"""Copies the string part of the integer checker (Solutions/Sigma15/Num*.lean) to the namespace SigmaFifteen.NF (Sx*.lean): unit STEP = 2 ^ 6 · 35138119,
functional accumulators, up to 16384 tiles. Usage: clone.py [names]"""
import re,sys,os
W=os.path.expanduser('~/claude/prove2me_workspace/Solutions/Sigma15/')
def drop(s,name):
    """removes a declaration with its doc comment"""
    m=re.search(r'(/--(?:(?!-/).)*-/\n)?(?:set_option [^\n]*\n)?(?:theorem|def|structure|lemma) '+re.escape(name)+r'(?=[\s({:]).*?(?=\n\n|\n(?:/--|/-!|theorem|def|structure|lemma|section|end|variable|namespace|set_option|attribute|noncomputable))',s,re.S)
    assert m,name
    return s[:m.start()]+s[m.end():]
def only(s,names):
    pass
JOBS={}
def job(new,old,imports,drops=(),subs=(),title=None):
    JOBS[new]=(old,imports,drops,subs,title)
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'jobs.py')).read())
def run(new):
    old,imports,drops,subs,title=JOBS[new]
    s=open(W+old+'.lean').read()
    i=s.index('set_option autoImplicit false')
    doc=s[:i]; body=s[i:]
    m=re.search(r'# (.*)',doc)
    head=''.join(f'import Solutions.Sigma15.{x}\n' for x in imports)+f'/-!\n# Up to 16384 tiles: {(title or m.group(1)).replace("The integer checker: ","")}\nCopy of `{old}.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.\n-/\n'
    for d in drops: body=drop(body,d)
    body=body.replace('namespace SigmaFifteen.Num.Rg\n','namespace SigmaFifteen.NF.Rg\nopen SigmaFifteen.Num hiding sq\nopen SigmaFifteen.Num.Rg SigmaFifteen.NF\n')
    body=body.replace('namespace SigmaFifteen.Num\n','namespace SigmaFifteen.NF\nopen SigmaFifteen.Num hiding sq\n')
    body=body.replace('end SigmaFifteen.Num','end SigmaFifteen.NF').replace('_root_.SigmaFifteen.Num.','_root_.SigmaFifteen.NF.')
    body=re.sub(r'(?<![.\w])Num\.(uend|ugap|ucrude|utan|tan|Good)\b',r'NF.\1',body)
    for a,b in subs:
        if isinstance(a,str):
            assert a in body,(new,a); body=body.replace(a,b)
        else:
            assert a.search(body),(new,a.pattern); body=a.sub(b,body)
    open(W+new+'.lean','w').write(head+body)
for n in (sys.argv[1:] or JOBS): run(n)
