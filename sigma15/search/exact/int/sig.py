import sys,re
# print declarations with statement only (up to := or by at line end)
for f in sys.argv[1:]:
    print('=====',f); L=open(f).read().split('\n'); out=[];on=False
    for i,l in enumerate(L):
        if re.match(r'(private |noncomputable |omit .* in|@\[.*\] )*(theorem|lemma|def|structure|abbrev|instance|variable|open|namespace|section|end)\b',l) or l.startswith('/--') or l.startswith('/-!'): on=True; isdef=bool(re.search(r'\b(def|structure|abbrev)\b',l.split('(')[0]))
        if on:
            m=re.search(r':=( by)?\s*$|:= (fun|by|⟨|rfl|\()',l)
            if m and not isdef and not l.startswith('/--'): print(l[:m.start()]); on=False
            else:
                print(l)
                if l.strip()=='' or (l.startswith('/-') and l.rstrip().endswith('-/')): on=False
