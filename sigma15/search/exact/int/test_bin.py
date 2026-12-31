"""test_bin.py : the check binGeo (NumBinS.lean) on bins from gen_bin.py: true, and false when a number, a weight or a border is wrong. Run from the folder `fifteen`; needs NumBinS and NumTabV built.
(A smaller weight need not be refused where area is given up: the bound of the total variation does not change.)"""
import sys,os,subprocess,re; sys.path[:0]=['exact/int']; import gen_bin as g
W=os.path.expanduser('~/claude/prove2me_workspace')
cases=dict(full=(0,64,45,46,45),lacut=(64,128,38,39,36),both=(192,256,43,44,36),corner=(224,256,47,48,36),start=(0,64,36,37,36),small=(224,256,95,96,72),none=(192,256,42,43,36))
cases['full']=(192,256,36,37,36)
L=['import Solutions.Sigma15.NumBinS','import Solutions.Sigma15.NumTabV','set_option maxRecDepth 1000000','set_option exponentiation.threshold 100000','namespace SigmaFifteen.Num.TB']
for k,c in cases.items():
    B=g.binL(*c)
    if B is None: print(k,g.binL.why); continue
    assert g.geo(B); a,l,e=B.args(); print(k,c,'m',B.m,B.mm,[('e' if P.edge else 'f',2*P.uh,P.w) for P in B.L],'loss %.5f V1/V0-1 %.1e'%(B.ew/2**30,B.V1/B.V0-1))
    L+=[f'def L_{k} : List Piece := {l}',f'theorem t_{k} : binGeo tabV {a} L_{k} {e} = true := by decide +kernel']
    f=lambda m,a=a,l=None,e=e:L.append(f'theorem x_{k}_{len(L)} : binGeo tabV {a} {l or "L_"+k} {e} = false := by decide +kernel -- {m}')
    f('ew',e=f'{B.ew-1} {B.V0} {B.V1}'); f('V0',e=f'{B.ew} {B.V0+1} {B.V1}'); f('V1',e=f'{B.ew} {B.V0} {B.V1-1}')
    P=B.L[-1]; P.w+=1; f('weight up',l=B.args()[1]); P.w-=1
    if B.m==B.a0: P.w-=8; f('weight down',l=B.args()[1]); P.w+=8
    P.uc+=1; f('border',l=B.args()[1]); P.uc-=1; P.uh+=1; f('width',l=B.args()[1]); P.uh-=1
    P.la+=1; f('level',l=B.args()[1]); P.la-=1
    f('m',a=f'{B.a0} {B.a1} {B.la} {B.lb} {B.ld} {B.m+1} {B.mm}'); 
    if len(B.L)>1: L.append(f'theorem y_{k} : binGeo tabV {a} L_{k}.tail {e} = false := by decide +kernel')
    if B.L[0].edge and not B.L[-1].edge: f("m'",a=f'{B.a0} {B.a1} {B.la} {B.lb} {B.ld} {B.m} {B.mm-1}')
L+=['end SigmaFifteen.Num.TB']; open('/tmp/TBin.lean','w').write('\n'.join(L))
o=subprocess.run(['lake','env','lean','/tmp/TBin.lean'],cwd=W,capture_output=True,text=True,env=dict(os.environ,LEAN_PRIORITY='8')); e=[l[:200] for l in o.stdout.split('\n') if 'error' in l]; print(len([l for l in L if l.startswith('theorem')]),'statements,',len(e),'wrong',*e,sep='\n'); print(o.stderr[-300:] if o.returncode and not e else '')
