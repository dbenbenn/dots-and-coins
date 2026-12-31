"""t7.py r f n nu j l : hints of one uncut box, strings of region2 (Lean), brute force at p = 0, 1/2, 1; env LIB, LD (levels 1 + l/LD), RAD (half width of the cell at f = 1), PROF"""
import sys,os,re,subprocess; sys.path[:0]=['exact/int']; from gen2 import *; import numpy as np, truth as t
a=sys.argv[1:7]; r,f=float(a[0]),float(a[1]); n,nu,bn,bd=map(int,a[2:]); rad=float(os.environ.get('RAD','.008')); LIB=os.environ.get('LIB','Sigma15'); LD=int(os.environ.get('LD','36')); tag='_'.join(a); W=os.path.expanduser('~/claude/prove2me_workspace')
C=ck.Cell(r-rad*f,r+rad*f); w=256//nu; lo,hi=1+bd/LD,1+(bd+1)/LD; B=ck.Box(w*(2*bn+1)//2,w//2,lo,hi); nt={}
H=region2(B,C,n,nt); print(a,nt)
L=head(n,128,C); L[0]='import Solutions.'+LIB+'.NumU'; L[-1]=f'def b : Box := {boxL(B)}'; L+=[f'def H : RegH := {regL(H)}','def lanes (x : ℕ) : List ℕ := (List.range F.n).map fun i => (x >>> (128*i)) % 2^128','def S := region2 tab b C F H','#eval region2OK tab b C F AN H',*[f'#eval IO.println (toString (lanes S.{v}))' for v in ('m0','m1','dl','rs')],
 "#eval ((pass1' tab b C F H).ok, (pass2' F H (pass1' tab b C F H)).ok, (pass1' tab b C F H).nE, (pass1' tab b C F H).nS, (pass2' F H (pass1' tab b C F H)).nc)"]
if 'PROF' in os.environ: L+=['set_option profiler true','theorem p1 : region2OK tab b C F AN H = true := by decide +kernel']
p=f'/tmp/T7_{tag}.lean'; open(p,'w').write('\n'.join(L))
o=subprocess.run(['lake','env','lean',p],cwd=W,capture_output=True,text=True,env=dict(os.environ,LEAN_PRIORITY='8')).stdout; print(a,o.split('\n')[0][:300],o.split('\n')[-2][:100] if 'PROF' not in os.environ else re.findall('type checking took.*',o)); q=re.findall(r'\[[^\]]*\]',o)
m0,m1,dl,rs=[np.array(eval(v),dtype=float)/(ck.TU//n) for v in q[-4:]]; tol=dl+np.roll(dl,1)+rs; print(a,'sums dl %.2f rs %.2f'%(dl.sum(),rs.sum()))
for p in (0,.5,1):
    x=t.truth(B,C.r0/ck.ONE+p*(C.r1-C.r0)/ck.ONE,n,lo,hi); e=abs(x-((1-p)*m0+p*m1))-tol; k=int(e.argmax()); print(a,'p',p,'max excess %.4f at %d: true %.3f string %.3f tol %.3f'%(e[k],k,x[k],(1-p)*m0[k]+p*m1[k],tol[k]),'mean diff %.4f'%(abs(x.mean()-((1-p)*m0+p*m1).mean())))
