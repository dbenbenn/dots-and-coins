"""cellfile.py r f n nu OUT [kinds] : Lean file with the stored strings of one cell of distances (NumFinS.cellN / cellDN), one theorem per bin; so far the full bins only.
Environment: RAD half width of a cell per unit of f (default .008), BINS=lo:hi bands, DIRS=lo:hi directions, D=1 also D = M - N (bands below DB, default 3), PROF=1 time of the kernel.
The rounded numbers come from Lean itself (#eval of `store`)."""
import sys,os,subprocess,re,time; sys.path[:0]=['exact/int']; from gen2 import *; import gen_edge
from concurrent.futures import ProcessPoolExecutor
sys.set_int_max_str_digits(0); W=os.path.expanduser('~/claude/prove2me_workspace'); rad=float(os.environ.get('RAD','.008')); E=os.environ.get
STORE="""def store (F : Fmt) (s : S4) : ℕ := (List.range F.n).foldl (fun L i =>
  (fun m0 m1 dl rs => (fun a b => (fun d r => L + (a + b * 2^13 + d * 2^26 + r * 2^45) * 2^(64*i)) ((4096*dl + F.T - 1) / F.T) ((4096*rs + max (adist (4096*m0) (F.T*a)) (adist (4096*m1) (F.T*b)) + F.T - 1) / F.T))
    ((4096*m0 + F.T/2) / F.T) ((4096*m1 + F.T/2) / F.T)) (lnS F s.m0 i) (lnS F s.m1 i) (lnS F s.dl i) (lnS F s.rs i)) 0"""
def lean(p,prio='8'): return subprocess.run(['lake','env','lean',p],cwd=W,capture_output=True,text=True,env=dict(os.environ,LEAN_PRIORITY=prio)).stdout
def hd(n,C): return ['import Solutions.Sigma15.NumFinS','import Solutions.Sigma15.NumTabV','set_option maxRecDepth 1000000','set_option exponentiation.threshold 200000','set_option autoImplicit false','namespace SigmaFifteen.Num.Ex',f'def F : Fmt := mkFmt {n} 128',f'def C : Cell := {cellL(C)}',f'def AN : ℕ := {ann(C):#x}']
def full(b,l,nu):
    """(uc, uh, la, lb) if the bin is not cut"""
    uh=128//nu; uc=uh*(2*b+1); return (uc,uh,36+l,37+l) if 3*(37+l)<4*36 and (37+l)*(ck.trig(uc-uh)[0]+1)**2<=36<<56 else None
def one(a):
    b,l,nu,C,n,D=a; uc,uh,la,lb=full(b,l,nu); B=ck.Box(uc,uh,la/36,lb/36); nt={}; h=region2(B,C,n,nt); r=[b,l,f'[({boxL(B)}, 65536, {regL(h)})]',nt]
    if D: M=gen_edge.unitL(uc,uh); nm={}; g=region2(M,C,n,nm); r+=[f'[({M.lean()}, 65536, {regL(g)})]',nm]
    return r
def main():
    r,f=map(float,sys.argv[1:3]); n,nu=map(int,sys.argv[3:5]); out=sys.argv[5]; C=ck.Cell(r-rad*f,r+rad*f); bl=slice(*map(int,E('BINS','0:12').split(':'))); bd=slice(*map(int,E('DIRS',f'0:{nu}').split(':'))); DB=int(E('DB','3')) if 'D' in os.environ else 0
    J=[(b,l,nu,C,n,l<DB) for b in range(nu)[bd] for l in range(12)[bl] if full(b,l,nu)]; t=time.time()
    with ProcessPoolExecutor(6) as P: R=list(P.map(one,J))
    print(len(J),'bins, hints %.0f s;'%(time.time()-t),'arcs',sum(x[3]['arcs'] for x in R)/len(R),'kinds',[sum(x[3]['kinds'][k] for x in R) for k in range(4)],'crude lenses',sum(x[3]['crude'] for x in R),flush=True)
    L=hd(n,C)+[STORE]
    for x in R: b,l=x[:2]; L+=[f'def L{b}_{l} : List (Box × ℕ × RegH) := {x[2]}',f'#eval IO.println s!"({{piecesOK tabV C F AN L{b}_{l}}}, {{store F (mixS tabV C F 0 L{b}_{l})}})"']+([f'def M{b}_{l} : List (Box × ℕ × RegH) := {x[4]}',f'#eval IO.println s!"({{piecesOK tabV C F AN M{b}_{l}}}, {{store F (S4.diff F (mixS tabV C F 0 M{b}_{l}) (mixS tabV C F 0 L{b}_{l}))}})"'] if len(x)>4 else [])
    open(out+'.0.lean','w').write('\n'.join(L)); t=time.time(); o=lean(out+'.0.lean'); v=re.findall(r'\((true|false), (\d+)\)',o); k=sum(1+(len(x)>4) for x in R)
    print('numbers %.0f s'%(time.time()-t),[i for i,a in enumerate(v) if a[0]!='true'],o[:500] if len(v)!=k else ''); L=hd(n,C)+(['set_option Elab.async false','set_option profiler true'] if 'PROF' in os.environ else [])+['theorem hA : annOK C AN 16384 0 = true := by decide +kernel']; i=0; S={}
    for x in R:
        b,l=x[:2]; L+=[f'def L{b}_{l} : List (Box × ℕ × RegH) := {x[2]}',f'def N{b}_{l} : ℕ := {int(v[i][1]):#x}']; S[b,l,1]=int(v[i][1]); i+=1
        if len(x)>4: L+=[f'def M{b}_{l} : List (Box × ℕ × RegH) := {x[4]}',f'def D{b}_{l} : ℕ := {int(v[i][1]):#x}',f'theorem h{b}_{l} : cellDN tabV C F AN 0 L{b}_{l} M{b}_{l} N{b}_{l} D{b}_{l} = true := by decide +kernel']; S[b,l,0]=int(v[i][1]); i+=1
        else: L+=[f'theorem h{b}_{l} : cellN tabV C F AN 0 L{b}_{l} N{b}_{l} = true := by decide +kernel']
    open(out,'w').write('\n'.join(L+['end SigmaFifteen.Num.Ex'])+'\n'); import pickle; pickle.dump((r,f,n,nu,C.rc,C.rho,S),open(out+'.pkl','wb')); t=time.time(); o=lean(out); T=[float(a)*(1 if u=='s' else .001) for a,u in re.findall(r'type checking took ([\d.]+)(m?s)',o)]
    print('check %.0f s'%(time.time()-t),'errors:',o.count('error'),re.findall('error.*',o)[:3],'kernel',len(T),'sum %.1f s'%sum(T),[round(a,2) for a in sorted(T)[-6:]],'size %.0f kB'%(os.path.getsize(out)/1000))
if __name__=='__main__': main()
