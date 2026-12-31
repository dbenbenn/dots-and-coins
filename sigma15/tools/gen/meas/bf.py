"""bn.py DIR SET [N] : CPU seconds of the parts of the program for N random sides of the plan on each side (one string cell each): fine strings, coarse strings, transforms, product; against rule.sec -> DIR/bn_SET.json"""
import sys,json,subprocess,os,re
S='/home/claude/claude/disk42-search/fifteen/lean/native/store'; sys.path.insert(0,S); A=sys.argv[1:]; sys.argv=['drive.py','none',os.environ.get('BNP','/tmp/sigma15-native/gen/plan')]; exec(compile(open(S+'/drive.py').read().replace('__file__',repr(S+'/drive.py')),'d','exec'))
Z,st=A[0],A[1]; n=int(A[2]) if len(A)>2 else 6; R=runpy.run_path(os.environ.get('BNR',S+'/rule.py')); q=Pl(R); p=plan(); rg=np.random.default_rng(3); C=[(f['h'],f['hy'],c) for f in p['files'] if f['set']==st for c in f['cells'] if c[1]>=0]; yy=json.load(open(D+'/meta.json'))['Y']
X=[];Y=[]
def pick(I):                                     # n sides (cell, width), evenly over log r
    U=sorted(I); x=np.log([max(q.Y[z],1e-3) for z,_ in U]); w=np.linspace(x[0],x[-1],n); return [I[U[i]] for i in sorted({int(abs(x-v).argmin()) for v in w})]
for T,i in ((X,0),(Y,1)):
    I={}; [I.setdefault((c[i],(h,hy)[i]),(c[i],(h,hy)[i],q.sp(*c))) for h,hy,c in (C[j] for j in rg.permutation(len(C)))]
    for z,w,s in pick(I): a=int(rg.integers(s)); E=P.ends((q.Y[z+1]-q.Y[z])/s,w,q.Y[z]+a*(q.Y[z+1]-q.Y[z])/s); j=int(rg.integers(len(E)-1)); T.append((z,a,s,E[j],E[j+1]))
L=lambda T:'['+', '.join('⟨%d, %d, %d, false, 0, [%d, %d]⟩'%t for t in T)+']'
open(f'{Z}/src/Bn{st}.lean','w').write(f'''import Solutions.Sigma15.StoW
import StoreB
import Set{st}
set_option maxRecDepth 1000000
open SigmaFifteen SigmaFifteen.Sto SigmaFifteen.Sto.Data Sx
namespace SigmaFifteen.Sto.Bn{st}
def XS : List Side := {L(X)}
def YS : List Side := {L(Y)}
def now : IO Nat := do return (((← IO.FS.readFile "/proc/thread-self/schedstat").splitOn " ").headD "0").toNat! / 1000
@[noinline] def lz {{α : Type}} (f : Unit → α) : IO α := IO.lazyPure f
def go : IO Unit := do
  let E := Set{st}.E; let Z := Set{st}.Z; let n := 2 ^ Z.P.k; let tb := Tb.of E.tab; let _ ← lz fun _ => (E.B.length, E.R.length, (E.B'.length, E.R'.length))
  let mut X := #[]; let mut Y := #[]
  for s in XS do for c in s.cells nodesY do
    let t0 ← now; let F ← lz fun _ => fineS E.tab tb (E.K * n) E.B c.c E.oX
    let t1 ← now; let F := F.getD #[]; if F.isEmpty then IO.println "refused"
    let S ← lz fun _ => cellF n E.K Z.U (keysB E.B) F E.R; let t2 ← now; let S := S.getD #[]; if S.isEmpty then IO.println "refused"
    let x ← lz fun _ => Z.x S; let _ ← lz fun _ => x.s.length; let t3 ← now; X := X.push x
    IO.println s!"X {{s.c}} {{t1 - t0}} {{t2 - t1}} {{t3 - t2}}"
  for s in YS do for c in s.cells nodesY do
    let t0 ← now; let F ← lz fun _ => fineS E.tab tb (E.K * n) E.B' c.c E.oY
    let t1 ← now; let F := F.getD #[]; if F.isEmpty then IO.println "refused"
    let S ← lz fun _ => cellF n E.K Z.U (keysB E.B') F E.R'; let t2 ← now; let S := S.getD #[]; if S.isEmpty then IO.println "refused"
    let y ← lz fun _ => Z.y S; let _ ← lz fun _ => y.s.length; let t3 ← now; Y := Y.push y
    IO.println s!"Y {{s.c}} {{t1 - t0}} {{t2 - t1}} {{t3 - t2}}"
  let t0 ← now; let mut m := 0
  for x in X do for y in Y do let t ← lz fun _ => Z.t x y; m := m + t.1.size
  IO.println s!"P {{X.size * Y.size}} {{(← now) - t0}} 0 0"
#eval go
end SigmaFifteen.Sto.Bn{st}
''')
r=subprocess.run(['bash','-c',f'cd ~/claude/prove2me_workspace; P=$(lake env printenv LEAN_PATH); LEAN_PRIORITY=8 LEAN_PATH=$P:{Z}/lib lean -j1 --root={Z}/src --load-dynlib={Z}/libsto.so --load-dynlib={Z}/so/{st}.so {Z}/src/Bn{st}.lean'],capture_output=True,text=True); o=[l.split() for l in r.stdout.split('\n') if re.match(r'[XYP] \d+ \d+ \d+ \d+$',l)]
if not o: print(st,'FAILED',r.stdout[-600:],r.stderr[-300:]); sys.exit(1)
u=R['par'](*R['INFO'][st]); hot=st[-1]; out=[]
for l in o:
    if l[0]=='P': t=R['T'][u['n']]; j=R['jobs'](u['nu'],u['ns'],u['mo']); print('%-5s product %.1f ms, plan %.1f'%(st,int(l[2])/1e3/int(l[1]),(j*t[0]+t[1])/1e3)); out.append(('P',0,int(l[2])/1e6/int(l[1]),(j*t[0]+t[1])/1e6)); continue
    k=u['kx' if l[0]=='X' else 'ky']; e=R['sec'](q.Y[int(l[1])],k,u['n'],u['nu'],u['ns'],u['mo'],u['K'],u['tol']); f=[int(x)/1e6 for x in l[2:]]; out.append((l[0],q.Y[int(l[1])],*f,*map(float,e))); print('%-5s %s r %-8.4g fine %.2f (plan %.2f, ratio %.2f) coarse %.2f (plan %.2f) transforms %.3f s'%(st,l[0],q.Y[int(l[1])],f[0],e[0],f[0]/e[0],f[1],e[1],f[2]))
json.dump(out,open(f'{Z}/bn_{st}.json','w'))
