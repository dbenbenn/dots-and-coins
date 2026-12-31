"""prodtest.py CELL1.pkl CELL2.pkl [M] : kernel times of the pair check (tabOK) for the bins stored by cellfile.py, N N' only; M x M copies of the pair in one theorem share the derived strings"""
import sys,pickle; sys.path[:0]=['exact/int']; from cellfile import *
A,B=[pickle.load(open(p,'rb')) for p in sys.argv[1:3]]; n=A[2]; SA,SB=A[-1],B[-1]; K=[k for k in SA if k[2]==1 and k in SB]
L=['import Solutions.Sigma15.NumFinS','set_option maxRecDepth 1000000','set_option exponentiation.threshold 200000','set_option autoImplicit false','namespace SigmaFifteen.Num.Ex',f'def F : Fmt := mkFmtS {n} 64']
for i,k in enumerate(K): L+=[f'def X{i} : ℕ := {SA[k]:#x}',f'def Y{i} : ℕ := {SB[k]:#x}']
c=60000//len(K)
L+=['''def swp (w BN x s : ℕ) : ℕ := (fun M => ((x &' M) <<' (w *' s)) +' ((x >>' (w *' s)) &' M)) (BN /' (1 <<' (w *' s) +' 1))
def revB (F : Fmt) (a : ℕ) : ℕ := swp F.w F.BN (swp F.w F.BN (swp F.w F.BN (swp F.w F.BN (swp F.w F.BN (swp F.w F.BN (swp F.w F.BN (swp F.w F.BN (swp F.w F.BN a 1) 2) 4) 8) 16) 32) 64) 128) 256
def _root_.SigmaFifteen.Num.Der.revB (F : Fmt) (d : Der) : Der := d.map fun a => (Ex.revB F a) <<' F.w
def ptB (F : Fmt) (a b : ℕ) : (Der × Der) × Der × Der := (fun X Y : Der => ((X, X.revB F), Y, Y.revB F)) (deriveS F (S4.load F a)) (deriveS F (S4.load F b))''','def pt (F : Fmt) (a b : ℕ) : (Der × Der) × Der × Der := (fun X Y : Der => ((X, X.rev F), Y, Y.rev F)) (deriveS F (S4.load F a)) (deriveS F (S4.load F b))']
def lst(m): return '['+', '.join(f'(⟨false, {c}, 0⟩, pt F X{i} Y{i})' for i in range(m))+']'
hi=(1<<62)-1; J='(F.J *\' %d)'%((1<<62)-1)
L+=['set_option Elab.async false','#eval IO.monoMsNow']
for nm,st in [*[(nm.upper(),st.replace('pt F','ptB F').replace('.rev F','.revB F')) for nm,st in ()],('load','Nat.ble 0 (S4.load F X0).rs'),('small','S4.small F (S4.load F X0)'),('der','Nat.ble 0 (deriveS F (S4.load F X0)).wt'),('rev1','Nat.ble 0 ((deriveS F (S4.load F X0)).rev F).m0'),('drev',"(fun d : Der => Nat.ble 0 d.m0 && Nat.ble 0 d.m1 && Nat.ble 0 d.up && Nat.ble 0 d.gr && Nat.ble 0 d.gr0 && Nat.ble 0 d.dl && Nat.ble 0 d.rs && Nat.ble 0 d.dv && Nat.ble 0 d.w && Nat.ble 0 d.wt) ((deriveS F (S4.load F X0)).rev F)"),
   *[(nm,'('+' && '.join(f'tabOK F (prods F [(⟨false, 60000, 0⟩, pt F X{i} Y{j})] Prods.zero) 0 {J} {J} {J} {J}' for i,j in ij)+')') for nm,ij in (('one',[(0,0)]),('diag',[(0,0),(1,1),(2,2)]),('all9',[(i,j) for i in range(3) for j in range(3)]))],
   ('sum9',f'tabOK F (prods F ['+', '.join(f'(⟨false, 6000, 0⟩, pt F X{i} Y{j})' for i in range(3) for j in range(3))+f'] Prods.zero) 0 {J} {J} {J} {J}')]+[('eqB','Nat.beq (((deriveS F (S4.load F X0)).rev F).m0) (((deriveS F (S4.load F X0)).revB F).m0)')]+[(nm,'('+' && '.join(f'tabOK F (prods F [(⟨false, 60000, 0⟩, ptB F X{i} Y{j})] Prods.zero) 0 {J} {J} {J} {J}' for i,j in ij)+')') for nm,ij in (('Bone',[(0,0)]),('Bdiag',[(0,0),(1,1),(2,2)]),('Ball9',[(i,j) for i in range(3) for j in range(3)]))]: L.append(f'theorem {nm} : {st} = true := by decide +kernel\n#eval IO.monoMsNow')
open('/tmp/prod.lean','w').write('\n'.join(L+['end SigmaFifteen.Num.Ex'])+'\n'); o=lean('/tmp/prod.lean'); T=[int(v) for v in re.findall(r'^(\d+)$',o,re.M)]; print(len(K),'strings',re.findall('error.*',o)[:4],dict(zip(re.findall(r'^theorem (\w+)',open('/tmp/prod.lean').read(),re.M),[b-a for a,b in zip(T,T[1:])])))
