"""mks.py DIR : the runs of S (native/one/runs.py) -> DIR/runs.bin, module StoreRuns (`runs`), one file SRun<i> for every run (native_decide, machine code of libsto.sh), SAll (every run bounds S). Independent of tables and certificate; depends on the rule q15 only.
The full set costs about 130 thread hours: do not start it before the certificate is accepted (lean/RESUME.md)."""
import sys,os,json,numpy as np
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H+'/../one']; import runs as Q
K=17320.508075688772; HD='set_option maxHeartbeats 0\nset_option autoImplicit false\nnamespace SigmaFifteen.Sto.Data\n'
def ints(v): return np.ceil(v/K*2**25).astype(np.int64)
def write_runs(D,RR,base=True):          # StoreRuns.runs: the runs before the corrections of one/fix.txt; StoreRuns1.runs1: the corrected ones, used by the certificate. Returns the numbers of the corrected runs
    R0=Q.all_runs(fix=False) if base else RR; ch=[i for i,(x,y) in enumerate(zip(R0,RR)) if not np.array_equal(ints(x[2]),ints(y[2]))]; assert len(R0)==len(RR)
    os.makedirs(D+'/src',exist_ok=True)
    for (a,b,v,*_),(a2,b2,*_2) in zip(RR,RR[1:]): assert b2<=b+2*a*(len(v)-1)          # runs may overlap (One.joined)
    def put(f,L):
        r=[]
        for a,b,v,*_ in L: r+=[a,b,len(v)]+ints(v).tolist()
        np.array(r,np.int64).tofile(D+f); return 8*len(r)
    n=put('/runs.bin',R0); n1=put('/runs1.bin',[RR[i] for i in ch])
    open(D+'/src/StoreRuns.lean','w').write(f'''import Solutions.Sigma15.StoI
{HD}def runsN : Array Nat := nat_files% "{D}/runs.bin" 0 {n} 1
@[noinline] def runs : List Tri.K.Rn := readRuns (bytesA 64 runsN[0]! {n} (ByteArray.emptyWithCapacity {n})) {len(RR)} 0
end SigmaFifteen.Sto.Data
''')
    t='runs'
    for k,i in enumerate(ch): t=f'({t}).set {i} fixed[{k}]!'
    fx=f'''def fixedN : Array Nat := nat_files% "{D}/runs1.bin" 0 {n1} 1
@[noinline] def fixed : List Tri.K.Rn := readRuns (bytesA 64 fixedN[0]! {n1} (ByteArray.emptyWithCapacity {n1})) {len(ch)} 0
''' if ch else ''
    open(D+'/src/StoreRuns1.lean','w').write(f'''import StoreRuns
import Solutions.Sigma15.StoS
{HD}{fx}@[noinline] def runs1 : List Tri.K.Rn := {t}
theorem get_set {{l : List Tri.K.Rn}} {{i j : Nat}} (h : j ≠ i) (a : Tri.K.Rn) : (l.set j a)[i]! = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
end SigmaFifteen.Sto.Data
''')
    return ch
def main(D):
    RR=Q.all_runs(); ch=write_runs(D,RR)
    for i,(a,b,v,k,g) in enumerate(RR):
        env,_,_,_,tol,_=Q.SEGS[k]; f=tuple(max(1,t//4) for t in tol)
        nm,l,im=('SFix','runs1','StoreRuns1') if i in ch else ('SRun','runs','StoreRuns')
        open(D+'/src/%s%d.lean'%(nm,i),'w').write(f'''import {im}
import Solutions.Sigma15.StoS
{HD}open SigmaFifteen.One OneArc
/-- cells {len(v)-1}, r from {b/2**25:.5f} to {(b+2*a*(len(v)-1))/2**25:.5f}; {g} values guessed -/
theorem {nm.lower()}{i} : ({l}[{i}]!).run.OK 12 b15 q15 := runB_ok (lev := {env[1]}) (s := {env[2]}) (levS := {env[3]}) (levM := {env[4]}) (τ := [{tol}, {f}]) (by decide) (by decide) (by decide) (by native_decide)
end SigmaFifteen.Sto.Data
''')
    N=len(RR); t='\n'.join('  | %d, _ => sfix%d'%(i,i) if i in ch else '  | %d, _ => by unfold runs1; %sexact srun%d'%(i,'rw ['+', '.join(['get_set (by decide)']*len(ch))+']; ' if ch else '',i) for i in range(N))
    open(D+'/src/SAll.lean','w').write('import StoreRuns1\n'+''.join('import %s%d\n'%('SFix' if i in ch else 'SRun',i) for i in range(N))+f'''{HD}open One OneArc
theorem sall : ∀ i < {N}, (runs1[i]!).run.OK 12 b15 q15 := fun i h => match i, h with
{t}
  | n + {N}, h => absurd h (by omega)
theorem one : ∀ r ∈ runs1, r.run.OK 12 b15 q15 := runs_all (n := {N}) (by native_decide) sall
end SigmaFifteen.Sto.Data
#print axioms SigmaFifteen.Sto.Data.one
''')
    json.dump([dict(i=i,a=a,b=b,cells=len(v)-1,guessed=g,env=Q.SEGS[k][0][1:],fixed=i in ch) for i,(a,b,v,k,g) in enumerate(RR)],open(D+'/runs.json','w'))
    print(N,'runs',sum(len(x[2])-1 for x in RR),'cells, guessed',sum(x[4] for x in RR))
if __name__=='__main__': main(sys.argv[1])
