"""blocktest.py kinds CELL.pkl ... / CELL.pkl ... : kernel time of blocks of pairs of cells (all bins stored by cellfile.py), one theorem per number of pairs; kinds: NN (far) or all (D D', D N', N D', N N' where stored)"""
import sys,pickle; sys.path[:0]=['exact/int']; from cellfile import *
kd=sys.argv[1]; s=sys.argv.index('/'); A,B=[[pickle.load(open(p,'rb')) for p in a] for a in (sys.argv[2:s],sys.argv[s+1:])]; n=A[0][2]; k2=n.bit_length()-1
L=['import Solutions.Sigma15.NumFinS','import Solutions.Sigma15.NumRevS','set_option maxRecDepth 1000000','set_option exponentiation.threshold 200000','set_option autoImplicit false','namespace SigmaFifteen.Num.Ex',f'def F : Fmt := mkFmtS {n} 64']
nm=lambda s,i,k:f'{s}{i}_{k[0]}_{k[1]}_{k[2]}'
for s,Z in (('X',A),('Y',B)):
    for i,c in enumerate(Z): L+=[f'def {nm(s,i,k)} : ℕ := {v:#x}' for k,v in c[-1].items() if kd!='NN' or k[2]==1]
def P(i,j):
    SA,SB=A[i][-1],B[j][-1]; T=[(k,(k[0],k[1],b)) for k in SA for b in (0,1) if (k[0],k[1],b) in SB and (kd!='NN' or k[2]==b==1)]; c=65536//len(T); return '['+', '.join(f'(⟨false, {c}, 0⟩, {nm("X",i,k)}, {nm("Y",j,l)})' for k,l in T)+']',len(T)
J='(F.J *\' %d)'%((1<<62)-1); L+=['set_option Elab.async false','set_option profiler true','set_option profiler.threshold 1','#eval IO.monoMsNow']; q=[]
for m in range(1,1+max(len(A),len(B))):
    ij=[(i,j) for i in range(min(m,len(A))) for j in range(min(m,len(B)))]; q.append((len(ij),sum(P(*x)[1] for x in ij)))
    L+=['theorem b%d : (%s) = true := by decide +kernel'%(m,' && '.join(f'pairOK F {k2} {P(*x)[0]} 0 {J} {J} {J} {J}' for x in ij)),'#eval IO.monoMsNow']
out=f'/tmp/block_{os.getpid()}.lean'; open(out,'w').write('\n'.join(L+['end SigmaFifteen.Num.Ex'])+'\n'); o=lean(out); T=[int(v) for v in re.findall(r'^(\d+)$',o,re.M)]; tc=[float(a)*(1000 if u=='s' else 1) for a,u in re.findall(r'type checking took ([\d.]+)(m?s)',o)]; print('kernel ms',tc); print(re.findall('error.*',o)[:4],'(pairs, products): ms',list(zip(q,[b-a for a,b in zip(T,T[1:])])),'%.0f kB'%(os.path.getsize(out)/1000))
