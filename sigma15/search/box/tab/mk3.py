"""mk3.py OLD NEW : new state (second ladder of grid.LAD) from the old one: node values and parts copied, levels translated; then state.py computes all raises"""
import sys,shutil; sys.path[:0]=['box/tab']; from state import *; A,B=sys.argv[1:3]; os.makedirs(B,exist_ok=True); [os.path.exists(B+'/'+f) or os.link(A+'/'+f,B+'/'+f) for f in ('NS.npy','TT.pt')]; s=State(B); o=np.load(A+'/lev.npy'); P=np.load(A+'/sp.npy'); a=s.NS[:-1]; R=np.maximum.outer(a,a)
MAP={'DE':[0,0,1,1,2],'DD':[0,0,1,2,3,3],'DC':[0,0,1,2,3,4,4],'CA':[0,2,3,3],'CB':[0,0,1,2,3,4,4],'CC':[0,0,0,2,3,4,4],'BB':[0,0,1,2,3,3],'BA':[0,1,1,2],'AA':[0,0,1,2,3],'A0':[0,0,1,2]}; L=np.zeros_like(o)
for c,m in MAP.items(): k=s.cl==c; L[k]=np.array(m)[np.maximum(o[k],0)]
ca=s.cl=='CA'; L[ca&(L==0)&(R<9.5)]=1; L[ca&(R>=9.5)]=np.minimum(L,1)[ca&(R>=9.5)]; dc=(s.cl=='DC')&(R>=19.99); L[dc]=np.minimum(L,1)[dc]; dd=(s.cl=='DD'); L[dd&(R>=24.4)]=0; k=dd&(R>=19.99)&(R<24.4); L[k]=np.minimum(L,1)[k]          # beyond 20 only two kinds of strings: (2, 16) and (1, 8)
if 'DRY' in os.environ: np.save(B+'/target.npy',L); sys.exit()
s.apply(L,P)
