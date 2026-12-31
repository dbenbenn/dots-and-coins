"""tgrid2.py DIR N : recomputes the raises of N random pairs per setting of a saved state and compares them with the saved ones"""
import sys; sys.path[:0]=['box/tab']; from state import *; D,N=sys.argv[1],int(sys.argv[2]); s=State(D); rng=np.random.default_rng(0); G={}
for i in range(s.K):
    for j in range(i+1): G.setdefault((LAD[s.cl[i,j]][s.lev[i,j]],int(s.sp[i,j])),[]).append((i,j))
for (st,m),v in sorted(G.items(),key=lambda z:-len(z[1]))[:int(sys.argv[3]) if len(sys.argv)>3 else 8]:
    q=[v[k] for k in rng.permutation(len(v))[:N]]; e=[]
    def out(i,j,z): z=torch.where(z<-1e8,z*0,z); w=s.sub[i,j] if m>1 else s.Z[i,j][None,None]; e.append(float((z-w).abs().max()))
    s.g.raises(st,q,out,m=m); print(st,m,'%d pairs, largest difference %.1e'%(len(e),max(e)),flush=True)
