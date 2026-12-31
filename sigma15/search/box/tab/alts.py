"""alts.py DIR "CLASS LEVEL, CLASS LEVEL, ..." : the raise of all pairs of T cells of the class at the (cheaper) LEVEL where the present level is higher, with the present number of parts: DIR/alt_CLASS_LEVEL.pt = list of (i, j, raise [m, m, 1024] in half precision, rounded up by .01)"""
import sys; sys.path[:0]=['box/tab']; from state import *; D=sys.argv[1]; s=State(D); tri=np.tril(np.ones((s.K,s.K),bool))
for w in sys.argv[2].split(','):
    c,l=w.split(); l=int(l); G={}; q=[]
    for i,j in zip(*np.where((s.cl==c)&(s.lev>l)&tri)): G.setdefault((setting(s.NS[i],s.NS[j],l),int(s.sp[i,j])),[]).append((int(i),int(j)))
    def out(i,j,z): q.append((int(i),int(j),(torch.where(z<-1e8,z*0,z)+.01).half().clone()))
    for (st,m),p in G.items():
        for a in range(0,len(p),6000): s.g.raises(st,p[a:a+6000],out,m=m)
    torch.save(q,D+'/alt_%s_%d.pt'%(c,l)); print(c,l,len(q),'pairs',flush=True)
