"""nodF.py DIR RMIN OUT : node values of T with the main part of mode F (no products with K > 0) where the larger distance is >= RMIN, the other values from DIR/TT.pt"""
import sys; sys.path[:0]=['box/tab']; from grid import *; D,RM,OUT=sys.argv[1],float(sys.argv[2]),sys.argv[3]; NS=np.load(D+'/NS.npy'); n=len(NS); TT=torch.load(D+'/TT.pt'); t0=time.time()
w=np.r_[np.minimum(np.diff(NS),.06*np.array([h0(x) for x in NS[:-1]])),0]; C=[(x,x+max(v,1e-9)) if i<n-1 else (x-1e-3,x) for i,(x,v) in enumerate(zip(NS,w))]; p=np.r_[np.zeros(n-1,int),1]; Z=Strings(C,2048,16,2,1,P=2,DM=4); far=np.where(NS>=RM)[0]
for a in range(0,len(far),48):
    I=far[a:a+48].tolist(); SP=None
    for b in range(0,I[-1]+1,48):
        J=list(range(b,min(b+48,I[-1]+1))); M=Z.bound(I,Z,J)[0]; v=torch.stack([torch.stack([M[x,y,p[i],p[j]] for y,j in enumerate(J)]) for x,i in enumerate(I)]); TT[np.ix_(I,J)]=v; TT[np.ix_(J,I)]=v.transpose(0,1)
    print('%d of %d, %.0f s'%(a+len(I),len(far),time.time()-t0),flush=True)
torch.save(TT,OUT)
