"""at.py T.pt "r,s,angle ..." : T at a point (node part, raise), and tight brackets (thin cells, fine setting): main part and main + loss, max over the grid angles next to it"""
import sys; sys.path[:0]=['box/tab']; from grid import *; torch.set_num_threads(4); d=torch.load(sys.argv[1],weights_only=False,mmap=True); NS=d['NS']; g=Grid(NS)
for p in sys.argv[2].split():
    r,s,t=map(float,p.split(',')); i,j=[int(np.clip(np.searchsorted(NS,x,'right')-1,0,len(NS)-2)) for x in (r,s)]; a,b=[(x-NS[k])/(NS[k+1]-NS[k]) for x,k in ((r,i),(s,j))]; h=t/np.pi*1024; k=min(int(h),1023); T=sum(w*float(d['TT'][i+u,j+v,k]) for u,v,w in ((0,0,(1-a)*(1-b)),(1,0,a*(1-b)),(0,1,(1-a)*b),(1,1,a*b))); z=float(d['Z'][i,j,k]); o='%s cells [%.4g %.4g] [%.4g %.4g]: T = %.2f + raise %.2f;'%(p,NS[i],NS[i+1],NS[j],NS[j+1],T,z); f=.03; fr=int(r>=4); m=mode(NS[i],NS[j]) if r>=s else 'A'
    for na in (1024,4096):
        nu,ns=(16,2) if fr else (64,6); Z=Strings([(x-h0(x)*f/2,x+h0(x)*f/2) for x in (r,s)],na,nu,ns,fr,P=4,DM=6); M,L=Z.bound([0],Z,[1],mode=m); q=int(t/np.pi*na); q=min(q,na//2-1) if na//2<=q else q; q=int(t/(2*np.pi)*na); M=M[0,0].amax((0,1)); o+=' n %d: %.2f + %.2f;'%(na,float(M[q:q+2].max()),float(L[0,0][q:q+2].max()))
    print(o,flush=True)
