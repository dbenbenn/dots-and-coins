"""kcost.py DIR : cost in Lean's kernel of a state (state.py), with the settings of grid.LAD. Measured times of the checker (lean/RESUME.md, bosgame under load):
twelve large multiplications of .1 ms (512 tiles) per string (the partner's strings of the band are mixed with the coefficients first); strings once per cell of distances and setting: 3 ms per arc, about 3.9 r (at least 6) arcs per piece, PC pieces per bin of the whole sector and sub-band (8 bins: 199 coarse far, 548 fine). Since 28 December the arcs are counted (arcs.json), not guessed; 3 ms per arc is the checker's own measurement for far cells."""
import sys; sys.path[:0]=['box/tab']; from grid import *
def bands(b,nu): return int(np.clip(np.ceil((1/np.cos(np.pi/6*(b+1)/nu)**2-1)*36-1e-9),0,12))
def nst(nu,ns,mo): return sum(len(slist(b,nu,ns,int(mo=='F'))) for b in range(nu))
def pieces(f,nu,ns): return (199 if f>=1 else 548 if f>.25 else 1942)*max(1,(nu*ns/8)**.5)
AF=HERE+'/arcs.json'          # arcs visited by strs2 per cell, all bins and bands, counted at some distances (every fourth bin), 2 strings families far (tiles n and 4 n), 4 near: divided by that, the arcs of one checker run
def arcs(r,f,na,nu,ns,far,DM):
    import json; R=[.003,.03,.15,.6,1.5,2.5,4.5,7,9.3,14,20,30,42,55]; A=arcs.d=getattr(arcs,'d',None) or (json.load(open(AF)) if os.path.exists(AF) else {}); k='%g_%d_%d_%d_%d'%(f,nu,ns,far,DM)
    if k not in A:
        FL.cellstr.restype=ctypes.c_long; FL.cellstr.argtypes=[d,d]+[ctypes.c_int]*8+[ctypes.c_void_p]*2; o=[]; buf=np.zeros(200*NF*512,np.int16); w=np.zeros(1000)
        for x in R: a,b=cell(x,f*h0(x)); b_=range(1,nu,max(1,nu//(4 if x<10 else 2))); o.append(sum(FL.cellstr(a,b,q,nu,512,ns,far,8,DM,11,P_(buf),P_(w)) for q in b_)*nu/len(b_)/(2 if far else 4))
        A[k]=o; json.dump(A,open(AF,'w'))
    return float(np.exp(np.interp(np.log(r),np.log(R),np.log(np.maximum(A[k],1)))))
def cost(NS,lev,verb=True):
    g=Grid(NS); K=g.K; D={}; use={}; tot=np.zeros(2); R=[]
    for i in range(K):
        for j in range(i+1): D.setdefault((cls(NS[i],NS[j]),int(lev[i,j]),LAD[cls(NS[i],NS[j])][int(lev[i,j])][6]),[]).append((i,j))
    for (c,l,mo),q in sorted(D.items()):
        st=LAD[c][l]; st=st[:6]+st[7:]; dl_=max(4,st[4]) if c[0]!='D' else 4;  f,na,nu,ns=st[:4]; h=st[8] if len(st)>8 else f; n,k=g.count(f),g.count(h); q=np.array(q); N=(n[q[:,0]]*k[q[:,1]]*np.where((q[:,0]==q[:,1])&(f==h),.5,1)).sum(); tp=nst(nu,ns,mo)*12e-4*(na/512)**1.15; tot+=(N,N*tp/3600); R.append((c,l,mo,st[:4],h,N,N*tp/3600)); fine=(f,na,nu,ns)
        for i,j in q:          # strings of one kind (step, bins, depth) are counted once for all numbers of tiles: the arcs are the same
            t=setting(NS[i],NS[j],l); use[f,0,nu,ns,mo=='F',t[4],i]=n[i]; use[h,0,nu,ns,mo=='F',t[7] if len(t)>7 else t[4],j]=k[j]
    S={}
    for (f,na,nu,ns,far,DM,i),n in use.items(): z=S.setdefault((f,na,nu,ns,bool(far),DM),[0,0.]); z[0]+=n; z[1]+=n*(2+arcs(max(NS[i],.003),f,na,nu,ns,int(far),DM)*.003)/3600
    if verb:
        for r in sorted(R,key=lambda r:-r[6])[:12]: print('%s level %d mode %s %s, smaller distance %g: %8.0f pairs, products %6.1f h'%r)
        for k,z in sorted(S.items(),key=lambda t:-t[1][1])[:10]: print('strings (%g, tiles %d, %d, %d) far %d depth %d: %6d cells %6.1f h'%(*k,*z))
        print('kernel: %.2f million pairs of C cells, products %.0f h, strings %.0f h'%(tot[0]/1e6,tot[1],sum(z[1] for z in S.values())),flush=True)
    return tot
if __name__=='__main__': cost(np.load(sys.argv[1]+'/NS.npy'),np.maximum(np.load(sys.argv[1]+'/lev.npy'),0))
