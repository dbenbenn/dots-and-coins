import numpy as np,sys
f=open('u8.bin','rb'); m,N,BS,ZB=np.fromfile(f,np.int32,4); nd=np.fromfile(f,np.float64,m); cell=np.fromfile(f,np.int32,m); zix=np.fromfile(f,np.int32,N)
np_=m*(m+1)//2; F=np.fromfile(f,np.float32,np_*(N+1)); Z=np.fromfile(f,np.float32,BS*BS*ZB).reshape(BS,BS,ZB); ng=np.fromfile(f,np.int32,1)[0]; gx=np.fromfile(f,np.float64,ng); gs=np.fromfile(f,np.float64,ng); c0=np.fromfile(f,np.float64,1)[0]
k=np.fromfile(f,np.int32,1)[0]; tn=np.fromfile(f,np.float64,BS); SX=np.fromfile(f,np.int32,BS*BS).reshape(BS,BS); SM=np.fromfile(f,np.int32,BS*BS).reshape(BS,BS); SZ=np.memmap('u8.bin',np.float32,'r',f.tell(),(k,ZB))
print(m,BS,k,ng,c0,ZB)
# node 0 in front
X=np.r_[0,np.round(nd*2**28)].astype(np.int64); ce=np.r_[0,cell]; assert (np.diff(X)>0).all()
F=F.reshape(np_,N+1); out=open('F.u32','wb')
for i in range(m+1):
    a=max(0,i-1); js=[max(0,j-1) for j in range(i+1)]; r=F[[a*(a+1)//2+j for j in js]]; out.write((np.ceil((r.astype(np.float64)+.0002)*65536)+2**26).astype(np.uint32).tobytes())
out.close()
(np.r_[X,ce,0,np.round(tn*2**28).astype(np.int64),SX.ravel(),SM.ravel()]).astype(np.int64).tofile('head.i64')
np.minimum(255,np.ceil(Z*32)).astype(np.uint8).tofile('Z.u8')
with open('SZ.u8','wb') as o:
    for a in range(0,k,20000): o.write(np.minimum(255,np.ceil(SZ[a:a+20000]*32)).astype(np.uint8).tobytes())
# side majorants
GX=np.r_[0,gx]; GS=np.r_[gs[0],gs]; M=np.zeros((m,2*8192),np.uint32); Xf=X/2**28
for i in range(m):
    g=Xf[i]+(Xf[i+1]-Xf[i])*np.arange(4097)/4096; v=np.interp(g,GX,GS)
    s=np.where((GX>g[0])&(GX<g[-1]))[0]
    for t in s:
        x=(GX[t]-g[0])/(g[-1]-g[0])*4096; a=min(4095,int(x)); w=x-a; e=GS[t]-(v[a]*(1-w)+v[a+1]*w)
        if e>0: v[a]+=e; v[a+1]+=e
    for l in range(13):
        n=4096>>l; A=v[:-1:n]; B=v[n::n]; W=np.arange(n)/n; V=v[:-1].reshape(-1,n); e=np.maximum(0,(V-(A[:,None]+(B-A)[:,None]*W)).max(1))
        h=2*((1<<l)+np.arange(1<<l)); M[i,h]=np.ceil((A+e+1024)*65536+1); M[i,h+1]=np.ceil((B+e+1024)*65536+1)
M.tofile('M.u32'); open('meta','w').write('%d %d %d %.12f'%(m+1,BS,k,c0))
