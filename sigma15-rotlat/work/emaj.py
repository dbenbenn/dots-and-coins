"""emaj.py: as jmaj.py for the single corner v3(r,z,phi): sup of the pair alone and of S' + pair, over their limits. emaj.py z [Q M its RM]: sup over r>=56, phi of J with real majorants: S' (|q|<=40) and the pair sum (|q|<=Q, |m|<=M); the quantity the proof bounds, before the losses of cells"""
import sys,os,time; sys.path.insert(0,'rotlat'); from maj3 import *; from scipy.special import jv
z=float(sys.argv[1]); Q=float(sys.argv[2]) if len(sys.argv)>2 else 24; MM=int(sys.argv[3]) if len(sys.argv)>3 else 60; its=int(sys.argv[4]) if len(sys.argv)>4 else 400; RM=float(sys.argv[5]) if len(sys.argv)>5 else 150
t0=time.time(); n=240; T=Tor(n,1440); s=T.one(); lim0=s.mean(); m=mask2(n,40)[:,:n//2+1]; P,l,u=lift(s,m,1500); c=np.fft.fft2(P).real/n/n; x,y=qgrid(n); N=np.round(12*(x*x+y*y)).astype(int); sel=(N>0)&(N<=12*1600); sh=np.unique(N[sel]); cs=np.bincount(np.searchsorted(sh,N[sel]),c[sel],len(sh)); k=2*np.pi*np.sqrt(sh/12)
def J0(x): return np.sqrt(2/np.pi/x)*(np.cos(x-np.pi/4)*(1-9/128/x**2)+np.sin(x-np.pi/4)/8/x)
rf=np.arange(55.9,RM+z+1,.004); Sf=c[0,0]+np.concatenate([J0(np.outer(b,k)).dot(cs) for b in np.array_split(rf,200)]); print('S: lim %.3f mean of majorant %.3f sup %.3f at %.2f; >100 %.3f  %.0fs'%(lim0,c[0,0],Sf[rf>=56].max(),rf[Sf.argmax()],Sf[rf>=100].max(),time.time()-t0),flush=True)
n=120; na=180; T=Tor(n,720); H=np.moveaxis(T.pairs(z,na,na,1)[0],0,2); L0=H.mean(); P,l,u=lift(H,mask2(n,Q)[:,:,None]&(np.arange(na//2+1)<=MM)[None,None],its,1.9); print('pairs: lim %.3f loss %.3f  %.0fs'%(L0,l,time.time()-t0),flush=True)
c=np.moveaxis(np.fft.fftn(P)/P.size,2,0); x,y=qgrid(n); N=np.round(12*(x*x+y*y)).astype(int); th=np.arctan2(y,x); sel=(N>0)&(N<=12*Q*Q); sh=np.unique(N[sel]); idx=np.searchsorted(sh,N[sel]); k=2*np.pi*np.sqrt(sh/12); CC=np.zeros((MM+1,len(sh)),complex); c0=np.zeros(MM+1,complex)
for m in range(MM+1): cm=c[m][sel]*np.exp(-1j*m*np.pi/na)*np.exp(1j*m*th[sel])*(1j)**m; CC[m]=np.bincount(idx,cm.real,len(sh))+1j*np.bincount(idx,cm.imag,len(sh)); c0[m]=c[m,0,0]*np.exp(-1j*m*np.pi/na)*(m==0)
nph=360; ph=2*np.pi*np.arange(nph)/nph; E=np.exp(-1j*np.outer(np.arange(MM+1),ph))*np.where(np.arange(MM+1)>0,2,1)[:,None]
best=[]; 
for r in np.array_split(np.arange(56,RM,.02),max(1,int((RM-56)/2))):
    X=np.outer(r,k); a=J0(X); b=jv(1,X); G=np.zeros((len(r),MM+1),complex)
    for m in range(MM+1): G[:,m]=a.dot(CC[m])+c0[m]; a,b=b,2*(m+1)/X*b-a
    Pj=(G@E).real; tot=Pj+np.interp(r,rf,Sf)[:,None]; i=np.unravel_index(tot.argmax(),tot.shape); best.append((tot[i]-lim0-L0,r[i[0]],ph[i[1]],Pj.max()-L0))
b=np.array(best); i=b[:,0].argmax(); print('z %.3f Q %g M %d: sup S+pair-lim %.3f at r %.2f phi %.2f; r>80 %.3f, >95 %.3f; sup pairs-lim %.3f  %.0fs'%(z,Q,MM,b[i,0],b[i,1],b[i,2],b[b[:,1]>80,0].max(),b[b[:,1]>95,0].max(),b[:,3].max(),time.time()-t0))
