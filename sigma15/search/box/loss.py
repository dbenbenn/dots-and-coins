"""loss.py: size of the certified losses of part C per pair of partners (mean over the angle, units 1e-4), all from products of nonnegative digit strings.
tile: sqrt(a(1-a)) products; dist: distances between grid points (step h = rho*r, at most hmax): |cumulative error of linear interpolation at the middle| x |difference of neighbouring digits| of the partner; ang: the same for angles between multiples of the rotation cell."""
import sys; sys.path.insert(0,'box'); import numpy as np,ctypes,time; from fastv import D_,P,q12
R0=np.array([.3,.5,.8,1.2,1.6,1.9,2.05,2.5,3,3.46,4.05,5,6.05,7,8.5]); nr=len(R0); cD=q12[:,3]; cDN=2*q12[:,3]+q12[:,4]; cN=-(q12[:,3]+q12[:,4]+q12[:,5])
def run(nu,na,ns,rho,hmax,K=4):
    h=np.minimum(rho*R0,hmax); R=np.ascontiguousarray(np.r_[R0,R0+h/2,R0+h]); nb=12*ns; buf=np.zeros((3*nr,nb+1,na),np.float32); out=np.zeros((3,nr,nr))
    for b in range(nu):
        u0,u1=[np.pi/6*(b+e)/nu for e in (0,1)]; hx=1/np.cos((u0+u1)/2)**2; D_.digits(3*nr,P(R),ctypes.c_double(u0),ctypes.c_double(u1),na,nb,ctypes.c_double(1/36/ns),K,P(buf)); N=buf[:,1:]; D=np.maximum(buf[:,:1]-N,0)
        W=np.array([np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4/nu for l in range(nb)]); l=np.arange(nb)//ns; S={}
        for nm,A in (('D',D),('N',N)):
            a,m,c=A[:nr],A[nr:2*nr],A[2*nr:]; w=np.sqrt(np.maximum(a*(1-a),0)).mean(2); gr=np.abs(np.roll(a,-1,2)-a).mean(2); e=m-(a+c)/2; dl=np.abs(np.cumsum(e,2)-0).mean(2)
            fr=np.roll(a,-1,2)-2*a+np.roll(a,1,2); S[nm]=(w,gr,dl,np.abs(np.roll(a,-1,2)-a).mean(2)/8)
        for k,(x,y) in enumerate(((0,0),(2,1),(3,1))):
            f=lambda p,q:np.einsum('rl,sl,l->rs',S[p][x],S[q][y],W*{'DD':2*cD,'DN':cDN,'ND':cDN,'NN':2*cN}[p+q][l]); z=f('D','D')+f('D','N')+f('N','D')+f('N','N'); out[k]+=z if k==0 else z+z.T if k==1 else z
    return out
t=time.time()
for nu,na,ns,rho,hm in ((32,2048,1,.0027,.008),(32,1024,1,.0027,.008),(32,2048,1,.0054,.016),(64,2048,2,.0027,.008)):
    o=run(nu,na,ns,rho,hm); s=o.sum(0); print('bins %d per 30 deg, cells %d, bands x%d, step %.4f r <= %.3f: per pair median tile %.3f dist %.3f ang %.3f, sum: median %.3f, max %.2f; three pairs %.2f  (%.0fs)'%(nu,na,ns,rho,hm,*np.median(o,(1,2)),np.median(s),s.max(),3*np.median(s),time.time()-t),flush=True)
    if nu==32 and na==2048 and rho<.003: print('   sum for equal distances',dict(zip(R0,np.diag(s).round(2)))); print('   parts at',R0[[1,4,6,9]],o[:,[1,4,6,9],[1,4,6,9]].round(3).tolist())
