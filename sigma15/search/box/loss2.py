"""loss2.py: as loss.py, but the cumulative interpolation error is reset where the boundary piece ends; the leftover (curvature of the boundary, pieces that appear or vanish) is charged against the partner's digit itself.
Columns: tile, dist (cumulative x step), left (leftover x digit)."""
import sys; sys.path.insert(0,'box'); import numpy as np,ctypes,time; from fastv import D_,P,q12
R0=np.array([.3,.5,.8,1.2,1.6,1.9,2.05,2.5,3,3.46,3.6,4.05,4.5,5,6.05,7,8.5]); nr=len(R0); cD=q12[:,3]; cDN=2*q12[:,3]+q12[:,4]; cN=-(q12[:,3]+q12[:,4]+q12[:,5])
C=ctypes.CDLL('./box/reset.so')
def run(nu,na,ns,rho,hmax,K=4):
    h=np.minimum(rho*R0,hmax); R=np.ascontiguousarray(np.r_[R0,R0+h/2,R0+h]); nb=12*ns; buf=np.zeros((3*nr,nb+1,na),np.float32); out=np.zeros((3,nr,nr))
    for b in range(nu):
        u0,u1=[np.pi/6*(b+e)/nu for e in (0,1)]; hx=1/np.cos((u0+u1)/2)**2; D_.digits(3*nr,P(R),ctypes.c_double(u0),ctypes.c_double(u1),na,nb,ctypes.c_double(1/36/ns),K,P(buf)); N=buf[:,1:]; D=np.maximum(buf[:,:1]-N,0)
        W=np.array([np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4/nu for l in range(nb)]); l=np.arange(nb)//ns; S={}
        for nm,A in (('D',D),('N',N)):
            a,m,c=A[:nr],A[nr:2*nr],A[2*nr:]; w=np.sqrt(np.maximum(a*(1-a),0)).mean(2); gr=np.abs(np.roll(a,-1,2)-a).mean(2); e=np.ascontiguousarray(m-(a+c)/2,np.float32); dl=np.zeros((nr,nb)); rs=np.zeros((nr,nb)); C.reset(nr*nb,na,P(e),P(dl),P(rs)); S[nm]=(w,gr,dl,rs,a.mean(2))
        for k,(x,y) in enumerate(((0,0),(2,1),(3,4))):
            f=lambda p,q:np.einsum('rl,sl,l->rs',S[p][x],S[q][y],W*{'DD':2*cD,'DN':cDN,'ND':cDN,'NN':2*cN}[p+q][l]); z=f('D','D')+f('D','N')+f('N','D')+f('N','N'); out[k]+=z if k==0 else z+z.T
    return out
if __name__!="__main__": raise SystemExit
t=time.time()
for nu,na,ns,rho,hm in ((32,2048,1,.0027,.008),(32,2048,1,.0014,.004),(32,2048,1,.0007,.002),(64,4096,2,.0027,.008)):
    o=run(nu,na,ns,rho,hm); s=o.sum(0); print('bins %d per 30 deg, cells %d, bands x%d, step %.4f r <= %.3f: per pair median tile %.3f dist %.3f left %.3f, sum: median %.3f, max %.2f; three pairs %.2f  (%.0fs)'%(nu,na,ns,rho,hm,*np.median(o,(1,2)),np.median(s),s.max(),3*np.median(s),time.time()-t),flush=True)
    print('   sum for equal distances',' '.join('%g:%.2f'%x for x in zip(R0,np.diag(s)))); i=[1,4,6,9,13]; print('   dist',o[1][i,i].round(3),'left',o[2][i,i].round(3),'at',R0[i])
