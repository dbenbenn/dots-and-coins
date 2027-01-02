"""cost.py c.npz hx single maxd look n eps..: as adapt2, but in every base cell the majorant is first raised by its largest violation at 4000 points of the cell (stands for a majorant without violations)"""
import sys; from adapt2 import *; from viol import P_at; from lift3 import hpt
a=sys.argv; S=SerC(a[1]); hx=float(a[2]); single,maxd,look,n=map(int,a[3:7]); rng=np.random.default_rng(3); cen=np.stack([2*rng.random(n),3**.5*rng.random(n),2*np.pi*rng.random(n)],1); ha=hx/(S.z0+S.dz); pol=S.local(cen,hx,ha,5); N=4000; ex=np.zeros(n)
u=rng.random((N,4))*[2,2,2,1]-[1,1,1,0]; u[:16,:3]=np.sign(u[:16,:3]); V=np.stack([np.ones(N)]) 
mon=np.einsum('ni,nj,nk->nijk',*[u[:,k][:,None]**np.arange(6) for k in range(3)]).reshape(N,-1)
gapmin=np.zeros(n); gapmean=np.zeros(n)
for i in range(n):
    c=pol[i].reshape(-1,2); v=(mon@c); v=v[:,0]*(1-u[:,3])+v[:,1]*u[:,3]; p=np.stack([cen[i,0]+hx*u[:,0],cen[i,1]+hx*u[:,1],cen[i,2]+ha*u[:,2],S.z0+S.dz*u[:,3]],1); h=hpt(p,single); g=v-(h[:,1] if single else h[:,0]); gapmin[i]=g.min(); gapmean[i]=g.mean()
LB.setO(F_(.06),F_(1.),F_(.002),3)
print('loss at the nodes',S.loss().round(3),'min gap in a base cell, quantiles',np.quantile(gapmin,[0,.05,.1,.25,.5,.75]).round(3),'mean raise %.3f'%np.maximum(-gapmin,0).mean())
b=np.maximum(-gapmin,0); pol.reshape(n,-1,2)[:,0,:]+=b[:,None]
tot=2*3**.5*2*np.pi/((2*hx)**2*2*ha)/12/S.dz
for eps in map(float,a[7:]):
    o,lev,_,e=run2(S,cen,hx,eps,single,maxd,look,pol=pol); print('eps %.2f: nodes/base cell %.1f (median %.0f, max %.0f), evals %.0f, us/eval %.1f; failing base cells %.4f, failed volume %.2e; per unit z: %.2e nodes, %.0f thread h at 10 us/node'%(eps,o[:,0].mean(),np.median(o[:,0]),o[:,0].max(),o[:,2].mean(),2e6*e/o[:,2].sum(),(o[:,1]>0).mean(),o[:,3].mean(),tot*o[:,0].mean(),tot*o[:,0].mean()*1e-5/3600),' levels',' '.join('%.3g'%(l/n) for l in lev[:maxd+1]),flush=True)
S3=3**.5
def dl(u): b=round(u[1]/S3) ; return min(np.hypot(u[0]-2*i-j,u[1]-S3*j) for j in range(int(b)-1,int(b)+2) for i in range(-3,4))
ws=np.zeros((n,3)); LB.worst(n,P(ws))
for k in np.argsort(-o[:,0])[:12]: x,y,A=cen[k]; z=S.z0+S.dz/2; w=z*np.array([np.cos(A),np.sin(A)]); X=np.array([x,y]); print('  nodes %d failed leaves %d vol %.1e: dist X %.3f Y %.3f w %.3f, psi mod 60 = %.2f, min gap %.2f mean gap %.2f; leaves: worst point violation %.2f, violated %d, mean loss %.2f'%(o[k,0],o[k,1],o[k,3],dl(X),dl(X-w),dl(w),np.degrees(A)%60,gapmin[k],gapmean[k],ws[k,0],ws[k,1],ws[k,2]/max(o[k,1],1)))
