import sys; sys.argv=['sur2.py','train','T33.pt','0',"sur4.pt"]; exec(open('sur2.py').read().split("opt=torch.optim")[0])
with torch.no_grad():
    C=sample(20000); R=corner(C); v=torch.tensor(pv(R.numpy())); Tz=Tv(R,Q,Z*0); T1=Tv(R,Q,Z); e=T1-v
    print('T-(-v): mean %.3f median %.3f q90 %.3f max %.2f min %.3f'%(e.mean(),e.median(),e.quantile(.9),e.max(),e.min()),' without raise: mean %.3f rms %.3f'%((Tz-v).mean(),(Tz-v).std()),' raise mean %.3f'%(T1-Tz).mean())
    b=base(C); print('consistency base: Phi share without pairs, triangles with sides > 20 differ:', (lin(C)-b-e.reshape(3,-1).sum(0)).abs().max().item())
    L3=torch.load('tp3_15r.pt',weights_only=False)['L']; Lc=L.data.clone(); 
    for nm,l in (('refined, exact pairs',L3),('sur2',Lc)):
        L.data[:]=l; k=ker(C); print(nm,'max Phi exact %.2f, with T %.2f'%((k+b).max(),(k+lin(C)).max()), 'top 1%% of exact: loss mean %.2f'%e.reshape(3,-1).sum(0)[(k+b).argsort(descending=True)[:200]].mean())
    X=np.load('run_w15_1.npz')['X'][:40]; I_=np.array([(i,j,k) for i in range(n) for j in range(i) for k in range(j)]); D=lambda x,i,j:np.linalg.norm(x[I_[:,i]]-x[I_[:,j]],axis=1); G=const(n)+feat(X)@q.ravel(); s=[]
    for x in X: c=torch.tensor(np.stack([D(x,0,1),D(x,0,2),D(x,1,2)],1)).clamp(min=1.1e-3); s.append(float(lin(c).sum()))
    print('hard sets: -G exact median %.0f max %.0f; with T median %.0f max %.0f'%(np.median(-G),(-G).max(),np.median(s),max(s)))
    s=torch.tensor(np.stack([D(X[0],0,1),D(X[0],0,2),D(X[0],1,2)],1)).clamp(min=1.1e-3); r=corner(s); e=Tv(r,Q,Z)-torch.tensor(pv(r.numpy())); i,_=hatS(r[:,0]); j,_=hatS(r[:,1]); print('set 0: mean loss per corner %.2f, '%e.mean()); k=e.argsort(descending=True)[:4]; print(torch.cat([r[k],e[k,None]],1).numpy().round(3)); e=T1-v; k=e.argsort()[:12]; print('bound too low at'); print(torch.cat([R[k],e[k,None]],1).numpy().round(4))
