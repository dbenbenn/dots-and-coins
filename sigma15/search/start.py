import sys; sys.argv=['sur.py','q15.npz','0','tp3_15r.pt']; exec(open('sur.py').read().split("tag=os.environ.get('TAG','sur')")[0])
with torch.no_grad():
    R=torch.cat([sampR(60000) for _ in range(4)]); v=torch.tensor(pv(R.numpy())); e=vio(R,v); lo=R[:,:2].min(1).values; hi=R[:,:2].max(1).values
    for a,b in ((0,.005),(.005,.02),(.02,.05),(.05,.1),(.1,.3),(.3,.6),(.6,1.5),(1.5,2.5),(2.5,4),(4,9),(9,60)):
        k=(lo>=a)&(lo<b)
        for c,d in ((0,.3),(.3,3),(3,10),(10,99)):
            m=k&(hi>=c)&(hi<d)
            if m.sum()>50: x=e[m]; i=x.argmax(); print('min in [%g,%g) max in [%g,%g) n %d: q99 %.2f q99.9 %.2f max %.2f'%(a,b,c,d,m.sum(),x.quantile(.99),x.quantile(.999),x[i]),R[m][i].numpy().round(4).tolist())
    j=e.argsort(descending=True)[:4000]; A,a=climbR(R[j],v[j],30); z=vio(A,a); 
    for a_,b_ in ((0,.05),(.05,.3),(.3,1),(1,99)): m=(A[:,:2].min(1).values>=a_)&(A[:,:2].min(1).values<b_); print('after climbing, min in',a_,b_,int(m.sum()),z[m].max().item() if m.any() else '',A[m][z[m].argmax()].numpy() if m.any() else '')
