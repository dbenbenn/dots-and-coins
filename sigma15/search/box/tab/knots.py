"""knots.py T.pt TOL : number of angle knots an upper approximation of T needs: node functions as piecewise linear with error in [0, TOL], raises as step functions with error in [0, TOL]; sampled pairs per region, scaled to all pairs"""
import sys,numpy as np,torch; torch.set_num_threads(2); d=torch.load(sys.argv[1],weights_only=False,mmap=True); TT,Z,NS=d['TT'],d['Z'],d['NS']; rng=np.random.default_rng(0); n=len(NS)
def pl(f,tol):          # greedy: knots on the grid with values in [f, f + tol], funnel from the value f + tol / 2
    k=1; i=0; N=len(f)-1; v=f[0]+tol/2
    while i<N:
        x=np.arange(1,N-i+1); lo=np.maximum.accumulate((f[i+1:]-v)/x); hi=np.minimum.accumulate((f[i+1:]+tol-v)/x); ok=lo<=hi; m=len(x) if ok.all() else int(np.argmin(ok)); m=max(m,1); s=(lo[m-1]+hi[m-1])/2; v=v+s*m; i+=m; v=min(max(v,f[i]),f[i]+tol); k+=1
    return k
def st(z,tol):
    k=1; a=b=z[0]
    for x in z[1:]:
        a,b=min(a,x),max(b,x)
        if b-a>tol: k+=1; a=b=x
    return k
E_=[0,.3,1.9,4,9.5,57]; g=[np.where((NS[:-1]>=x)&(NS[:-1]<y))[0] for x,y in zip(E_[:-1],E_[1:])]
for tol in map(float,sys.argv[2:]):
    A=B=0; print('tolerance %g: knots of node functions / steps of raises'%tol)
    for i,a in enumerate(g):
        o=[]
        for b in g[:i+1]:
            q=[(rng.choice(a),rng.choice(b)) for _ in range(60)]; x=np.mean([pl(TT[i_,j].double().numpy(),tol) for i_,j in q]); y=np.mean([st(Z[i_,j].numpy(),tol) for i_,j in q]); N=len(a)*len(b)*(.5 if a is b else 1); A+=N*x; B+=N*y; o.append('%.0f/%.0f'%(x,y))
        print('%5g'%E_[i],' '.join(o))
    print('total: %.2f million knots, %.2f million steps'%(A/1e6,B/1e6),flush=True)
