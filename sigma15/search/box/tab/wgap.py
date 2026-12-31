"""wgap.py x f "na,nu,ns" DM PN TOL : certified standard deviations (w, wy) against sampled ones, by size of the true value"""
import sys,os; XX,FF=float(sys.argv[1]),float(sys.argv[2]); SS=eval(sys.argv[3]); DM,PN=int(sys.argv[4]),int(sys.argv[5]); os.environ['TOL']=sys.argv[6]; sys.argv=['x','box/tab/g2/r2.hard.npz','1',str((FF,*SS)),'A']; exec(open('box/tab/proto.py').read().split("if __name__")[0]); import gram2
na,nu,ns=SS; c=cell(XX,h0(XX)*FF); T=strings(c,24,8,8); Z=gram2.Strings([c],na,nu,ns,0,P=PN,DM=DM); m=torch.from_numpy(np.array(Z.m[0]).astype(np.float32))/2**Z.Q; w=torch.tensor(W)[:,None].float(); w=w/w.sum()
for nm,a,b in (('w',m[:,7],T[:,8]),('wy',m[:,10],T[:,11])):
    e=[-1,1e-6,.02,.05,.1,.2,.35,.51]; print(nm,'total %.1f, sampled %.1f; by true size (certified / sampled):'%(float((w*a).sum()),float((w*b).sum())),' '.join('%g: %.2f/%.2f'%(q,float((w*a)[(b>p)&(b<=q)].sum()),float((w*b)[(b>p)&(b<=q)].sum())) for p,q in zip(e[:-1],e[1:])),flush=True)
