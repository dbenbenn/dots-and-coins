"""front.py HARD.npz N OUT.npz PART PARTS : loss by source of every corner of N hard triangles for many settings (for the best loss at a given cost, see frontier.py)"""
import sys,time; exec(open('box/tab/sens.py').read().split("tr=ev(")[0])
torch.set_num_threads(2); P,Q=int(sys.argv[4]),int(sys.argv[5]); ref=ev(.03,2048,16,2,6,4,'A',main=True)
S=[(f,na,nu,ns) for f in (.5,.25,.125) for na in (512,1024,2048) for nu,ns in ((8,2),(16,2),(32,2),(16,4),(32,4)) if not (na==2048 and f==.5) and not (na==512 and f==.125)]
S+=[(.0625,1024,16,2),(.0625,2048,32,2),(.0625,2048,32,4),(.0625,4096,32,4),(.125,4096,32,4),(.125,2048,64,4),(.125,1024,64,2)]
res={}; t0=time.time()
for st in S[P::Q]:
    f,na,nu,ns=st; Z=Strings([cell(x,h0(x)*f) for i in range(len(K)) for x in K[i,1:3]],na,nu,ns,0,P=4,DM=6)
    for mo in 'FPQA':
        o=np.zeros((len(K),6))
        for i in range(len(K)):
            M,L=Z.bound([2*i],Z,[2*i+1],mode=mo,parts=True); h=K[i,3]/2/np.pi*na; k=min(int(h),na//2-1); g=lambda w:float((1-h+k)*w[k]+(h-k)*w[k+1]); M=M[0,0]; m=g(M.mean((0,1))); o[i]=[m-ref[i],g(M.amax((0,1)))-m]+[g(L[t][0,0]) for t in ('cov','dist','rest','angle')]
        res['%g_%d_%d_%d_%s'%(*st,mo)]=o
    print(st,*['%s %.2f'%(mo,res['%g_%d_%d_%d_%s'%(*st,mo)].sum(1).mean()) for mo in 'FPQA'],'%.0fs'%(time.time()-t0),flush=True); np.savez(sys.argv[3]+'.%d.npz'%P,K=K,**res)
