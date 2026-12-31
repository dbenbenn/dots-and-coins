"""cen3.py HARD N "[(f,na,nu,ns,DM,P,TOL),...]" MODES : loss by source of the bound of gram2.py at the corners of N hard triangles: main + const - reference (gram.py), cov, dist, rest, angle"""
import sys,os,time; H=sys.argv; exec(open('box/tab/sens.py').read().split("tr=ev(")[0]); rf='/tmp/ref_%s_%s.npy'%(os.path.basename(H[1]),H[2]); torch.set_num_threads(2)
if not os.path.exists(rf): np.save(rf,ev(.03,2048,16,2,6,4,'A',main=True))
ref=np.load(rf); import gram2
for f,na,nu,ns,DM,P,TOL in eval(H[3]):
    os.environ['TOL']=str(TOL); t=time.time(); u=[]; ix=np.unique(K[:,1:3]); Z=gram2.Strings([cell(x,h0(x)*f) for i in range(len(K)) for x in K[i,1:3]],na,nu,ns,0,P=P,DM=DM); t=time.time()-t
    for mo in H[4]:
        o=[]
        for i in range(len(K)):
            m,e,L=Z.bound([2*i],Z,[2*i+1],mode=mo,parts=True); h=K[i,3]/2/np.pi*na; k=min(int(h),na//2-1); g=lambda w:float((1-h+k)*w[k]+(h-k)*w[k+1]); m=m[0,0]; a=max(g(m[p,q])+float(e[0,0,p,k]) for p in (0,1) for q in (0,1)); o.append([a-ref[i],float(L['cov'][0,0,k]),g(L['dist'][0,0]),g(L['rest'][0,0]),float(L['angle'][0,0,k])])
        o=np.array(o); print((f,na,nu,ns,DM,P,TOL),mo,'%.1f s/cell'%(t/2/len(K)*2),*['  '+' '.join('%.2f'%x for x in o[m].mean(0))+' | %.2f'%o[m].sum(1).mean() for m in (~NR,NR)],flush=True)
