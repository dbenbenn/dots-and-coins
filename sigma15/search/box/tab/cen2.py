"""cen2.py HARD N SET MODE Q : terms for the A/F/... modes with Q bits, without reference for the main part"""
import sys; exec(open('box/tab/sens.py').read().split("tr=ev(")[0]); torch.set_num_threads(2)
st=eval(sys.argv[3]); f,na,nu,ns,DM,P=st; Q=int(sys.argv[5]); Z=Strings([cell(x,h0(x)*f) for i in range(len(K)) for x in K[i,1:3]],na,nu,ns,0,P=P,DM=DM,Q=Q)
for mo in sys.argv[4]:
    o=[]
    for i in range(len(K)):
        M,L=Z.bound([2*i],Z,[2*i+1],mode=mo,parts=True); h=K[i,3]/2/np.pi*na; k=min(int(h),na//2-1); g=lambda w:float((1-h+k)*w[k]+(h-k)*w[k+1]); o.append([g(M[0,0].amax((0,1)))]+[g(L[t][0,0]) for t in ('cov','dist','rest','angle')])
    o=np.array(o); print(st,Q,mo,'CEN',CEN,'TOL',os.environ.get('TOL'),*['  '+' '.join('%.3f'%x for x in o[m].mean(0))+' | %.2f'%o[m].sum(1).mean() for m in (~NR,NR)],flush=True)
