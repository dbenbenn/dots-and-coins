"""refit.py Q rounds its NaS NaB OUT: majorants that satisfy the constraints of the checker at the nodes (T from target.py), by exchange. Writes OUT.txt, OUT-orbits.npz"""
from fit import *
Q,rounds,it,NS,NBn,out=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],sys.argv[5],sys.argv[6]; Na,Nb=512,887; U=2**32; P=Sp(Na,Nb,Q); o0=P.ids[(0,0)]; mm=np.arange(P.M); nn=np.arange(P.K); mu=P.mult(mm[:,None],nn[None])
num=np.bincount(P.id[P.sel],mu[P.sel],P.no); r=np.arange(56,150,.004); D=np.load('/tmp/one/F_%d_%d.npz'%(Na,Nb)); fo=open(out+'.txt','w'); orb={}; vs=[]
for nm,N1 in (('S',NS),('B',NBn)):
    PT=[]
    for fn_ in N1.split('+'):
        q=np.load('/tmp/one/T%s_%s.npz'%(nm,fn_)); T,n1,a0=q['T'],int(q['Na']),int(q['a0']); ia,ib=np.nonzero(T>-1e8); PT.append((n1,ia,ib,T[ia,ib],np.cos(np.pi*np.outer(np.arange(a0,a0+T.shape[0]),mm)/n1),np.cos(np.pi*np.outer(np.arange(T.shape[1]),nn)/(2*n1)),(a0+ia)/n1,ib/(2*n1)))
    x=np.concatenate([q[6] for q in PT]); y=np.concatenate([q[7] for q in PT]); print(nm,len(x),'constraints',flush=True)
    im=[]
    for a_,b_ in ((x,y),((x-3*y)/2,(x+y)/2),((x+3*y)/2,abs(x-y)/2)):
        for c,e in ((abs(a_),abs(b_)),(1-abs(a_),1-abs(b_))): im.append(np.minimum((c*Na).astype(int).clip(0),Na-1)*Nb+np.minimum((e*Nb).astype(int).clip(0),Nb-1))
    def excess(a,dl=0):
        co=np.where(P.sel,a[P.id]*mu,0); o=[]
        for n1,ia,ib,Tv,cx,cy,_,_ in PT:
            ep=(abs(co)*np.pi**2*(mm[:,None]**2+nn[None]**2/4.)).sum()/8/max(n1,1)**2; R=(cx@co); e=np.empty(len(ia)); 
            st=np.searchsorted(ia,np.arange(0,cx.shape[0]+256,256))
            for j in range(len(st)-1):
                if st[j+1]>st[j]: Z=R[256*j:256*j+256]@cy.T; e[st[j]:st[j+1]]=Tv[st[j]:st[j+1]]+ep-Z[ia[st[j]:st[j+1]]-256*j,ib[st[j]:st[j+1]]]
            o.append(e)
        return np.concatenate(o),ep
    f=D[nm].astype(float); z=None; g=.02*f.std()
    for k in range(rounds):
        t=time.time(); a,xx,dl,z=P.major(f,it if k else 2*it,z=z,g=g); e,ep=excess(a); shift=e.max(); q=np.full(Na*Nb,-1e9); [np.maximum.at(q,i,e) for i in im]; q=q.reshape(Na,Nb); print(nm,'round %d mean %.4f, shift for the checker %.4f (at %.4f %.4f), 99.9%% %.4f mean excess %.4f, second order %.4f, sup %.4f  %.0fs'%(k,a[o0],shift,x[e.argmax()],y[e.argmax()],np.quantile(e,.999),e.mean(),ep,scan(*P.ser(a),r).max()+shift,time.time()-t),flush=True)
        if k<rounds-1: ok=q>-1e8; fn=np.where(ok,xx+q,f); z=z+(fn-f)*(z-xx>1e-9)*0; f=fn if k==0 else np.where(ok,np.maximum(xx+q,f*0+xx+q),f)
    a[o0]+=shift+2e-4; A=np.round(a*U).astype(np.int64); orb[nm]=A; e,ep=excess(A/U); N,c=P.ser(A.astype(float)); c=np.round(c).astype(np.int64); print('%s %d %d'%(nm,c[0],len(N)-1),file=fo); [print(int(n),int(q),file=fo) for n,q in zip(N[1:],c[1:])]; v=scan(N,c/U,r); vs.append(v); print(nm,'final mean %.4f sup %.4f at %.2f, largest excess %.5f'%(c[0]/U,v.max(),r[v.argmax()],e.max()),flush=True)
print('S+B/2 %.4f S+B %.4f'%((vs[0]+vs[1]/2).max(),(vs[0]+vs[1]).max())); fo.close(); np.savez(out+'-orbits.npz',mn=np.array(P.can),S=orb['S'],B=orb['B'],num=num,Q=Q,U=U)
