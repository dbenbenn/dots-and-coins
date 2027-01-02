"""refit2.py Q rounds OUT: majorants above the corner values of the Lean program (files /tmp/oneb/{S,B}{a,n}.bin of T6, cone cell below), by exchange.
Coefficients of orbits are multiples of 2^-20. Writes OUT.txt, OUT-orbits.npz"""
from fit import *
Q,rounds,out=float(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; it=int(sys.argv[4]) if len(sys.argv)>4 else 300; Na,Nb=512,887; U=2**20; P=Sp(Na,Nb,Q); o0=P.ids[(0,0)]; mm=np.arange(P.M); nn=np.arange(P.K); mu=P.mult(mm[:,None],nn[None]); KA=17320.50807568877
num=np.bincount(P.id[P.sel],mu[P.sel],P.no); r=np.arange(56,150,.004); D=np.load('/tmp/one/F_%d_%d.npz'%(Na,Nb)); orb={}; vs=[]; ERR=float(os.environ.get('ERR','1e-3')) if (os:=__import__('os')) else 0
def load(nm,z,sd,a0,a1,nd):   # targets at nodes of spacing nd (x1), nd/2 (x2), units 2^-16; result T[a-a0*sub, b]
    sub=sd//nd; w=np.fromfile('/tmp/oneb/%s%s.bin'%(nm,z),np.int64).reshape(-1,4)*(KA/156/2**54 if nm=='S' else KA/12/2**58); T=np.full(((a1-a0)*sub+1,(2*a1//3+2)*sub+1),-1e9,np.float32); k=0; s=np.arange(sub+1)/sub
    for a in range(a0,a1):
        n=2*(a+1)//3+1; v=w[k:k+n]; k+=n
        for i,si in enumerate(s):
            lo=v[:,0]*(1-si)+v[:,1]*si; hi=v[:,2]*(1-si)+v[:,3]*si; row=T[(a-a0)*sub+i]
            for j,sj in enumerate(s): q=lo*(1-sj)+hi*sj; ix=np.arange(n)*sub+j; row[ix]=np.maximum(row[ix],q)
    assert k==len(w); return T
CN=np.load('/tmp/oneb/cones.npz')
def cone(nm): # rings [128i,128(i+1)] x [0,ceil(128(i+1)/3)], 256 cones of slopes [k,k+1]/768; nodes spacing 4 (x1), 2 (x2); target = max over cones meeting the adjacent cells
    C=CN[nm]*(KA/156/2**54 if nm=='S' else KA/12/2**58); R=CN['rings']; T=np.full((129,90),-1e9,np.float32)
    for i in range(4):
        x0,x1,y0,y1=R[i]
        for ia in range(32*i,32*(i+1)+1):
            X=4*ia; u=(X-x0)/(x1-x0)
            for ib in range(0,y1//2+2):
                Y=2*ib; v=min((Y-y0)/(y1-y0),1.0); lo=max(Y-2,0)/(X+4); hi=(Y+2)/max(X-4,1e-9); k0=int(np.floor(lo*768)); k1=min(int(np.ceil(hi*768)),256)
                if k0>=256 or Y>X/3+2: continue
                c=C[i,k0:k1]; val=((1-u)*(1-v)*c[:,0]+u*(1-v)*c[:,1]+(1-u)*v*c[:,2]+u*v*c[:,3]).max(); T[ia,ib]=max(T[ia,ib],val)
    return T
for nm in 'SB':
    G=[(2,load(nm,'n2',2,256,2048,2),256) if nm=='S' else (4,load(nm,'n4',4,128,1024,4),128),(8,load(nm,'a2' if nm=='S' else 'a',16 if nm=='S' else 64,256 if nm=='S' else 64,4096 if nm=='S' else 1024,8),512),(4,cone(nm),0)]
    PT=[]
    for nd,T,a0 in G:
        n1=65536//nd; ia,ib=np.nonzero(T>-1e8); PT.append((n1,ia,ib,T[ia,ib],np.cos(np.pi*np.outer(np.arange(a0,a0+T.shape[0]),mm)/n1),np.cos(np.pi*np.outer(np.arange(T.shape[1]),nn)/(2*n1)),(a0+ia)/n1,ib/(2*n1)))
    x=np.concatenate([q[6] for q in PT]); y=np.concatenate([q[7] for q in PT]); print(nm,len(x),'constraints',flush=True); im=[]
    for a_,b_ in ((x,y),((x-3*y)/2,(x+y)/2),((x+3*y)/2,abs(x-y)/2)):
        for c,e in ((abs(a_),abs(b_)),(1-abs(a_),1-abs(b_))): im.append(np.minimum((abs(c)*Na).astype(int).clip(0),Na-1)*Nb+np.minimum((abs(e)*Nb).astype(int).clip(0),Nb-1))
    def excess(a):
        co=np.where(P.sel,a[P.id]*mu,0); o=[]; eps=[]
        for n1,ia,ib,Tv,cx,cy,_,_ in PT:
            ep=(abs(co)*np.pi**2*(mm[:,None]**2+nn[None]**2/4.)).sum()/8/n1**2; eps.append(ep); R=(cx@co); e=np.empty(len(ia)); st=np.searchsorted(ia,np.arange(0,cx.shape[0]+256,256))
            for j in range(len(st)-1):
                if st[j+1]>st[j]: Z=R[256*j:256*j+256]@cy.T; e[st[j]:st[j+1]]=Tv[st[j]:st[j+1]]+ep+ERR-Z[ia[st[j]:st[j+1]]-256*j,ib[st[j]:st[j+1]]]
            o.append(e)
        return np.concatenate(o),max(eps)
    f=D[nm].astype(float); z=None; g=.02*f.std()
    for k in range(rounds):
        t=time.time(); a,xx,dl,z=P.major(f,it if k else 2*it,z=z,g=g); e,ep=excess(a); shift=e.max(); q=np.full(Na*Nb,-1e9); [np.maximum.at(q,i,e) for i in im]; q=q.reshape(Na,Nb); print(nm,'round %d mean %.4f, shift %.4f (at %.4f %.4f), 99.9%% %.4f mean excess %.4f, second order %.4f, sup %.4f  %.0fs'%(k,a[o0],shift,x[e.argmax()],y[e.argmax()],np.quantile(e,.999),e.mean(),ep,scan(*P.ser(a),r).max()+shift,time.time()-t),flush=True)
        if k<rounds-1: ok=q>-1e8; f=np.where(ok,xx+q,f)
    a[o0]+=shift; A=np.round(a*U).astype(np.int64); e,ep=excess(A/U); A[o0]+=int(np.ceil(e.max()*U))+4; orb[nm]=A; e,ep=excess(A/U); N,c=P.ser(A.astype(float)); c=np.round(c).astype(np.int64); v=scan(N,c/U,r); vs.append((c,v)); print(nm,'final mean %.4f sup %.4f at %.2f, largest excess %.5f, sum |c| of waves %.1f'%(c[0]/U,v.max(),r[v.argmax()],e.max(),(abs(A)*num).sum()/U),flush=True)
print('S+B/2 %.4f S+B %.4f'%((vs[0][1]+vs[1][1]/2).max(),(vs[0][1]+vs[1][1]).max()))
with open(out+'.txt','w') as fo:
    for nm,(c,_) in zip('SB',vs): print('%s %d %d'%(nm,c[0]*2**12,len(N)-1),file=fo); [print(int(n),int(q)*2**12,file=fo) for n,q in zip(N[1:],c[1:])]
np.savez(out+'-orbits.npz',mn=np.array(P.can),S=orb['S'],B=orb['B'],num=num,Q=Q,U=U)
