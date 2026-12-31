"""buildC.py OUT.pt [NU NA RHO HMAX]: smooth bound T that part C can certify: T >= -v + (tile + distance loss) at every node of the C grid (a refinement of T's nodes, so T is bilinear on each C cell), all angles 2 pi t / NA.
Losses as in loss2.py, as functions of the angle, all from Gram products of digit strings. The constant of the distance loss: value at the middle of the cell (the maximum over the cell is not bounded yet)."""
import sys,os,time; sys.path.insert(0,'box'); import numpy as np,torch,ctypes; from fastv import D_,P,q12
torch.set_num_threads(int(os.environ.get('TH','14'))); out=sys.argv[1]; nu,na,rho,hm=(int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5])) if len(sys.argv)>2 else (16,1024,.0054,.016); KS=6; MT=128; ZB=32
RS=ctypes.CDLL('./box/reset2.so'); old=torch.load('T33.pt',weights_only=False); NS=old['NS']; BS=len(NS)
def step(r): return max(2e-4,rho*4*r) if r<.3 else min(rho*r,hm) if r<9 else .03 if r<14 else .1 if r<20 else .3
g=[];cl=[]
for i in range(BS-1): w=NS[i+1]-NS[i]; k=max(1,int(np.ceil(w/step((NS[i]+NS[i+1])/2)-1e-9))); g+=list(NS[i]+w*np.arange(k)/k); cl+=[i]*k
g.append(NS[-1]); cl.append(BS-2); g=np.array(g); cl=np.array(cl); nf=len(g); print('C grid: %d distances (%s), %d pairs'%(nf,', '.join('%g-%g: %d'%(a,b,((g>=a)&(g<b)).sum()) for a,b in ((0,.05),(.05,.3),(.3,3),(3,9),(9,14),(14,60))),nf*(nf+1)//2),flush=True)
mid=(g[1:]+g[:-1])/2; R=np.ascontiguousarray(np.r_[g,mid]); nb=12; buf=np.zeros((len(R),nb+1,na),np.float32); NK=na//2+1; C=torch.zeros(NK,nf,nf); Cl=torch.zeros(NK,nf,nf); t0=time.time(); up=lambda A:np.concatenate([np.maximum(np.concatenate([A[:1],A]),np.concatenate([A,A[-1:]]))])
Kq=[np.linalg.eigh(np.array([[2*q[3],2*q[3]+q[4]],[2*q[3]+q[4],2*(q[3]+q[4]+q[5])]])) for q in q12]; Ka=[np.linalg.eigh(np.abs(np.array([[2*q[3],2*q[3]+q[4]],[2*q[3]+q[4],2*(q[3]+q[4]+q[5])]]))) for q in q12]   # in (D, N)
for b in range(nu):
    u0,u1=[np.pi/6*(b+e)/nu for e in (0,1)]; hx=1/np.cos((u0+u1)/2)**2; D_.digits(len(R),P(R),ctypes.c_double(u0),ctypes.c_double(u1),na,nb,ctypes.c_double(1/36),KS,P(buf)); N=buf[:,1:]; X=np.stack([np.maximum(buf[:,:1]-N,0),N],1)   # r, (D,N), level, cell
    a=X[:nf]; e=np.ascontiguousarray(X[nf:]-(a[1:]+a[:-1])/2,np.float32); dl=np.zeros_like(e); rs=np.zeros_like(e); RS.reset2(ctypes.c_long(e.size//na),na,P(e),P(dl),P(rs)); w=np.sqrt(np.maximum(a*(1-a),0)); gr=np.maximum(np.abs(np.roll(a,-1,3)-a),np.abs(np.roll(a,1,3)-a)); dl=up(dl); rs=up(rs)
    fe=[];sg=[];fl=[];sl=[]
    for l in range(nb):
        W=np.pi*np.clip((hx-1-l/36)*36,0,1)/36*1e4/nu
        if W<=0: continue
        for (ev,V),F,s_ in ((Kq[l],fe,sg),(Ka[l],fl,sl)):
            for k in range(2):
                if abs(ev[k])<1e-7: continue
                c=np.sqrt(W*abs(ev[k])); mix=lambda A:torch.from_numpy(c*(V[0,k]*A[:,0,l]+V[1,k]*A[:,1,l])).float(); s=np.sign(ev[k])
                if F is fe: F.append(mix(a)); s_.append(-s)
                else:
                    F.append(mix(w)); s_.append(s)
                    for p,q in ((gr,dl),(a,rs)): t=2.; x,y=mix(p),mix(q); F+= [(x/t+y*t)/2**.5,(x/t-y*t)/2**.5]; s_+=[s,-s]
    for F,s_,O in ((fe,sg,C),(fl,sl,Cl)):
        f=torch.fft.rfft(torch.stack(F,1),dim=2)/na; f=torch.cat([f.real,f.imag],1).permute(2,0,1).contiguous(); s=torch.tensor(np.r_[s_,s_],dtype=torch.float32); torch.baddbmm(O,f*s,f.transpose(1,2),out=O)
k=torch.arange(NK); at=torch.full((NK,),4.); at[0]=2; at[-1]=2; at/=1.; at=at/1.; half=2.   # two halves of the sector; modes k and -k
C*=(at/half)[:,None,None]; Cl*=(at/half)[:,None,None]; print('products %.0fs; loss mean over the angle: median %.3f'%(time.time()-t0,Cl[0].median()),flush=True)
nth=na//2; cs=torch.cos(torch.arange(nth+1)*np.pi/nth*k[:,None]).float(); node=np.searchsorted(g,NS); km=torch.arange(MT); U=C+Cl; Qk=U[:MT][:,node][:,:,node]*((1-(km/MT)**2)**2)[:,None,None].float()
Ph=torch.zeros(nf,BS); al=torch.tensor((g-NS[cl])/(NS[cl+1]-NS[cl])).float(); I=torch.arange(nf); c=torch.tensor(cl); Ph[I,c]=1-al; Ph[I,c+1]+=al; at=torch.tensor((g==NS[cl])&(cl>0)); per=nth//ZB; Z=torch.zeros(BS,BS,ZB); LP=torch.zeros(nf,nf)
PQ=torch.einsum('kpq,jq->kpj',Qk,Ph)
for i in range(nf):
    T0=torch.einsum('p,kpj->kj',Ph[i],PQ); e=U[:,i,:].T@cs-T0.T@cs[:MT]; LP[i]=(Cl[:,i,:].T@cs).max(1).values; m=torch.stack([e[:,z*per:(z+1)*per+1].max(1).values for z in range(ZB)],1); mj=torch.zeros(BS,ZB); mj.scatter_reduce_(0,c[:,None].expand(-1,ZB),m,'amax'); mj.scatter_reduce_(0,(c[at]-1)[:,None].expand(-1,ZB),m[at],'amax')
    for x in [cl[i]]+([cl[i]-1] if at[i] else []): Z[x]=torch.maximum(Z[x],mj)
Z=torch.maximum(Z,Z.transpose(0,1)); torch.save({'Q':Qk.permute(1,2,0).double(),'Z':Z.double(),'NS':NS,'q':old['q']},out); lo=NS[:-1]; reg=((0,.05),(.05,.3),(.3,1),(1,1.9),(1.9,2.1),(2.1,4),(4,9),(9,14),(14,60)); print('per pair of regions: mean loss / its maximum over the angle / raise')
for a,b in reg:
    s='[%g,%g) '%(a,b)
    for a2,b2 in reg:
        if a2>a: break
        i,j=(g>=a)&(g<b),(g>=a2)&(g<b2); m1,m2=np.where((lo>=a)&(lo<b))[0],np.where((lo>=a2)&(lo<b2))[0]; s+=' %.2f/%.2f/%.2f'%(Cl[0][i][:,j].mean(),LP[i][:,j].mean(),Z[m1][:,m2].mean())
    print(s)
print('%.0fs'%(time.time()-t0))
