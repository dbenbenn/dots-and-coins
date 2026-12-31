"""refine.py IN.pt OUT.pt RULE.. : lowers the bound at chosen pairs of points (T nodes and midpoints) by finer settings (least value of both). RULE = a name in rule() or "lo1,hi1,lo2,hi2,dmax,f,na,nu,ns,DM,PN" (first distance >= second, difference <= dmax)."""
import sys,time; a_=sys.argv; sys.path[:0]=['box/tab']; from nodes import *
def refine(U,PT,mask,f,na,nu,ns,far,DM=4,PN=8,BL=32,verb=True):
    """mask [n,n] bool, only r >= s used; f: step factor or pair of them. Returns the number of pairs."""
    f1,f2=(f if isinstance(f,tuple) else (f,f)); mask=np.tril(mask); i1=np.where(mask.any(1))[0]; i2=np.where(mask.any(0))[0]
    if not len(i1): return 0
    if f1==f2: ii=np.union1d(i1,i2); S1=S2=Strings([cell(PT[i],f1*h0(PT[i])) for i in ii],na,nu,ns,far,P=PN,DM=DM); k1=k2={i:j for j,i in enumerate(ii)}
    else: S1=Strings([cell(PT[i],f1*h0(PT[i])) for i in i1],na,nu,ns,far,P=PN,DM=DM); S2=Strings([cell(PT[i],f2*h0(PT[i])) for i in i2],na,nu,ns,far,P=PN,DM=DM); k1={i:j for j,i in enumerate(i1)}; k2={i:j for j,i in enumerate(i2)}
    w=lambda S,k,I:torch.tensor([(lambda q:[1-q,q])((PT[i]-S.c[k[i],0])/(S.c[k[i],1]-S.c[k[i],0])) for i in I]).float(); n=0; t=time.time()
    for a in range(0,len(i1),BL):
        I=i1[a:a+BL]; J=np.where(mask[I].any(0))[0]
        for b in range(0,len(J),BL):
            j=J[b:b+BL]
            if not mask[np.ix_(I,j)].any(): continue
            M,l=S1.bound([k1[x] for x in I],S2,[k2[x] for x in j]); v=up(torch.einsum('ijpqt,ip,jq->ijt',M,w(S1,k1,I),w(S2,k2,j))+l); m=torch.tensor(mask[np.ix_(I,j)]); o=U[np.ix_(I,j)]; o[m]=torch.minimum(o[m],v[m]); U[np.ix_(I,j)]=o; q=U[np.ix_(j,I)]; q=torch.minimum(q,o.transpose(0,1)); U[np.ix_(j,I)]=q; U[np.ix_(I,j)]=torch.minimum(U[np.ix_(I,j)],q.transpose(0,1)); n+=int(m.sum())
    if verb: print('  %s: %d pairs, %d + %d cells, %s, products %.0fs'%((f,na,nu,ns,int(far)),n,len(i1),len(i2),S1.log.strip().split('\n')[-1],time.time()-t),flush=True)
    return n
LTT=np.array(sorted({(i*i+i*j+j*j)**.5*2 for i in range(1,6) for j in range(6)})); LTT=LTT[LTT<9.5]; KN=np.array(sorted({round(abs(l+e),9) for l in LTT for e in (-2,0,2)})); KN=KN[(KN>.1)&(KN<9.5)]
near=lambda x,w:np.abs(x[...,None]-KN).min(-1)<w
def rule(x,PT):
    """named windows: mask, f, na, nu, ns, DM, PN"""
    r,s=np.meshgrid(PT,PT,indexing='ij'); t=r>=s
    if x=='tiny': return t&(r<.3),.5,128,64,12,8,4
    if x=='tiny2': return t&(r<.3),.5,256,64,12,8,4
    if x=='small': return t&(s<.3)&(r>=.3)&(r<=4),.5,512,64,6,6,4
    if x=='smallfar': return t&(s<.3)&(r>4),(1,.5),1024,32,2,6,4
    if x=='kink': return t&near(r,.06)&near(s,.06)&(s>=.3),.125,1024,32,4,6,4
    if x=='dkink': return t&near(r,.06)&(r-s<=.05)&(s>=.3),.125,4096,32,4,6,4
    if x=='two': return t&(r<=2.06)&(s>=1.94),.06,2048,64,12,6,4
    if x=='dnear': return t&(r-s<=.35)&(s>=.3)&(r<=4),.125,4096,32,2,6,4
    if x=='dfar': return t&(r-s<=.35)&(r>4),.25,4096,16,1,6,4
    if x=='near9': return t&(r<=9.5)&(s>=.1),.25,1024,16,2,6,4
    if x=='k2': g=lambda x:(x>1.88)&(x<2.06); return t&(r<=9.5)&(s>=.1)&(g(r)|g(s)),.125,1024,16,4,6,4
    lo1,hi1,lo2,hi2,dm,f,na,nu,ns,DM,PN=[float(y) for y in x.split(',')]; return t&(r>=lo1)&(r<=hi1)&(s>=lo2)&(s<=hi2)&(r-s<=dm),f,int(na),int(nu),int(ns),int(DM),int(PN)
if __name__=='__main__':
    d_=torch.load(a_[1],weights_only=False); U,PT=d_['U'],d_['PT']; r=PT[:,None]*np.ones(len(PT))
    for x in a_[3:]:
        m,f,na,nu,ns,DM,PN=rule(x,PT); print(x,flush=True)
        for fr in (0,1): refine(U,PT,m&((r>4)==bool(fr)),f,na,nu,ns,fr,DM,PN)
    torch.save({**d_,'U':U},a_[2]); print('saved')
