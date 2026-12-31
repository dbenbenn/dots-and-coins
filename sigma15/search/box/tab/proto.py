"""proto.py HARD N "(f,na,nu,ns)" MODES : losses of the improved bound (proto.cpp) at the corners of N hard triangles, schemes: 0 as now, 1 one-sided errors centered, 2 + linear mode of the direction, 3 + linear mode of the level"""
import sys,ctypes; exec(open('box/tab/sens.py').read().split("tr=ev(")[0]); torch.set_num_threads(2); LP=ctypes.CDLL('box/tab/proto.so'); FN=21; d=ctypes.c_double
f,na,nu,ns=eval(sys.argv[3]); sl=[slist(b,nu,ns,0) for b in range(nu)]; of=np.r_[0,np.cumsum([len(x) for x in sl])].astype(np.int32); SL=np.concatenate(sl).astype(np.int32)
Z0=Strings([[1,1.01]],na,nu,ns,0,run=False) if 0 else None
def weights():
    ds=1/36/ns; o=[]
    for b in range(nu):
        u0,u1=np.pi/6*b/nu,np.pi/6*(b+1)/nu
        for t,l in sl[b]:
            p,q=np.arctan((l*ds)**.5),np.arctan(((l+1)*ds)**.5); F=lambda u:(np.tan(u)-u)/ds-l*u; lo,hi=max(u0,p),min(u1,q); x=(F(hi)-F(lo) if hi>lo else 0); lo=max(u0,q); x+=(u1-lo if u1>lo else 0); o.append(np.pi*x/(u1-u0)/36/ns*1e4/nu)
    return np.array(o)
W=weights()
def strings(c,NU=10,NV=5,PR=4): o=np.zeros((of[-1],FN,na),np.float32); LP.proto(d(c[0]),d(c[1]),nu,ns,na,int(of[-1]),P_(SL),P_(of),PR,NU,NV,P_(o),int(os.environ.get('TH','2'))); return torch.from_numpy(o)
def pairs(mode):          # coefficient lists: X string, Y string, signed coefficient
    a=[]
    for b in range(nu):
        for x in range(of[b],of[b+1]):
            for y in range(of[b],of[b+1]):
                if SL[x,1]==SL[y,1]:
                    l=SL[x,1]//ns; k=KM[l,SL[x,0],SL[y,0]]; v=W[x]*k*(k<0 or keep(mode,l,SL[x,0],SL[y,0]))
                    if abs(v)>1e-9: a.append((x,y,v))
    a=np.array(a); return torch.tensor(a[:,0]).long(),torch.tensor(a[:,1]).long(),torch.tensor(a[:,2]).float()[:,None]
def corr(A,B,c): r=torch.fft.irfft((torch.fft.rfft(A).conj()*torch.fft.rfft(B)*c).sum(0),n=na)/na; return r
def bound(X,Y,mode,sch,out=None):
    x,y,c=pairs(mode); aC=c.abs(); X,Y=X[x],Y[y]; n=lambda r:(r+r.flip(-1).roll(1))/2; e=lambda r:(r+r.flip(-1))/2; up=lambda z:z.roll(-1,-1)-z; dn=lambda z:z-z.roll(1,-1); cen=sch>0
    cum=lambda S:((S[:,18]+S[:,19])/2 if cen else 0*S[:,18],(S[:,19]-S[:,18])/2 if cen else torch.maximum(-S[:,18],S[:,19])); (cx,hx),(cy,hy)=cum(X),cum(Y); mm=lambda S,c0:[S[:,i]+dn(c0) for i in (0,1)]; mx,my=mm(X,cx),mm(Y,cy); gr=lambda S:torch.maximum(up(S[:,0]).abs(),up(S[:,1]).abs())
    node=torch.stack([torch.stack([n(corr(mx[i],my[j],-c)+(corr(X[:,2+i],Y[:,2+j],-c) if sch>1 else 0)+(corr(X[:,4+i],Y[:,4+j],-c) if sch>2 else 0)) for j in (0,1)]) for i in (0,1)])
    k=[8,8,9,10][sch]; cov=corr(X[:,k],Y[:,k+3],aC); cov=e(cov); dist=corr(hx,gr(Y),aC)+corr(gr(X),hy,aC); tm=lambda S:torch.maximum(S[:,0],S[:,1])+S[:,8]; dist=dist+corr(X[:,20],tm(Y),aC)+corr(tm(X),Y[:,20],aC); dist=torch.maximum(e(dist),e(dist.roll(-1)))
    if sch>1:
        t=0
        for a,D_,E_ in ((2,6,16),(4,7,17))[:sch-1]: ax,ay=[torch.maximum(S[:,a].abs(),S[:,a+1].abs()) for S in (X,Y)]; t=t+corr(ax+X[:,D_],Y[:,D_]+Y[:,E_],aC)+corr(X[:,D_],torch.maximum(ay,ay.roll(-1,-1)),aC)
        mod=e(t)
    else: mod=0*cov
    lo,hi=Y[:,14],Y[:,15]; dl=dn((X[:,0]+X[:,1])/2); dg=torch.maximum(dn(X[:,0]).abs(),dn(X[:,1]).abs()); ce=e(corr(dl,(lo+hi)/2,c)) if cen else 0*cov; ang=e(corr(dg,(hi-lo)/2 if cen else torch.maximum(-lo,hi),aC))
    return node,ce,dict(cov=cov,mod=mod,dist=dist,angle=ang)
if __name__=='__main__':
    ref=ev(.03,2048,16,2,6,4,'A',main=True); R={}
    for i in range(len(K)):
        X,Y=[strings(cell(x,h0(x)*f)) for x in K[i,1:3]]; h=K[i,3]/2/np.pi*na; k=min(int(h),na//2-1); g=lambda w:float((1-h+k)*w[k]+(h-k)*w[k+1])
        for mo in sys.argv[4]:
            for sch in range(4): M,ce,L=bound(X,Y,mo,sch); m=g(M.amax((0,1))); R.setdefault((mo,sch),[]).append([m+float(ce[k])-ref[i]]+[float(L[t][k]) for t in ('cov','mod','dist','angle')])
    print((f,na,nu,ns),'columns: main (+ center) - reference, cov, modes, dist, angle | sum; corners r >= 4: %d, r < 4: %d'%((~NR).sum(),NR.sum()))
    for (mo,sch),o in R.items(): o=np.array(o); print(mo,sch,*['  '+' '.join('%5.2f'%x for x in o[m].mean(0))+' | %.2f'%o[m].sum(1).mean() for m in (~NR,NR)],flush=True)
