"""bumpto.py K heights.txt out.npz fit.npz [fit2.npz ...]: P + eps >= target + SPARE (env, default 1.5) in boxes around the lattice corners (0,0), (2,0), psi = 0 (and
their images under the group), by the nonnegative bump of bump.py; heights.txt lines 'z target rx rpsi' (rx, rpsi radii of the box; nodes not
listed get nothing). The nodes of the fits are merged (a later fit wins at a node it has); eps as export.py computes it (reserve .05 / .04)."""
from bump import *
if __name__=='__main__':
    K,hf,out=sys.argv[1:4]; fits=sys.argv[4:]; f=Fr(n=N,na=NA); B=kernel(f); S=Sup(f,K); far=Sup(f,K,RM=130,dr=.01,np_=181)
    Z=dict(np.load(fits[0])); a=Z['a'].copy()
    for x in fits[1:]:
        Y=np.load(x)
        for j,z in enumerate(Y['z']):
            i=np.flatnonzero(abs(Z['z']-z)<1e-9)
            if len(i): a[i[0]]=Y['a'][j]
    Q=Z['Q'].copy(); Mm=Z['M'].copy(); tg={round(float(l.split()[0]),7):tuple(map(float,l.split()[1:])) for l in open(hf) if l.strip() and not l.startswith('#')}
    def eps(a_,z,t): s=S.fine(a_,z)[0]; T2=far(a_,z,1)[0]; s=max(s,float(T2[far.r>89].max())+.03); return t-s-(.04 if t-s<.95 else .05)
    for j,z in enumerate(Z['z']):
        k=round(float(z),7)
        if k not in tg: continue
        T,rx,rp=tg[k]; T+=float(os.environ.get('SPARE','1.5')); u=np.linspace(-1,1,9); X,Y_,P_=np.meshgrid(u*rx,u*rx,u*rp,indexing='ij'); box=np.stack([X.ravel(),Y_.ravel(),P_.ravel()],1); box=box[np.hypot(box[:,0],box[:,1])<=rx*1.0001]
        box=np.r_[box,box+[2,0,0]]; bv=f.at(B,box); tot=0
        for it in range(4):
            e=eps(a[j],z,Z['allowed'][j]); d=T-(f.at(a[j],box)+e); h=max(0.,float((d/bv).max()))
            print('  z %.7f pass %d: eps %.3f, P + eps at the corner %.2f, min over the box %.2f (target %.2f), bump +%.3f'%(z,it,e,f.at(a[j],np.zeros((1,3)))[0]+e,(f.at(a[j],box)+e).min(),T,h),flush=True)
            if h<=0: break
            a[j]+=np.float32(h*1.003+.005)*B; tot+=h*1.003+.005; Q[j]=24; Mm[j]=60
        print('z %.7f: bump %.3f, mean +%.5f'%(z,tot,tot*B[f.r0,0].real),flush=True)
    Z['a']=a; Z['Q']=Q; Z['M']=Mm; np.savez(out,**Z)
