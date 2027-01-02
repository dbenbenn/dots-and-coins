"""export.py K fit.npz OUT reserve: files wd-K-z.txt and pair-K-z.txt for the nodes; P0 is raised by (left - reserve), left = allowed - sup of the scan; prints a table.
C = Re a, D = -Im a (a = coefficient with the phase of phs in PrB: P = p0 + sum C cos(phs) + D sin(phs))"""
from solve import *
def write(f,K,z,a,eps,out):
    U=2**30; a=a.astype(complex); fx=(f.G[6:]==f.G[0]).any(0); a[fx]=a[fx].real; mm=max(m for m in f.m if abs(a[:,m]).max()>0)+1; mm=49 if mm<=49 else 61; used=(abs(a[f.ri]).max(1)>0); c=a[f.ri]; c[f.cj]=np.conj(c[f.cj]); C=np.rint(c.real*U).astype(np.int64); D_=np.rint(-c.imag*U).astype(np.int64); i0=f.i0; P0=int(np.ceil((a[f.r0,0].real+eps)*U)); C[i0,0]=0; D_[i0,0]=0; o=np.lexsort((f.b,f.a)); o=o[used[o]|(o==f.i0)]; ms=f.m[:mm]
    assert ((f.a+f.b)%2==0).all() and abs(C).max()<2**40 and abs(P0)<2**39
    with open(out+'/wd-%s-%.7f.txt'%(K,z),'w') as F_: F_.write('%d\n'%P0); F_.write(''.join('%d %d %d %d %d\n'%(f.a[i],f.b[i],m,C[i,m],D_[i,m]) for i in o for m in ms))
    sh=np.unique(f.N[f.N>0]); s=np.flatnonzero((f.N>0)&used); sh=np.unique(f.N[s]); ix=np.searchsorted(sh,f.N[s]); T=np.zeros((len(sh),f.M+1),np.int64); np.add.at(T,ix,C[s]); R=(2*T+64)//128; err=np.abs(T-64*R).sum(); p=-((-(P0*1000+83*int(err)))//64000)
    with open(out+'/pair-%s-%.7f.txt'%(K,z),'w') as F_: F_.write('0 0 %d\n'%p); F_.write(''.join('%d %d %d\n'%(N_,m,R[i,m]) for i,N_ in enumerate(sh) for m in ms))
    return P0/U,p/2**24
if __name__=='__main__':
    K,fn,out,rs,rt=sys.argv[1],sys.argv[2],sys.argv[3],float(sys.argv[4]),float(sys.argv[5]); os.makedirs(out+'/skipped',exist_ok=True); Z=np.load(fn); f=Fr(n=N,na=NA); S=Sup(f,K); far=Sup(f,K,RM=130,dr=.01,np_=181)
    kk=Z['p'][:,3].astype(int); gc=np.array([max(0,Z['g'][kk==k].max()) if (kk==k).any() else 0 for k in range(len(Z['z'])-1)])
    print('| node | loss of mean | allowed | sup at r, phi | left | eps | largest H - P found in the adjacent cells | margin = eps - that |')
    for j,(z,a,m,t) in enumerate(zip(Z['z'],Z['a'],Z['mean'],Z['allowed'])):
        s,r,ph=S.fine(a,z); T2=far(a,z,1)[0]; s2=float(T2[far.r>89].max())+.03; s=max(s,s2); eps=t-s-(rt if t-s<.95 else rs); a=a.copy(); P0,p=write(f,K,z,a,eps,out if not any(abs(z-float(x))<1e-6 for x in os.environ.get('SKIP','').split()) else out+'/skipped'); v=gc[max(j-1,0):j+1].max() if len(gc) else 0.
        print('|%s %.7f|%.3f|%.3f|%.3f at r %.2f, phi %.3f|%.3f|%.3f|%.3f|%.3f|'%(K,z,a[f.r0,0].real-m,t,s,r,ph,t-s,eps,v,eps-v),flush=True)
