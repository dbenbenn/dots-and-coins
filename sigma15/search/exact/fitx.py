"""fitx.py BUDGETS.npz K/N SECS [MARGIN SHARE] : cheapest setting (distance step factor, cells, bins) of the exact pair bound that fits budget = SHARE*(-MARGIN - Phi), for the pairs K, K+N, ... of the file"""
import sys,os,time; sys.path[:0]=['exact','box','.']; t0=time.time(); from pair import *; Z=np.load(sys.argv[1]); K_,N_=map(int,sys.argv[2].split('/')); SECS=float(sys.argv[3]); MG=float(sys.argv[4]) if len(sys.argv)>4 else .3; SH=float(sys.argv[5]) if len(sys.argv)>5 else 1/3
kw=dict(K=tuple(int(x) for x in os.environ.get('K','1,1').split(',')),P=int(os.environ.get('PN','8')),DM=int(os.environ.get('DM','6'))); QB=int(os.environ.get('QB','8')); LIB.settol(d(float(os.environ.get('TOL','1e-3')))); th=np.arange(1,1025)*np.pi/1024; LS=[(4.,128,8,1),(4.,128,16,4),(2.,256,32,4),(2.,256,32,12),(1.,256,64,12),(1.,512,64,24),(.5,1024,96,32)]; LF=[(16.,128,2),(8.,128,4),(8.,256,4),(4.,512,4),(2.,1024,8),(1.,2048,8),(.5,4096,16)]; LN=[(8.,256,8),(4.,512,8),(2.,512,16),(1.,1024,16),(.5,2048,16),(.25,4096,32),(.125,8192,32)]
for n_ in range(K_,len(Z['P']),N_):
    if time.time()-t0>SECS: break
    i,j,r,s=Z['P'][n_]; FARP=max(r,s)>float(os.environ.get('RF','99'))
    if os.environ.get('ONLYFAR') and not FARP: continue
    if os.environ.get('ONLYNEAR') and FARP: continue
    if os.environ.get('ONLYSMALL') and not (min(r,s)<.3 and max(r,s)<1.5): continue
    SMP=min(r,s)<.3 and max(r,s)<1.5; LV=LS if SMP else LF if FARP else LN
    if os.environ.get('LAD'): LV=[tuple(float(y) if m==0 else int(y) for m,y in enumerate(x.split(','))) for x in os.environ['LAD'].split(';')]
    ph=Z['phi'][n_]; ok=~np.isnan(ph)
    if not ok.any(): continue
    bud=SH*(-MG-ph[ok]); ex=Z['ex'][n_][ok]; x=th[ok]/(2*np.pi); cost=0; note={}
    def ev(f,na,nu,ns=1):
        cr,cs=cell(r,f*h0(r)),cell(s,f*h0(s)); M,L=bound(cr,cs,nu,na,QB,far=FARP,ns=ns,**kw); p,t=(r-cr[0])/(cr[1]-cr[0]),(s-cs[0])/(cs[1]-cs[0]); T=sum(L.values()); v=((1-p)*(1-t)*M[0,0]+(1-p)*t*M[0,1]+p*(1-t)*M[1,0]+p*t*M[1,1]+T).numpy(); y=x*na; k=np.floor(y).astype(int); g=y-k
        m=float(((1-g)*v[k%na]+g*v[(k+1)%na]-ex-bud).max()); note[(f,na,nu,ns)[:4 if ns>1 else 3]]=' '.join('%s %.2f'%(a,z.mean()) for a,z in L.items() if z.max()>0); return m
    w=[]; best=None
    for l in LV:
        w.append(ev(*l))
        if w[-1]<=0: best=l; break
        if time.time()-t0>SECS+15: break
    if best:
        for d_ in range(len(best)):
            while time.time()-t0<SECS+15:
                t=list(best); t[d_]=t[d_]*2 if d_==0 else t[d_]//2
                if t[0]>16 or t[1]<32 or t[2]<1 or min(t[2:])<1 or ev(*t)>0: break
                best=tuple(t)
    print(int(i),int(j),'%.4f %.4f'%(r,s),len(w)-1,','.join('%g'%x for x in best) if best else 'none','%.3f'%bud.min(),' '.join('%.2f'%z for z in w),'|',note[best if len(best)<4 or best[3]>1 else best[:3]] if best else list(note.values())[-1],flush=True)
