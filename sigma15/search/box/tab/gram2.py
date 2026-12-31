"""gram2.py : as gram.py, with the tighter strings of strs2.cpp and losses per angle cell; the pair bound of exact/pair.py for all pairs of two lists of cells at once. Strings come from ./strs (cached in $CACHE, default box/tab/cache, within the limits of disk.py), one FFT per string, one matrix product per frequency.
S = Strings(cells, na, nu, ns, far); main, loss = S.bound(I, S2, J): values at the four corners [I, J, 2, 2, na/2+1] and sum of losses [I, J, na/2+1] at the angles 2 pi k / na."""
import os,sys,ctypes,hashlib,subprocess,threading,fcntl; import numpy as np,torch; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE]; import disk; d=ctypes.c_double; FL=ctypes.CDLL(HERE+'/strs2.so'); P_=lambda a:a.ctypes.data_as(ctypes.c_void_p); NF=13
q12=np.load(HERE+'/../../cert/q15.npz')['q'].reshape(-1,6)[-12:]; KM=np.array([[[2*z[3],2*z[3]+z[4]],[2*z[3]+z[4],2*(z[3]+z[4]+z[5])]] for z in q12]); # diagonal form (mode E): with t <= K_DN/K_DD, K_DD D D' + K_DN (D N' + N D') + K_NN N N' >= k E E' + (K_NN - k t^2) N N', E = D + t N, k = min(K_DD, K_DN/t)
def diag(t):
    K=KM.copy(); 
    for l in range(3): a,b,c=KM[l,0,0],KM[l,0,1],KM[l,1,1]; k=min(a,b/t[l]); K[l]=[[k,0],[0,c-k*t[l]**2]]
    return K
TE=[np.floor(1024*KM[l,0,1]/KM[l,0,0])/1024 for l in range(3)] if os.environ.get('TE','')=='' else [float(x) for x in os.environ['TE'].split(',')]; KE=diag(TE); TS=','.join('%.10g'%x for x in TE)
CEN=int(os.environ.get('CEN','1')); W3=int(os.environ.get('W3','1')); TV=[np.floor(1024*KM[l,0,1]/KM[l,0,0])/1024 for l in range(3)]; os.environ['TV']=','.join('%.10g'%x for x in TV)          # covariance of the form of mode A: K_DD cov(E, E') + (K_NN - K_DD t^2) cov(N, N') + (K_DN - K_DD t)(..), E = D + t N
KF=KM*0; KF[:,1,1]=np.minimum(KM[:,1,1],0)
h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); KK=np.array(sorted({abs((i*i+i*j+j*j)**.5*2+e) for i in range(30) for j in range(30) for e in (-2,0,2)})); KK=KK[KK<10.2]
CACHE=os.environ.get('CACHE',HERE+'/cache'); TH=int(os.environ.get('TH','8')); torch.set_num_threads(TH); os.makedirs(CACHE,exist_ok=True)
def cell(x,h):          # as pair.cell
    a,b=max(x-h/2,1e-5),x+h/2
    for z in KK[(KK>a)&(KK<b)]:
        if z<=x: a=max(a,z)
        else: b=min(b,z)
    return a,b
def keep(mode,l,a,b):          # which products with a positive coefficient are used (the others are replaced by 0, valid since D, N >= 0): A all, F none, Q D N' and N D', P the same in the bands 1 and 2 only
    return mode=='A' or mode in 'PQ' and a+b==1 and (mode=='Q' or l in (1,2))
def slist(b,nu,ns,far): o=np.zeros((2000,2),np.int32); k=FL.nslist(b,nu,ns,int(far),P_(o)); return o[:k].copy()
def names(cells,na,nu,ns,far,P,DM,Q): k=hashlib.md5(np.ascontiguousarray(cells,float).round(12).tobytes()).hexdigest()[:10]; return '%s/u%d_%d_%d_%d_%d_%d_%d_%s'%(CACHE,na,nu,ns,far,P,DM,Q,k)
def strs(txt,bin_,*a,te='0,0,0'): z=subprocess.run([HERE+'/strs2',txt,bin_,*map(str,a)],capture_output=True,text=True,env=dict(os.environ,TE=te)); assert z.returncode==0,z.stdout+z.stderr; return z.stdout
def recbytes(nu,ns,far,na): return sum(len(slist(b,nu,ns,far)) for b in range(nu))*NF*na*2          # strings of one cell
def make(c,f,na,nu,ns,far,P,DM,Q,want=None,lk=None,te='0,0,0'):
    """strings of the wanted cells into f.bin, at most disk.CHUNK bytes at a time (disk.py keeps the limits); with REMOTE=k (threads on beelink) a share k/(k+TH) of the missing cells is computed there and copied back compressed"""
    n=len(c); rb=recbytes(nu,ns,far,na); k0=int(os.environ.get('REMOTE','0')) if not far else 0;          # the strings of far cells take longer to copy than to compute
    ar=(na,nu,ns,far,TH,P,DM,Q); tot=[0,0]
    with open(f+'.make.lock','a') as mk:          # one maker per file
        fcntl.flock(mk,fcntl.LOCK_EX); done=disk.readdone(f,n); todo=np.array([i for i in (range(n) if want is None else sorted(set(map(int,want)))) if not done[i]],int)
        if not len(todo): return 'all there\n'
        if rb*(n if want is None else len(set(map(int,want))))>disk.CACHEMAX: raise disk.Low('%.0f GB of strings asked for at once, CACHEMAX is %.0f'%(rb*(n if want is None else len(set(map(int,want))))/1e9,disk.CACHEMAX/1e9))
        todo=todo[np.random.default_rng(0).permutation(len(todo))]; st=max(1,int(disk.CHUNK//rb))
        for a in range(0,len(todo),st):
            x=np.sort(todo[a:a+st]); disk.room(f,lk,rb*len(x),n,rb,range(n) if want is None else want); u=part(c,f,x,rb,k0 if len(x)>=16 else 0,ar,n,te); tot[0]+=u[0]; tot[1]+=u[1]
    return '%d cells here, %d on beelink\n'%tuple(tot)
def part(c,f,todo,rb,k,ar,n,te='0,0,0'):
    w=k; g=np.arange(len(todo))%(w+TH)<w; g=g[np.random.default_rng(0).permutation(len(g))]; far_,loc=todo[g],todo[~g]; b=os.path.basename(f); R='jobs/sigma15-tab/cache/'; out=[]; ch=max(8,int(4e9//rb)); na,nu,ns,far,_,P,DM,Q=ar          # at most 4 GB at a time on beelink's disk
    clean=lambda:[os.remove(f+x) for x in ('.r.bin','.l.bin','.l.bin.done','.r.txt','.l.txt') if os.path.exists(f+x)]; clean()
    def rem():
        for q in range(0,len(far_),ch):
            np.savetxt(f+'.r.txt',c[far_[q:q+ch]],fmt='%.17g')
            cmd="set -e; rsync -a %s.r.txt beelink:%s; ssh beelink 'cd ~/jobs/sigma15-tab && TV=%s CEN=%d TE=%s nice -n 10 ./strs2 cache/%s.r.txt cache/%s.r.bin %d %d %d %d %d %d %d %d >&2 && zstd -q -3 -T4 -c cache/%s.r.bin && rm -f cache/%s.r.*' | zstd -q -d >> %s.r.bin"%(f,R,os.environ['TV'],CEN,te,b,b,na,nu,ns,far,k,P,DM,Q,b,b,f)
            out[:]=[subprocess.run(['bash','-o','pipefail','-c',cmd],capture_output=True,text=True)]
            if out[0].returncode: return
    try:
        t=threading.Thread(target=rem); len(far_) and t.start()
        try: len(loc) and (np.savetxt(f+'.l.txt',c[loc],fmt='%.17g'),strs(f+'.l.txt',f+'.l.bin',*ar,te=te))
        finally: len(far_) and t.join()
        assert not len(far_) or out[0].returncode==0,out[0].stderr
        fd=os.open(f+'.bin',os.O_RDWR|os.O_CREAT,0o644)
        try:
            os.ftruncate(fd,n*rb)
            for e,ix in (('r',far_),('l',loc)):
                if not len(ix): continue
                assert os.path.getsize(f+'.%s.bin'%e)==rb*len(ix),(e,os.path.getsize(f+'.%s.bin'%e),rb*len(ix))
                with open(f+'.%s.bin'%e,'rb') as h:
                    for i in ix: m=h.read(rb); assert len(m)==rb; disk.write(fd,np.frombuffer(m,np.uint8),int(i)*rb)
            os.fsync(fd)
        finally: os.close(fd)
        d=disk.readdone(f,n); d[todo]=1; disk.writedone(f,d)
    finally: clean()
    return len(loc),len(far_)
class Strings:
    def __init__(s,cells,na,nu,ns=1,far=0,P=int(os.environ.get('PN','8')),DM=int(os.environ.get('DM','6')),Q=11,run=True,want=None,E=False):
        s.c=np.array(cells,float).reshape(-1,2); s.na,s.nu,s.ns,s.far,s.Q=na,nu,ns,int(far),Q; f=names(s.c,na,nu,ns,far,P,DM,Q)+('_C2' if CEN else '')+('_E'+hashlib.md5(TS.encode()).hexdigest()[:4] if E else ''); s.E=E; s.file=f; s.lock=disk.lock(f); np.savetxt(f+'.txt',s.c,fmt='%.17g')
        if run: s.log=make(s.c,f,na,nu,ns,int(far),P,DM,Q,want,s.lock,TS if E else '0,0,0')
        s.sl=[slist(b,nu,ns,far) for b in range(nu)]; s.of=np.r_[0,np.cumsum([len(x) for x in s.sl])]; s.m=np.memmap(f+'.bin',np.int16,'r',shape=(len(s.c),s.of[-1],NF,na)); s.W=[]          # exact weights: area of band x bin inside the hexagon
        ds=1/36/ns
        for b in range(nu):
            u0,u1=np.pi/6*b/nu,np.pi/6*(b+1)/nu; w=[]
            for t,l in s.sl[b]:
                p,q=np.arctan((l*ds)**.5),np.arctan(((l+1)*ds)**.5); F=lambda u:(np.tan(u)-u)/ds-l*u; lo,hi=max(u0,p),min(u1,q); x=(F(hi)-F(lo) if hi>lo else 0); lo=max(u0,q); x+=(u1-lo if u1>lo else 0); w.append(np.pi*x/(u1-u0)/36/ns*1e4/nu)
            s.W.append(np.array(w))
    def feats(s,I,side,b,idx):          # spectra of the wanted fields of bin b: [cells, strings, fields, freq] real view
        
        def fix(m):          # second side: the step of the digits used, shifted by any delta (3), and their size (6); field 3 of the file has the second difference of one tile only
            if not side: return m[:,idx]
            m=np.array(m); M=m.astype(np.int32); e=M[:,12]; r=lambda x,k:np.roll(x,-k,-1); d1=r(e,1)-e; m[:,3]=np.maximum(abs(r(M[:,0],1)-M[:,0]),abs(r(M[:,1],1)-M[:,1]))+np.maximum(abs(r(d1,1)-d1),abs(d1-r(d1,-1))); m[:,6]=np.maximum(abs(M[:,0]),abs(M[:,1]))+np.maximum(abs(d1),abs(r(d1,-1))); return m[:,idx]
        A=torch.from_numpy(np.stack([fix(np.asarray(s.m[i,s.of[b]:s.of[b+1]])) for i in I]).astype(np.float32)); A[:,:,:]/=2.**s.Q; return torch.fft.rfft(A)
    def bound(s,I,o,J,parts=False,mode='A'):
        """main [I, J, 2, 2, nf] and loss [I, J, nf] at the nodes k (linear between them), and for the angle cell from k to k + 1: const [I, J, 2, nf-1] (first index: end of the first distance), loss [I, J, nf-1].
        On the cells of the distances and on the angle cell the pair term is at most max over the ends of (main + const) + node loss + cell loss. parts: the losses as a dict (cov, dist, rest, angle), dist and rest at the nodes"""
        na=s.na; nf=na//2+1; nI,nJ=len(I),len(J); K=KE if s.E else KF if s.far else KM; z=lambda *a:torch.zeros(nf,*a); Mn,Ec=z(2*nI,2*nJ),z(2*nI,2*nJ); P={k:[z(nI,nJ),z(nI,nJ)] for k in ('cov','dist','rest','angle')}; ri=torch.view_as_real
        for b in range(s.nu):
            sl=s.sl[b]; W=s.W[b]; n=len(sl); C=np.zeros((n,n))
            for x in range(n):
                for y in range(n):
                    if sl[x,1]==sl[y,1]: l=sl[x,1]//s.ns; k=K[l,sl[x,0],sl[y,0]]; C[x,y]=W[x]*k*(k<0 or s.E or keep(mode,l,sl[x,0],sl[y,0]))
            C[abs(C)<=1e-9]=0; D=sl[:,0]==0; NN=np.outer(~D,~D); f=lambda M_:torch.tensor(M_,dtype=torch.complex64); X=s.feats(I,0,b,[0,1,2,4,5,6,7,8]); Y=o.feats(J,1,b,[0,1,2,3,5,6,9,10,11,12])
            G=lambda Z:ri(Z).permute(2,0,1,3).reshape(nf,Z.shape[0],-1); mix=lambda Z,M_:torch.einsum('xy,jyf->jxf',f(M_),Z); aC=abs(C)
            def add(k,x,y): P[k][0]+=torch.bmm(G(x),G(y).transpose(1,2)); P[k][1]+=torch.bmm(G(x),G(y*-1j).transpose(1,2))
            A=torch.cat([G(X[:,:,p]) for p in (0,1)],1); B=lambda t:torch.cat([G(mix(Y[:,:,p],-C)*t) for p in (0,1)],1); Mn+=torch.bmm(A,B(1).transpose(1,2)); ec=mix(Y[:,:,9],-C); Ec+=torch.bmm(A,torch.cat([G(ec),G(ec*-1j)],1).transpose(1,2)); add('dist',torch.cat([X[:,:,2],X[:,:,3]],1),torch.cat([mix(Y[:,:,3],aC),mix(Y[:,:,2],aC)],1)); add('rest',torch.cat([X[:,:,4],X[:,:,5]],1),torch.cat([mix(Y[:,:,5],aC),mix(Y[:,:,4],aC)],1)); add('angle',X[:,:,3],mix(Y[:,:,6],aC)); V=aC; Ed=np.zeros((n,n))
            if mode=='A' and not s.far and W3!=2:          # diagonal form for the covariance
                V=C.copy()
                for x in range(n):
                    if D[x]: y=int(np.where((sl[:,0]==1)&(sl[:,1]==sl[x,1]))[0][0]); l=sl[x,1]//s.ns; a=W[x]*KM[l,0,0]; Ed[x,x]=a; V[x,x]=0; V[y,y]-=a*TV[l]**2; V[x,y]-=a*TV[l]; V[y,x]-=a*TV[l]
                V=abs(V)
            add('cov',X[:,:,6],mix(Y[:,:,7],V)); Ed.any() and add('cov',X[:,:,7],mix(Y[:,:,8],Ed))
        iv=lambda a,b:torch.fft.irfft(torch.complex(a,b).permute(1,2,0),n=na)/na; nd=lambda c:((c+c.flip(-1).roll(1,-1))/2)[...,:nf]; ce=lambda c:((c+c.flip(-1))/2)[...,:nf-1]
        m=torch.fft.irfft(Mn.permute(1,2,0).to(torch.complex64),n=na)[...,:nf]/na; m=m.reshape(2,nI,2,nJ,nf).permute(1,3,0,2,4); e=Ec.reshape(nf,2*nI,2,nJ); e=iv(e[:,:,0],e[:,:,1]); e=ce(e.roll(-1,-1)-e).reshape(2,nI,nJ,nf-1).permute(1,2,0,3)
        L=dict(dist=nd(iv(*P['dist'])),rest=nd(iv(*P['rest'])),cov=ce(iv(*P['cov'])),angle=ce(iv(*P['angle']).roll(-1,-1)))
        return (m,e,L) if parts else (m,L['dist']+L['rest'],e,L['cov']+L['angle'])
# ---- fast engine (eng.cpp): bound of all pairs at the angles of T: U [I, J, 2, 2, 1025] main + node loss, V [I, J, 2, 1024] const + cell loss (test: teng.py)
ENG=ctypes.CDLL(HERE+'/eng.so') if os.path.exists(HERE+'/eng.so') else None
def coef(s,mode):          # partners [n, 2] and coefficients c, v (covariance), e (form of E) of the strings of all bins
    n=int(s.of[-1]); p=np.full((n,2),-1,np.int32); c,v,e=[np.zeros((n,2),np.float32) for _ in range(3)]; K=KF if s.far else KM
    for b in range(s.nu):
        sl=s.sl[b]; W=s.W[b]; o=int(s.of[b]); at={(int(t),int(l)):k for k,(t,l) in enumerate(sl)}
        for x,(t,l) in enumerate(sl):
            l0=l//s.ns; dg=mode=='A' and not s.far and (0,int(l)) in at
            for j,u in enumerate((int(t),1-int(t))):          # first partner: the string itself
                y=at.get((u,int(l)))
                if y is None: continue
                k=K[l0,t,u]; z=W[x]*k*(k<0 or keep(mode,l0,int(t),u)); z=0 if abs(z)<=1e-9 else z; p[o+x,j]=o+y; c[o+x,j]=z; a=W[x]*KM[l0,0,0]
                if dg: v[o+x,j]=0 if t==u==0 else abs(z-a*TV[l0]**2) if t==u==1 else abs(z-a*TV[l0]); e[o+x,j]=a if t==u==0 else 0
                else: v[o+x,j]=abs(z)
    return p,c,v,e
def sizes(s): z=(ctypes.c_long*4)(); ENG.sizes(int(s.of[-1]),s.na,z); return int(z[3])*4          # bytes per cell
BUF={}
def buf(side,k):          # one buffer per side, kept (fresh pages are slow)
    if side not in BUF or len(BUF[side])<k: BUF[side]=np.empty(k,np.float32)
    return BUF[side]
def spec(s,I,side,mode,th=None):
    s.co=getattr(s,'co',{}); k=mode; s.co[k]=s.co.get(k) or coef(s,k); p,c,v,e=s.co[k]; ix=np.ascontiguousarray(I,np.int64); out=buf(side,sizes(s)//4*len(ix))
    ENG.spec(side,ctypes.c_void_p(s.m.ctypes.data),ctypes.c_long(s.m.shape[1]*s.m.shape[2]*s.m.shape[3]),P_(ix),len(ix),int(s.of[-1]),s.na,P_(p),P_(c),P_(v),P_(e),P_(out),th or TH); return out
def prod(s,X,nI,Y,nJ,th=None): U=torch.empty(nI,nJ,2,2,1025); V=torch.empty(nI,nJ,2,1024); ENG.prod(P_(X),P_(Y),nI,nJ,int(s.of[-1]),s.na,d(2.**-s.Q),ctypes.c_void_p(U.data_ptr()),ctypes.c_void_p(V.data_ptr()),th or TH); return U,V
def cap(s,I):          # bound without products, per cell: -V <= sum |K_NN| E[N N'] <= sum |K_NN| E[N] (N N' <= N; products with K > 0 dropped)
    s.cp=getattr(s,'cp',{}); q=2.**-s.Q
    for i in map(int,I):
        if i in s.cp: continue
        t=0.
        for b in range(s.nu):
            k=[x for x,(u,l) in enumerate(s.sl[b]) if u==1]; m=np.asarray(s.m[i,s.of[b]:s.of[b+1]])[k].astype(np.int64); e=np.maximum(m[:,0].sum(1),m[:,1].sum(1))+m[:,2].max(1)+m[:,5].sum(1); c=np.array([max(0,-KM[s.sl[b][x][1]//s.ns,1,1]) for x in k]); t+=float((s.W[b][k]*c*np.minimum(e*q/s.na,1)).sum())
        s.cp[i]=t
    return np.array([s.cp[int(i)] for i in I],np.float32)
