"""farcheck.py CERT.pt [CONSTS.json | ft] [--T T.pt] [--last] [--write OUT.json] [--depth N] [--hard OUT.npz] : margins of all triangles with a side beyond 56, in train units (2 Phi of Lean); good: all < 0.
CONSTS.json: {"t1":,"t2":,"t3":,"B":,"E":[[z0,z1,v],..],"J":[[z0,z1,v],..]} (the fields of FarBounds, train units); `ft`: the allowances of data/n3.pt (S' .3, T' .6 = EC, J 3.0 = JL in the windows WIN of J, WIN2 of E, lists of pairs as for ft.py; env EC, JL, W=width of a cell).
far row of the certificate: `t` of the file (value of the certificate beyond 56), with --last the row of the node 56.
Upper bounds as in Lean: cells of the merged nodes (certificate and table), in every cell the largest of the vertices, table T bilinear + raise, sides = chord + largest excess; cells that fail are halved. Angles only where x > 56 is possible.
--hard: the worst places for training: one far y z x v (x at the angle of the bound), two far z2 v2 (v with the constants used).
Run with fifteen/py from anywhere. Every combination of the constants that follows from FarBounds is used:
 (E(z) bounds s3 r + v3(r,z) together)
 one far (x; y >= z near): s3 x + v3(x,y) + v3(x,z) <= min(t3 + B, t1 + 2B, E(y) + B, E(z) + B)
 two far (z near): <= min(J(z), 2 t3 + B, 2 t2 + 2 B, 2 E(z) + B);  three far: 3 t3."""
import sys,os,json,time,numpy as np,torch; torch.set_num_threads(int(os.environ.get('TH','2')))
R_=os.path.dirname(os.path.abspath(__file__)); F_=os.path.abspath(R_+'/../..'); A=sys.argv[1:]
def opt(k,d):
    if k not in A: return d
    i=A.index(k); v=A[i+1]; del A[i:i+2]; return v
Tf=opt('--T',F_+'/box/tab/g41/T.pt'); out=opt('--write',None); hard=opt('--hard',None); DEP=int(opt('--depth','5')); last='--last' in A; A=[a for a in A if a!='--last']; ce=A[0]; src=A[1] if len(A)>1 else 'ft'
WJ=eval(os.environ.get('WIN','[(.25,.57),(1.43,1.56),(1.99,2.03)]')); WE=eval(os.environ.get('WIN2','[(1.45,1.48),(1.99,2.01)]'))          # windows of J and of E (as ft.py)
def constants(src):
    if src!='ft': return json.load(open(src))
    t=np.load(R_+'/../data/t02.npz'); z,o=t['z'],t['o']; w=float(os.environ.get('W','.002')); EC,JL=float(os.environ.get('EC','.6')),float(os.environ.get('JL','3.0'))
    def cells(f,WW):
        r=[]
        for a,b in WW:
            g=np.linspace(a,b,int(round((b-a)/w))+1); g=np.unique(np.r_[g,[q for q in (1.9998,1.9999,1.99995,1.99998,2.,2.0001,2.0002) if a<q<b]])          # square root edge of the limits below 2
            for p,q in zip(g,g[1:]): r.append([float(p),float(q),float(max([np.interp(p,z,f),np.interp(q,z,f)]+list(f[(z>p)&(z<q)])))])
        return r
    return dict(t1=6.91,t2=7.22,t3=7.53,B=.77,E=cells(6.91+o[:,0]+o[:,1]+EC,WE),J=cells(11.06+2*(o[:,0]+o[:,1])+o[:,2]+o[:,3]+JL,WJ))
c=constants(src); t1,t2,t3,B=[c[k] for k in ('t1','t2','t3','B')]
if out: json.dump(c,open(out,'w'))
def step(l,lo,hi):          # least known bound on [lo, hi]: joined cells of the list; inf where they do not cover it
    r=np.full(len(lo),np.inf); l=sorted(l)
    for n,(a,b) in enumerate(zip(lo,hi)):
        p=a; m=-np.inf
        for x,y,v in l:
            if x<=p+1e-12 and p<=y+1e-12 and p<b:
                if y>p: m=max(m,v); p=y
        if p>=b-1e-12: r[n]=m
    return r
if __name__=='__main__':
    T0=time.time(); d=torch.load(ce,weights_only=False,map_location='cpu'); L=d['L'].double().numpy(); N=d['nodes'].double().numpy()[1:]; NM,_,R=L.shape; far=d['t'].double().numpy() if 't' in d and not last else L[0,-1]; k0=L[0,0]; assert abs(N[-1]-56)<1e-9
    if last: assert abs(L[1:,-1]).max()==0
    d=torch.load(Tf,weights_only=False,mmap=True); NS=np.asarray(d['NS']); X=np.unique(np.r_[N,NS].round(9)); X=X[X<=56]; X=np.r_[0,X]; m=len(X); cl=np.maximum(X,X[1])
    C=float(np.load(F_+'/box/tab/g41/T.pt.side.npz')['c'])+3*(k0@k0)/91; ff=far@far; dfar=2*(ff+2*k0@far)/13          # constant and side term 2 dg(far)/13
    def row(x,L_=L):          # rows of the certificate at x <= 56: [mode, x, column]
        i=np.clip(np.searchsorted(N,x,'right')-1,0,len(N)-2); a=np.clip((x-N[i])/(N[i+1]-N[i]),0,1)[None,:,None]; return (1-a)*L_[:,i+2]+a*L_[:,i+3]
    sys.path.insert(0,F_+'/box/tab'); import stab; x_,y_=stab.load(.5,c0=float(NS[0]))
    def side(x): r=row(x); return 2/13*np.interp(np.maximum(x,X[1]),x_,y_)+2/13*((r**2).sum((0,2))+2*r[0]@k0)          # 2 (S + dg) / 13
    K=256; fr=np.arange(K+1)/K; U=np.stack([side((1-f)*cl[:-1]+f*cl[1:]) for f in fr],1)          # [cell, place]
    def ends(i,l,j):          # line above the side function on the part j of 2^l of the cell i
        n=K>>l; u=U[i,j*n:(j+1)*n+1]; a,b=u[0],u[-1]; e=(u-(a+(b-a)*np.arange(n+1)/n)).max(); return a+e,b+e
    P56=2*row(cl)[0]@far          # 2 P0(56+, node); linear between the nodes
    # three far
    three=C+3*dfar+6*ff+3*t3
    print('constant %.4f, far row %s, its 2dg/13 %.4f and square %.4f, merged nodes %d (%.0f s)'%(C,'= node 56' if last or 't' not in torch.load(ce,weights_only=False) else '= t of the file',dfar,ff,m,time.time()-T0)); print('three far sides: %.4f'%three,flush=True)
    # two far
    def E(i,l,j): h=(X[i+1]-X[i])/2**l; return step(c['E'],[X[i]+j*h],[X[i]+(j+1)*h])[0]
    def J(i,l,j): h=(X[i+1]-X[i])/2**l; return step(c['J'],[X[i]+j*h],[X[i]+(j+1)*h])[0]
    res=[]
    def two(i,l,j):
        a,b=ends(i,l,j); p=lambda s:(1-s)*P56[i]+s*P56[i+1]; v=max(a+2*p(j/2**l),b+2*p((j+1)/2**l)); g=min(J(i,l,j),2*t3+B,2*t2+2*B,2*E(i,l,j)+B); return C+2*dfar+2*ff+v+g,g
    st=[(i,0,0) for i in range(m-1)]; best=[]
    while st:
        i,l,j=st.pop(); v,g=two(i,l,j)
        if v>-.35 and l<DEP: st+=[(i,l+1,2*j),(i,l+1,2*j+1)]
        else: h=(X[i+1]-X[i])/2**l; best.append((v,X[i]+j*h,X[i]+(j+1)*h,g))
    best.sort(reverse=True); print('two far sides: %.4f; worst cells of the third side (value, z0, z1, constant used):'%best[0][0]); [print('   %.4f  %.5f %.5f  %.3f'%b) for b in best[:6]]
    w=WJ if src=='ft' else sorted({(a,b) for a,b in WJ}); o=[b for b in best if not any(p<=b[1] and b[2]<=q for p,q in w)]; print('   outside the windows: %.4f at %.4f'%o[0][:2]); 
    for p,q in w: s=[b for b in best if p<=b[1] and b[2]<=q]; print('   window %.2f..%.2f: %.4f at %.4f'%(p,q,*max(s)[:2])) if s else 0
    sys.stdout.flush()
    # one far
    r=row(cl); i=np.clip(np.searchsorted(NS,cl,'right')-1,0,len(NS)-2); a=(cl-NS[i])/(NS[i+1]-NS[i]); a[a<1e-9]=0; ang=np.arange(1025); cs=np.cos(np.pi*ang/1024*np.arange(NM)[:,None]); TT,Z,SM,SX,SZ=[d[k] for k in ('TT','Z','SM','SX','SZ')]
    y0=np.flatnonzero(X[1:]>=28)[0]; mem={}
    def table(k):          # [node of z, angle]: 2 P + T at the node k of y
        if k not in mem:
            [mem.pop(q) for q in list(mem) if q<k-1]; M=np.einsum('mr,mjr->jm',r[:,k],r); t=lambda q:TT[int(q)].numpy().astype(float); W=(1-a[k])*t(i[k])+a[k]*t(i[k]+1); mem[k]=2*M@cs+(1-a)[:,None]*W[i]+a[:,None]*W[i+1]
        return mem[k]
    EE=[E(q,0,0) for q in range(m-1)]
    def raise_(p,q,lp,jp,lq,jq,k):          # raise on parts of the merged cells p, q from the angle cell k on (table cells i[p], i[q] or their parts)
        u,v=int(i[p] if p<m-1 else i[-1]),int(i[q]); z=Z[u,v,k:].numpy(); s=int(SM[u,v])
        if s==1 or lp+lq==0: return z.astype(float)
        def rg(p,l,j,u): h=(cl[p+1]-cl[p])/2**l; f=lambda x:(x-NS[u])/(NS[u+1]-NS[u])*s; return range(min(s-1,int(f(cl[p]+j*h)+1e-6)),min(s,max(int(np.ceil(f(cl[p]+(j+1)*h)-1e-6)),1)))
        A,B_=rg(p,lp,jp,u),rg(q,lq,jq,v)
        if u<v: A,B_=B_,A
        b=int(SX[u,v]); return np.max([SZ[b+x*s+y,k:].numpy() for x in A for y in B_],0).astype(float)
    def tmin(y,z):
        u=(y*y+z*z-56*56)/(2*y*z); return 2000. if u<=-1 else np.arccos(min(1,u))/np.pi*1024
    def one(p,q,lp=0,jp=0,lq=0,jq=0):
        hp,hq=(X[p+1]-X[p])/2**lp,(X[q+1]-X[q])/2**lq; Y1,Z1=X[p]+(jp+1)*hp,X[q]+(jq+1)*hq
        if Y1+Z1<=56 or X[q]+jq*hq>=Y1: return -99,0,0
        k=min(1023,int(tmin(Y1,Z1)-1e-6)); a0,a1=ends(p,lp,jp); b0,b1=ends(q,lq,jq); T0_,T1_=table(p)[:,k:],table(p+1)[:,k:]; z=raise_(p,q,lp,jp,lq,jq,k); best=-99
        ep=E(p,lp,jp) if lp else EE[p]; eq=E(q,lq,jq) if lq else EE[q]; g=min(t3+B,t1+2*B,ep+B,eq+B)
        for e,x in ((0,a0),(1,a1)):
            f=(jp+e)/2**lp
            for e_,w in ((0,b0),(1,b1)):
                h=(jq+e_)/2**lq; v=(1-f)*((1-h)*T0_[q]+h*T0_[q+1])+f*((1-h)*T1_[q]+h*T1_[q+1]); v=np.maximum(v[:-1],v[1:])+z; n=v.argmax(); v=v[n]+x+w+(1-f)*P56[p]+f*P56[p+1]+(1-h)*P56[q]+h*P56[q+1]
                if v>best: best=v; k_=k+n
        return best+C+dfar+g,g,k_
    allv=[]; nsplit=0; lim=float(os.environ.get('SPLIT','-.3'))
    for p in range(y0,m-1):
        for q in range(p+1):
            if X[p+1]+X[q+1]<=56: continue
            st=[(0,0,0,0)]
            while st:
                s=st.pop(); v,g,k=one(p,q,*s)
                if v>lim and s[0]<DEP: st+=[(s[0]+1,2*s[1]+x,s[2]+1,2*s[3]+y) for x in (0,1) for y in (0,1)]; nsplit+=1; continue
                if v>-90: h,h_=(X[p+1]-X[p])/2**s[0],(X[q+1]-X[q])/2**s[2]; allv.append((v,X[p]+s[1]*h,X[p]+(s[1]+1)*h,X[q]+s[3]*h_,X[q]+(s[3]+1)*h_,g,k,s[0]))
    allv.sort(reverse=True); print('one far side: %.4f (%d boxes, %d halved; a box above %.2f is halved up to %d times); worst (value, y0 y1, z0 z1, constant used, angle cell of the maximum, depth): %.0f s'%(allv[0][0],len(allv),nsplit,lim,DEP,time.time()-T0))
    seen={}; [seen.setdefault((np.searchsorted(X,v[1]+1e-9),np.searchsorted(X,v[3]+1e-12)),v) for v in allv]
    for v in list(seen.values())[:8]: print('   %.4f  %.4f %.4f  %.4f %.4f  %.3f %d %d'%v)
    for lo,hi in ((0,.2),(.2,1.42),(1.42,2.1),(2.1,4),(4,28),(28,56)): s=[v for v in allv if lo<=v[3]<hi]; print('   z in %5.2f..%5.2f: %.4f at y %.4f z %.4f'%(lo,hi,s[0][0],s[0][1],s[0][3])) if s else 0
    print('LARGEST: one %.4f two %.4f three %.4f -> %s'%(allv[0][0],best[0][0],three,'all good' if max(allv[0][0],best[0][0],three)<0 else 'NOT good'))
    if hard:
        V=np.array([v for v in allv if v[0]>allv[0][0]-1.5][:200000]); y,z=V[:,2],V[:,4]; x=np.sqrt(y*y+z*z-2*y*z*np.cos((V[:,6]+.5)*np.pi/1024)).clip(56,y+z); b=np.array(best); np.savez(hard,y=y,z=z,x=x,v=V[:,0],z2=b[:,1],v2=b[:,0])
