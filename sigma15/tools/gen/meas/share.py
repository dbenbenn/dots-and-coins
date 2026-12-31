# share.py : what one file per GRID (sets with the same bins, angles, tiles; options and widths belong to the side) would save
exec(open('/tmp/sigma15-native/gen/lim.py').read().split("if __name__")[0]); import collections
H=R['hours']; GR=collections.defaultdict(list); NG=collections.defaultdict(list)
for k,L in B.items(): z=R['SETS'][k[0]]; GR[z['grid'],z['k'],z['K'],z['U'],z['form']].append((k,L)); NG[k].append((k,L))
def use(n,i):          # hours per product for the transforms of the kept cells: .8 s per cell and chunk for 533 jobs and 1024 angles; a chunk of the streamed side has at most 4 GB, 16 to 64 cells
    f=R['INFO'][n]; u=R['LAD'][f[0]][f[1]]; w=R['jobs'](u[2],u[3],u[6])*u[1]; ch=min(64,max(8,4*2**30/(w*16*(7 if i else 9)))); return .8*w/533/1024/ch/3600
def one(k,z,o): return H(k[0],[(Y[z[0]] if z[0]>=0 else 0.,o)],[],0),H(k[0],[],[(Y[z[0]] if z[0]>=0 else 0.,o)],0)
def total(M,i,lim,MAXH,f):          # i = 1: s side kept
    kept={}; S=collections.defaultdict(dict); PR=collections.defaultdict(float)
    for k,L in M:
        z=R['SETS'][k[0]]; o=(str(k[1]),z['oX']),(str(k[2]),z['oY']); u=ke(k[0],'y' if i else 'x')*f; pq=H(k[0],[],[],1e6)/1e6+use(k[0],i)
        for c in L:
            s=q.sp(*c); w=[s if x>=0 else 1 for x in c]; n=[q.nc(c[j],w[j],k[1+j]) for j in (0,1)]
            for a in range(w[0]):
                for b in range(min(w[1],a+1) if c[0]==c[1]>=0 else w[1]):
                    d=(c[0],w[0],a,o[0]),(c[1],w[1],b,o[1]); m=n[0][a],n[1][b]; K=d[i]; V=d[1-i]
                    if K not in kept: kept[K]=(one(k,K,m[i])[i],m[i]*u)
                    if V not in S[K]: S[K][V]=TM.setdefault((V,m[1-i],1-i),None) or one(k,V,m[1-i])[1-i]; TM[V,m[1-i],1-i]=S[K][V]
                    PR[K]+=m[0]*m[1]*pq
    T=0; F=0; cur=[]; a=0; hc=0
    def put():
        nonlocal T,F
        hk=sum(kept[K][0] for K in cur); st={}; [st.update(S[K]) for K in cur]; hs=sum(st.values())+sum(PR[K] for K in cur); n=max(1,int(np.ceil(hs/max(MAXH-hk,1)))); T+=hs+n*hk; F+=n
    for K in sorted(kept,key=str if 0 else lambda K:(K[0],str(K[1:]))):
        if cur and (a+kept[K][1]>lim or hc+kept[K][0]>MAXH/3): put(); cur=[]; a=0; hc=0
        cur.append(K); a+=kept[K][1]; hc+=kept[K][0]
    put(); return T,F
TM={}
W=[g for g in GR.items()]
if __name__=='__main__':
    for f,g,h in ((.155,12,24),(.155,25,24)):
        a={k:min(total(M,i,g,h,f) for i in (0,1)) for k,M in NG.items()}; print('one file per set, %g GB, %g h: %.0f h, %d files'%(g,h,sum(x[0] for x in a.values()),sum(x[1] for x in a.values())),flush=True); T={}
        for k,x in a.items(): T[k[0]]=T.get(k[0],0)+x[0]
        print({x:round(y,1) for x,y in sorted(T.items(),key=lambda x:-x[1])[:24]})
        s=0
        for G_,M in GR.items():
            if len(M)<2: s+=a[M[0][0]][0]; continue
            r=min(total(M,i,g,h,f) for i in (0,1)); e=sum(a[k][0] for k,_ in M); s+=min(r[0],e); print('   grid',G_[:3],sorted({k[0] for k,_ in M}),'%.1f h separately, %.1f h together (%d files)'%(e,*r),flush=True)
        print('together where it helps: %.0f h'%s)
        if g==12:          # pairs of sets
            D=[]
            for G_,M in GR.items():
                for x in range(len(M)):
                    for y in range(x):
                        if a[M[x][0]][0]+a[M[y][0]][0]<1.5: continue
                        r=min(total([M[x],M[y]],i,g,h,f)[0] for i in (0,1)); D.append((a[M[x][0]][0]+a[M[y][0]][0]-r,M[x][0],M[y][0]))
            for d in sorted(D,key=lambda d:-d[0])[:16]: print('   pair saves %.1f h'%d[0],d[1],d[2])
