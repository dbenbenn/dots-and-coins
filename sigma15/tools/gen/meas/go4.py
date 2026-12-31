"""go4.py TAG CLASS[,CLASS] N [SEED] : sample of pairs of C cells for every level of the classes, against T of g3 (= KEEP-T without the expected losses). Cells = those of store/mkpair.py: every part of a T cell cut into equal cells, settings of rule.py.
Kinds of pairs: smallest s, smallest r, largest r, nearest to r = s, hot (ranges HOT and the cells just below 2) x 2, hard triangles of the certificate g4/w3 x 2, random up to N
env OV="FX=2 PX=.5 FY= PY= DM= TOL= K=" changes the settings (F, P: factors of width and parts), KEYS=DE2,CA2 only these sets"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen','lean/native/store']; from cmpb import *; import rule,collections
tag,cl,N=sys.argv[1],sys.argv[2].split(','),int(sys.argv[3]); rg=np.random.default_rng(int(sys.argv[4]) if len(sys.argv)>4 else 7); ext='f64n'
NS=np.load('box/tab/g4/NS.npy'); lev=np.load('box/tab/g3/lev.npy'); C=np.load(G_+'hard.npz')['C']; g=Grid(NS); P=collections.defaultdict(list); S=[]; J=[]
hot=np.array([any(min(b,y)-max(a,x)>1e-9 for x,y in HOT+[(1.9994,2)]) for a,b in zip(NS[:-1],NS[1:])])
H=collections.defaultdict(list)
for a,b in ((0,1),(0,2),(1,2)):
    r,s=np.maximum(C[:,a],C[:,b]),np.minimum(C[:,a],C[:,b]); i=np.clip(np.searchsorted(NS,r,'right')-1,0,547); j=np.clip(np.searchsorted(NS,s,'right')-1,0,547)
    for x in zip(i,j,r,s): H[x[0],x[1]].append(x[2:])
for i in range(548):
    for j in range(i+1):
        c=cls(NS[i],NS[j])
        if c in cl: P[c+str(lev[i,j])].append((i,j))
IX=np.fromfile(G_+'plan/ix.bin',np.uint32); sp=lambda i,j:int(IX[i*(i+1)//2+j]&255)
def cell(i,w,x,m,s=1):          # production cell of the T cell i (a part of 1/s, cut into equal cells of width at most w): contains x, or random
    e=np.linspace(NS[i],NS[i+1],s*max(1,int(np.ceil((NS[i+1]-NS[i])/s/w-1e-6)))+1); k=int(np.clip(np.searchsorted(e,x,'right')-1,0,len(e)-2)) if x is not None else int(rg.integers(len(e)-1))
    if m=='hot':
        q=[u for u in range(len(e)-1) if any(min(e[u+1],y)-max(e[u],z)>1e-9 for z,y in HOT+[(1.9994,2)])]; k=int(rg.choice(q)) if q else k
    return e[k],e[k+1]
a_,b_=map(int,os.environ.get('DIAG','0-0').split('-'))
def DG(key):          # near the diagonal: the same cell twice; two cells of one T cell; the touching cells of neighbors; T cells a_ .. b_-1
    q=[]
    for i in range(a_,b_):
        if (i,i) in P[key]: x=float(rg.uniform(NS[i],NS[i+1])); q+=[('same',(i,i),(x,x)),('near',(i,i),(x,float(rg.uniform(NS[i],NS[i+1]))))]
        if i and (i,i-1) in P[key]: q+=[('touch',(i,i-1),(NS[i]+1e-9,NS[i]-1e-9))]
    return q
for key in sorted(P):
    if key not in os.environ.get('KEYS',key).split(','): continue
    v=np.array(P[key]); pick=[]; r_=lambda q:tuple(q[int(rg.integers(len(q)))]); R,Q=NS[v[:,0]],NS[v[:,1]]
    pick+=[('min s',r_(v[Q==Q.min()]),None),('min r',r_(v[R==R.min()]),None),('max r',r_(v[R==R.max()]),None),('r=s',r_(v[(R-Q)<=(R-Q).min()+.02*R]),None)]
    q=v[hot[v[:,0]]|hot[v[:,1]]]; pick+=[('hot',r_(q),None) for _ in range(2) if len(q)]
    q=[tuple(x) for x in v if tuple(x) in H]; w=np.array([len(H[x]) for x in q],float)
    if q: pick+=[('cert',q[k],H[q[k]][int(rg.integers(len(H[q[k]])))]) for k in rg.choice(len(q),min(2,len(q)),replace=False,p=w/w.sum())]
    pick+=[('rand',r_(v),None) for _ in range(max(0,N-len(pick)))]
    if 'DIAG' in os.environ: pick=DG(key)
    for m,(i,j),x in pick:
        i,j=int(i),int(j); l=int(lev[i,j]); nm,hx,hy=rule.choose(NS[i],NS[j],l,i,j); hx,hy=[float(h)*h0(NS[k]) if isinstance(h,str) else h for h,k in ((hx,i),(hy,j))]; e=rule.SETS[nm]; kx,dm,tol=[int(z) for z in e['oX'][1:-1].split(', ')]; ky=int(e['oY'][1:-1].split(', ')[0]); OV=dict(v.split('=') for v in os.environ.get('OV','').split()); O=lambda n,v:float(OV.get(n,v)); hx*=O('FX',1); hy*=O('FY',1); kx,ky=max(1,int(kx*O('PX',1))),max(1,int(ky*O('PY',1))); dm,tol=int(O('DM',dm)),int(O('TOL',tol)); KK=int(O('K',e['K'])); X,Y=cell(i,hx,x and x[0],m,sp(i,j)),cell(j,hy,x and x[1],m,sp(i,j))
        S.append(dict(key=key,kind=m,c=key[:2],i=i,j=j,l=l,X=X,Y=Y)); gr=rule.GRIDS['G'+e['grid'][1:]]; b=G_+'B%d_%d_%d_%d%s.txt'%(*gr[:4],ext if gr[0]<128 else ext+'3e-7'); J.append(' '.join(map(str,[len(S)-1,b,b,int(e['kn']=='NS'),e['k'],KK,e['U'],e['ku'],*rc(X),*rc(Y),0,kx,dm,tol,ky])))
pickle.dump(S,open(G_+tag+'.pkl','wb')); print(tag,len(S),'pairs')
NP=int(os.environ.get("NP","4"))
for p in range(4): open(G_+f"{tag}.{p}","w").write("\n".join(J[p::NP]) if p<NP else "")
