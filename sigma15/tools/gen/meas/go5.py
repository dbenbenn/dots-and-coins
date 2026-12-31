"""go5.py TAG r,s ... | TAG rand KEYS N : production cells exactly as in the plan (rule.choose, mkpair.ends, options of the set, parts of the store plan/ix.bin). r,s: the cell that contains r and ALL cells of the side that contains s; rand: N random T cell pairs of each set in KEYS (comma, '' = all), random part and cell. For ev6.py, cols.py. env NP = processes"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen','lean/native/store']; from cmpb import *; import rule,mkpair as P,collections
P.TANG[:]=rule.TANG; NS=np.load('box/tab/g5/NS.npy'); lev=np.load('box/tab/g3/lev.npy'); IX=np.fromfile(G_+'plan/ix.bin',np.uint32); sp=lambda i,j:int(IX[i*(i+1)//2+j]&255); OV=dict((x.split(':')[0],x.split(':')[1:]) for x in os.environ.get('W','').split(',') if x); rg=np.random.default_rng(int(os.environ.get('SEED','11'))); S=[]; J=[]
def side(c,a,s,h): w=(NS[c+1]-NS[c])/s; lo=NS[c]+a*w; return [lo+w*x/256 for x in P.ends(w,h,lo)]
def add(i,j,X,Y,nm,kind):
    e=dict(rule.SETS[nm]); w=OV.get(nm); w and e.update(oX=w[2].replace('/',', ').join('⟨⟩'),oY=w[3].replace('/',', ').join('⟨⟩'),k=int(w[4]),K=int(w[5])); o=lambda k:[int(z) for z in e[k][1:-1].split(', ')]; gr=rule.GRIDS['G'+e['grid'][1:]]; b=G_+'B%d_%d_%d_%d%s.txt'%(*gr[:4],'f64n' if gr[0]<128 else 'f64n3e-7'); kx,dx,tx=o('oX'); ky,dy,ty=o('oY')
    S.append(dict(key=nm,kind=kind,c=nm[:2],i=i,j=j,l=int(lev[i,j]),X=X,Y=Y)); J.append(' '.join(map(str,[len(S)-1,b,b,int(e['kn']=='NS'),e['k'],e['K'],e['U'],e['ku'],*rc(X),*rc(Y),0,kx,dx,tx,ky,dy,ty])))
if sys.argv[2]!='rand':
    for q in sys.argv[2:]:
        r,s=map(float,q.split(',')); i,j=[int(np.searchsorted(NS,v+1e-7,'right')-1) for v in (r,s)]; nm,hx,hy=rule.choose(NS[i],NS[j],int(lev[i,j]),i,j); m=sp(i,j); a,b=[int(min(m-1,np.floor((v+1e-7-NS[k])/(NS[k+1]-NS[k])*m))) for v,k in ((r,i),(s,j))]; X,Y=side(i,a,m,hx),side(j,b,m,hy); k=int(np.clip(np.searchsorted(X,r+1e-7,'right')-1,0,len(X)-2)); print(q,nm,'m',m,'cells',len(X)-1,len(Y)-1)
        for u in range(len(Y)-1): add(i,j,(X[k],X[k+1]),(Y[u],Y[u+1]),nm,'gate')
else:
    D=collections.defaultdict(list)
    for i in range(548):
        for j in range(i+1): D[rule.choose(NS[i],NS[j],int(lev[i,j]),i,j)[0]].append((i,j))
    for nm in sorted(D):
        if sys.argv[3] and nm not in sys.argv[3].split(','): continue
        for t in rg.choice(len(D[nm]),min(len(D[nm]),int(sys.argv[4])),replace=False):
            i,j=D[nm][t]; _,hx,hy=rule.choose(NS[i],NS[j],int(lev[i,j]),i,j); hx,hy=OV[nm][:2] if nm in OV else (hx,hy); m=sp(i,j); a=int(rg.integers(m)); b=int(rg.integers(a+1 if i==j else m)); X,Y=side(i,a,m,hx),side(j,b,m,hy); k,u=int(rg.integers(len(X)-1)),int(rg.integers(len(Y)-1)); add(i,j,(X[k],X[k+1]),(Y[u],Y[u+1]),nm,'rand')
pickle.dump(S,open(G_+sys.argv[1]+'.pkl','wb')); print(len(S),'jobs'); NP=int(os.environ.get('NP','4'))
for p in range(4): open(G_+f'{sys.argv[1]}.{p}','w').write('\n'.join(J[p::NP]) if p<NP else '')
