"""go6.py TAG SET N var [var ..] : N random pairs of the set (as go5.py rand, production cells), each with every variant; var = NAME=fx:fy:kx:ky:k:K[:nu_ns_sr_uh[:F|A[:tol[:ku]]]]; '-' = as in rule.py; fx, fy step factors ('.5t' graded). Then run2.sh Si1 TAG and ev6.py TAG"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen','lean/native/store']; from cmpb import *; import rule,mkpair as P,collections
P.TANG[:]=rule.TANG; NS=np.load('box/tab/g5/NS.npy'); lev=np.load('box/tab/g3/lev.npy'); IX=np.fromfile(G_+'plan/ix.bin',np.uint32); sp=lambda i,j:int(IX[i*(i+1)//2+j]&255); rg=np.random.default_rng(int(os.environ.get('SEED','11'))); S=[]; J=[]; tag,nm,N=sys.argv[1:4]
L=[(i,j) for i in range(548) for j in range(i+1) if rule.choose(NS[i],NS[j],int(lev[i,j]),i,j)[0]==nm]
A_,B_=map(float,os.environ.get('SR','0:99').split(':')); L=[(i,j) for i,j in L if A_<=NS[j]<B_]; RA,RB=map(float,os.environ.get('RR','0:99').split(':')); L=[(i,j) for i,j in L if RA<=NS[i]<RB]          # SR=a:b only pairs with s in [a, b)
def side(c,a,s,h): w=(NS[c+1]-NS[c])/s; lo=NS[c]+a*w; return [lo+w*x/256 for x in P.ends(w,h,lo)]
for t in rg.choice(len(L),min(len(L),int(N)),replace=False):
    i,j=L[t]; m=sp(i,j); a=int(rg.integers(m)); b=int(rg.integers(a+1 if i==j else m)); u,v=rg.random(2)
    for z in sys.argv[4:]:
        n,_,o=z.partition('='); o=(o.split(':')+['-']*10)[:10] if o else ['-']*10; e=rule.SETS[nm]; _,hx,hy=rule.choose(NS[i],NS[j],int(lev[i,j]),i,j); q=lambda x,d:d if x=='-' else x; op=lambda k:[int(z) for z in e[k][1:-1].split(', ')]; kx,dx,tx=op('oX'); ky,dy,ty=op('oY'); gr=rule.GRIDS['G'+e['grid'][1:]]
        X,Y=side(i,a,m,q(o[0],hx)),side(j,b,m,q(o[1],hy)); X,Y=[(lambda k:(X[k],X[k+1]))(min(len(X)-2,int(np.searchsorted(X,X[0]+w*(X[-1]-X[0]),'right')-1))) for X,w in ((X,u),(Y,v))]
        A=q(o[7],'A' if e['kn']=='NS' else 'F')=='A'; k=int(q(o[4],e['k'])); b_=G_+'B%sf64n%s.txt'%(q(o[6],'%d_%d_%d_%d'%tuple(gr[:4])),'3e-7' if o[6]=='-' and gr[0]==128 else ''); tl=int(q(o[8],0)); U=e['U'] if e['kn']=='NS' and A or k==e['k'] and not A else (1024 if k>=11 or nm[:2]=='A0' else 2048); ku=(e['ku'] if e['kn']=='NS' else 1474405423) if A else 356137868; ku=int(q(o[9],ku))
        S.append(dict(key=nm+' '+n,kind='rand',c=nm[:2],i=i,j=j,l=int(lev[i,j]),X=X,Y=Y)); J.append(' '.join(map(str,[len(S)-1,b_,b_,int(A),k,int(q(o[5],e['K'])),U,ku,*rc(X),*rc(Y),0,int(q(o[2],kx)),dx,tl or tx,int(q(o[3],ky)),dy,tl or ty])))
pickle.dump(S,open(G_+tag+'.pkl','wb')); print(len(S),'jobs'); NP=int(os.environ.get('NP','4'))
for p in range(4): open(G_+f'{tag}.{p}','w').write('\n'.join(J[p::NP]) if p<NP else '')
