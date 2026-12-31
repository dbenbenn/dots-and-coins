"""go3.py TAG STATE item ... : item = r,s[,x][;K:kx:ky:dm:tol[:ylist]] : the pair of T cells that contain r, s (s = 0: strip, Y cells between the ends ylist of 256, default 1-256), setting of rule.py at the level of STATE/lev.npy; writes sample TAG.pkl and jobs; run: run2.sh Si1 TAG, pt.py TAG TAG"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen','lean/native/store']; from cmpb import *; import rule
tag,st=sys.argv[1:3]; NS=np.load(st+'/NS.npy'); lev=np.load(st+'/lev.npy'); S=[]; J=[]; ext=os.environ.get('EXT','f64n')
for q in sys.argv[3:]:
    a,_,o=q.partition(';'); r,s=map(float,a.split(',')[:2]); i=int(np.searchsorted(NS,r,side='right')-1); j=int(np.searchsorted(NS,s,side='right')-1) if s>=NS[0] else -1; l=int(lev[i,max(j,0)]); nm,hx,hy=rule.choose(NS[i],NS[j] if j>=0 else 0.,l,i,j)
    l=rule.INFO[nm][1]; e=rule.SETS[nm]; o=o.split(':') if o else []; kx,dm,tol=[int(x) for x in e['oX'][1:-1].split(', ')]; ky=int(e['oY'][1:-1].split(', ')[0]); K=e['K']; Yl=['1-256']
    if len(o)>=5: K,kx,ky,dm,tol=map(int,o[:5])
    if len(o)>5: Yl=o[5].split(',')
    m=int(np.ceil((NS[i+1]-NS[i])/hx-1e-9)); X=(NS[i],NS[i]+(NS[i+1]-NS[i])/m)
    if j>=0: m=int(np.ceil((NS[j+1]-NS[j])/hy-1e-9)); Ys=[(NS[j],NS[j]+(NS[j+1]-NS[j])/m)]
    else: Ys=[tuple(int(v)*NS[0]/256 for v in y.split('-')) for y in Yl]
    for Y in Ys:
        S.append(dict(c=rule.INFO[nm][0],i=i,j=j,l=l,st=nm,X=X,Y=Y,U=np.zeros((2,2,1025)),V=np.zeros((2,1024)),cap=(1,1))); u=rule.LAD[rule.INFO[nm][0]][l]; g=rule.GRIDS['G%d_%d'%(u[2],u[3])]; b=G_+'B%d_%d_%d_%d%s.txt'%(*g[:4],ext if g[0]<128 else ext+'3e-7')
        J.append(' '.join(map(str,[len(S)-1,b,b,int(u[6]=='A'),e['k'],K,e['U'],e['ku'],*rc(X),*rc(Y),0,kx,dm,tol,ky]))); print(len(S)-1,nm,'X %.6g %.6g Y %.6g %.6g'%(*X,*Y),'k %d %d dm %d tol %d'%(kx,ky,dm,tol))
pickle.dump(S,open(G_+tag+'.pkl','wb'))
for p in range(4): open(G_+f'{tag}.{p}','w').write('\n'.join(J[p::4]))
