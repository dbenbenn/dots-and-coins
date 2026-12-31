# lim.py : hours of the full plan (rule.py) against the kept limit, factor of the kept bytes, hours per file; strings once in all sets together
import sys,json
S='/home/claude/claude/disk42-search/fifteen/lean/native/store'; sys.path.insert(0,S); sys.argv=['drive.py','none','/tmp/sigma15-native/gen/plan']; exec(compile(open(S+'/drive.py').read().replace('__file__',repr(S+'/drive.py')),'d','exec'))
R=runpy.run_path(S+'/rule.py'); q=Pl(R); Y=q.Y; N=len(Y)-1; lev=np.load('box/tab/g3/lev.npy'); P.TANG[:]=R['TANG']; B={}
for c in range(N):
    for e in range(-1,c+1): B.setdefault(R['choose'](Y[c],Y[max(e,0)] if e>=0 else 0.,int(lev[c,max(e,0)]),c,e),[]).append((c,e))
ke=R['kept']
if __name__=='__main__':
    U={}
    for k,L in B.items():
        X,Z,n=q.sides(k,L); z=R['SETS'][k[0]]
        for T,o,h in ((X,'oX',k[1]),(Z,'oY',k[2])):
            for a,m in T.items(): U[a,str(h),z['grid'],z['k'],z['K'],z[o]]=R['hours'](k[0],[(Y[a[0]] if a[0]>=0 else 0.,m)],[],0) if o=='oX' else R['hours'](k[0],[],[(Y[a[0]] if a[0]>=0 else 0.,m)],0)
    print('strings once, sides shared by all sets and both roles: %.0f h'%sum(U.values()))
    for f,g,H in ((1,7,12),(1,12,12),(1,12,24),(1,25,24),(.5,7,12),(.5,12,24),(.5,25,24),(1,1e9,1e9)):
        R['kept']=lambda n,s:ke(n,s)*f; T={}; n=0
        for k,L in B.items(): v=min((q.bands(k,L,i,H,g) for i in 'yx'),key=lambda V:sum(x['hours'] for x in V)); T[k[0]]=T.get(k[0],0)+sum(x['hours'] for x in v); n+=len(v)
        print('bytes x %g, kept %g GB, files up to %g h: %d files, %.0f h'%(f,g,H,n,sum(T.values())),{a:round(b) for a,b in sorted(T.items(),key=lambda x:-x[1])[:10]},flush=True)
