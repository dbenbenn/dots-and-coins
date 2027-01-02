"""slack.py CERT.pt [CERT..] : the largest J(z) for which two far sides stay below -.1 (t1, t2, t3, B of farcheck.py fixed), as excess over the limit, on the cells of farcheck.py; the least over the certificates -> /tmp/rl15/slack.npz (z0, z1, J)"""
import sys; CE=sys.argv[1:]; RR_=[]
for ce in CE:
    sys.argv=['rotlat/triangles/farcheck.py',ce]; os_=__import__('os'); os_.environ['WIN']='[(.2,.6),(1.42,1.58),(1.985,2.035)]'
    import io,contextlib
    with contextlib.redirect_stdout(io.StringIO()): exec(open('rotlat/triangles/farcheck.py').read().replace('__file__',"'rotlat/triangles/farcheck.py'").replace("v>-.35 and l<DEP","l<3").split("    # one far")[0])
    b=np.array(best); b=b[(b[:,1]>.15)&(b[:,1]<4.2)]; b=b[b[:,1].argsort()]; RR_.append((b[:,1],b[:,2],b[:,3]-b[:,0]-.1))
a=RR_[0]; J=np.min([r[2] for r in RR_],0); _t=np.load('rotlat/data/t02.npz'); lim=lambda q:11.06+np.interp(q,_t['z'],2*(_t['o'][:,0]+_t['o'][:,1])+_t['o'][:,2]+_t['o'][:,3]); np.savez('/tmp/rl15/slack.npz',z0=a[0],z1=a[1],J=J); triv=min(2*t3+B,2*t2+2*B); print('without J: %.2f'%triv)
n=J<triv; ed=np.flatnonzero(np.diff(np.r_[0,n,0])); print('J needed on:',[(round(a[0][p],5),round(a[1][q-1],5)) for p,q in zip(ed[::2],ed[1::2])])
for lo,w,hi in ((.2,.01,.6),(1.43,.005,1.56),(1.985,.001,2.03),(1.9992,.0002,2.0022)):
    for q in np.arange(lo,hi,w):
        m=(a[1]>q+1e-7)&(a[0]<q+w-1e-7)
        if m.any() and J[m].min()<triv: print('%.4f J %.2f = limit + %.2f'%(q,J[m].min(),(J[m]-np.maximum(lim(a[0][m]),lim(a[1][m]))).min()))
