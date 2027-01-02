"""slacke.py CERT.pt : the largest E(z) for which one far side stays below -.1 (t1, t3, B of farcheck.py fixed), on cells of z near 1.46 and 2 -> /tmp/rl15/slacke.npz"""
import sys,os,io,contextlib; sys.argv=['rotlat/triangles/farcheck.py',sys.argv[1]]; os.environ.update(WIN2='[(1.4,1.55),(1.98,2.03)]',SPLIT='-.6')
with contextlib.redirect_stdout(io.StringIO()): exec(open('rotlat/triangles/farcheck.py').read().replace('__file__',"'rotlat/triangles/farcheck.py'").replace("    allv.sort(reverse=True)","    raise SystemExit\n    allv.sort(reverse=True)").replace("raise SystemExit","pass",1).split("    seen={}")[0])
v=np.array(allv); v=v[(v[:,3]>1.3)&(v[:,3]<2.1)]; E_=v[:,5]-v[:,0]-.1-B; triv=min(t3,t1+B); _t=np.load('rotlat/data/t02.npz'); lim=lambda q:6.91+np.interp(q,_t['z'],_t['o'][:,0]+_t['o'][:,1])
ed=np.unique(v[:,3:5].round(9)); J=np.array([E_[(v[:,3]<b-1e-10)&(v[:,4]>a+1e-10)].min() if ((v[:,3]<b-1e-10)&(v[:,4]>a+1e-10)).any() else 99 for a,b in zip(ed,ed[1:])]); np.savez('/tmp/rl15/slacke.npz',z0=ed[:-1],z1=ed[1:],E=J)
for a,b,j in zip(ed,ed[1:],J):
    if j<triv: print('%.7f %.7f E %.2f = limit + %.2f'%(a,b,j,j-max(lim(a),lim(b))))
print('without E: %.2f'%triv)
