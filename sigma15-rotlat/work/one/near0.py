from ridge import *
zB=z['B']/float(z['U']); coB=np.where(P.sel,zB[P.id]*P.mult(m,n),0)
def PB(x,y): return np.cos(np.pi*x*np.arange(P.M))@coB@np.cos(np.pi*y*np.arange(P.K))
for r in (1e-5,1e-4,1e-3,3e-3,.01,.02,.04,.08):
    print(r,end=' ')
    for k in (0,.1,.2,.33): b=brute(r,r*k,200000); print('F %.3f P %.3f B %.4f PB %.4f'%(b[0],Pv(r,r*k),b[1],PB(r,r*k)),end=' | ')
    print()
