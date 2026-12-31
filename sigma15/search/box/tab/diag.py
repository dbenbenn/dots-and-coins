"""diag.py far f na nu ns r : loss for partners at r and r + e (e = 0, .01, .03, .1, .3): largest over the angle, value at third side c = .002, .01, .03, .1, .3 (angle (c^2 - e^2)^.5 / r), mean over the angle"""
import sys,os,time; sys.path[:0]=['box/tab']; os.environ['CACHE']='/tmp/u/cache'; from gram import *
far=int(sys.argv[1]); f=float(sys.argv[2]); sh=tuple(map(int,sys.argv[3:6])); r=float(sys.argv[6]); E=[0,.01,.03,.1,.3]; t=time.time(); Z=Strings([cell(r+e,f*h0(r)) for e in E],*sh,far); o=[]
_,L=Z.bound([0],Z,range(5)); L=L[0].numpy(); na=sh[0]
for i,e in enumerate(E):
    c=[(x*x-e*e)**.5/r if x>=e else None for x in (.002,.01,.03,.1,.3)]; o.append('e %g: max %.1f [%s] mean %.2f'%(e,L[i].max(),' '.join('-' if a is None else '%.2f'%np.interp(a/2/np.pi*na,np.arange(na//2+1),L[i]) for a in c),L[i].mean()))
print('r %g f %g %s %.0fs |'%(r,f,sh,time.time()-t),' | '.join(o),flush=True)
