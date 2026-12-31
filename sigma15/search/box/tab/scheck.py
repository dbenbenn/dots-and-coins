"""scheck.py T.pt : Lean's runs of S (lean/native/one/runs.py, with its corrections) minus the one-side means of the side file, in units of S; the certificate allows SLOSS = .5"""
import sys; import numpy as np; sys.path.insert(0,'lean/native/one'); import runs
d=np.load(sys.argv[1]+'.side.npz'); g,s=d['g'],d['s']; X=[];E=[]
for q in runs.all_runs():
    a,b,v=q[:3]; x=(b+2*a*np.arange(len(v)))/2**25; X.append(x); E.append(v)
x=np.concatenate(X); v=np.concatenate(E); print('nodes',len(x),'values',v.min(),v.max(),'| side file',s.min(),s.max()); y=np.interp(x,g,s); print('linear fit lean ~ a s + b',np.polyfit(y[x<56],v[x<56],1)); np.savez('/tmp/s15_s.npz',x=x,v=v,y=y)
