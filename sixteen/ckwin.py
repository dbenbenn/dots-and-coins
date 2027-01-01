"""ckwin.py FILE: values of the best window under finer sampling (selection from few samples is biased upward); window chosen on one half of the samples, value from the fine run"""
import sys,os; f=sys.argv[1]; sys.argv=['x','q','16','0','w']
import rotlp as r; from base import *; import run
r.NC=12; r.kind='w'; d=np.load(f); X=d['X'][np.argsort(d['G'])[:16]]; B=run.basis('q',16); q=np.linalg.lstsq(B,d['tab'].T,rcond=None)[0].T; cc=const(16)
for S in (8192,32768,131072): os.environ['FS']=str(S); e=cc+np.einsum('mcld,ld->mc',r.chist(X,B),q); print(S,e.max(1).round())
