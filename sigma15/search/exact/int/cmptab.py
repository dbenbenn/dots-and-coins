"""cmptab.py PAIR SET CELLX CELLY far|all : the tables of a pair file against the floating-point main part of ../pair.py (unit 1e4 / area): smallest (must be > 0) and mean difference, and the bound of pair.py for the same cells"""
import sys,pickle; sys.path[:0]=['exact','exact/int']; import numpy as np, pair as P
m,s,x,y,k=sys.argv[1:6]; T=pickle.load(open(f'/tmp/{m}.pkl','rb'))[x,y]; q=pickle.load(open(f'/tmp/{s}.pkl','rb')); A,B=[pickle.load(open(f'/tmp/{c}.pkl','rb')) for c in (x,y)]; n=q['n']; U=1<<28
f=lambda C:((C['rc']-C['rho'])/U,(C['rc']+C['rho'])/U); u=1e4*6*q['ku']/(2**40*(1<<20))/(2**8*n*2**24)
t=np.array([[(v>>(64*i))%(1<<64)-(1<<60) for i in range(n)] for v in T],float)*u
M,L=P.bound(f(A),f(B),q['nu'],n,far=k=='far',ns=q['ns']); M=M.numpy().reshape(4,n); l=sum(L.values()).numpy()
print('table - main part: min %.3f mean %.3f max %.3f'%((t-M).min(),(t-M).mean(),(t-M).max()),'| pair.py: mean %.3f max %.3f'%(l.mean(),l.max()),{a:round(float(v.mean()),3) for a,v in L.items()},'| range of the main part',M.min().round(2),M.max().round(2),'| not listed %.4f'%(q['o1']*u))
