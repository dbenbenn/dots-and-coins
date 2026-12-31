"""ev5.py TAG ... : ev4 with the pairs split: t = a cell touches (or lies within a width of) a lattice distance 2 sqrt(a^2+ab+b^2), n = none does"""
import sys,re; src=open('/tmp/sigma15-native/gen/ev4.py').read()
TG=sorted({2*(a*a+a*b+b*b)**.5 for a in range(30) for b in range(a+1) if a}|{2.})
TOUCH=lambda s:any(X[0]-.6*(X[1]-X[0])<=t<=X[1]+.6*(X[1]-X[0]) for X in (s['X'],s['Y']) for t in TG)
src=src.replace("A[s['key']].append(r)","A[s['key']+('t' if TOUCH(s) else 'n')].append(r)").replace("'%s %2d |","'%-5s %2d |"); exec(src)
