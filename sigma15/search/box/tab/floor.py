"""floor.py DIR "CLASS LEVEL, CLASS LEVEL, ..." : raises every pair of T cells of the class to at least LEVEL (state saved about every 4 minutes; run again to continue), then T.pt"""
import sys; sys.path[:0]=['box/tab']; from state import *; s=State(sys.argv[1]); L=s.lev.copy()
for w in sys.argv[2].split(','): c,l=w.split(); m=(s.cl==c)&(L<int(l)); print(c,l,np.tril(m).sum(),'pairs'); L[m]=int(l)
s.apply(L,None)
