"""redo.py DIR CLASS LEVEL : all pairs of T cells of the class to LEVEL, computed anew (after a change of the ladder)"""
import sys; sys.path[:0]=['box/tab']; from state import *; D,c,l=sys.argv[1],sys.argv[2],int(sys.argv[3]); s=State(D); L=s.lev.copy(); m=s.cl==c; L[m]=l; s.lev[m]=-1; s.apply(L)
