#!/usr/bin/env python3
"""zcells.py [OP ...] : writes data/zcells.json, the z cells used by the pairs and the scans; data/allow.json (the cells of the certificate) is not touched.
  OP  merge:K:lo:hi    the cells inside [lo, hi] become one          move:K:z:w   the node z goes to w (between its neighbors)        none   the cells of allow.json
      split:K:z        a new node at z
The value of a cell is the smallest one of the cells of allow.json that it meets (in more than a point). Every call starts from allow.json: give all operations at once. The covering is proved in the join (BesU, FarBounds.cover)."""
import sys,json,os
H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); A=json.load(open(H+'/data/allow.json')); q=lambda z:round(z*2**28); ex=lambda s:float(eval(s,{'__builtins__':{}}))
def near(N,z):
    n=min(N,key=lambda x:abs(x-z)); assert abs(n-z)<1e-6,'no node at %r, nearest %r'%(z,n); return n
def make(ops):
    out={}
    for K in 'EJ':
        al=sorted(A[K]); iv=[(l,h) for l,h,_ in al]; N=lambda:sorted({z for c in iv for z in c})
        for o in ops:
            p=o.split(':')
            if p[0]=='none' or p[1]!=K: continue
            if p[0]=='merge':
                l,h=near(N(),ex(p[2])),near(N(),ex(p[3])); m=[c for c in iv if l<=c[0] and c[1]<=h]; assert m and q(m[0][0])==q(l) and q(m[-1][1])==q(h) and all(q(a[1])==q(b[0]) for a,b in zip(m,m[1:])),'not a run of cells: '+o
                iv=sorted([c for c in iv if c not in m]+[(l,h)])
            elif p[0]=='move':
                z,w=near(N(),ex(p[2])),ex(p[3]); L=[c for c in iv if q(c[1])==q(z)]; R=[c for c in iv if q(c[0])==q(z)]; assert len(L)==len(R)==1 and L[0][0]<w<R[0][1],'the node is not inside a run or w is outside: '+o
                iv=sorted([c for c in iv if c not in L+R]+[(L[0][0],w),(w,R[0][1])])
            elif p[0]=='split':
                z=ex(p[2]); c=[c for c in iv if c[0]<z<c[1]]; assert len(c)==1; iv=sorted([d for d in iv if d!=c[0]]+[(c[0][0],z),(z,c[0][1])])
            else: raise SystemExit('unknown: '+o)
        out[K]=[[l,h,min(t for a,b,t in al if min(q(b),q(h))>max(q(a),q(l)))] for l,h in iv]
    return out
if __name__=='__main__':
    o=make(sys.argv[1:]); json.dump(dict({k:v for k,v in A.items() if k not in 'EJ'},**o,ops=sys.argv[1:]),open(H+'/data/zcells.json','w'),indent=0)
    for K in 'EJ':
        a={(q(l),q(h)) for l,h,_ in A[K]}; print(K,len(A[K]),'cells in allow.json,',len(o[K]),'in use; new:',*['[%.7f, %.7f] %.4f'%(l,h,t) for l,h,t in o[K] if (q(l),q(h)) not in a])
