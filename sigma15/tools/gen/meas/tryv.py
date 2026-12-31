# tryv.py "SET key=val .." ... : planned hours of a set family (with hot variants) with other settings (12 GB, 24 h)
import sys; A=sys.argv[1:]; exec(open('/tmp/sigma15-native/gen/lim.py').read().split("if __name__")[0])
def fam(nm,ov):
    o=R['par'].__globals__['OV']; sv=o.get(nm); 
    if ov is not None: o[nm]={**(sv or {}),**ov}
    B={}
    for c in range(N):
        for e in range(-1,c+1):
            if R['cls'](Y[c],Y[max(e,0)] if e>=0 else 0.)!=nm[:-1]: continue
            k=R['choose'](Y[c],Y[max(e,0)] if e>=0 else 0.,int(lev[c,max(e,0)]),c,e)
            if k[0].rstrip('xyz')==nm: B.setdefault(k,[]).append((c,e))
    h=0; st=0
    for k,L in B.items(): h+=min(sum(x['hours'] for x in q.bands(k,L,i,24,12)) for i in 'yx'); X,Z,m=q.sides(k,L); st+=R['hours'](k[0],[],[],m)
    if ov is not None:
        if sv is None: o.pop(nm)
        else: o[nm]=sv
    return h,st
for a in A:
    n,*w=a.split(); ov={x.split('=')[0]:float(x.split('=')[1]) if '.' in x else int(x.split('=')[1]) for x in w}; h=fam(n,ov or None); print('%-40s %6.1f h (products %.1f)'%(a,*h),flush=True)
