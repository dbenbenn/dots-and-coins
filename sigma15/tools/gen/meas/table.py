# table.py : every measured change alone: planned hours before and after (12 GB, 24 h files), loss before and after -> rows for cost-table.md
import re,glob
exec(open('/tmp/sigma15-native/gen/tryv.py').read().split("for a in A:")[0]); G='/tmp/sigma15-native/gen/'
M={}
for f in ['var_all.log','var2.log','e.log','var4.log']:
    if os.path.exists(G+f):
        for l in open(G+f):
            m=re.match(r'(\w+) (\S+)\s+(\d+) \| *(\S+) \| *(\S+) +(\S+) +(\S+) \|',l)
            if m: M.setdefault(m[1],{})[m[2]]=(int(m[3]),*map(float,m.groups()[4:]))
V={'K2':dict(K=2),'n11':dict(n=2048,K=4),'n11K2':dict(n=2048),'n11p2':dict(n=2048,K=4,kx=2,ky=2),'n10':dict(n=1024),'n9':dict(n=512),'n8':dict(n=256),'g32_2':dict(nu=32,ns=2),'g32_1':dict(nu=32,ns=1),'g16_2':dict(nu=16,ns=2),'g64_3':dict(nu=64,ns=3),'g64_12':dict(nu=64),'g64_6':dict(nu=64,ns=6),'g32_2n10':dict(ns=2,n=1024),'n8g64_3':dict(ns=3,n=256),'g16_2p4':dict(nu=16,kx=4),'g16_2K2':dict(nu=16,K=2),'p2':dict(kx=2,ky=2),'p1':dict(kx=1,ky=1),'p4':dict(kx=4),'p2y1':dict(kx=2,ky=1),'y5p2':dict(h=.5,kx=2,ky=2),'p2y1K2':dict(kx=2,ky=1,K=2),'y5p2K2':dict(h=.5,kx=2,ky=2,K=2),'g32_1p2':dict(ns=1,kx=2,ky=2),'g32_1K2':dict(ns=1,K=2),'y1':dict(ky=1),'n10y5p2':dict(n=1024,h=.5,kx=2,ky=2)}
R['par'].__globals__['OV'].clear(); r=[]
for s in M:
    if 'b' not in M[s]: continue
    b=M[s]['b']; h0,_=fam(s,None)
    print('| %s | today | %d | %.0f | | %.2f / %.2f / %.2f | | |'%(s,b[0],h0,*b[1:]),flush=True)
    for v,x in M[s].items():
        if v=='b' or v not in V: continue
        o=dict(V[v]); 
        if s in('CB2','CB2y') and v=='p2': o=dict(kx=2)
        h,_=fam(s,o); d=x[1]-b[1]; print('| | %s | %d | %.0f | %.0f | %.2f / %.2f / %.2f | %+.2f | %s |'%(v,x[0],h,h0-h,*x[1:],d,'%.1f'%((h0-h)/d/100) if d>.004 else '-'),flush=True)
