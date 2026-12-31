# wt.py BINS OUT [top] : mean dl, rs of the strings (a = 1) weighted by the areas of the bins
import sys
f=open(sys.argv[1]); nu,ns,_=map(int,f.readline().split()); V=list(map(int,f.readline().split())); T=sum(V[1::2]); R=[]
for x in open(sys.argv[2]):
    z=x.split()
    if z[:1]!=['l'] or z[5]!='1': continue
    v=V[2*(int(z[1])*nu+int(z[3]))+1]/T*nu*9/128*128/nu; R.append((v*float(z[7]),v*float(z[9]),int(z[1]),int(z[3]),float(z[7]),v*1e3))
print('weighted dl %.4f rs %.5f'%(sum(r[0] for r in R),sum(r[1] for r in R)))
if len(sys.argv)>3:
    for r in sorted(R,reverse=True)[:int(sys.argv[3])]: print('   l %d j %d: dl %.3f weight %.3f part %.5f'%(r[2],r[3],r[4],r[5],r[0]))
