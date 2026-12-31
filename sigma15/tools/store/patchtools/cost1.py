import sys,json; sys.path.insert(0,'lean/native/store'); sys.path.insert(0,'box/tab'); import os; os.environ.setdefault('D','/tmp/sigma15-native/fin')
import numpy as np, rule as R, mkpair as P, collections
D='/tmp/sigma15-native/fin'; p=json.load(open(D+'/plan.json')); m=json.load(open(D+'/meta.json')); Y=np.array(m['Y'])/2**28; ix=np.fromfile(D+'/ix.bin',np.uint32); sp=lambda c,e:int(ix[c*(c+1)//2+e]&255); P.TANG[:]=p.get('tang',[])
def cost(st,h,hy,cells):
    X={};Z={};q=0
    def n(c,a,s,h): return len(P.ends((Y[c+1]-Y[c])/s,h,Y[c]+a*(Y[c+1]-Y[c])/s))-1
    for c,e in cells:
        if e<0: continue
        s=sp(c,e); x=[X.setdefault((c,a,s),n(c,a,s,h)) for a in range(s)]; y=[Z.setdefault((e,b,s),n(e,b,s,hy)) for b in range(s)]; q+=sum(x)*sum(y)*(.5 if c==e else 1)
    f=lambda T:[(Y[k[0]],v) for k,v in T.items()]
    return dict(hours=round(R.hours(st,f(X),f(Z),q),2),noprod=round(R.hours(st,f(X),f(Z),0),2),X=sum(X.values()),Y=sum(Z.values()),q=int(q),keptx=round(R.kept(st,'x')*sum(X.values()),1),kepty=round(R.kept(st,'y')*sum(Z.values()),1),usex=round(q*R.use(st,'x'),2))
for f in p['files']:
    if f['name'] in('BB1_11','BB3_21','BB2_16','DC2_49','CA2_31','BA1_5','CB2_35'):
        print(f['name'],f['hours'],cost(f['set'],f['h'],f['hy'],f['cells']))
        if f['name']=='BB1_11': print('  as BB2',cost('BB2','0.25','0.25',f['cells'])); B=f['cells']; print('  .5 x .25',cost('BB2','0.5','0.25',B)); print('  r>1.9',cost('BB2','0.25','0.25',[c for c in B if Y[c[0]]>1.9 and Y[c[1]]>1.4]))
        if f['name']=='BA1_5': print('  as BA2',cost('BA2','0.25','0.25~5',f['cells']))
print('---')
for r,s in ((1.9,1.4),(1.4,1.4),(1.9,.9),(1.4,.9),(1.4,.6),(0,0)):
    a=[c for c in B if Y[c[0]]>r and Y[c[1]]>s]; b=[c for c in B if not(Y[c[0]]>r and Y[c[1]]>s)]; x=cost('BB2','0.25','0.25',a); z=cost('BB1','0.5','0.5',b) if b else dict(hours=0,usex=0)
    print(r,s,len(a),len(b),'fine',round(x['hours']+x['usex'],1),x['keptx'],'rest',round(z['hours']+z['usex'],1))
