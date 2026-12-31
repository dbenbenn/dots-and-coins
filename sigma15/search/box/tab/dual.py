"""dual.py CERT.pt HARD.npz TNEW.pt TOLD.pt FINAL.npz FLOOR [THIN .6] [FARX .4]: what holds the certificate up. Weights of the training pool as in train3.py ((Phi + margins - FLOOR)_+): share of margins, of kinds of triangles, of sets of rows, and what every set of rows contributes (TNEW minus TOLD)"""
import sys,os,numpy as np,torch,collections; A=sys.argv; torch.set_num_threads(8); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); FL=float(A[6]); TH_=float(A[7]) if len(A)>7 else .6; FX=float(A[8]) if len(A)>8 else .4
def load(T): sys.argv=['x',T,A[1],'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); return q
R=torch.tensor(np.load(A[2])['C']); R=R[(R.min(1).values>1e-3)&(R.max(1).values<56)]; O=[]; s=R.sort(1).values
thin=TH_*(s[:,0]<.11).float(); far=FX*((s[:,2]>10)&((s[:,0]<.02*s[:,2])|(s.sum(1)-2*s[:,2]<.01))).float()
for T in A[3:5]:
    q=load(T); r=R.clamp(min=float(q['NS'][0]),max=float(q['NS'][-1])-1e-6); NT=q['NT']; i=(torch.searchsorted(NT,r.contiguous(),right=True)-1).clamp(0,q['BS']-2); a=((r-NT[i])/(NT[i+1]-NT[i])).float(); z=[]
    for x,y,u in q['corners'](R): k=(torch.acos(u)/np.pi*q['NTH']).long().clamp(0,q['NTH']-1); z.append(q['rz'](i[:,x],i[:,y],a[:,x],a[:,y],q['zix'][k]))
    if not O:
        with torch.no_grad(): phi=torch.cat([q['ker'](x)+q['lin'](x) for x in R.split(20000)])
    O.append(torch.stack(z,1)); ix=i; C=[(x,y) for x,y,u in q['corners'](R)]; NS=np.asarray(q['NS']); del q
v=phi+thin+far; w=(v-FL).clamp(min=0); w=(w/w.sum()).numpy(); dz=(O[0]-O[1]).numpy(); v=v.numpy(); print('%d triangles, %d with weight; level (weighted mean of Phi + margins) %.3f = Phi %.3f + thin %.3f + far %.3f; rows new minus old %.3f'%(len(v),(w>0).sum(),(w*v).sum(),(w*phi.numpy()).sum(),(w*thin.numpy()).sum(),(w*far.numpy()).sum(),(w*dz.sum(1)).sum()))
if 'DBG' in os.environ:
    m=((s[:,2]>30)&(s[:,0]>1.99)&(s[:,0]<2.05)).numpy(); print('kind (2, >30, >30): %d triangles, weight %.3f, dz %.3f'%(m.sum(),w[m].sum(),(w[m]*dz.sum(1)[m]).sum())); o=np.nonzero(m)[0]; o=o[np.linspace(0,len(o)-1,14).astype(int)]
    for n in o: print(R[n].numpy(),'w %.4f v %.3f phi %.3f'%(w[n],v[n],phi[n]),'new',O[0][n].numpy().round(2),'old',O[1][n].numpy().round(2),[(int(ix[n,x]),int(ix[n,y])) for x,y in C])
D=np.load(A[5]); st={(int(a),int(b)):x for (a,b),x in zip(D['ij'],D['set'])}; S=collections.defaultdict(lambda:[0.,0.]); cell=collections.defaultdict(lambda:[0.,0.,'']); I=[torch.maximum(ix[:,x],ix[:,y]).numpy() for x,y in C]; J=[torch.minimum(ix[:,x],ix[:,y]).numpy() for x,y in C]
kn=collections.defaultdict(float); e=[0,.11,.3,1,1.9,2.1,4.05,9.5,20,56]; lab=np.searchsorted(e,s.numpy())
for n in np.nonzero(w>0)[0]:
    kn[tuple(lab[n])]+=w[n]
    for c in range(3): k=(int(I[c][n]),int(J[c][n])); x=S[st.get(k,'-')]; x[0]+=w[n]; x[1]+=w[n]*dz[n,c]; y=cell[k]; y[0]+=w[n]; y[1]+=w[n]*dz[n,c]
print('kinds (sides below)',[('%g,%g,%g'%tuple(e[i] for i in k),round(float(x),3)) for k,x in sorted(kn.items(),key=lambda t:-t[1])[:14]])
print('sets: corners per triangle, contribution',[(str(k),round(float(x[0]),3),round(float(x[1]),4)) for k,x in sorted(S.items(),key=lambda t:-t[1][0])])
if 'CELLS' in os.environ: import json; json.dump([[k[0],k[1],float(x[0]),float(x[1]),str(st.get(k,'-'))] for k,x in cell.items()],open(os.environ['CELLS'],'w'))
print('cells with the largest weight',len(cell)); [print('  %s %-4s r %.5f..%.5f s %.5f..%.5f weight %.4f contribution %+.4f'%(k,st.get(k,'-'),NS[k[0]],NS[k[0]+1],NS[k[1]],NS[k[1]+1],x[0],x[1])) for k,x in sorted(cell.items(),key=lambda t:-t[1][1])[:40]]
