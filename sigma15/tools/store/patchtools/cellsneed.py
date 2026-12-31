"""cellsneed.py CERT TNEW TOLD FINAL LEVEL OUT.json : hard triangles of ev.npz above LEVEL for every mixture: cells whose row is above the old table there"""
import sys,os,json,numpy as np,torch,collections; A=sys.argv; torch.set_num_threads(4); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); os.environ['FARX']='0'
E=np.load('/tmp/sigma15-native/ev.npz'); lv=float(A[5]); mn=np.minimum(E['a'],E['b']); w=(mn>lv)&(E['R'].max(1)>.0011); w|=(E['a']>float(os.environ.get('LA','.15')))&(E['R'].max(1)>.0011); R=torch.tensor(E['R'][w]); ph=E['a'][w]; print(int(w.sum()),'triangles')
def load(T): sys.argv=['x',T,A[1],'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); return q
O=[]
for T in A[2:4]:
    q=load(T); r=R.clamp(min=float(q['NS'][0]),max=float(q['NS'][-1])-1e-6); NT=q['NT']; i=(torch.searchsorted(NT,r.contiguous(),right=True)-1).clamp(0,q['BS']-2); a=((r-NT[i])/(NT[i+1]-NT[i])).float(); z=[]; K=[]
    for x,y,u in q['corners'](R): k=(torch.acos(u)/np.pi*q['NTH']).long().clamp(0,q['NTH']-1); K.append(k); z.append(q['rz'](i[:,x],i[:,y],a[:,x],a[:,y],q['zix'][k]))
    O.append(torch.stack(z,1)); C=[(x,y) for x,y,u in q['corners'](R)]; NS=np.asarray(q['NS'])
dz=(O[0]-O[1]).numpy(); D=np.load(A[4]); st={(int(a),int(b)):str(s) for (a,b),s in zip(D['ij'],D['set'])}; c=collections.defaultdict(lambda:[0,0.,-9.])
for k,(x,y) in enumerate(C):
    I=torch.maximum(i[:,x],i[:,y]).numpy(); J=torch.minimum(i[:,x],i[:,y]).numpy()
    for n in range(len(R)):
        e=c[int(I[n]),int(J[n])]
        if dz[n,k]>.15: e[0]+=1; e[1]=max(e[1],float(dz[n,k])); e[2]=max(e[2],float(ph[n]))
L=sorted([[a,b,*v,st.get((a,b),'-')] for (a,b),v in c.items() if v[0]],key=lambda x:-min(x[3],x[4]+.2)); json.dump(L,open(A[6],'w')); print(len(L),'cells',collections.Counter(x[5] for x in L))
for x in L[:45]: print('(%d,%d) %-4s n %5d dz %.2f Phi %.2f  r %.4f-%.4f s %.4f-%.4f'%(x[0],x[1],x[5],x[2],x[3],x[4],NS[x[0]],NS[x[0]+1],NS[x[1]],NS[x[1]+1]))
