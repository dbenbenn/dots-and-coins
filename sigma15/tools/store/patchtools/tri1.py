"""tri1.py CERT TNEW TOLD FINAL a,b,c .. : Phi and rows of single triangles"""
import sys,os,numpy as np,torch; A=sys.argv; torch.set_num_threads(4); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); os.environ['FARX']='0'
def load(T): sys.argv=['x',T,A[1],'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); return q
R=torch.tensor([[float(x) for x in t.split(',')] for t in A[5:]],dtype=torch.float64); O=[]; D=np.load(A[4]); IJ,PT,ST=D['ij'],D['part'],D['set']; st={}
for (a,b),p,s in zip(IJ,PT,ST): st.setdefault((int(a),int(b)),set()).add(str(s))
for T in A[2:4]:
    q=load(T); r=R.clamp(min=float(q['NS'][0]),max=float(q['NS'][-1])-1e-6); NT=q['NT']; i=(torch.searchsorted(NT,r.contiguous(),right=True)-1).clamp(0,q['BS']-2); a=((r-NT[i])/(NT[i+1]-NT[i])).float(); z=[]; K=[]
    for x,y,u in q['corners'](R): k=(torch.acos(u)/np.pi*q['NTH']).long().clamp(0,q['NTH']-1); K.append(k); z.append(q['rz'](i[:,x],i[:,y],a[:,x],a[:,y],q['zix'][k]))
    with torch.no_grad(): O.append((torch.stack(z,1),q['ker'](R).numpy(),q['lin'](R).numpy())); C=[(x,y) for x,y,u in q['corners'](R)]
for n in range(len(R)): print(R[n].tolist(),'| Phi new %.3f (ker %.3f lin %.3f) old %.3f |'%(O[0][1][n]+O[0][2][n],O[0][1][n],O[0][2][n],O[1][1][n]+O[1][2][n]),[((int(max(i[n,x],i[n,y])),int(min(i[n,x],i[n,y]))),'th %d'%K[c][n],st.get((int(max(i[n,x],i[n,y])),int(min(i[n,x],i[n,y])))),'%.2f/%.2f'%(O[0][0][n,c],O[1][0][n,c])) for c,(x,y) in enumerate(C)])
