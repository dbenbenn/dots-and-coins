"""corner3.py T.pt CERT a,b,c .. : cells, table value (new and g16) at the three corners, Phi"""
import sys,os,json,numpy as np,torch; A=sys.argv; os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); os.environ['FARX']='0'; torch.set_num_threads(4)
def load(T): sys.argv=['x',T,A[2],'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); return q
R=torch.tensor([[float(x) for x in t.split(',')] for t in A[3:]],dtype=torch.float64); Q=[load(A[1]),load('box/tab/g16/KEEP-T.pt')]; K={}
for d in ('fin','finP11','finP12','finP13','finP14'):
    for f in json.load(open('/tmp/sigma15-native/%s/plan.json'%d))['files']:
        for c in f['cells']: K.setdefault(tuple(c),[]).append(f['name']+':'+str(f['h']))
for n in range(len(R)):
    r=R[n:n+1]; print(r[0].tolist()); 
    for q,l in zip(Q,('new','g16')):
        NT=q['NT']; i=(torch.searchsorted(NT,r.contiguous(),right=True)-1).clamp(0,q['BS']-2); a=((r-NT[i])/(NT[i+1]-NT[i])).float(); s=[]
        for x,y,u in q['corners'](r):
            k=(torch.acos(u)/np.pi*q['NTH']).long().clamp(0,q['NTH']-1); z=q['rz'](i[:,x],i[:,y],a[:,x],a[:,y],q['zix'][k]); c=(int(max(i[0,x],i[0,y])),int(min(i[0,x],i[0,y]))); s.append('%s ang %d z %.2f %s'%(c,int(k[0]),float(z[0]),K.get(c) if l=='new' else ''))
        print('  ',l,'Phi %.3f ker %.3f lin %.3f'%(float((q['ker'](r)+q['lin'](r))[0]),float(q['ker'](r)[0]),float(q['lin'](r)[0])),' | '.join(s))
