"""terms.py HARD.npz N : the loss of sens.py split by source, for corners with r >= 4 and r < 4: dropped products (main of the mode - main of A), spread over the cell (corner maximum - middle), and the terms cov, dist, rest, angle"""
import sys; exec(open('box/tab/sens.py').read().split("tr=ev(")[0])
def ev2(f,na,nu,ns,DM,P,mo):
    Z=Strings([cell(x,h0(x)*f) for i in range(len(K)) for x in K[i,1:3]],na,nu,ns,0,P=P,DM=DM); o=[]
    for i in range(len(K)):
        h=K[i,3]/2/np.pi*na; k=min(int(h),na//2-1); g=lambda w:float((1-h+k)*w[k]+(h-k)*w[k+1]); q=mo if mo!='*' else mode(K[i,1],K[i,2]); MA,_=Z.bound([2*i],Z,[2*i+1],mode='A'); M,L=Z.bound([2*i],Z,[2*i+1],mode=q,parts=True); M,MA=M[0,0],MA[0,0]
        o.append([g(M.mean((0,1)))-g(MA.mean((0,1))),g(M.amax((0,1)))-g(M.mean((0,1)))]+[g(L[t][0,0]) for t in ('cov','dist','rest','angle')])
    return np.array(o)
print('corners r >= 4: %d, r < 4: %d; columns: dropped, spread, cov, dist, rest, angle | sum'%((~NR).sum(),NR.sum()))
for st in [(.25,1024,16,2,6,4,'*'),(.25,1024,16,2,6,4,'P'),(.25,1024,16,2,6,4,'A'),(.0625,2048,32,2,6,4,'*'),(.0625,2048,32,2,6,4,'P'),(.0625,2048,32,2,6,4,'A')]:
    o=ev2(*st); print(st,*['  '+' '.join('%.2f'%x for x in o[m].mean(0))+' | %.2f'%o[m].sum(1).mean() for m in (~NR,NR)],flush=True)
