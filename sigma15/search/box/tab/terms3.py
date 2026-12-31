"""terms3.py HARD.npz N : as terms.py, for the diagonal form E (two products D + tN, N per band) against the modes; MODES and SETS below"""
import sys; exec(open('box/tab/sens.py').read().split("tr=ev(")[0])
import json,os
def ev3(f,na,nu,ns,DM,P,mo,ref):
    cl=[cell(x,h0(x)*f) for i in range(len(K)) for x in K[i,1:3]]; Z=Strings(cl,na,nu,ns,0,P=P,DM=DM,E=mo=='E'); o=[]
    for i in range(len(K)):
        h=K[i,3]/2/np.pi*na; k=min(int(h),na//2-1); g=lambda w:float((1-h+k)*w[k]+(h-k)*w[k+1]); q=mo if mo!='*' else mode(K[i,1],K[i,2]); M,L=Z.bound([2*i],Z,[2*i+1],mode='A' if mo=='E' else q,parts=True); M=M[0,0]
        o.append([g(M.mean((0,1)))-ref[i],g(M.amax((0,1)))-g(M.mean((0,1)))]+[g(L[t][0,0]) for t in ('cov','dist','rest','angle')])
    return np.array(o)
def main(sets,modes):
    print('corners r >= 4: %d, r < 4: %d; columns: dropped (+ change of the main part), spread, cov, dist, rest, angle | sum'%((~NR).sum(),NR.sum()))
    for st in sets:
        Z=Strings([cell(x,h0(x)*st[0]) for i in range(len(K)) for x in K[i,1:3]],*st[1:4],0,P=st[5],DM=st[4]); ref=[]
        for i in range(len(K)):
            h=K[i,3]/2/np.pi*st[1]; k=min(int(h),st[1]//2-1); M,_=Z.bound([2*i],Z,[2*i+1]); w=M[0,0].mean((0,1)); ref.append(float((1-h+k)*w[k]+(h-k)*w[k+1]))
        for mo in modes: o=ev3(*st,mo,ref); print(st,mo,*['  '+' '.join('%.2f'%x for x in o[m].mean(0))+' | %.2f'%o[m].sum(1).mean() for m in (~NR,NR)],flush=True)
if __name__=='__main__': main([(.25,1024,16,2,6,4),(.0625,2048,32,2,6,4)],'*AE')
