"""modes.py HARD N "(f,na,nu,ns)" : covariance loss with signed linear modes (sampled, modes.cpp), at the corners of N hard triangles: none | phi | direction, level | all three; H = 1, 2, 4 pieces of the angle cell"""
import sys,ctypes; A=list(sys.argv); sys.argv=[A[0],A[1],A[2],A[3],'A']; exec(open('box/tab/proto.py').read().split("if __name__")[0]); LM=ctypes.CDLL('box/tab/modes.so'); t0=1/1.8
def ms(c,H): FM=12+12*H; o=np.zeros((of[-1],FM,na),np.float32); LM.modes(d(c[0]),d(c[1]),nu,ns,na,int(of[-1]),P_(SL),P_(of),2,8,4,H,P_(o),int(os.environ.get('TH','2'))); return torch.from_numpy(o)
x,y,c=pairs('A'); aC=c.abs(); e=lambda r:(r+r.flip(-1))/2; R={}
for i in range(len(K)):
    h_=K[i,3]/2/np.pi*na; k=min(int(h_),na//2-1)
    for H in (1,2,4):
        X,Y=[ms(cell(z,h0(z)*f),H) for z in K[i,1:3]]; X,Y=X[x],Y[y]
        for nm,mk,r in (('none',(),8),('phi',(1,),11),('dir lev',(2,3),10),('all',(1,2,3),9)):
            best=-1e9
            for q in range(H):
                o=12+12*q; tot=e(corr(X[:,r],Y[:,o+r],aC))
                for m in mk: tot=tot+e(corr(X[:,m],Y[:,o+m],-c))+e(corr(X[:,m].abs()+X[:,4+m],Y[:,o+4+m],aC))+e(corr(X[:,4+m],Y[:,o+m].abs(),aC))
                best=max(best,float(tot[k]))
            R.setdefault((H,nm),[]).append(best)
print((f,na,nu,ns),'covariance loss (with the signed part), mean over corners r >= 4 | r < 4')
for k,v in R.items(): v=np.array(v); print(k,'%.2f | %.2f'%(v[~NR].mean(),v[NR].mean()),flush=True)
