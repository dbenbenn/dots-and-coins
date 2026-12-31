"""dmscan.py DM P far f na nu ns r1 r2 .. : loss of the pairs when boxes are split at most DM times"""
import sys,os,time; sys.path[:0]=['box/tab']; os.environ['CACHE']='/tmp/u/cache'; from gram import *
DM,P,far=map(int,sys.argv[1:4]); f=float(sys.argv[4]); sh=tuple(map(int,sys.argv[5:8])); R=[float(x) for x in sys.argv[8:]]; t=time.time(); Z=Strings([cell(r,f*h0(r)) for r in R],*sh,far,P=P,DM=DM); I=range(len(R)); _,L=Z.bound(list(I),Z,list(I),parts=True); T=sum(L.values()).mean(-1).numpy()
print('DM',DM,'P',P,f,sh,Z.log.split('\n')[-2],' '.join('%g/%g:%.2f'%(R[i],R[j],T[i,j]) for i in I for j in range(i+1)),' cov %.2f dist %.2f rest %.2f angle %.2f'%tuple(L[k][-1,0].mean() for k in L),flush=True)
