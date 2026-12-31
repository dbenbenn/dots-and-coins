"""k1.py TAG 'i,j,..' sub:dm:tol:suby ... : jobs with halving and parts"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
import os
BN={(8,1):'2_4',(16,1):'2_2',(32,2):'1_2',(32,4):'1_2',(64,3):'1_1',(64,6):'1_1',(64,12):'1_1'}
S=pickle.load(open(G_+os.environ.get('SM','s1')+'.pkl','rb')); W=[int(x) for x in sys.argv[2].split(',')] if sys.argv[2]!='all' else list(range(len(S))); O=os.environ.get('OLD'); EX=os.environ.get('EX','f16e45')
def auto(s,m=1,tol=300):
    st=s['st']; f=st[0]; h=st[9] if len(st)>9 else f; F=st[6]=='F'; g=lambda f,x:max(1,int(m*({2:8,1:4,.5:4,.25:2} if F else {1:8,.5:4,.25:4,.125:2})[f])) if x>.3 else 1
    return '%d:10:%d:%d'%(g(f,s['X'][0]),tol,g(h,s['Y'][0]))
def conf(s):
    k_=[i for i,x in enumerate(S) if x['X'][0]==s['X'][0] and x['Y'][0]==s['Y'][0]][0]
    if k_ not in W: return
    f,na,nu,ns,DM,PN,mo=s['st'][:7]; k=int(np.log2(na)); form=int(mo!='F'); ku=int((356137868 if not form else 1474405423)*float(os.environ.get('KUF','1'))); U=1024 if na>=2048 else 2048; b=f'{nu}_{ns}_{BN[nu,ns]}{EX}'
    for q in sys.argv[3:]: v,_,q=q.rpartition('v'); KK=4; q,_,kk=q.partition('K'); KK=int(kk or 4); a_=q[4:].split(','); q=auto(s,float(a_[0] or 1),int((a_+[300])[1])) if q[:4]=='auto' else q; yield (b,b,form,k,KK,U,ku,v or 0)+tuple(q.split(':'))
jobs(os.environ.get('SM','s1'),sys.argv[1],conf)
