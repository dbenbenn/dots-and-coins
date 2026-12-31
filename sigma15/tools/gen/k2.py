"""k2.py NAME TAG 'IDX' conf ... : conf = nu_ns/na/K/U/parts/dm/tol/partsY/v ; any setting against the reference of the sample"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
BN={'64_3':'1_1','64_6':'1_1','64_12':'1_1','32_4':'1_2','128_12':'1_1','128_24':'1_1'}; W=[int(x) for x in sys.argv[3].split(',')]; S=pickle.load(open(G_+sys.argv[1]+'.pkl','rb'))
def conf(s):
    i=[k for k,x in enumerate(S) if x is s or (x['X'],x['Y'])==(s['X'],s['Y'])][0]
    if i not in W: return
    for q in sys.argv[4:]: e_,_,q=q.rpartition('@'); b,na,K,U,p,dm,tol,py,v=q.split('/'); b=b+'_'+BN[b]+(e_ if e_[:1]=='f' else 'f16'+(e_ or 'e55')); yield (b,b,1,int(np.log2(int(na))),K,U,int(os.environ.get('KU','1474405423')),v,p,dm,tol,py)
jobs(sys.argv[1],sys.argv[2],conf)
