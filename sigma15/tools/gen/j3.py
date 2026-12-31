import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
S=pickle.load(open(G_+'s1.pkl','rb')); W={3:'16_1_4_1',5:'16_1_4_1',7:'16_1_4_1',10:'16_1_4_1',9:'32_2_2_1',14:'32_4_2_1',16:'64_6_1_1'}
def conf(s):
    k_=[i for i,x in enumerate(S) if x['X'][0]==s['X'][0] and x['Y'][0]==s['Y'][0]][0]
    if k_ not in W: return
    f,na,nu,ns,DM,PN,mo=s['st'][:7]; k=int(np.log2(na)); form=int(mo!='F'); ku=(356137868 if not form else 1474405423); U=1024 if na>1024 else 2048; b=W[k_]
    for v in ((0,1,2,3,4) if k_<14 else (0,3,1)): yield b,b,form,k,4,U,ku,v
jobs('s1','j3',conf)
