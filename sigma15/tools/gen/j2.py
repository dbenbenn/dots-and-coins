import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
S=pickle.load(open(G_+'s1.pkl','rb')); W={3:['16_1_1_4','16_1_2_2','16_1_4_1','16_1_8_1'],5:['16_1_1_4','16_1_2_2','16_1_4_1','16_1_8_1'],10:['16_1_1_4','16_1_2_2','16_1_4_1','16_1_8_1'],7:['16_1_4_1','16_1_8_1'],9:['32_2_2_2','32_2_4_1']}
def conf(s):
    k_=[i for i,x in enumerate(S) if x['X'][0]==s['X'][0] and x['Y'][0]==s['Y'][0]][0]
    if k_ not in W: return
    f,na,nu,ns,DM,PN,mo=s['st'][:7]; k=int(np.log2(na)); form=int(mo!='F'); ku=(356137868 if not form else 1474405423); U=2048
    for b in W[k_]: yield b,b,form,k,4,U,ku
    if k_ in (3,5): yield '16_1_4_1','16_1_4_1',form,k,16,U,ku
jobs('s1','j2',conf)
