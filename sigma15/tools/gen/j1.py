import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
def conf(s):
    f,na,nu,ns,DM,PN,mo=s['st'][:7]; k=int(np.log2(na)); form=int(mo!='F'); ku=(356137868 if not form else 1474405423); U=1024 if na>=2048 else 2048; P={(16,1):'2_2',(8,1):'4_2',(32,2):'2_2',(32,4):'2_1',(64,3):'1_1',(64,6):'1_1',(64,12):'1_1'}[nu,ns]; b=f'{nu}_{ns}_{P}'
    yield b,b,form,k,4,U,ku
jobs('s1','j1',conf)
