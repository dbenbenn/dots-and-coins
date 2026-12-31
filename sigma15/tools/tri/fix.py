import numpy as np
f=open('u8.bin','rb'); m,N,BS,ZB=np.fromfile(f,np.int32,4); f.seek(16+m*8+m*4+N*4+(m*(m+1)//2)*(N+1)*4); Z=np.fromfile(f,np.float32,BS*BS*ZB); np.clip(np.ceil(Z*32),0,255).astype(np.uint8).tofile('Z.u8')
ng=np.fromfile(f,np.int32,1)[0]; f.seek(int(ng)*16+8,1); k=np.fromfile(f,np.int32,1)[0]; f.seek(BS*8+BS*BS*8,1); S=np.memmap('u8.bin',np.float32,'r',f.tell(),(k,ZB))
with open('SZ.u8','wb') as o:
    for a in range(0,k,20000): o.write(np.clip(np.ceil(S[a:a+20000]*32),0,255).astype(np.uint8).tobytes())
print(k,(S[::997]>7.96).mean())
