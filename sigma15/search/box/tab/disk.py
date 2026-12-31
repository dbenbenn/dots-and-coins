"""disk.py : limits on the disk used by the strings of gram.py (added after they filled bosgame's disk on 27 December 2026). All numbers in GB, from the environment:
CACHEMAX (100) strings kept in $CACHE; KEEPFREE (60) least free space on the disk, never undercut: Low is raised instead; CHUNK (8) strings computed and merged at a time; MAXB (50) strings asked for at a time by grid._raises.
Every Strings object holds a shared lock on NAME.lock; only files nobody holds are evicted, least recently used first. If that is not enough, cells of the own file that are not wanted now are freed (holes), provided nobody else uses the file."""
import os,fcntl,ctypes; import numpy as np
E=lambda k,d:float(os.environ.get(k,d))*1e9; CACHEMAX,KEEPFREE,CHUNK,MAXB=E('CACHEMAX',100),E('KEEPFREE',60),E('CHUNK',8),E('MAXB',50)
LIBC=ctypes.CDLL(None,use_errno=True); LIBC.fallocate.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.c_long,ctypes.c_long]
class Low(RuntimeError): pass
def free(D): v=os.statvfs(D); return v.f_bavail*v.f_frsize
def used(D):
    t=0
    for e in os.scandir(D):
        try: t+=e.stat().st_blocks*512
        except FileNotFoundError: pass
    return t
def lock(f): h=open(f+'.lock','a'); fcntl.flock(h,fcntl.LOCK_SH); return h
def readdone(f,n):
    d=np.fromfile(f+'.bin.done',np.uint8) if os.path.exists(f+'.bin.done') and os.path.exists(f+'.bin') else np.zeros(0,np.uint8); return d if len(d)==n else np.zeros(n,np.uint8)
def writedone(f,d):
    with open(f+'.bin.done.tmp','wb') as h: h.write(d.astype(np.uint8).tobytes()); h.flush(); os.fsync(h.fileno())
    os.replace(f+'.bin.done.tmp',f+'.bin.done')
def write(fd,a,off):          # pwrite, not a memory map: a full disk is then an error, not a crash
    m=memoryview(np.ascontiguousarray(a)).cast('B')
    while len(m): k=os.pwrite(fd,m,off); m=m[k:]; off+=k
def room(f,h,need,n,rec,want):
    """make room for need bytes more in f.bin (n cells of rec bytes; want: cells to keep, None = all; h: own lock) and as much again for the parts not yet merged"""
    D=os.path.dirname(f); over=lambda:max(used(D)+need-CACHEMAX,free(D)*-1+2*need+KEEPFREE)
    if over()<=0: return
    with open(D+'/.evict','a') as g:
        fcntl.flock(g,fcntl.LOCK_EX); B={}
        for e in os.scandir(D):
            if e.name[0]!='.' and not e.name.endswith('.lock'): B.setdefault(e.name.split('.')[0],[]).append(e.path)
        age=lambda b:max(os.path.getmtime(p) if os.path.exists(p) else 0 for p in B[b])
        for b in sorted(B,key=age):
            if over()<=0: return
            if b==os.path.basename(f): continue
            with open(D+'/'+b+'.lock','a') as l:
                try: fcntl.flock(l,fcntl.LOCK_EX|fcntl.LOCK_NB)
                except BlockingIOError: continue
                for p in sorted(B[b],key=lambda p:not p.endswith('.done')):          # the list of finished cells goes first
                    if os.path.exists(p): os.remove(p)
        if over()>0 and want is not None and os.path.exists(f+'.bin'):
            try: fcntl.flock(h,fcntl.LOCK_EX|fcntl.LOCK_NB); own=True
            except BlockingIOError: own=False
            if own:
                d=readdone(f,n); x=np.setdiff1d(np.where(d)[0],np.array(sorted(want),int))[:int(np.ceil(over()/rec))]
                if len(x):
                    d[x]=0; writedone(f,d); fd=os.open(f+'.bin',os.O_RDWR)
                    for i in x:
                        if LIBC.fallocate(fd,3,int(i)*rec,rec): e=ctypes.get_errno(); os.close(fd); raise OSError(e,os.strerror(e))
                    os.close(fd)
            fcntl.flock(h,fcntl.LOCK_SH)
    if free(D)-2*need<KEEPFREE: raise Low('%.0f GB free, %.1f GB needed for strings, and %.0f GB must stay free (KEEPFREE)'%(free(D)/1e9,2*need/1e9,KEEPFREE/1e9))
    if used(D)+need>CACHEMAX: print('  strings in use: %.0f GB, above CACHEMAX'%((used(D)+need)/1e9),flush=True)
