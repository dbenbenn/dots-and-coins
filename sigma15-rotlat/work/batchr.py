"""batch.py DIR JOBS THREADS [i/n] MODULE.. : Lean modules of a store directory (SRun*, Tri*) with run.sh, JOBS at a time; DIR/lib/MODULE.olean appears only after success, so a second call goes on where the first ended.
MODULE may be NAME:a-b for NAMEa .. NAMEb. Progress on stdout for the monitoring page, output of every module in DIR/log, failures also in DIR/fail.txt; the others go on. No numpy: works on beelink."""
import sys,os,re,subprocess,time,threading,concurrent.futures as cf
H=os.path.dirname(os.path.abspath(__file__)); D=os.path.abspath(sys.argv[1]); J,T=int(sys.argv[2]),sys.argv[3]; A=sys.argv[4:]; i,n=0,1
if A and re.fullmatch(r'\d+/\d+',A[0]): i,n=map(int,A.pop(0).split('/'))
M=[]
for a in A:
    m=re.fullmatch(r'(\w+):(\d+)-(\d+)',a); M+=['%s%d'%(m[1],k) for k in range(int(m[2]),int(m[3])+1)] if m else [a]
M=M[i::n]; os.makedirs(D+'/log',exist_ok=True); os.makedirs(D+'/lib',exist_ok=True); out=lambda m:D+'/lib/%s.olean'%m
todo=[m for m in M if not os.path.exists(out(m))]; print(len(M)-len(todo),'done before,',len(todo),'to do',flush=True); lk=threading.Lock(); z=[0,0]; t0=time.time()
def one(m):
    t=time.time(); r=subprocess.run(['bash',os.path.dirname(os.path.abspath(__file__))+'/runr.sh',D,m,'olean.part'],capture_output=True,text=True,env=dict(os.environ,TH=T,LEAN_NUM_THREADS=T)); o=r.stdout+r.stderr; ok=r.returncode==0 and 'error' not in o and 'sorry' not in o
    open(D+'/log/%s.txt'%m,'w').write(o)
    if ok: os.replace(out(m)+'.part',out(m))
    else: open(D+'/fail.txt','a').write('== %s exit %d\n%s\n'%(m,r.returncode,o[-1500:]))
    with lk: z[0]+=1; z[1]+=not ok; e=time.time()-t0; print('%s %.0f s %s | %d of %d, failed %d, about %.1f h left'%(m,time.time()-t,'ok' if ok else 'FAILED',z[0],len(todo),z[1],e/z[0]*(len(todo)-z[0])/3600),flush=True)
    return ok
with cf.ThreadPoolExecutor(J) as ex: r=list(ex.map(one,todo))
print('END',sum(r),'ok',len(r)-sum(r),'failed',flush=True); sys.exit(not all(r))
