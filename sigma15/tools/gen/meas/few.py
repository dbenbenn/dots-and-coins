# few.py DIR SETS THREADS : files of the plan with these sets, one after the other, time and memory
import sys,os,json,subprocess,time,resource
sys.path.insert(0,'/home/claude/claude/disk42-search/fifteen/lean/native/store'); import onepass as O
import threading,glob
pk=[0]
def watch(D):
    while True:
        for d in glob.glob('/proc/[0-9]*'):
            try:
                if open(d+'/comm').read()!='lean\n' or D+'/src/One' not in open(d+'/cmdline').read(): continue
                for l in open(d+'/status'):
                    if l[:8]=='RssAnon:' or l[:7]=='VmSwap:': pk.append(int(l.split()[1]))
                if len(pk)>2: pk[:]=[max(pk[0],pk[1]+pk[2])]
                else: del pk[1:]
            except (OSError,IndexError): del pk[1:]
        time.sleep(1)
threading.Thread(target=watch,args=(sys.argv[1],),daemon=True).start()
D=sys.argv[1]; S=sys.argv[2].split(','); T=sys.argv[3]
for f in sorted(O.plan(D)['files'],key=lambda f:f['hours']):
    if f['set'] not in S and f['name'] not in S or os.path.exists(D+'/lib/One%s.olean'%f['name']): continue
    pk[0]=0; t=time.time(); u=resource.getrusage(resource.RUSAGE_CHILDREN); n=O.file(D,f['name'],f['set'],f['cells'],f['h'],f['hy'],f.get('s1'),f.get('parts'),f.get('keep','y'),f.get('ch'))
    r=subprocess.run(['bash',O.H+'/one.sh',D,f['name'],f['set']],capture_output=True,text=True,env=dict(os.environ,TH=T,LEAN_NUM_THREADS=T)); o=r.stdout+r.stderr; open(D+'/log/One%s.txt'%f['name'],'w').write(o)
    v=resource.getrusage(resource.RUSAGE_CHILDREN); ok=r.returncode==0 and 'sorry' not in o
    print(f['name'],'cells',len(f['cells']),n,'ok' if ok else 'FAILED','%.0f s, user %.0f s, planned %.0f, own memory %.1f GB, planned kept %.2f'%(time.time()-t,v.ru_utime-u.ru_utime,f['hours']*3600,pk[0]/2**20,f.get('gb',0)),flush=True)
    if not ok: print(o[-800:])
