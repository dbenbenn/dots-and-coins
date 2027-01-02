# c.sh X [n]: compile, errors only; says FAILED when lean exits nonzero (e.g. memory)
cd /home/claude/claude/disk42-search/fifteen/rotlat/C; ./lc.sh $1 > /tmp/pr/$1.out 2>&1; ec=$?; python3 - $1 ${2:-60} $ec <<'P'
import sys,re
t=open('/tmp/pr/%s.out'%sys.argv[1]).read(); b=re.split(r'\n(?=Solutions/)',t); o=[x for x in b if not re.match(r'Solutions/\S+: warning',x)]
s='\n'.join(o); print('\n'.join(s.split('\n')[:int(sys.argv[2])])); print(('FAILED exit %s'%sys.argv[3]) if sys.argv[3]!='0' else ('done, sorry' if 'sorry' in t else 'done'))
P
