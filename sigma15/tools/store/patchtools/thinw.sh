# thinw.sh DIR TAB CERT "(1,0,0),(..)" : worst failing leaf of every piece, with the table's corners there
cd ~/claude/disk42-search/fifteen; sed "s/LIST/[$4]/; s/400/${CAPT:-1500}/g" lean/native/store/WhereT.lean > $1/src/WhereT.lean; timeout 500 bash lean/native/store/run.sh $1 WhereT > $1/wt2.txt 2>&1
.pyenv/bin/python3 - $1 <<'P'
import sys
s={}; n={}
for l in open(sys.argv[1]+'/wt2.txt'):
    if l.startswith('P'): h=l.strip(); h=h[:h.index('leaves')]
    if l.startswith('L'):
        x=list(map(int,l.split()[1:])); n[h]=n.get(h,0)+1
        if h not in s or s[h][0]<x[0]: s[h]=x
for h,x in s.items(): print(h,'leaves',n[h],'excess %.4f'%(x[0]/2**40),[round(v/2**40,8) for v in x[1:7]],x[7:])
open('/tmp/pts','w').write(' '.join('%.9f,%.9f,%.9f'%tuple((x[k]+x[k+1])/2/2**40 for k in (1,3,5)) for x in list(s.values())[:7]))
P
./py /tmp/sigma15-native/corner3.py $2/T.pt $3 $(cat /tmp/pts) 2>/dev/null | rg -v g16 | cut -c1-300
