"""lines.py next LINE ... : puts lines directly after the one that runs now into pairs/queue-bosgame.txt.   lines.py cells K:lo:hi [down] : prints one line `pair` per z cell of a range"""
import sys,json,os; R=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/pairs/'; a=sys.argv
if a[1]=='next':
    f=R+'queue-bosgame.txt'; n=int(open(f+'.done').read())+1; L=open(f).read().splitlines(); L[n:n]=a[2:]; open(f+'.new','w').write('\n'.join(L)+'\n'); os.replace(f+'.new',f)
else:
    K,l,h=a[2].split(':'); C=[(c['z0']/2**28,c['z1']/2**28) for c in json.load(open(R+'cfg.json'))['cells'] if c['K']==K]; C=[c for c in C if float(l)<=c[0] and c[1]<=float(h)]
    for c in (reversed(C) if len(a)>3 else C): print('pair %s:%.7f:%.7f'%(K,c[0]-1e-6,c[1]+1e-6))
