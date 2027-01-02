"""margins.py NAME...: per cell: eps at both nodes (from out/NAME.table), largest H - P of the fit's own last search and of the fresh dense verification (final/NAME-v.npz), margin = min eps - largest"""
import sys,os,numpy as np
O=os.path.expanduser('~/.cache/rotlatM/'); 
for x in sys.argv[1:]:
    L=[l.split('|') for l in open(O+'out/%s.table'%x) if l.startswith('|') and 'node' not in l]; z=[float(l[1].split()[1]) for l in L]; e=[float(l[6]) for l in L]; Z=np.load(O+'final/%s.npz'%x); V=np.load(O+'final/%s-v.npz'%x); k=Z['p'][:,3].astype(int)
    for c in range(len(z)-1):
        g1=Z['g'][k==c].max() if (k==c).any() else 0; g2=V['gm'][c]; m=min(e[c],e[c+1])-max(g1,g2,0); print('%s [%.7f, %.7f] eps %.3f %.3f, largest H - P: fit %.3f, verify %.3f; margin %.3f'%(x,z[c],z[c+1],e[c],e[c+1],g1,g2,m))
