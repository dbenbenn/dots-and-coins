exec(open('/tmp/sigma15-native/gen/cmpt.py').read().split("for w,fn in")[0])
for n in sys.argv_ if hasattr(sys,'argv_') else ['mCA2','mAA3','mDE2','mDC2','mBB4']:
    f={f['name']:f for f in json.load(open('/tmp/sigma15-native/gen/zv/plan.json'))['files']}[n]; k=f['set']; X,Z,m=q.sides((k,f['h'],f['hy']),f['cells'],f['parts']); print(n,'X %.0f Y %.0f products %.0f transforms %.0f'%(H(k,tt(X),[],0)*3600,H(k,[],tt(Z),0)*3600,H(k,[],[],m)*3600,m*R['use'](k,'y')*3600),sorted({round(q.Y[z[0]],2) for z in X}),sorted({round(q.Y[z[0]],3) for z in Z}))
