"""train5.py : train3.py with offsets (sigma15-native, 31 December): what Lean's check of the thin piece (1, 0, 0) needs. Its side below .001 is clamped to .001, so triangles with all sides below .001 are never looked at (offset -1);
nearly flat shapes with largest side .001 to .002 (flat up to .0015) lose up to 1.2 in the windows of the angles, the boxes of Lean are 2.4e-7 wide (offset +OFF)."""
import os; s=open('box/tab/train3.py').read(); a,b=s.split("if __name__=='__main__':",1); exec(a); _lin5=lin; OFF=float(os.environ.get('OFF','.6')); OFF2=float(os.environ.get('OFF2','1.5'))          # OFF2: more where the two shorter sides are nearly equal (window of the angles covers two steps of the rows)
def lin(R):
    q=R.sort(1).values; c,m,M=q[:,0],q[:,1],q[:,2]; z=(M>=.00099)&(M<.0021)&(c>.03*M)&(m+c<1.0015*M); return _lin5(R)+OFF*z.float()+(OFF2-OFF)*(z&(c>.4*M)).float()-1.*(M<.00099).float()
exec("if __name__=='__main__':"+b)
