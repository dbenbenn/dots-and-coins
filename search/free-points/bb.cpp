// Exact proof that a point set cannot be covered by pairwise disjoint open unit disks: our own branch and bound in
// integer arithmetic, independent of Bundo and Nakai's verifier. A state is a list of disks, each with a box for its center
// and the points assigned to it; boxes shrink and split, and points are assigned, until every state contradicts itself.
// usage: ./bb FILE [BUDGET]   FILE: coordinates x y x y ..., multiples of 1e-8 or of 1/2048
//   exit code 0 = proved not coverable. It cannot prove that a set IS coverable: it then stops at a tiny box or at the budget.
// build: g++ -O3 -march=native -std=c++20 -o bb bb.cpp
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef __int128 LL;
int N;
vector<ll> PX, PY;
ll R;
LL R2, R4;
struct Box {
  ll x0, x1, y0, y1;
};
static inline LL sq(LL a) { return a * a; }
LL minD2(const Box &b, ll px, ll py) {
  ll dx = px < b.x0 ? b.x0 - px : (px > b.x1 ? px - b.x1 : 0);
  ll dy = py < b.y0 ? b.y0 - py : (py > b.y1 ? py - b.y1 : 0);
  return sq(dx) + sq(dy);
}
LL maxD2(const Box &b, ll px, ll py) {
  ll dx = max(llabs(px - b.x0), llabs(px - b.x1));
  ll dy = max(llabs(py - b.y0), llabs(py - b.y1));
  return sq(dx) + sq(dy);
}
LL maxBB(const Box &a, const Box &b) {
  ll dx = max(llabs(a.x1 - b.x0), llabs(b.x1 - a.x0));
  ll dy = max(llabs(a.y1 - b.y0), llabs(b.y1 - a.y0));
  return sq(dx) + sq(dy);
}
long long nodes = 0, budget;
int maxDisks = 0;
vector<Box> boxes;
vector<int> asg;
ll TH;
int TH2;
// single-test refutation of disk i's box b (others as in boxes)
bool boxDead(int i, const Box &b) {
  int m = boxes.size();
  for (int p = 0; p < N; p++) {
    if (asg[p] == i) {
      if (minD2(b, PX[p], PY[p]) >= R2) return true;
    } else if (asg[p] >= 0) {
      if (maxD2(b, PX[p], PY[p]) < R2) return true;
    }
  }
  for (int j = 0; j < m; j++)
    if (j != i && maxBB(b, boxes[j]) < R4) return true;
  return false;
}
bool infeasible() {
  int m = boxes.size();
  for (int i = 0; i < m; i++)
    if (boxDead(i, boxes[i])) return true;
  return false;
}
// contract box i: returns false if fully dead
int contractAll() { // returns number of contractions; -1 if dead
  int m = boxes.size();
  int cnt = 0;
  bool changed = true;
  int rounds = 0;
  while (changed && rounds < 20) {
    changed = false;
    rounds++;
    for (int i = 0; i < m; i++) {
      for (int side = 0; side < 4; side++) {
        Box b = boxes[i];
        ll lo, hi; // find largest strip
        ll len = (side < 2) ? b.x1 - b.x0 : b.y1 - b.y0;
        if (len <= 0) continue;
        // binary search t in [0,len]: strip of width t dead?
        auto strip = [&](ll t) {
          Box s = b;
          if (side == 0)
            s.x1 = b.x0 + t;
          else if (side == 1)
            s.x0 = b.x1 - t;
          else if (side == 2)
            s.y1 = b.y0 + t;
          else
            s.y0 = b.y1 - t;
          return s;
        };
        if (boxDead(i, strip(len))) return -1;
        lo = 0;
        hi = len; // dead(lo) assumed for lo=0 trivially; find max t with dead
        while (hi - lo > 1) {
          ll mid = (lo + hi) / 2;
          if (boxDead(i, strip(mid)))
            lo = mid;
          else
            hi = mid;
        }
        if (lo >= max<ll>(1, len / 64)) { // worth it
          if (side == 0)
            boxes[i].x0 += lo;
          else if (side == 1)
            boxes[i].x1 -= lo;
          else if (side == 2)
            boxes[i].y0 += lo;
          else
            boxes[i].y1 -= lo;
          cnt++;
          changed = true;
        }
      }
    }
  }
  return cnt;
}
bool solve(int depth) {
  nodes++;
  if (nodes > budget) return false;
  if (infeasible()) return true;
  vector<Box> saved = boxes;
  if (contractAll() < 0) {
    boxes = saved;
    return true;
  }
  int m = boxes.size();
  int best = -1, bestc = 1e9;
  for (int p = 0; p < N; p++)
    if (asg[p] < 0) {
      int c = 0;
      bool forced = false;
      for (int i = 0; i < m; i++) {
        if (minD2(boxes[i], PX[p], PY[p]) < R2) c++;
        if (maxD2(boxes[i], PX[p], PY[p]) < R2) forced = true;
      }
      c++;
      if (forced) c = 0;
      if (c < bestc) {
        bestc = c;
        best = p;
      }
    }
  ll maxside = 0;
  int bi = -1;
  for (int i = 0; i < m; i++) {
    ll s = max(boxes[i].x1 - boxes[i].x0, boxes[i].y1 - boxes[i].y0);
    if (s > maxside) {
      maxside = s;
      bi = i;
    }
  }
  bool doBranch = best >= 0 && (m == 0 || bestc <= 1 || maxside <= TH || (bestc <= TH2 && maxside <= 4 * TH));
  bool r;
  if (doBranch) {
    int p = best;
    for (int i = 0; i < m; i++) {
      if (minD2(boxes[i], PX[p], PY[p]) >= R2) continue;
      asg[p] = i;
      r = solve(depth + 1);
      asg[p] = -1;
      if (!r) {
        boxes = saved;
        return false;
      }
    }
    boxes.push_back({PX[p] - R, PX[p] + R, PY[p] - R, PY[p] + R});
    asg[p] = m;
    maxDisks = max(maxDisks, m + 1);
    r = solve(depth + 1);
    boxes.pop_back();
    asg[p] = -1;
    boxes = saved;
    return r;
  }
  if (bi < 0 || maxside <= 1) {
    fprintf(stderr, "stuck depth %d\n", depth);
    boxes = saved;
    return false;
  }
  Box b = boxes[bi];
  Box c1 = b, c2 = b;
  if (b.x1 - b.x0 >= b.y1 - b.y0) {
    ll mid = (b.x0 + b.x1) >> 1;
    c1.x1 = mid;
    c2.x0 = mid;
  } else {
    ll mid = (b.y0 + b.y1) >> 1;
    c1.y1 = mid;
    c2.y0 = mid;
  }
  boxes[bi] = c1;
  r = solve(depth + 1);
  if (r) {
    boxes[bi] = c2;
    r = solve(depth + 1);
  }
  boxes = saved;
  return r;
}
int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: bb FILE [BUDGET]\n");
    return 2;
  }
  budget = argc > 2 ? atoll(argv[2]) : 3000000000LL;
  R = 800000000; // integer units per disk radius = 2^11 5^8, so multiples of 1/2048 and of 1e-8 are exact
  R2 = sq(R);
  R4 = 4 * R2;
  TH = R / 25 * 3;
  TH2 = 2;
  ifstream f(argv[1]);
  long double x;
  vector<ll> v;
  while (f >> x) {
    long double y = x * R;
    if (fabsl(y - roundl(y)) > 1e-3) {
      fprintf(stderr, "a coordinate is not a multiple of 1e-8 or 1/2048\n");
      return 2;
    }
    v.push_back(llroundl(y));
  }
  for (size_t i = 0; i + 1 < v.size(); i += 2) {
    PX.push_back(v[i]);
    PY.push_back(v[i + 1]);
  }
  N = PX.size();
  if (!N) {
    fprintf(stderr, "no points in %s\n", argv[1]);
    return 2;
  }
  asg.assign(N, -1);
  bool r = solve(0);
  printf("%s: %d points, %s (%lld nodes, up to %d disks)\n", argv[1], N,
         r ? "NOT coverable by disjoint open unit disks" : "undecided, probably coverable", nodes, maxDisks);
  return r ? 0 : 1;
}
