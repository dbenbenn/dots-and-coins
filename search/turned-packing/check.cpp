// Does some shifted and turned copy of the densest packing (open unit disks) cover the points? Branch and bound over all
// poses, in double precision with a 1e-11 margin (the published 37 points also have an exact proof in Lean).
// usage: ./check FILE [TRIES [SEED]]   FILE: "x y" per line. With TRIES > 0 it then drops points in random order as long
//   as no copy covers the rest, and prints the smallest sets left.
// build: g++ -O3 -march=native -std=c++20 -o check check.cpp
#include <bits/stdc++.h>
using namespace std;
typedef vector<array<double, 2>> V;
const double S3 = sqrt(3.0);
double dl(double x, double y) {
  double b = y / S3, a = (x - b) / 2;
  double fa = floor(a), fb = floor(b), m = 1e9;
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 2; j++) {
      double u = x - 2 * (fa + i) - (fb + j), v = y - S3 * (fb + j);
      m = min(m, u * u + v * v);
    }
  return sqrt(m);
}
long nodes;
double W[3];
// 1 covered, 0 refuted, -1 undecided
int go(const V &Q, double th, double a, double b, double ht, double ha, int d) {
  nodes++;
  double c = cos(th), s = sin(th), tx = 2 * a + b, ty = S3 * b, dt = 2 * S3 * ha; // |ha*e1 +- ha*e2| <= 2*sqrt3*ha
  double m = 0;
  bool cut = false;
  for (auto &q : Q) {
    double r = hypot(q[0], q[1]);
    double x = dl(c * q[0] - s * q[1] + tx, s * q[0] + c * q[1] + ty);
    m = max(m, x);
    if (x > 1 + r * ht + dt + 1e-11) {
      cut = true;
      break;
    }
  }
  if (cut) return 0;
  if (m < 1 - 1e-11) {
    W[0] = th;
    W[1] = a;
    W[2] = b;
    return 1;
  }
  if (d == 0) return -1;
  int res = 0;
  for (int k = 0; k < 8; k++) {
    int r = go(Q, th + (k & 1 ? ht : -ht) / 2, a + (k & 2 ? ha : -ha) / 2, b + (k & 4 ? ha : -ha) / 2, ht / 2, ha / 2, d - 1);
    if (r == 1) return 1;
    if (r < 0) res = -1;
    if (res < 0) return -1;
  }
  return res;
}
int dec(const V &Q, int depth = 14) {
  nodes = 0;
  int n = 12;
  double T = M_PI / 3;
  int res = 0;
  for (int k = 0; k < n; k++)
    for (int i = 0; i < 8; i++)
      for (int j = 0; j < 8; j++) {
        int r = go(Q, (k + .5) * T / n, (i + .5) / 8, (j + .5) / 8, T / n / 2, 1. / 16, depth);
        if (r == 1) return 1;
        if (r < 0) res = -1;
      }
  return res;
}
int main(int c, char **v) {
  if (c < 2) {
    fprintf(stderr, "usage: check FILE [TRIES [SEED]]\n");
    return 2;
  }
  V P;
  double x, y;
  ifstream f(v[1]);
  while (f >> x >> y) P.push_back({x, y});
  double mx = 0, my = 0;
  for (auto &p : P) {
    mx += p[0] / P.size();
    my += p[1] / P.size();
  }
  for (auto &p : P) {
    p[0] -= mx;
    p[1] -= my;
  }
  int r = dec(P);
  printf("n=%zu full set: %s nodes %ld", P.size(),
         r == 1   ? "COVERED"
         : r == 0 ? "NOT covered by any rigid copy"
                  : "undecided",
         nodes);
  if (r == 1) printf(" theta=%.4f deg a=%.5f b=%.5f", W[0] * 180 / M_PI, W[1], W[2]);
  puts("");
  int T = c > 2 ? atoi(v[2]) : 0;
  if (r || !T) return 0;
  mt19937 g(c > 3 ? atoi(v[3]) : 1);
  map<int, int> h;
  size_t best = 99;
  for (int t = 0; t < T; t++) {
    vector<int> I(P.size()), o;
    iota(I.begin(), I.end(), 0);
    o = I;
    shuffle(o.begin(), o.end(), g);
    for (int i : o) {
      vector<int> J;
      V Q;
      for (int j : I)
        if (j != i) {
          J.push_back(j);
          Q.push_back(P[j]);
        }
      if (dec(Q, 9) == 0) I = J;
    }
    h[I.size()]++;
    if (I.size() < best) {
      best = I.size();
      printf("size %zu idx:", best);
      for (int i : I) printf(" %d", i);
      puts("");
      fflush(stdout);
    }
  }
  for (auto &k : h) printf("%d:%d ", k.first, k.second);
  puts("");
}
