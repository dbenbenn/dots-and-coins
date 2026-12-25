// The search of free.cpp from one chosen start shape, optionally with a symmetry that is kept until the search is stuck.
// Best result over all shapes: 38 points, so the 37 of free.cpp stand.
// usage: ./shapes SEED HOURS OUTDIR SHAPE N
//   SHAPE: t2.3 two disks of points at distance 2.3; h2.4 three; d1.4 one disk of radius 1.4; a1.0 ring; s4 strip of
//   length 4; p2.5 disk plus outliers up to 2.5 away; C3_1.2 3-fold symmetric, radius 1.2; D2_1.5 the same with mirrors
// build: g++ -O3 -march=native -std=c++20 -o shapes shapes.cpp -I$HIGHS/include/highs -L$HIGHS/lib -lhighs
#include "common.hpp"

static S shape(const string &k, int n) {
  S Q;
  auto disk = [&](double x, double y, double r, int m) {
    for (int i = 0; i < m; i++) {
      double a = r * sqrt(U()), t = U(0, 2 * M_PI);
      Q.push_back({x + a * cos(t), y + a * sin(t)});
    }
  };
  auto num = [&](size_t p) { return atof(k.substr(p).c_str()); };
  if (k[0] == 't') {
    double d = num(1);
    disk(-d / 2, 0, .95, n / 2);
    disk(d / 2, 0, .95, n - n / 2);
  } // t2.3 two disks
  else if (k[0] == 'h') {
    double d = num(1);
    for (int i = 0; i < 3; i++) disk(d / S3 * cos(2 * M_PI * i / 3), d / S3 * sin(2 * M_PI * i / 3), .95, n / 3 + (i < n % 3));
  } // h2.4 three disks
  else if (k[0] == 'd')
    disk(0, 0, num(1), n); // d1.4 one big disk
  else if (k[0] == 'a') {
    double r = num(1);
    for (int i = 0; i < n; i++) {
      double a = r + U(-.25, .25), t = U(0, 2 * M_PI);
      Q.push_back({a * cos(t), a * sin(t)});
    }
  } // a1.0 ring
  else if (k[0] == 's') {
    double l = num(1);
    for (int i = 0; i < n; i++) Q.push_back({U(-l / 2, l / 2), U(-.5, .5)});
  } // s4 strip
  else if (k[0] == 'p') {
    double r = num(1);
    disk(0, 0, .98, n - 8);
    for (int i = 0; i < 8; i++) {
      double a = U(1.02, r), t = U(0, 2 * M_PI);
      Q.push_back({a * cos(t), a * sin(t)});
    }
  } // p2.5 disk + outliers
  else {
    MIR = k[0] == 'D';
    SM = k[1] - '0';
    double r = num(3);
    int o = ord();
    for (int i = 0; i < n / o; i++) {
      double a = r * sqrt(U()), t = U(0, 2 * M_PI);
      for (int g = 0; g < o; g++) Q.push_back(act(g, a * cos(t), a * sin(t)));
    }
    if (U() < .5 && o > 1) Q.push_back({0, 0});
  } // C3_1.2, D2_1.5
  return Q;
}
int main(int c, char **v) {
  if (c < 6) {
    fprintf(stderr, "usage: shapes SEED HOURS OUTDIR SHAPE N\n");
    return 2;
  }
  int seed = atoi(v[1]);
  R.seed(seed * 7919 + 13);
  double t0 = now();
  DEAD = t0 + 3600 * atof(v[2]);
  string D = v[3], K = v[4];
  int N0 = atoi(v[5]);
  fs::create_directories(D);
  int run = 0;
  while (now() < DEAD) {
    run++;
    int gm = 99;
    vector<pair<double, string>> B;
    for (auto &e : fs::directory_iterator(D)) {
      string n = e.path().filename();
      if (n.size() < 4 || n.substr(n.size() - 4) != ".txt") continue;
      int m = atoi(n.c_str());
      double r = atof(n.substr(n.find('_') + 1).c_str());
      gm = min(gm, m);
      B.push_back({m * 10 - r, e.path()});
    }
    sort(B.begin(), B.end());
    S Q;
    SM = 1;
    MIR = 0;
    bool fresh = B.empty() || U() < .35;
    string kind = K;
    if (!fresh) {
      int k = min<int>(B.size(), 8);
      if (!rd(B[(int)(k * U() * U())].second, Q)) continue;
      double s = LG(1e-4, .05);
      for (auto &q : Q) {
        q[0] += s * G();
        q[1] += s * G();
      }
      kind += "/best";
    } else
      Q = shape(K, N0);
    Pool P;
    V w;
    double r;
    bool ok = settle(Q, P, w, r, .05, 60);
    double best = r;
    int fail = 0;
    auto say = [&](const char *k) {
      printf("s%d run %d %s %s o%d n %zu r %.6f rad %.2f %.0fs\n", seed, run, kind.c_str(), k, ord(), Q.size(), r, rad(Q),
             now() - t0);
      fflush(stdout);
    };
    say(ok ? "start-ok" : "start");
    while (now() < DEAD) {
      int o = ord();
      if (ok) {
        ok = false;
        if (o == 1) center(Q);
        char nm[200];
        snprintf(nm, 200, "%s/%zu_%.6f_s%d_%d.txt", D.c_str(), Q.size(), r, seed, run);
        if ((int)Q.size() <= gm) {
          ofstream f(string(nm) + ".t");
          f.precision(9);
          for (auto &q : Q) f << q[0] << " " << q[1] << "\n";
          f.close();
          fs::rename(string(nm) + ".t", nm);
          gm = Q.size();
        }
        say("OK");
        if (w.size() != Q.size()) w.assign(Q.size(), 1.);
        int no = Q.size() / o, k = 0;
        double b = 1e9;
        for (int i = 0; i < no; i++) {
          double e = 0;
          for (int g = 0; g < o; g++) e += w[i * o + g];
          e *= exp(.5 * G());
          if (e < b) {
            b = e;
            k = i;
          }
        }
        Q.erase(Q.begin() + k * o, Q.begin() + (k + 1) * o);
        P.clear();
        ok = settle(Q, P, w, r, .05, 60);
        best = r;
        fail = 0;
        if (!ok) say("drop");
        continue;
      }
      int lim = o > 1 ? 10 : 25;
      if (best < (Q.size() > 40 ? .97 : .985) || fail >= lim) {
        if (o > 1) { // release the symmetry: put the best set back, break ties slightly
          say("release");
          bool got = false;
          vector<pair<double, string>> M;
          for (auto &e : fs::directory_iterator(D)) {
            string n = e.path().filename();
            if (n.find("_s" + to_string(seed) + "_" + to_string(run) + ".txt") != string::npos)
              M.push_back({atoi(n.c_str()) - atof(n.substr(n.find('_') + 1).c_str()), e.path()});
          }
          sort(M.begin(), M.end());
          SM = 1;
          MIR = 0;
          if (!M.empty()) got = rd(M[0].second, Q);
          if (!got) break;
          for (auto &q : Q) {
            q[0] += .003 * G();
            q[1] += .003 * G();
          }
          P.clear();
          ok = settle(Q, P, w, r, .03, 60);
          best = r;
          fail = 0;
          continue;
        }
        break;
      }
      S q = Q;
      Pool P2;
      V w2;
      double r2 = 0;
      int no = q.size() / o;
      if (U() < .5) {
        double s = LG(.01, .15);
        int m = 1 + R() % 6;
        for (int z = 0; z < m; z++) {
          int i = o * (R() % no);
          q[i][0] += s * G();
          q[i][1] += s * G();
        }
      } else {
        int i = 0;
        double b = 1e9;
        for (int j = 0; j < no; j++) {
          double e = (w.size() == q.size() ? w[j * o] : 1) * exp(G());
          if (e < b) {
            b = e;
            i = j;
          }
        }
        int j = R() % no;
        q[i * o] = {q[j * o][0] + .25 * G(), q[j * o][1] + .25 * G()};
      }
      expand(q);
      ok = settle(q, P2, w2, r2, .03, 40);
      if (ok || r2 > best + 1e-6) {
        Q = q;
        P = P2;
        w = w2;
        best = r = r2;
        fail = 0;
      } else
        fail++;
    }
    r = best;
    say("end");
  }
}
