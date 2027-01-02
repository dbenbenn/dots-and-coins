#!/bin/sh
cd "$(dirname "$0")"; for p in loss1:libloss loss5:libloss5 adapt2:libadapt2; do g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC ${p%%:*}.cpp -o ${p##*:}.so; done
