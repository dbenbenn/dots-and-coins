#!/usr/bin/env bash
# long.sh: long adversarial runs of the cubic inequalities, side by side
export STEPS=${STEPS:-3000} HS=32768; ./batch.sh ${1:-.75} 3600 3 <<X
Lc16 c 16
Lc17 c 17 SEED=2
Lc18 c 18 SEED=3
Lm16 =1,m,n,mm,mn,nn,mmm,mmn 16 SEED=4
X
