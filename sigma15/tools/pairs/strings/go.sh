#!/usr/bin/env bash
# go.sh PROG: sync, build and run a test program; output in scratch/PROG.out
cd "$(dirname "$0")"; ./sync2.sh; rm -f $1.exe
timeout 600 ../build.sh . $1 NatN Num NumS NumU SxPNum SxPGeo SxPTan SxPReg SxPCell PrDef PrDefS SxPStr Core DataF DataN $( [ $1 = Q1 ] || echo QT ) $( [ $1 = Q4 ] && echo DataD ) 2>&1 | rg -A5 error; [ -e $1.exe ] && ./$1.exe > scratch/$1.out; cat scratch/$1.out | head -${N:-80}
