# sm.sh X : compiles bes/sample/X.lean (module X) with the native program
cd /home/claude/claude/prove2me_workspace; S=/home/claude/claude/disk42-search/fifteen/rotlat/bes/sample; mkdir -p /tmp/smo
time LEAN_PRIORITY=8 LEAN_PATH=$(lake env printenv LEAN_PATH):/tmp/smo /home/claude/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean --load-dynlib=/tmp/libbes.so -R $S -o /tmp/smo/$1.olean $S/$1.lean
