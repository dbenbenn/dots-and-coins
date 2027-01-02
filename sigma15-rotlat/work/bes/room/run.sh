mkdir -p /tmp/x/m
# run.sh G A B N [TAG]
S=~/claude/disk42-search/fifteen/rotlat/scans; python3 ~/claude/disk42-search/fifteen/rotlat/bes/room/genJ.py "$@"; cd $S
LEAN_PRIORITY=8 LEAN_PATH=$S/lib lean -j 1 --load-dynlib=$S/libbes.so /tmp/x/m/$1$5.lean
