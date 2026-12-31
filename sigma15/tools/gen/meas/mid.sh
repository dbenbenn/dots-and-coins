G=/tmp/sigma15-native/gen; Y=~/claude/disk42-search/fifteen/.pyenv/bin/python3; cd ~/claude/disk42-search/fifteen
for s in CA2 AA3 DE2 DC2 BB4; do $Y -u $G/few.py $G/zv m$s 6; done; echo END
