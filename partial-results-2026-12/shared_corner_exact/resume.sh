#!/bin/sh
# usage: resume.sh file lo hi sizes T out   -- runs exact_sub one pattern at a time, skipping indices already in out
f=$1; lo=$2; hi=$3; sz=$4; T=$5; out=$6
i=$lo
while [ $i -lt $hi ]; do
  if ! grep -q "^$i " $out 2>/dev/null; then python3 exact_sub.py $f $i:$((i+1)) $sz $T >> $out; fi
  i=$((i+1))
done
echo FIN >> $out
