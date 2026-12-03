#!/bin/sh
# Hostile search: a polygon with the given caps in which XCAP (number or 'all') cross-cap pairs have two apexes.
# usage: run_xcap.sh n W caps xcap [K]
cd $ERDOS_ROOT/agent_runs/gmin
PY=../tests_abc/venv/bin/python
n=$1; W=$2; CAPS=$3; X=$4; K=${5:-0}; tag=xcap_n${n}_$(echo $CAPS | tr ',' '-')_$X
r=0
while [ $r -lt $W ]; do
  XCAP=$X CAPS=$CAPS PREFIX=$K ISO_S=1 NUMSCREEN=1 SINGULAR=/opt/homebrew/bin/Singular LAMLIB=0 nohup $PY code/gmin_iso_caps.py $n 0 runs/$tag --allmax --r $r --W $W > ${tag}_w$r.out 2>&1 &
  r=$((r+1))
done
echo "$(date -u +%FT%TZ) started $tag on $W workers (gmin_iso_caps.py XCAP=$X CAPS=$CAPS PREFIX=$K)" >> jobs.log
