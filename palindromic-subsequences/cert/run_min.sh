#!/bin/zsh
# prints n, m(n)=min LPS, count of minimizers with first letter 1, 4m-3(n-2)
for n in $(seq $1 $2); do
  T=$(( (2*(n-2)+2)/3 )); [ $T -lt 1 ] && T=1
  while true; do
    out=$(./minlps $n $T | tail -1)
    c=$(echo $out | sed 's/.*count(first=1)=\([0-9]*\).*/\1/')
    if [ "$c" != "0" ]; then echo "n=$n m=$T cnt=$c slack4=$(( 4*T-3*(n-2) )) ex=$(./minlps $n $T | head -1)"; break; fi
    T=$((T+1))
  done
done
