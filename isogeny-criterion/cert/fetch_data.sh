#!/bin/sh
# Download the a_p lists of J. Cremona's elliptic curve data (conductors 1..499999) at a fixed revision.
# usage: sh fetch_data.sh DATA_DIR
set -e
REV=6fedd3ab463a70e52061ebc0b04832ad19fd2e01
D="$1"; mkdir -p "$D/aplist"
a=0
while [ $a -lt 50 ]; do
  lo=$((a*10000)); hi=$((lo+9999))
  if [ $a -eq 0 ]; then name="aplist.00000-09999"; else name="aplist.${lo}-${hi}"; fi
  [ -s "$D/aplist/$name" ] || curl -sS -L -o "$D/aplist/$name" "https://raw.githubusercontent.com/JohnCremona/ecdata/$REV/aplist/$name"
  a=$((a+1))
done
(cd "$D/aplist" && shasum -a 256 -c "$OLDPWD/aplist.sha256")
