#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake env lean -DwarningAsError=true Tails.lean
lake env lean -DwarningAsError=true Blocks.lean
