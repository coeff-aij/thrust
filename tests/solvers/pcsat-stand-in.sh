#!/bin/sh
# Reads PCSat's declarations: turns them into `z3`'s and runs `z3`, so that it refutes as PCSat
# would and gives no refutation.
query=$(mktemp)
sed 's/(declare-dep-exists-fun \([^ ]*\) () /(declare-fun \1 /' "$1" > "$query"
z3 fp.engine=spacer -smt2 "$query"
status=$?
rm -f "$query"
exit $status
