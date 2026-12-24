#!/bin/sh
# refute-goals-together.sh <with-70707> <other> <query>: refutes a query of several goals, and
# answers one of a single goal <with-70707> when that number is in it and <other> when not.
if [ "$(grep -c ' false)))$' "$3")" -gt 1 ]; then echo unsat
elif grep -q 70707 "$3"; then echo "$1"
else echo "$2"; fi
