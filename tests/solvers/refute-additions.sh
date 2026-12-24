#!/bin/sh
# Refutes a query with an addition, and does not decide any other.
if grep -q '(+ ' "$1"; then echo unsat; else echo unknown; fi
