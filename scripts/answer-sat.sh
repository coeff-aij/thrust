#!/bin/sh
# Only for collecting lint suggestions: a stand-in for THRUST_SOLVER that answers `sat` to every
# query without solving it. Its output is never a verification result.
echo sat
