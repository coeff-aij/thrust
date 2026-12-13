#!/bin/sh
# A stand-in for THRUST_SOLVER when only the compiler's diagnostics matter (the spec-style lints):
# it answers `sat` to every query without solving it.
echo sat
