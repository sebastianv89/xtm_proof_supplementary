#!/bin/sh
# Verify the whole development from scratch (~20s).
cd "$(dirname "$0")"
rm -f XtM.eco
easycrypt compile XtM.ec 2>&1 | tr '\r' '\n' | grep -v 'frag\|^ *$'
