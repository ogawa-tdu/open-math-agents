#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p build/OMAStatements
export LEAN_PATH="$PWD/build${LEAN_PATH:+:$LEAN_PATH}"
for module in OMAStatements/S_wp_hodge_conjecture HodgeFourfold HodgeSegreFourfold HodgeNormalizeTwo HodgeSurfaceClasses HodgeSurfaceCarriers HodgeShufflePaths HodgeSegreHyperplane HodgeRulingClasses HodgeProductCapClasses HodgeSegreSpanning HodgeMiddleProjections HodgeSegreSlice HodgeCurveEvaluation HodgeEmbeddedCaps HodgeProductAssembly HodgeSurfaceIndependence HodgePlaneCells HodgeShuffleHomology HodgeProjectiveLineCycle HodgeProjectiveLineQuotient HodgeSegreBridge HodgePullOnCarrier HodgeLineProductCap HodgeQuadraticCycle HodgeQuadraticDegree HodgeQuadraticBridge; do
  lean -R . -o "build/$module.olean" "$module.lean"
done
lean -R . Audit.lean
