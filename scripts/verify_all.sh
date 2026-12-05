#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

echo "=== 1. Verifying SHA-256 checksums ==="
(cd "$ROOT_DIR" && sha256sum -c SHA256SUMS.txt)

echo "=== 2. Building standalone zero-Mathlib Lean 4 library ==="
cd "$ROOT_DIR/lean"
lean --version
lake build

echo "=== 3. Running independent kernel replay (leanchecker --fresh) ==="
TARGETS=(
  tc0_capp.B2CircuitDAG
  tc0_capp.B2SchnorrLowerBound
  tc0_capp.B2LowerBound25n
  tc0_capp.B2WeightedLocal6Bound
  tc0_capp.B2HybridCAPP205
  tc0_capp.B2CampaignObstructions
  tc0_capp.ZakLazyNondeterministicHierarchy
  tc0_capp.WilliamsTransfer
  tc0_capp.B2MCSPBridge
  tc0_capp.MagnificationTransfer
  tc0_capp.B2MCSPLearningBridge
)
for mod in "${TARGETS[@]}"; do
  echo "--- leanchecker --fresh $mod ---"
  lake env leanchecker --fresh "$mod"
done

echo "ALL CHECKS PASSED."
