#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

CERT_BIN="$ROOT_DIR/data/c91_int_R60854.bin"

if [ -x /usr/bin/python3 ]; then
  SYS_PY="/usr/bin/python3"
else
  SYS_PY="$(command -v python3)"
fi

echo "======================================================================"
echo "  C_91 CERTIFIED UPPER BOUND VERIFICATION SUITE (7 GATES)"
echo "  Target: C_91 <= 30833172 / 100000000 = 0.30833172 < 0.308332"
echo "  Improves Rosenfeld (2024) 0.315514 by -0.00718228"
echo "======================================================================"

echo ""
echo "[Gate 1/7] Comment-stripped Pure Lean 4.36.0 static hygiene audit..."
"$SYS_PY" "$ROOT_DIR/scripts/check_lean_static.py" "$ROOT_DIR/lean"

echo ""
echo "[Gate 2/7] Zero-float Python verifier + Lean Spec cross-check + tamper controls..."
"$SYS_PY" "$ROOT_DIR/scripts/verify_c91a_python.py" "$CERT_BIN" --check-lean "$ROOT_DIR/lean/C91a/Spec.lean"

echo ""
echo "[Gate 3/7] Strict zero-float C++17 verifier (-O3 -Wall -Wextra -Werror) + MC soundness..."
TMP_BIN="$(mktemp /tmp/verify_int_cert.XXXXXX)"
trap 'rm -f "$TMP_BIN" "${TMP_AX:-}"' EXIT
c++ -O3 -Wall -Wextra -Werror -std=c++17 "$ROOT_DIR/src/verify_int_cert.cpp" -o "$TMP_BIN"
"$TMP_BIN" "$CERT_BIN"

echo ""
echo "[Gate 4/7] Pure Lean 4.36.0 (Init-only) lake build (zero errors, zero warnings)..."
cd "$ROOT_DIR/lean"
BUILD_OUT="$(lake build 2>&1)"
echo "$BUILD_OUT"
if echo "$BUILD_OUT" | grep -qiE "(^warning:|error:)"; then
  echo "FAIL: lake build emitted warnings or errors"
  exit 1
fi

echo ""
echo "[Gate 5/7] Standalone Lean 4.36.0 kernel replay: lake env leanchecker -v C91a..."
lake env leanchecker -v C91a

echo ""
echo "[Gate 6/7] Axiom audit (#print axioms) on all headline theorems..."
TMP_AX="$(mktemp /tmp/c91a_axioms.XXXXXX.lean)"
cat > "$TMP_AX" <<'EOF'
import C91a
#print axioms C91a.exists_validEdit_ed
#print axioms C91a.master_finite_n_bound
#print axioms C91a.c91a_finite_n_record
#print axioms C91a.c91a_strict_upper_bound
#print axioms C91a.beats_r2024_record
EOF
AX_OUT="$(lake env lean "$TMP_AX" 2>&1)"
echo "$AX_OUT"
if echo "$AX_OUT" | grep -qiE "(sorryAx|ofReduceBool|trustCompiler|error:)"; then
  echo "FAIL: forbidden axiom detected!"
  exit 1
fi
if ! echo "$AX_OUT" | grep -q "'C91a.beats_r2024_record' does not depend on any axioms"; then
  echo "FAIL: beats_r2024_record should depend on zero axioms"
  exit 1
fi

echo ""
echo "[Gate 7/7] SHA-256 manifest integrity check (SHA256SUMS.txt)..."
cd "$ROOT_DIR"
shasum -a 256 -c SHA256SUMS.txt

echo ""
echo "======================================================================"
echo "  ALL 7/7 VERIFICATION GATES PASSED (EXIT 0)"
echo "======================================================================"
