#!/usr/bin/env bash
set -eu
sources=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?Supply the path to the pinned formal-conjectures checkout}" && pwd)
cd "$project"
expected=0df444a360eaa60ab8c11dca51a86af692955474
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$expected"
export PATH="$(lake env printenv PATH)"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean --version
python3 "$sources/verify-excision.py"
