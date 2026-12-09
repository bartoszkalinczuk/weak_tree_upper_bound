# Source this to use the repo-local Lean install:  source lean/env.sh
export ELAN_HOME="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)/.elan"
export PATH="$ELAN_HOME/bin:$PATH"
