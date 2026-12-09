#!/usr/bin/env bash
# Re-run every machine check used by the proof. Usage: bash proofs/run_all.sh  (from the repo root)
set -u
export PYTHONPATH=.
PY=.venv/bin/python
fail=0
run() {
  local name=$1; shift
  local t0=$(date +%s)
  if "$@" > "runs/check_${name}.log" 2>&1; then
    echo "PASS  ${name}  ($(( $(date +%s) - t0 ))s)  $(grep -v Warning runs/check_${name}.log | tail -1)"
  else
    echo "FAIL  ${name}  (see runs/check_${name}.log)"; fail=1
  fi
}
run tests            $PY -m pytest -q tests
run plane_theorem    $PY proofs/check_plane_theorem.py
run multiplane       $PY proofs/check_multiplane.py
run side_first_moves $PY proofs/side_first_moves.py 1,2,1 1,3,1 2,2,1 1,4,1 1,2,2
run rays             $PY proofs/rays.py
run check_rays       $PY proofs/check_rays.py
run schedules        $PY proofs/schedules.py
run check_quadrant   $PY proofs/check_quadrant.py
run gap2_exact       $PY proofs/gap2_exact.py 1500
run components       $PY proofs/check_components.py
run gap2_bags        $PY proofs/gap2_bags.py
run opening_tri      $PY proofs/check_opening_tri.py
run two_openings     $PY proofs/check_two_openings.py
run atop             $PY -u proofs/check_atop.py
run independent      $PY proofs/independent_check.py
run tie_line         $PY proofs/check_tie_line.py
run last_model       $PY proofs/last_opening.py
run last_stageB      $PY proofs/last_stageB.py
run last_stageB_ineq $PY proofs/check_last_stageB.py
run last_stageA      $PY proofs/last_stageA.py
run last_profiles    $PY proofs/last_profiles.py
run stageA_profiles  $PY proofs/stageA_profiles.py
run crosscheck       $PY proofs/crosscheck_structure.py
run wide_models      $PY proofs/check_wide_models.py
run cert_stageA      $PY proofs/certify.py stageA
run cert_side        $PY proofs/certify.py side
run cert_wide        $PY proofs/certify.py wide
exit $fail
