# math / treesearch

GPU search for long bad sequences of rooted trees (Friedman's weak tree(n) and TREE(k)).

- Env: `python3 -m venv .venv && .venv/bin/pip install -r requirements.txt` (CuPy + pip CUDA toolkit wheels; no system nvcc needed).
- Tests: `.venv/bin/python -m pytest -q tests` (GPU embedding matrix vs CPU reference; tree(1)=2, tree(2)=5, TREE(1)=1, TREE(2)=3).
- Experiments: `.venv/bin/python -m treesearch.cli weak --n 3 --cap 10 --verify` (exhaustive) or add `--beam 20000`; `... TREE --labels 3 --cap 6 --beam 20000`. Outputs go in `runs/`.
- "cap" = max tree size in the universe; capped results are lower bounds of the uncapped value, and exact when `length + n + 1 <= cap`.
- Hybrid tools (`treesearch/hybrid.py`): `openings(n, j)` = all non-dominated length-j openings; `enumerate_downset(N, labels, F)` = trees avoiding F (fast, leaf-extension); `exact_tail(n, F, k)` = exact remaining length after F starting at index k (exhaustive + dominance, cap auto-raised).
- Experiments: `PYTHONPATH=. .venv/bin/python experiments/endgame_formulas.py`, `experiments/tree3_openings.py`, `python -m treesearch.hybrid --depth 3 --cap 24`.
- Wall: bitset states need universe size ~ cap^2; exact values beyond ~150 need a parameter-space (skeleton + chain lengths) solver.
- Parameter-space games (`treesearch/params.py`, `treesearch/vgame.py`): after (()()()) ((()())()) the rest is exactly paths + V(s;x,y) (tested vs tree embeddings, `tests/test_params.py`). `ParamUniverse` plugs into `gpu.Searcher`. `lam(b)` = one-plane value (exact for b<=14), `plane_ordered(m, top)` = strategy value, `strategy(m, top)` = explicit sequence.
- `gpu.verify_bad_sequence(trees, n)` checks long explicit sequences on the GPU (universe built from their subtrees).
- Slow exact checks: `experiments/long_checks.py` (lam(14) took ~35 min; lam(15) runs out of GPU memory).
- Proofs (`proofs/*.md`) and their machine checks: `check_plane_theorem.py`, `check_multiplane.py`, `rays.py`, `check_rays.py`, `schedules.py`, `check_quadrant.py`, `side_first_moves.py` (GPU). Run each with `PYTHONPATH=. .venv/bin/python proofs/<name>.py`.
- Re-run every proof check: `bash proofs/run_all.sh` (~3 min; logs in runs/check_*.log). Write-up: proofs/WRITEUP.md.
- Independent checker: proofs/certcheck.py + proofs/cert/certcheck.c (build: `gcc -O2 -o proofs/cert/certcheck proofs/cert/certcheck.c`). Certificates: `proofs/certify.py side|wide|stageA`; structure cross-check: `proofs/crosscheck_structure.py`.
- Lean 4 (v4.36.0, no Mathlib) is installed repo-locally in `.elan/` (~3 GB); use it with `source lean/env.sh` (sets ELAN_HOME and PATH; nothing in ~ or shell profiles). Lean sources go in `lean/`.
- Lean checker: `source lean/env.sh && cd lean && lake build` builds `.lake/build/bin/certcheck` (verified `Cert.check`, theorem `Cert.sound`) and `bench` (phase timings on a certificate file). `TREECERT_LEAN=1` makes proofs/certcheck.py also run it; `TREECERT_KEEP=dir` keeps certificate files.
- Full Lean proof (complete): `lean/TreeCert/Assembly.lean` proves `tree3_upper` (every `Bad 3` sequence has <= 3*2^48-8 trees); no `sorry`. Check with `printf 'import TreeCert\n#print axioms tree3_upper\n' > /tmp/ax.lean && lake env lean /tmp/ax.lean` (only propext, Classical.choice, Quot.sound and native_decide axioms). The lower bound is proved independently, outside Lean. Structure: `Openings.lean` (`opening_reduction` to 97 openings), `Bridge.lean` (`Model`, `model_bound`), per-opening files listed in proofs/WRITEUP.md ("Lean proof of the upper bound"). Cold build ~10 min, mostly `checks20_ok` (native_decide, `Op20Check.lean`). Never evaluate a phase-multiset potential with two or more untouched triangles/quadrants (phase lists grow with the limit and exhaust memory). Arithmetic tip: `grind` proves ring identities; for inequalities, expand products into atoms and use `omega`; `omega` does not see through `let`, so use `obtain ⟨n, hn⟩ : ∃ n, n = ...`.

- Paper: `proofs/paper/tree3.tex` (+ compiled `tree3.pdf`, 12 pp, amsart, author blank). No system TeX: compile with a standalone Tectonic binary, e.g. download tectonic 0.15.0 (x86_64-unknown-linux-musl) to /tmp/tect and run `/tmp/tect/tectonic -X compile --outdir /tmp/tect/out proofs/paper/tree3.tex`. Numbers in the paper are those checked in Lean unless marked as Python/exhaustive-search values.
