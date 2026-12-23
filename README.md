# Two-Stage Online Quadratic Allocation with Recourse

Patrick S J Loughran · Research manuscript and reproducibility materials

[Preprint v1.1.0](paper/preprint.pdf) · [Zenodo v1.1.0](https://doi.org/10.5281/zenodo.25562347) · [Zenodo v1.0.0, 23 December 2026](https://doi.org/10.5281/zenodo.25558782) · [Anonymous paper](paper/anonymous.pdf) · [Source](paper/main.tex) · [Measurements](experiments/results.json)

How much does moving reserved work help when demand is unknown? Exact threshold testing at a supplied plan is NP-complete for unrestricted types. Both evaluation and policy optimization admit fully polynomial approximation schemes. Exact hardness of optimizing the plan itself remains open here.

| Paper | Artifact | Scope |
|---|---|---|
| 1–2 | curve.py, plot_curve.py | Plateau controls, scalar feasibility and numerical plot |
| 3 | separate.py, lean/Structure.lean | Two-price enumeration and structural lemmas |
| 4 | hardness_check.py, lean/Hardness.lean | Partition instances, continuous equivalence and encoding |
| 5 | approx.py, oracle.py, ellipsoid.py, lean/Theorem5.lean | Approximate oracle and outer search, formal lemmas including DP and conditional guarantees |
| Computational checks | benchmark.py, check_results.py | Timings and exact sign checks at saved bracket endpoints |

## Version notes

Version 1.1.0 spells out the cap domain in Theorem 1 and the ratio-weighted comparator perturbation in Theorem 2. Theorem 4 already supplies rational bisection and distinguishes testing a supplied plan from optimizing one. The [original PDF](paper/v1.0.0/preprint.pdf) retains its version-specific DOI. The citation file identifies the revised v1.1.0 deposit.

The [companion Lean project](https://github.com/PhatDot1/quadratic-separation-lean) proves rational threshold existence and the normalized primal equivalence for all positive integer inputs. Its final theorem quantifies over every admissible response. Polynomial bit bounds remain a paper proof.

## Replay

From this directory use Python 3.11+ with assertions enabled and only the standard library. The recorded run used CPython 3.14.3 on Windows x86-64.

    python -B verify.py --only python
    python -B plot_curve.py
    python -B benchmark.py experiments/replay.json

The first two commands check the archived results and figure without repeating the timed searches. The third is a separate, slower experiment. Allow several minutes. Each policy subprocess has a 180-second limit including exact certification. A timeout is recorded explicitly. Compare rational fields on completed runs, allowing times to vary. The timings array reports three raw observations and their median per full threshold query setting. Policy seconds time the search once. The bracket test checks saved plans against the planar solver independently of the approximate oracle. It does not certify the running time or independently recompute the optimum lower bound.

Use Lean 4.36.0 with mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. With an existing compiled cache, set LEAN_PATH to the path-separated list of dependency .lake/build/lib/lean directories and optionally LEAN to the matching executable. Then run

    python -B verify.py --only lean
    python -B verify.py

The second command combines the Lean and Python suites. With the pinned packages already built in a local Lake workspace, use `lake env python -B verify.py`. The checker expects 9, 18 and 31 axiom reports respectively, each using only propext, Classical.choice and Quot.sound. The proofs do not certify the Python programs, Turing complexity or the whole manuscript.

## Typesetting and integrity

From paper/ run each command twice with pdfLaTeX, TikZ, setspace, microtype, booktabs, hyperref and AMS packages installed.

    pdflatex -no-shell-escape anonymous.tex
    pdflatex -no-shell-escape preprint.tex

The included tables and plot allow offline compilation. Regenerate the policy rows and coordinates from the repository root with `python -B check_results.py --write` and `python -B plot_curve.py --write`. PDF metadata and wall times can vary. Check archived file bytes before rebuilding with `sha256sum -c SHA256SUMS`.

MIT covers code, proofs and experiment data. The Zenodo edition carries its own license. See paper/RIGHTS.md. OpenAI Codex agents assisted with the mathematics, formalization, implementation and writing.
