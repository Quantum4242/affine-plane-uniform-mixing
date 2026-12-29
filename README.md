# Uniform Mixing and Sampling Rigidity in Weighted Affine-Plane Quantum Walks

Public research preprint · 29 December 2026 · [Release v1.0.0](https://github.com/Quantum4242/affine-plane-uniform-mixing/releases/tag/v1.0.0). English and Chinese research manuscripts, source, exact illustrative tests, and Lean proof.

## Main result
Over every finite field of order q, paired real rationally independent energies with positive multiplicities a_j, A=sum a_j and 2A<=q give connected loopless real signed-weight Hamiltonians of rational gap rank d>=2. Both instantaneous and Borel-random-time exact uniform mixing exist iff q<4A. Both approximate notions exist iff q<=4A. A conserved-line witness forces every exact observation law to be concentrated on a countable set of instantaneous mixing times; no nonatomic law works. For every admissible time set, exact and approximate local average mixing are equivalent to the corresponding global instantaneous notions, with a quantitative two-observable conversion; see AffineTransfer. This does not classify all weighted or unweighted graphs.

- [English paper (PDF)](papers/affine-mixing-en.pdf) · [LaTeX](papers/affine-mixing-en.tex)
- [中文论文 (PDF)](papers/affine-mixing-zh.pdf) · [LaTeX](papers/affine-mixing-zh.tex)
- Core theorem: [`PairedMaster.four_mixing_thresholds`](lean/PairedMaster.lean).
- Spectrum, support rigidity, arbitrary Borel time laws: [PairedSpectrum](lean/PairedSpectrum.lean), [AffineAtomic](lean/AffineAtomic.lean), [AffineBorel](lean/AffineBorel.lean).
- Arithmetic in manuscript Section 5 is an analytic proof; not claimed to be part of the Lean-certified theorem.

## Relationship to the general spectral decision theory

The subsequent [QWM-06 general decidability paper](https://github.com/Quantum4242/quantum-uniform-mixing-decidability) gives finite existence tests for exact global instantaneous and random-time uniform mixing for arbitrary finite algebraic Hermitian matrices. This affine-plane paper gives the explicit family-specific thresholds, includes both approximate notions, and proves rigidity of every exact sampling law and the allowed-time-set transfer. Those stronger structural and resource conclusions are not consequences of the general YES/NO criterion alone. The results are complementary, not duplicate classification claims.

## Reproduce
On Linux, run `bash scripts/verify.sh` (pinned Lean v4.36.0 and Mathlib, includes a fresh 52-module build and stock leanchecker replay). Internet access is required on a new machine to download dependencies. `python tests/check_threshold.py` uses SymPy. The local package was freshly compiled and replayed. Both the Lean and exact-check jobs passed for the expanded 52-module revision in [GitHub Actions run 52459338210](https://github.com/Quantum4242/affine-plane-uniform-mixing/actions/runs/52459338210).

The package contains a minimal reviewed dependency closure rather than the entire private research history. Compared with the previous private proof, AffineLateSign extracts the unconditional density/continuity interface from earlier research; it avoids bringing in the Schanuel-dependent development. The actual threshold statements are unchanged. All 52 modules were rebuilt from source using only Mathlib objects (no imported project compilation objects) and replayed with the stock Lean checker.

## Attribution and boundaries
See [REVIEW.md](REVIEW.md), [VERIFICATION.md](VERIFICATION.md), and [RIGHTS.md](RIGHTS.md). The classical affine scheme, static Hadamard framework and approximate-local eigenvector obstruction are prior mathematics. The paired-spectral dynamical threshold and random-time support rigidity form the central contribution. AI-assisted research; neither GitHub release nor Lean verification constitutes journal peer review.
