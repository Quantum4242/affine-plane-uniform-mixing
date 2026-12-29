# Uniform Mixing and Sampling Rigidity in Weighted Affine-Plane Quantum Walks

Private publication candidate; not yet publicly released or submitted. English and Chinese research manuscripts, source, exact illustrative tests, and Lean proof.

## Main result
Over every finite field of order q, paired real rationally independent energies with positive multiplicities a_j, A=sum a_j and 2A<=q give connected loopless real signed-weight Hamiltonians of rational gap rank d>=2. Both instantaneous and Borel-random-time exact uniform mixing exist iff q<4A. Both approximate notions exist iff q<=4A. A conserved-line witness forces every exact observation law to be concentrated on a countable set of instantaneous mixing times; no nonatomic law works. For every admissible time set, exact and approximate local average mixing are equivalent to the corresponding global instantaneous notions, with a quantitative two-observable conversion; see AffineTransfer. This does not classify all weighted or unweighted graphs.

- English: papers/affine-mixing-en.pdf
- 中文：papers/affine-mixing-zh.pdf
- Core theorem: lean/PairedMaster.lean, declaration PairedMaster.four_mixing_thresholds.
- Spectrum, support rigidity, arbitrary Borel time laws: PairedSpectrum, AffineAtomic, AffineBorel.
- Arithmetic in manuscript Section 5 is an analytic proof; not claimed to be part of the Lean-certified theorem.

## Reproduce
On Linux, run `bash scripts/verify.sh` (pinned Lean v4.36.0 and Mathlib, includes a fresh 52-module build and stock leanchecker replay). Internet access is required on a new machine to download dependencies. `python tests/check_threshold.py` uses SymPy. The local package was freshly compiled and replayed; the previous 51-module package passed both GitHub verification jobs. The expanded 52-module revision requires its own CI before public release.

The package contains a minimal reviewed dependency closure rather than the entire private research history. Compared with the previous private proof, AffineLateSign extracts the unconditional density/continuity interface from earlier research; it avoids bringing in the Schanuel-dependent development. The actual threshold statements are unchanged. All 52 modules were rebuilt from source using only Mathlib objects (no imported project compilation objects) and replayed with the stock Lean checker.

## Attribution and boundaries
See REVIEW.md and RIGHTS.md. The classical affine scheme, static Hadamard framework and approximate-local eigenvector obstruction are prior mathematics. The paired-spectral dynamical threshold and random-time support rigidity form the central candidate contribution. AI-assisted research; neither GitHub release nor Lean verification constitutes journal peer review.
