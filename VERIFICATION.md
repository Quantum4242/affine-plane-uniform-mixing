# Local verification

- Lean 4.36.0 at commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
- Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- A clean source closure of 52 modules compiled using pinned Mathlib objects only. All 52 stock leanchecker invocations completed with status zero.
- 184 explicit declaration axiom reports were reviewed; all mention only propext, Classical.choice and Quot.sound (or a subset).
- Both exact and approximate IUM and UAM conclusions use actual matrix exponential semantics. Arbitrary Borel time measures are included; no additional axiom is introduced.
- Analytic Section 5 uses standard transcendence theorems; arbitrary-rank character exclusion explicitly assumes Schanuel. These arithmetic consequences are not represented as end-to-end Lean verified.
- Exact finite checks are illustrative; not used as a finite search proof of the infinite theorem.
- Both PDF manuscripts compiled and all pages were rendered and visually checked. The initial 51-module GitHub verification (run 52457730125) passed both jobs. The 52-module revision adds the general allowed-time transfer; both Lean and exact jobs passed in [run 52459338210](https://github.com/Quantum4242/affine-plane-uniform-mixing/actions/runs/52459338210), on the released source commit 2ba66feab3c6ec56d86a237eb2def7d9b7dc19fe. Human peer review has not occurred.
