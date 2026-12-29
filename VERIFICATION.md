# Local verification

- Lean 4.36.0 at commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
- Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- A clean source closure of 51 modules compiled using pinned Mathlib objects only. All 51 stock leanchecker invocations completed with status zero.
- 177 explicit declaration axiom reports were reviewed; all mention only propext, Classical.choice and Quot.sound (or a subset).
- Both exact and approximate IUM and UAM conclusions use actual matrix exponential semantics. Arbitrary Borel time measures are included; no additional axiom is introduced.
- Analytic Section 5 uses standard transcendence theorems; arbitrary-rank character exclusion explicitly assumes Schanuel. These arithmetic consequences are not represented as end-to-end Lean verified.
- Exact finite checks are illustrative; not used as a finite search proof of the infinite theorem.
- Both PDF manuscripts compiled and all pages were rendered and visually checked. External CI on this package, release audit, and human review remain pending.
