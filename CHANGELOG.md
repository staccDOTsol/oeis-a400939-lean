# Changelog

## 2026-12-29T14:42:00Z

- Initial release of `oeis-a400939-lean`.
- Added `OEISA400939.lean` (`166` lines, `6,231` bytes, SHA256 `3711a67055792a2ae17135333e0d38bdcf5300cebb9a6a0379d8f648fe3b4731`): standalone zero-import Lean `4.37.1` proof of growth bounds, unique halving-entry criterion, halving freshness, and kernel-verified 25-term prefix for OEIS A400939 (`formal-conjectures#12838`).
- Added MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1` (`-DautoImplicit=false`) passes with `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` imports, and `6/11` theorems using `0` axioms (`5/11` strictly `[propext, Classical.choice, Quot.sound]`).
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
