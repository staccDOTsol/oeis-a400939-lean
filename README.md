> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oeis-a400939-lean

Standalone zero-import Lean `4.37.1` proof of exact growth bounds, unique halving-entry criterion, freshness of halving steps, and kernel-verified 25-term prefix for the halving Recaman walk [OEIS A400939](https://oeis.org/A400939) ([google-deepmind/formal-conjectures#12838](https://github.com/google-deepmind/formal-conjectures/pull/12838)):

> `a(1) = 1`; for `n > 1`, `a(n) = a(n - 1) / 2` if `a(n - 1)` is even and `a(n - 1) / 2` has not already appeared, otherwise `a(n) = a(n - 1) + n`.

## Proved theorems (ALL `n, x : Nat`, zero gaps)

1. **`walk_pos` & `walk_le_tri`:** `1 <= a(n)` and `2 * a(n) <= n * (n + 1)` for all `n >= 1`.
2. **`walkVal_mem_seen` & `walkSeen_mono`:** `walkVal n in walkSeen n` and monotonicity of `walkSeen`.
3. **`halving_unique_entry`:** For all `n, x : Nat` with `x <= n + 1` and `x not in walkSeen (n + 1)`, `walkVal (n + 2) = x <-> walkVal (n + 1) = 2 * x`.
4. **`halving_step_strictly_fresh`:** Whenever the halving condition holds, `walkVal (n + 2) not in walkSeen (n + 1)`.
5. **`a400939_prefix_25_ok`:** Kernel-verified exact 25-term prefix `[1, 3, 6, 10, 5, 11, 18, 9, 18, 28, 14, 7, 20, 34, 17, 33, 50, 25, 44, 22, 43, 65, 88, 112, 56]` (`0` axioms).

## Honest scope

- **Proved:** Exact triangular upper bound, positivity, exact unique halving-entry criterion, freshness of halving steps, and kernel-verified 25-term prefix.
- **Open:** Whether every positive integer appears (`13` is still missing after `100,000` steps) remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA400939.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms`: `walkVal_one`, `walkSeen_one`, `walkVal_step`, `walkSeen_step`, `walkSeen_mono`, `a400939_prefix_25_ok` use `0` axioms; remaining `5/11` strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
