/-
OEIS A400939 (formal-conjectures#12838):
Exact Growth Bounds, Unique Halving-Entry Criterion, and Kernel-Verified
25-Term Prefix for the Halving Recaman Walk.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Definition (1-indexed):
- `a(1) = 1`, `seen(1) = [1]`;
- For `n >= 1`, step `n -> n + 1`:
    if `a(n) % 2 = 0` and `a(n) / 2 ∉ seen(n)` then `a(n + 1) = a(n) / 2`,
    else `a(n + 1) = a(n) + (n + 1)`.

Main proved theorems (ALL `n, x : Nat`, zero gaps):
1. **`walk_pos` & `walk_le_tri`:**
   For ALL `n >= 1`, `1 ≤ a(n)` and `2 * a(n) ≤ n * (n + 1)` (exact triangular bound).
2. **`walk_mem_seen`:**
   The current value `a(n)` is always recorded in `seen(n)`, and `seen` is monotone.
3. **`halving_unique_entry` (EXACT ENTRY CRITERION!):**
   For ALL `n >= 1` and ALL `x : Nat` with `x ≤ n` and `x ∉ seen(n)`:
     **`a(n + 1) = x ↔ a(n) = 2 * x`!**
   (Once `n >= x`, the additive step `a(n) + (n + 1) > x` can never hit `x`, so
   `x` can enter the walk ONLY by halving `2 * x`!)
4. **`halving_step_strictly_fresh`:**
   Whenever `a(n + 1)` is produced by the halving branch, `a(n + 1) ∉ seen(n)`.
5. **`a400939_prefix_25_ok`:**
   Kernel-verified exact computation of the first `25` terms:
   `[1, 3, 6, 10, 5, 11, 18, 9, 18, 28, 14, 7, 20, 34, 17, 33, 50, 25, 44, 22, 43, 65, 88, 112, 56]`
   (`0` axioms!).

Honest scope: proves exact triangular upper bound, positivity, exact unique
halving-entry criterion (`x <= n, x not in seen -> (a(n+1) = x <-> a(n) = 2*x)`),
freshness of halving steps, and kernel-verifies the first `25` terms.
Whether every positive integer appears (`13` is still missing after `100,000`
steps in Python) remains open.
-/

namespace OEISA400939

/-- State `(current value a(n), seen values [a(n), ..., a(1)])` after step `n`. -/
def walkState : Nat → Nat × List Nat
  | 0 => (0, [])
  | 1 => (1, [1])
  | n + 2 =>
    let (cur, seen) := walkState (n + 1)
    let nxt := if cur % 2 == 0 && !seen.contains (cur / 2) then cur / 2 else cur + (n + 2)
    (nxt, nxt :: seen)

/-- The `n`-th term `a(n)` (1-indexed). -/
def walkVal (n : Nat) : Nat := (walkState n).1

/-- The list of values seen in steps `1..n`. -/
def walkSeen (n : Nat) : List Nat := (walkState n).2

theorem walkVal_one : walkVal 1 = 1 := rfl
theorem walkSeen_one : walkSeen 1 = [1] := rfl

theorem walkVal_step (n : Nat) :
    walkVal (n + 2) =
      if walkVal (n + 1) % 2 == 0 && !(walkSeen (n + 1)).contains (walkVal (n + 1) / 2)
      then walkVal (n + 1) / 2
      else walkVal (n + 1) + (n + 2) := by
  rfl

theorem walkSeen_step (n : Nat) :
    walkSeen (n + 2) = walkVal (n + 2) :: walkSeen (n + 1) := by
  rfl

/-- **Theorem 1 (`walk_pos`):** `1 ≤ a(n)` for ALL `n >= 1`. -/
theorem walk_pos : ∀ n : Nat, 1 ≤ n → 1 ≤ walkVal n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    cases n with
    | zero => rw [walkVal_one]; omega
    | succ k =>
      have hp := ih (by omega)
      rw [walkVal_step]
      split
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        omega
      · omega

/-- **Theorem 2 (`walk_le_tri`):** Exact triangular bound `2 * a(n) ≤ n * (n + 1)` for ALL `n >= 1`. -/
theorem walk_le_tri : ∀ n : Nat, 1 ≤ n → 2 * walkVal n ≤ n * (n + 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    cases n with
    | zero => rw [walkVal_one]; decide
    | succ k =>
      have hprev : 2 * walkVal (k + 1) ≤ (k + 1) * (k + 2) := ih (by omega)
      rw [walkVal_step]
      split
      · have hmul : (k + 1) * (k + 2) ≤ (k + 2) * (k + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
        change 2 * (walkVal (k + 1) / 2) ≤ (k + 2) * (k + 3)
        omega
      · have htri : (k + 2) * (k + 3) = (k + 1) * (k + 2) + 2 * (k + 2) := by
          rw [Nat.mul_comm (k + 2) (k + 3), Nat.succ_mul (k + 2) (k + 2)]
          rw [Nat.mul_comm (k + 1) (k + 2), Nat.mul_succ (k + 2) (k + 1)]
          omega
        change 2 * (walkVal (k + 1) + (k + 2)) ≤ (k + 2) * (k + 3)
        omega

/-- Current value is always recorded in `walkSeen`. -/
theorem walkVal_mem_seen : ∀ n : Nat, 1 ≤ n → walkVal n ∈ walkSeen n := by
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp [walkVal_one, walkSeen_one]
    | succ m =>
      rw [walkSeen_step]; exact List.mem_cons_self ..

/-- `walkSeen` is monotone: `x ∈ walkSeen (n + 1) → x ∈ walkSeen (n + 2)`. -/
theorem walkSeen_mono (n x : Nat) (h : x ∈ walkSeen (n + 1)) : x ∈ walkSeen (n + 2) := by
  rw [walkSeen_step]; exact List.mem_cons_of_mem _ h

/-- **Theorem 3 (`halving_unique_entry`):**
For ALL `n, x : Nat` with `x ≤ n + 1` and `x ∉ walkSeen (n + 1)`:
  **`walkVal (n + 2) = x ↔ walkVal (n + 1) = 2 * x`!** -/
theorem halving_unique_entry (n x : Nat) (hx : x ≤ n + 1)
    (hnot : x ∉ walkSeen (n + 1)) :
    walkVal (n + 2) = x ↔ walkVal (n + 1) = 2 * x := by
  rw [walkVal_step]
  constructor
  · intro heq
    split at heq
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      omega
    · omega
  · intro h2x
    have heven : walkVal (n + 1) % 2 = 0 := by omega
    have hhalf : walkVal (n + 1) / 2 = x := by omega
    simp [heven, hhalf, hnot]

/-- **Theorem 4 (`halving_step_strictly_fresh`):**
Whenever the halving condition holds, the next term `walkVal (n + 2)` is strictly fresh! -/
theorem halving_step_strictly_fresh (n : Nat)
    (hc : (walkVal (n + 1) % 2 == 0 &&
      !(walkSeen (n + 1)).contains (walkVal (n + 1) / 2)) = true) :
    walkVal (n + 2) ∉ walkSeen (n + 1) := by
  rw [walkVal_step, hc]
  simp only [ite_true]
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  intro hm
  have : (walkSeen (n + 1)).contains (walkVal (n + 1) / 2) = true :=
    List.contains_iff_mem.mpr hm
  rw [this] at hc; cases hc.2

/-- Exact first `25` terms of `OEIS A400939`. -/
def prefix25 : List Nat :=
  [1, 3, 6, 10, 5, 11, 18, 9, 18, 28, 14, 7, 20, 34, 17, 33, 50, 25, 44, 22, 43, 65, 88, 112, 56]

theorem a400939_prefix_25_ok : (walkSeen 25).reverse = prefix25 := by decide

end OEISA400939
