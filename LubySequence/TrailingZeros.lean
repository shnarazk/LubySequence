module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Bits
import LubySequence.Size
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Cases
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

open Finset Nat

attribute [local simp] binaryRec

-- Nat.trailingZeros returns the number of zeros at the end of bit representation of Nat `n`.
-- Note: `trailingZeros 0 = 0`
-- It differs from the Rust implementation which returns 64 if n = 0_u64.

-- #eval List.range 9 |>.map (fun n ↦ (n, trailingZeros n))

/-- The number of trailing zeros in 1 is 0. -/
@[simp]
public theorem trailingZeros1 : trailingZeros 1 = 0 := trailingZeros_eq_zero_of_mod_eq (by grind)

/--
Returns the number of consecutive ones at the end of bit representation of Nat `n`.
For example, `trailing_ones 7 = 3` since 7 in binary is 111.
-/
def trailing_ones (n : ℕ) : ℕ :=
  if h : n < 2 then
    n
  else if n % 2 = 1 then
    1 + trailing_ones (n / 2)
  else
    0

/-- The number of trailing zeros in 2^n equals n. -/
public theorem trailingZeros_prop3 : ∀ n : ℕ, trailingZeros (2 ^ n) = n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simp [pow_succ]
    by_cases n_eq_0 : n = 0
    · subst n_eq_0; simp [trailingZeros_def]
    · have : 2 ^ n ≠ 0 := by grind
      rw [mul_comm, Nat.trailingZeros_two_mul this]
      grind

public theorem testBit_add_two_pow_of_lt (n : Nat)
    : ∀ k < 2 ^ n, ¬ k = 0 → ∀ i < n, (k + 2 ^ n).testBit i = k.testBit i := by
  intro k _ _ i hi
  rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hi]

/-- Bits strictly below `trailingZeros k` are zero. -/
public theorem testBit_eq_false_of_lt_trailingZeros (k : ℕ)
    : ∀ j < trailingZeros k, k.testBit j = false := by
  induction k using Nat.div2Induction with
  | ind n ih =>
    intro j hj
    rw [trailingZeros_def] at hj
    split at hj
    next hn => omega
    next hn =>
      split at hj
      next heven =>
        cases j with
        | zero => simp [Nat.testBit_zero, heven]
        | succ j =>
          rw [Nat.testBit_succ]
          exact ih (by omega) j (by omega)
      next heven => omega

/-- For k < 2^n and k ≠ 0, trailingZeros(k + 2^n) = trailingZeros(k). -/
public theorem trailingZeros_prop7
    : ∀ n : ℕ, ∀ k < 2 ^ n, ¬ k = 0 → trailingZeros (k + 2 ^ n) = trailingZeros k := by
  intro n k hk hk0
  have hlt : trailingZeros k < n := Nat.trailingZeros_lt_of_lt_two_pow hk0 hk
  refine Nat.trailingZeros_eq_of_testBit ?_ ?_
  · rw [testBit_add_two_pow_of_lt n k hk hk0 _ hlt]
    exact Nat.testBit_trailingZeros hk0
  · intro j hj
    rw [testBit_add_two_pow_of_lt n k hk hk0 j (by omega)]
    exact testBit_eq_false_of_lt_trailingZeros k j hj

/-
#eval List.range 6 |>.map (fun n' ↦
 let o := n'
 let n := n' + 2
 ((∑ i ∈ range (o - 1), (trailingZeros (2 ^ n + i + 1) + 1) + 1),
 (∑ i ∈ range (o - 1), (trailingZeros (        i + 1) + 1) + 1)))
-/

/--
For k ≤ 2^n, the sum of (trailingZeros(2^n + i + 1) + 1) over i ∈ [0, k-2] equals
the sum of (trailingZeros(i + 1) + 1) over the same range.
-/
public theorem trailingZeros_prop8
    : ∀ n : ℕ, ∀ k ≤ 2 ^ n,
      ∑ i ∈ range (k - 1), (trailingZeros (2 ^ n + i + 1) + 1)
        = ∑ i ∈ range (k - 1), (trailingZeros (      i + 1) + 1) := by
  intro n k hk
  let f1 := (fun i ↦ if h : i < 2 ^ n then trailingZeros (i + 2 ^ n) else 0)
  have f1_def : f1 = value_of% f1 := rfl
  have f1eq
      : f1
        = (fun i ↦
          if h : i < 2 ^ n then
            if h' : i == 0 then trailingZeros (2 ^ n) else trailingZeros i
          else
            0) := by
    simp [f1_def]
    ext x
    split <;> expose_names
    · split <;> expose_names
      · simp [h_1]
      · exact trailingZeros_prop7 n x h h_1
    · simp at h; exact rfl
  have t1
      : (∑ x ∈ range (k - 1), (trailingZeros (2 ^ n + x + 1) + 1))
        = (∑ x ∈ range (k - 1), (f1             (        x + 1) + 1)) := by
    simp [f1_def]
    refine sum_congr rfl ?_
    · intro y hy
      split <;> expose_names
      · have : 2 ^ n + y + 1 = y + 1 + 2 ^ n := by grind
        simp [this]
      · have t1 : y < k - 1 := List.mem_range.mp hy
        replace t1 : y + 1 < k := add_lt_of_lt_sub t1
        replace t1 : y + 1 < 2 ^ n := lt_of_lt_of_le t1 hk
        exact absurd t1 h
  simp [t1]
  clear t1
  let f2 := (fun i ↦ if h : (i + 1) < 2 ^ n then trailingZeros ((i + 1) + 2 ^ n) else 0)
  have f2_def : f2 = value_of% f2 := rfl
  have t2 : (∑ i ∈ range (k - 1), (f1 (i + 1) + 1)) = (∑ i ∈ range (k - 1), (f2  i      + 1)) := by
    exact rfl
  simp [t2]
  let f3 := (fun i ↦ if h : i + 1 < 2 ^ n then trailingZeros (i + 1) else 0)
  have f3_def : f3 = value_of% f3 := rfl
  have f2eqf3 : f2 = f3 := by
    simp [f2_def, f3_def]
    ext i
    split
    · expose_names; exact trailingZeros_prop7 n (i + 1) h (by grind)
    · exact rfl
  simp [f2eqf3]
  have t3
      : (∑ i ∈ range (k - 1), (trailingZeros (i + 1) + 1))
        = (∑ i ∈ range (k - 1), (f3              i + 1)) := by
    simp [f3_def]
    refine sum_congr rfl ?_
    · intro y hy
      split <;> expose_names
      · exact rfl
      · have t1 : y < k - 1 := List.mem_range.mp hy
        replace t1 : y + 1 < k := add_lt_of_lt_sub t1
        replace t1 : y + 1 < 2 ^ n := lt_of_lt_of_le t1 hk
        exact absurd t1 h
  simp [t3]

/--
For `k < 2 ^ n`, the sum of `(trailingZeros (2 ^ n + i + 1) + 1)` over i in range k equals
the sum of `(trailingZeros (i + 1) + 1)` over the same range.
This is a strict version of `trailingZeros_prop8` using strict inequality.
-/
public theorem trailingZeros_prop9
    : ∀ n : ℕ, ∀ k < 2 ^ n,
      ∑ i ∈ range k, (trailingZeros (2 ^ n + i + 1) + 1)
        = ∑ i ∈ range k, (trailingZeros (i + 1) + 1) := by
  intro n k' k_lt_pow2
  let k := k' + 1
  have k_def : k = value_of% k := rfl
  replace k_def : k' = k - 1 := by grind
  simp [k_def] at *
  exact trailingZeros_prop8 n k k_lt_pow2

-- #eval List.range 6
--    |>.map (fun n ↦ 2 ^ n)
--    |>.map (fun n ↦ (n, range n, ∑ i ∈ range n, (trailingZeros (i + 1) + 1), 2 * n - 1))

-- The following was proved by Aristotle:
public theorem sum_of_trailingZeros_prop
    : ∀ n : ℕ,
      n = (2 : ℕ) ^ (n.size - 1)
        → ∑ i ∈ range n, (trailingZeros (i + 1) + 1) = (2 : ℕ) * n - 1 := by
  intro n hn
  have h_sum_powers_of_two
      : ∀ k : ℕ, ∑ i ∈ Finset.range (2 ^ k), (trailingZeros (i + 1) + 1) = 2 * 2 ^ k - 1 := by
    -- We proceed by induction on $k$.
    intro k
    induction' k with k ih
    · simp
    · rw [Nat.pow_succ']
      -- We can split the sum into two parts: the sum over the first half and the sum over the second half.
      have h_split
          : ∑ i ∈ Finset.range (2 * 2 ^ k), (trailingZeros (i + 1) + 1)
            = (∑ i ∈ Finset.range (2 ^ k), (trailingZeros (i + 1) + 1))
              + (∑ i ∈ Finset.range (2 ^ k), (trailingZeros (2 ^ k + i + 1) + 1)) := by
        rw [Nat.two_mul]
        exact sum_range_add (fun x ↦ trailingZeros (x + 1) + 1) (2 ^ k) (2 ^ k)
      -- By the properties of trailing zeros, we can simplify the second sum.
      have h_simplify
          : ∑ i ∈ Finset.range (2 ^ k), (trailingZeros (2 ^ k + i + 1) + 1)
            = ∑ i ∈ Finset.range (2 ^ k), (trailingZeros (i + 1) + 1) + 1 := by
        have h_simplify
            : ∀ i ∈ Finset.range (2 ^ k),
              trailingZeros (2 ^ k + i + 1)
                = trailingZeros (i + 1) + (if i + 1 = 2 ^ k then 1 else 0) := by
          intro i hi
          split_ifs <;> simp_all +singlePass [add_comm, add_left_comm]
          · rw [show i + (1 + 2 ^ k) = 2 ^ k + 2 ^ k by linarith]
            simp +arith +decide [*, trailingZeros_prop3]
            ring_nf
            convert trailingZeros_prop3 ( k + 1 ) using 1
            ring_nf
            exact Nat.add_comm 1 k
          · convert trailingZeros_prop7 k ( i + 1 ) _ _ using 1
              <;> norm_num [ add_comm, add_left_comm, add_assoc ]
            exact lt_of_le_of_ne hi (by tauto)
        rw [Finset.sum_congr rfl fun i hi => by rw [h_simplify i hi]]
        simp +arith +decide [Finset.sum_add_distrib]
        ring_nf
        rw [show { x ∈ Finset.range ( 2 ^ k ) | 1 + x = 2 ^ k } = {2 ^ k - 1} from
          Finset.eq_singleton_iff_unique_mem.mpr ⟨
            Finset.mem_filter.mpr ⟨
              Finset.mem_range.mpr (Nat.sub_lt (by exact Nat.two_pow_pos k) (by norm_num)),
              by rw [add_tsub_cancel_of_le (Nat.one_le_pow _ _ (by norm_num))]
            ⟩,
            fun x hx => by
              linarith [ Finset.mem_filter.mp hx, Nat.sub_add_cancel ( Nat.one_le_pow k 2 ( by norm_num ) ) ]
          ⟩]
        norm_num -- ring;
      exact eq_tsub_of_add_eq (by
        linarith [ Nat.sub_add_cancel ( show 0 < 2 * 2 ^ k from by positivity ) ])
  grind
