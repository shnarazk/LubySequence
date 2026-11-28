module

public import Mathlib.Data.Nat.Find
public import LubySequence.TrailingZeros
import LubySequence.Size
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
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
import Mathlib.Tactic.ReduceModChar

attribute [local simp] Nat.binaryRec

/-!
# Segment Sequence

Direct conversion version of segment manipulation for the Luby sequence.

This module defines `Segment`, a structure that represents contiguous portions of the Luby sequence.
Each segment has an index (starting from 1) and a start position within the sequence.
The module provides functions to navigate between segments, compute segment boundaries,
and establish relationships between segment indices and positions.

## Main Definitions

- `Segment`: A structure with an index and start position
- `one`: The initial segment with index 1 and start position 0
- `next`: Advance a segment by n steps
- `segmentStarts`: Compute the cumulative start positions
- `segmentIdOver`, `segmentOver`: Find the segment containing a given position

## Key Theorems

- Segment properties establish monotonicity and correctness of segment boundaries
- Equivalences between different representations of segment positions
-/

open Finset

/--
A segment represents a contiguous portion of the Luby sequence.
Each segment has an index (starting from 1) and a start position.
The segment structure ensures that the index is always at least 1.
-/
public structure Segment where
  /-- (one-based) segment is -/
  index : ℕ
  /-- the (zero-based) index of the element at which this segment starts -/
  start : ℕ

namespace Segment

/--
The initial segment with index 1 and start position 0.
This represents the first segment in the Luby sequence.
-/
@[expose, simp]
public def one : Segment := ⟨1, 0⟩

/--
Default instance for `Segment`, using `one` as the default value.
This allows `Segment` to be used in contexts requiring an `Inhabited` instance.
-/
instance inst : Inhabited Segment where
  default := one

/--
The length of a segment, computed as the number of trailing zeros in its index plus 1.
This corresponds to how many elements in the Luby sequence belong to this segment.
-/
@[expose]
public def length (s : Segment) : ℕ := Nat.trailingZeros s.index + 1

/--
The sum of a segment's start position and its length.
This gives the position where the next segment would start.
-/
@[expose]
public def nextStart (s : Segment) : ℕ := s.start + s.length

/--
Custom string representation for `Segment`.
Displays a segment in the form "Seg{index}@{start}:{end}" where end is `nextStart - 1`.
-/
public instance repl : Repr Segment where
  reprPrec s n := "Seg" ++ reprPrec s.index n ++ "@" ++ reprPrec s.start n ++ ":" ++ reprPrec (s.nextStart - 1) n

/--
Compute the `repeating`-th segment after the current one.
The `repeating` parameter specifies how many steps to advance (default is 1).
When `repeating = 0`, returns the current segment unchanged.
For `repeating > 0`, recursively advances through segments.
-/
@[expose, simp]
public def next (self : Segment := one) (repeating : ℕ := 1) : Segment :=
  match repeating with
  | 0     => self
  | t + 1 => let s := self.next t ; Segment.mk (s.index + 1) s.nextStart

/--
Instance that allows using `+` operator to advance a segment by `n` steps.
This enables the syntax `segment + n` as shorthand for `Segment.next segment n`.
-/
public instance : HAdd Segment Nat Segment where
  hAdd s t := Segment.next s t

/--
The `next` function can be equivalently expressed using the `+` operator.
This theorem establishes that `next s n` and `s + n` are definitionally equal.
-/
public theorem next_as_add : ∀ s : Segment, ∀ t : ℕ, next s t = s + t := by
  intro s t
  exact rfl

/--
Convert a natural number to a segment by advancing from the initial segment.
For `s = 0`, returns a segment with index 1 and start 0.
For `s > 0`, returns the segment reached after `s - 1` steps from `one`.
-/
@[expose, simp]
public def ofNat (t : ℕ) : Segment := match t with
  | 0 => one
  | i + 1 => one + i

-- Basic examples demonstrating segment operations
example : Segment.one.next 0 = { index := 1, start := 0 } := by simp
example : Segment.next one 0 = { index := 1, start := 0 } := by simp
example : Segment.one.next 1 = { index := 2, start := 1 } := by simp [nextStart, length]
example : one + 1 = { index := 2, start := 1 } := by simp [←next_as_add, nextStart, length]
example : Segment.ofNat 1 = { index := 1, start := 0 } := by simp [←next_as_add]
example : Segment.ofNat 2 = { index := 2, start := 1 } := by simp [←next_as_add, nextStart, length]

/--
Explicit formula for the segment after `n` steps from `one`.
The segment has index `n + 1` and its start position is the sum of all
previous segment lengths, where each length is `trailingZeros (i + 1) + 1`.
-/
public theorem unfold_segment : ∀ t : ℕ,
    one + t = { index := t + 1, start := ∑ i ∈ range t, (Nat.trailingZeros (i + 1) + 1) } := by
  intro t
  simp only [←next_as_add] at *
  induction t with
  | zero => simp
  | succ t ih =>
    rw [next]
    simp only [ih, nextStart, length]
    have : ∑ i ∈ range t, (Nat.trailingZeros (i + 1) + 1) + (Nat.trailingZeros (t + 1) + 1) =
        ∑ i ∈ range (t + 1), (Nat.trailingZeros (i + 1) + 1) := by
      exact Eq.symm (sum_range_succ (fun x ↦ Nat.trailingZeros (x + 1) + 1) t)
    simp [this]

/- #eval List.range 20
    |>.map (fun n ↦ (n, (Segment.zero.next n).start, ∑ i ∈ range n, (trailingZeros (i + 1) + 1)))
-/

/--
The start position of the segment after `n` steps from zero is the sum of
the lengths of all previous segments (each length is `trailingZeros (i + 1) + 1`).
-/
public theorem unfold_segment_start : ∀ t : ℕ, (one + t).start = ∑ i ∈ range t, (Nat.trailingZeros (i + 1) + 1) := by
  intro t
  simp only [unfold_segment]

/--
Compute the start position for segment index `t`.
Returns the cumulative sum of lengths of the 1 to `t`-th segments.
It is an (zero-based) index, not a (one-based) segment index.
-/
@[expose]
public def segmentStarts (t : ℕ) : ℕ := ∑ i ∈ range (t - 1), (Nat.trailingZeros (i + 1) + 1)

-- Examples showing segmentStarts computation
-- example : segmentStarts 0 = 0 -- 0 is not a valid segment index
example : segmentStarts 1 = 0 := by simp [segmentStarts]
example : segmentStarts 2 = 1 := by simp [segmentStarts]
example : segmentStarts 3 = 3 := by
  simp [segmentStarts, range, Nat.trailingZeros]
  exact
    Nat.add_succ 2
      (if 1 = 2 ^ (Nat.size 1 - 1) then Nat.size 1 - 1
      else Nat.trailingZeros (1 - 2 ^ (Nat.size 1 - 1)))

/--
The `segmentStarts` function is monotonic: if `a ≤ b`, then `segmentStarts a ≤ segmentStarts b`.
This follows from the fact that each term in the sum is non-negative.
-/
public theorem segmentStarts_is_monotone : ∀ {a b : ℕ}, a ≤ b → segmentStarts a ≤ segmentStarts b := by
  intros a b h
  induction h with
  | refl => simp [segmentStarts]
  | step h ih =>
    expose_names
    have : segmentStarts m ≤ segmentStarts m.succ := by
      simp [segmentStarts]
      refine  sum_le_sum_of_subset ?_
      · refine range_subset_range.mpr ?_
        · exact Nat.sub_le m 1
    exact Nat.le_trans ih this

/--
Strict lower bound for `segmentStarts`: for any `s`, `segmentStarts (s + 2) > s`.
-/
public theorem segmentStarts_gt_self : ∀ t : ℕ, segmentStarts (t + 2) > t := by
  intro n
  simp [segmentStarts]
  have : ∑ i ∈ range (n + 1), 1 ≤ ∑ i ∈ range (n + 1), (Nat.trailingZeros (i + 1) + 1) := by
    refine sum_le_sum ?_
    · intro i ih
      exact Nat.le_add_left 1 (Nat.trailingZeros (i + 1))
  have aux (n : ℕ) : ∑ i ∈ range n, 1 = n := sum_range_induction (fun k ↦ 1) id rfl n fun k ↦ congrFun rfl
  exact le_of_eq_of_le (id (Eq.symm (aux (n + 1)))) this

/--
Relationship between `segmentStarts` and the `start` field of a segment.
For any `n`, `segmentStarts (n + 1)` equals the start position of the segment
reached after `n` steps from `one`.
-/
public theorem segmentStarts_to_segment_start : ∀ n, segmentStarts (n + 1) = (one + n).start := by
  intro n
  simp only [segmentStarts]
  rw [unfold_segment n]
  exact rfl

/--
The `segmentStarts` function is strictly increasing for positive indices.
If `0 < a < b`, then `segmentStarts a < segmentStarts b`.
This follows from the fact that each segment has positive length.
-/
public theorem segmentStarts_is_increasing' : ∀ {a b : ℕ}, a > 0 → a < b → segmentStarts a < segmentStarts b := by
  intros a b a_ge_1 h
  simp [segmentStarts]
  let d := b - a
  have d_def : d = value_of% d := rfl
  have d_ge_1 : d ≥ 1 := by exact Nat.le_sub_of_add_le' h
  have b_def : b = a + d := by grind
  simp [b_def]
  have : a + d - 1 = a - 1 + d := Nat.sub_add_comm a_ge_1
  simp [this]
  simp [sum_range_add]
  replace : ∑ x ∈ range d, 1 ≤ ∑ x ∈ range d, (Nat.trailingZeros (a - 1 + x + 1) + 1) := by
    refine sum_le_sum ?_
    · intro i i_def
      exact Nat.le_add_left 1 (Nat.trailingZeros (a - 1 + i + 1))
  have aux : ∑ x ∈ range d, 1 = 1 * d := sum_range_induction (fun k ↦ 1) (HMul.hMul 1) rfl d fun k ↦ congrFun rfl
  simp [aux] at this
  replace aux : 0 < d := d_ge_1
  exact Nat.lt_of_lt_of_le d_ge_1 this

/--
Find the smallest segment index whose start position exceeds `n`.
Uses `Nat.find` to locate the smallest index where `segmentStarts` exceeds `n`,
which identifies the boundary between segments covering and not covering position `n`.
-/
@[expose]
public def segmentIdOver (n : ℕ) : ℕ :=
  Nat.find (by use n + 2 ; exact segmentStarts_gt_self n : ∃ i : ℕ, segmentStarts i > n)

theorem segmentStarts_is_infinite (n: ℕ) : ∃ i, segmentStarts i > n := by
  use n + 2
  exact segmentStarts_gt_self n

/--
Find the smallest segment index whose start position is at least `n`.
Uses `Nat.find` to locate the smallest index `i` where `segmentStarts i ≥ n`,
identifying the segment that covers position `n`.
This is the non-strict variant of `segmentIdOver`, which uses `>` instead of `≥`.
-/
@[expose]
public def segmentIdCovering (n : ℕ) : ℕ := segmentIdOver n - 1

/--
The segment ID covering position 0 is 2.
This is the base case showing that position 0 lies within the first segment,
which has index 1, so `segmentIdOver 0` returns the next segment's index (2).
-/
public theorem segmentIdOver_0 : segmentIdOver 0 = 2 := by
  simp [segmentIdOver]
  refine
    (Nat.find_eq_iff
          (Eq.ndrec (motive := fun {p} ↦ ∀ [DecidablePred p], ∃ n, p n)
            (fun [DecidablePred fun i ↦ segmentStarts i > 0] ↦ segmentStarts_is_infinite 0)
            (funext fun i ↦ by exact Eq.propIntro (fun a ↦ a) fun a ↦ a))).mpr
            -- (funext fun i ↦ gt_iff_lt._simp_1))).mpr
      ?_
  · constructor
    · simp [segmentStarts]
    · intro n n_def
      replace n_def : n ≤ 1 := Nat.le_of_succ_le_succ n_def
      obtain n_eq_1|n_eq_0 : n = 1 ∨ n < 1 := by exact Nat.eq_or_lt_of_le n_def
      · simp [n_eq_1, segmentStarts]
      · replace n_eq_0 : n = 0 := by exact Nat.lt_one_iff.mp n_eq_0
        simp [n_eq_0]
        simp [segmentStarts]

/--
Extend the initial segment to cover position `limit`.
Returns the segment that contains position `limit` by advancing from `one`
using `findLargestCoveredSegment` to determine the appropriate number of steps.
-/
@[expose]
public def segmentOver (limit : ℕ) : Segment := Segment.ofNat (segmentIdOver limit)

/--
Returns the segment including index `n`.
-/
@[expose]
public def segmentCovering (n : ℕ) : Segment := Segment.ofNat (segmentIdCovering n)

-- #eval List.range 30 |>.map (fun n ↦ (n + 2, segmentIdOver (∑ i ∈ Finset.range n, (trailingZeros (i + 1) + 1))))

/-- The value returned by `segmentIdCovering` is always positive. -/
public theorem segmentIdCovering_pos (m : ℕ) : segmentIdCovering m > 0 := by
  simp only [segmentIdCovering, segmentIdOver]
  have h_ex : ∃ i : ℕ, segmentStarts i > m := ⟨m + 2, segmentStarts_gt_self m⟩
  change Nat.find h_ex - 1 > 0
  have h0 : ¬(segmentStarts 0 > m) := by simp [segmentStarts]
  have h1 : ¬(segmentStarts 1 > m) := by simp [segmentStarts]
  have hne0 : Nat.find h_ex ≠ 0 := fun heq => h0 (heq ▸ Nat.find_spec h_ex)
  have hne1 : Nat.find h_ex ≠ 1 := fun heq => h1 (heq ▸ Nat.find_spec h_ex)
  omega

/--
For any `n`, the segment ID covering position `2 ^ (n + 1) - 2`
(the last position before the next envelope boundary) equals `2 ^ n + 1`.

This follows by rewriting the envelope position as the cumulative sum of segment lengths,
then applying the characterization of `segmentIdOver` via `Nat.find` and
monotonicity of `segmentStarts`.
-/
public theorem segmentIdOver_at_envelope (n : ℕ) : segmentIdOver (2 ^ (n + 1) - 2) = 2 ^ n + 1 := by
  have hpow : (2 : ℕ) ^ n = 2 ^ ((2 ^ n).size - 1) := by
    rw [size_of_pow2_eq_self_add_one]; simp
  have hsum : ∑ i ∈ range (2 ^ n), (Nat.trailingZeros (i + 1) + 1) = 2 ^ (n + 1) - 1 := by
    simpa [pow_succ, mul_comm] using (sum_of_trailingZeros_prop (2 ^ n) hpow)
  have hstart : segmentStarts (2 ^ n + 1) = 2 ^ (n + 1) - 1 := by
    simp [segmentStarts, hsum]
  simp [segmentIdOver]
  refine
    (Nat.find_eq_iff
          (Eq.ndrec (motive := fun {p} ↦ ∀ [DecidablePred p], ∃ n, p n)
            (fun [DecidablePred fun i ↦ segmentStarts i > 2 ^ (n + 1) - 2] ↦
              segmentStarts_is_infinite (2 ^ (n + 1) - 2))
            (funext fun i ↦ by exact Eq.propIntro (fun a ↦ a) fun a ↦ a))).mpr ?_
  constructor
  · simp [hstart]
    refine Nat.sub_succ_lt_self (2 ^ (n + 1)) 1 ?_
    · exact Nat.one_lt_two_pow' n
  · intro t ht
    have ht' : t ≤ 2 ^ n := by exact Nat.le_of_succ_le_succ ht
    have hmono : segmentStarts t ≤ segmentStarts (2 ^ n) := segmentStarts_is_monotone ht'
    have hinc : segmentStarts (2 ^ n) < segmentStarts (2 ^ n + 1) := by
      exact segmentStarts_is_increasing' (Nat.two_pow_pos n) (lt_add_one (2 ^ n))
    have hle : segmentStarts (2 ^ n) ≤ 2 ^ (n + 1) - 2 := by
      have hlt : segmentStarts (2 ^ n) < 2 ^ (n + 1) - 1 := by
        simpa [hstart] using hinc
      exact Nat.le_pred_of_lt hlt
    exact Nat.not_lt_of_ge (Nat.le_trans hmono hle)

/-- define Luby value from segment structure -/
@[expose]
public def lubyViaSegment (n : ℕ) := 2 ^ (n - (Segment.ofNat (segmentIdCovering n)).start)

/-- Equation lemma for `lubyViaSegment`, usable from downstream modules. -/
public theorem lubyViaSegment_def (n : ℕ) :
    lubyViaSegment n = 2 ^ (n - (Segment.ofNat (segmentIdCovering n)).start) := rfl

-- #eval (segmentIdCovering 0)
-- #eval (segmentIdCovering 1)
-- #eval (segmentIdCovering 2)
-- #eval (segmentIdCovering 3)
-- #eval (segmentIdCovering 4)
-- #eval (segmentIdCovering 5)
-- #eval (segmentIdCovering 6)
-- #eval (segmentIdCovering 7)
-- #eval (segmentIdCovering 8)


/-- The Luby value of index 0 is 1. -/
public theorem lubyViaSegment_zero_eq_one : lubyViaSegment 0 = 1 := by
  have h_id : segmentIdOver 0 = 2 := by simp [segmentIdOver_0]
  simp only [lubyViaSegment, segmentIdCovering, h_id]
  simp [ofNat, ←next_as_add]

end Segment
