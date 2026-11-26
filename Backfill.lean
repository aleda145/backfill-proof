import Mathlib

open scoped BigOperators

/-!
# Backfill interval propagation

Time is indexed by integers; a trailing window has radius r ≥ 0
(and thus width r + 1). The result is about worst-case recomputation,
not whether a particular correction changes every output.
-/

namespace Backfill

/-- A source index s contributes to output index t. -/
def Depends (r t s : ℤ) : Prop := t - r ≤ s ∧ s ≤ t

/-- Inputs agree everywhere outside the source correction interval. -/
def AgreeOutside (a b : ℤ) (x y : ℤ → ℤ) : Prop :=
  ∀ s, ¬ (a ≤ s ∧ s ≤ b) → x s = y s

/-- A trailing rolling sum over integer-indexed partitions. -/
def rolling (r : ℤ) (x : ℤ → ℤ) (t : ℤ) : ℤ :=
  ∑ s ∈ Finset.Icc (t - r) t, x s

/-- An output has a dependency inside the correction interval
    exactly when it lies in the expanded interval. -/
theorem interval_expansion (a b r t : ℤ)
    (hab : a ≤ b) (hr : 0 ≤ r) :
    (∃ s : ℤ, a ≤ s ∧ s ≤ b ∧ Depends r t s) ↔
      a ≤ t ∧ t ≤ b + r := by
  constructor
  · rintro ⟨s, ha, hb, hs⟩
    rcases hs with ⟨hl, hu⟩
    constructor <;> omega
  · rintro ⟨ha, hb⟩
    by_cases h : a ≤ t - r
    · refine ⟨t - r, h, ?_, ?_⟩
      · omega
      · constructor <;> omega
    · refine ⟨a, le_rfl, hab, ?_⟩
      constructor <;> omega

/-- Sufficiency: every output outside the expansion is unchanged. -/
theorem unchanged_outside (a b r t : ℤ)
    (x y : ℤ → ℤ) (h : AgreeOutside a b x y)
    (hout : ¬ (a ≤ t ∧ t ≤ b + r)) :
    rolling r x t = rolling r y t := by
  unfold rolling
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hs
  apply h s
  rintro ⟨ha, hb⟩
  apply hout
  constructor <;> omega

/-- A single unit correction at s. -/
def impulse (s : ℤ) : ℤ → ℤ := fun i => if i = s then 1 else 0

/-- A unit correction contributes exactly one whenever it is in the window. -/
theorem rolling_impulse (r t s : ℤ) (h : Depends r t s) :
    rolling r (impulse s) t = 1 := by
  classical
  have hs : s ∈ Finset.Icc (t - r) t := Finset.mem_Icc.mpr h
  unfold rolling
  rw [Finset.sum_eq_single s]
  · simp [impulse]
  · intro i _ hi
    simp [impulse, hi]
  · intro hn
    exact (hn hs).elim

/-- Necessity: each output in the expansion can change under an allowed
    correction. The witness is a unit impulse against an all-zero input. -/
theorem can_change_inside (a b r t : ℤ)
    (hab : a ≤ b) (hr : 0 ≤ r) (hin : a ≤ t ∧ t ≤ b + r) :
    ∃ x y : ℤ → ℤ, AgreeOutside a b x y ∧
      rolling r x t ≠ rolling r y t := by
  obtain ⟨s, ha, hb, hs⟩ := (interval_expansion a b r t hab hr).mpr hin
  refine ⟨fun _ => 0, impulse s, ?_, ?_⟩
  · intro i hi
    have hne : i ≠ s := by
      intro he
      subst i
      exact hi ⟨ha, hb⟩
    simp [impulse, hne]
  · rw [rolling_impulse r t s hs]
    simp [rolling]

/-- Exact characterization of the outputs that may need recomputation. -/
theorem exact_backfill (a b r t : ℤ)
    (hab : a ≤ b) (hr : 0 ≤ r) :
    (∃ x y : ℤ → ℤ, AgreeOutside a b x y ∧
      rolling r x t ≠ rolling r y t) ↔
      a ≤ t ∧ t ≤ b + r := by
  constructor
  · rintro ⟨x, y, h, hne⟩
    by_contra hout
    exact hne (unchanged_outside a b r t x y h hout)
  · exact can_change_inside a b r t hab hr

/-- Composition of two trailing-window dependency relations. -/
theorem depends_comp (r q t s : ℤ) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    (∃ u : ℤ, Depends q t u ∧ Depends r u s) ↔
      Depends (r + q) t s := by
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    constructor <;> omega
  · rintro ⟨hl, hu⟩
    by_cases h : s ≤ t - q
    · refine ⟨t - q, ?_, ?_⟩ <;> constructor <;> omega
    · refine ⟨s, ?_, ?_⟩ <;> constructor <;> omega

end Backfill
