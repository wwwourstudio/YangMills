import Mathlib

/-!
# Uncle Ted — Hamiltonian strong-coupling reduction
Author: Uncle Ted.

Companion to YangMills.lean, not a replacement for its Wilson transfer results.
This file proves scalar estimates and the abstract coercivity transfer.
The application of local perturbation stability to the actual Hamiltonian
is an explicit open obligation, not an axiom or a proved theorem here.
-/

namespace UncleTed

def casimir (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) + 2) / 4

theorem casimir_floor (k : ℕ) (hk : 1 ≤ k) :
    (3 : ℝ) / 4 ≤ casimir k := by
  have h : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold casimir
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (k : ℝ) + 3 by positivity)]

def plaquetteWeight (t : ℝ) : ℝ := 1 - t

theorem plaquette_bounds (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 1) :
    0 ≤ plaquetteWeight t ∧ plaquetteWeight t ≤ 2 := by
  unfold plaquetteWeight
  constructor <;> linarith

theorem local_interaction_bound (g t : ℝ) (hg : 0 < g)
    (hl : -1 ≤ t) (hu : t ≤ 1) :
    |(8 / g^4) * plaquetteWeight t| ≤ 16 / g^4 := by
  have hp : 0 < g^4 := by positivity
  have hw := plaquette_bounds t hl hu
  rw [abs_of_nonneg (mul_nonneg (by positivity) hw.1)]
  calc
    (8 / g^4) * plaquetteWeight t ≤ (8 / g^4) * 2 :=
      mul_le_mul_of_nonneg_left hw.2 (by positivity)
    _ = 16 / g^4 := by ring

theorem rescale_gap (g a c n q : ℝ) (hg : 0 < g)
    (ha : 0 < a) (hc : 0 < c) (h : c * n ≤ q) :
    0 < g^2 / (2*a) * c ∧
    (g^2 / (2*a) * c) * n ≤ (g^2 / (2*a)) * q := by
  constructor
  · positivity
  · calc
      (g^2 / (2*a) * c) * n = (g^2 / (2*a)) * (c*n) := by ring
      _ ≤ (g^2 / (2*a)) * q := mul_le_mul_of_nonneg_left h (by positivity)

/-- A uniform dimensionless quadratic-form gap, on a specified excitation sector.
The actual Hamiltonian and its vacuum must be supplied by a separate construction. -/
def UniformGap {L X : Type*} (normSq : L → X → ℝ)
    (energy : L → X → ℝ) (excited : L → X → Prop) (c : ℝ) : Prop :=
  0 < c ∧ ∀ l x, excited l x → c * normSq l x ≤ energy l x

theorem restrict_gap {L X : Type*} {n q : L → X → ℝ}
    {p r : L → X → Prop} {c : ℝ}
    (h : UniformGap n q p c) (hr : ∀ l x, r l x → p l x) :
    UniformGap n q r c :=
  ⟨h.1, fun l x hx => h.2 l x (hr l x hx)⟩

theorem physical_gap {L X : Type*} {n q : L → X → ℝ}
    {p : L → X → Prop} {c g a : ℝ}
    (hg : 0 < g) (ha : 0 < a) (h : UniformGap n q p c) :
    UniformGap n (fun l x => (g^2 / (2*a)) * q l x) p
      ((g^2 / (2*a)) * c) := by
  refine ⟨by positivity, ?_⟩
  intro l x hx
  exact (rescale_gap g a c (n l x) (q l x) hg ha h.1 (h.2 l x hx)).2

/-- Open interface: uniform stability for the actual dimensionless Hamiltonian
after subtracting its true vacuum energy. This definition does not assert it. -/
def StrongCouplingTarget {L X : Type*} (n : L → X → ℝ)
    (q : ℝ → L → X → ℝ) (p : ℝ → L → X → Prop) : Prop :=
  ∃ gStar c : ℝ, 0 < gStar ∧ 0 < c ∧
    ∀ g > gStar, UniformGap n (q g) (p g) c

#print axioms casimir_floor
#print axioms local_interaction_bound
#print axioms physical_gap
#print axioms restrict_gap

end UncleTed
