import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
/-! Consolidation of all discoverable Axiom Yang–Mills Lean research at commit 05e94e61. External restored reference modules (CoarseProjection, DoobKernel, PlaquetteAction) are not imported; dependent sections are preserved as inactive archive text; proved statements preserve all hypotheses. No unresolved physical claim is an axiom. -/

/-!
# MassGapFull — honest conditional proof-interface master (Axiom)

Status: research only. This file is NOT a proof of existence of four-dimensional
quantum Yang–Mills or of its mass gap. It consolidates an exact published
finite-spectral curriculum and checked conditional algebra, and exposes the
unproved source/cutoff/continuum interfaces as explicit assumptions.

Source snapshot: Axiom 3b6ee8f586024f6ece6c2e8a104f3e18df091f02.
Actual teacher choice: frozen v61 FORCE-AT, course 17, native conditional
absorption. Existing spectral source: NeoYMSpectralCurriculum.lean,
Git blob 697238d218ba528acd3011e40d94f4bc9e767aa1 (attribution retained).
Other accepted source modules (separate imports not silently reconstructed):
mixed-cuts, Wilson coupling, Doob escape, reflected restriction, measured
bridge, YMTransfer overlap and two-hop comparison. Their exact source
references and status are in the accompanying dependency manifest.

The actual structural shell facts are accepted analytical ledger prerequisites,
not formalized Wilson measure declarations in this file. In particular no
actual continuum model, tuneable trajectory, physical relative source bound,
uniform strictly positive spectral margin, hidden-sector recovery, or
physical-time bounded/local intertwiner is produced here. Numerical variables
are NOT a substitute for the actual law. A record of propositions below
names obligations; it does not assert their truth. It is not enough to choose
arbitrary propositions or an artificial model satisfying scalar inequalities.

Stable IDs:
G01–G17 shared ledger prerequisites; C01–C10 scalar controls
(in this file named ctl_* to avoid collision with continuum IDs);
H00 missing actual interpretation of generic absorption variables;
S01–S07 source comparison; M01–M03 actual uniform/variable margin;
T01–T07 cutoff transfer; Z01–Z03 full-field/continuum endpoint.
The 48-node graph initially had seven explicit open/unregistered leaves
H00,S01,S02,S03,M01,T01,T04 and fourteen dependent blocked applications.
The separate continuum ledger has 52 listed gates; 33 have an open component.
These lists overlap and are not a count of all unknown mathematical steps.
-/

/-! Author: Uncle Ted.
Spectral/correlation curriculum: exact nonnegative finite spectral mixtures.
These lemmas are not the Wilson correlation estimate or a Yang–Mills gap.
Only autocovariance/positive spectral weights are used; cancellation in
signed cross-correlations cannot justify a spectral lower edge. -/
open Filter Topology
open scoped BigOperators
namespace NeoYMSpectralCurriculum

/-- A positive spectral coefficient cannot hide a slower geometric rate
behind an arbitrary finite prefactor, provided the bound holds for all n. -/
theorem one_mode_rate {w eig r C : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (h : ∀ n : ℕ, w * eig^n ≤ C * r^n) : eig ≤ r := by
  by_contra! hlt
  have heig : 0 < eig := hr.trans_lt hlt
  have hratio : r / eig < 1 := (div_lt_one heig).mpr hlt
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr heig.le) hratio
  have hlimC : Tendsto (fun n : ℕ => C * (r / eig)^n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlim
  have hlo (n : ℕ) : w ≤ C * (r / eig)^n := by
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos heig n)).mpr (h n)
  exact hw.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlimC (Eventually.of_forall hlo))

theorem one_mode_eventual_rate {w eig r C : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (h : ∀ᶠ n : ℕ in atTop, w * eig^n ≤ C * r^n) : eig ≤ r := by
  by_contra! hlt
  have heig : 0 < eig := hr.trans_lt hlt
  have hratio : r / eig < 1 := (div_lt_one heig).mpr hlt
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr heig.le) hratio
  have hlimC : Tendsto (fun n : ℕ => C * (r / eig)^n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlim
  have hlo : ∀ᶠ n : ℕ in atTop, w ≤ C * (r / eig)^n := by
    filter_upwards [h] with n hn
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos heig n)).mpr hn
  exact hw.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlimC hlo)

/-- Every positive-weight eigencomponent inherits a common covariance
decay envelope; no assumption that every eigencomponent has positive weight. -/
theorem finite_power_mixture_rate {I : Type*} [Fintype I]
    (w eig : I → ℝ) (r C : ℝ) (hw : ∀ i, 0 ≤ w i)
    (heig : ∀ i, 0 ≤ eig i) (hr : 0 ≤ r)
    (h : ∀ n : ℕ, (∑ i, w i * (eig i)^n) ≤ C * r^n) :
    ∀ i, 0 < w i → eig i ≤ r := by
  classical
  intro i hi
  apply one_mode_rate hi hr
  intro n
  exact (Finset.single_le_sum (f := fun j => w j * (eig j)^n)
    (fun j _ => mul_nonneg (hw j) (pow_nonneg (heig j) _))
    (Finset.mem_univ i)).trans (h n)

/-- Converse: total spectral weight is a valid prefactor. -/
theorem finite_power_mixture_envelope {I : Type*} [Fintype I]
    (w eig : I → ℝ) (r : ℝ) (hw : ∀ i, 0 ≤ w i)
    (heig : ∀ i, 0 ≤ eig i) (_hr : 0 ≤ r)
    (h : ∀ i, 0 < w i → eig i ≤ r) (n : ℕ) :
    (∑ i, w i * (eig i)^n) ≤ (∑ i, w i) * r^n := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : w i = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (heig i) (h i (lt_of_le_of_ne (hw i) (Ne.symm hz))) n) (hw i)

/-- Equivalent finite transfer spectral criterion, exact all-time decay. -/
theorem finite_power_mixture_iff {I : Type*} [Fintype I]
    (w eig : I → ℝ) (r : ℝ) (hw : ∀ i, 0 ≤ w i)
    (heig : ∀ i, 0 ≤ eig i) (hr : 0 ≤ r) :
    (∃ C : ℝ, ∀ n : ℕ, (∑ i, w i * (eig i)^n) ≤ C * r^n) ↔
    (∀ i, 0 < w i → eig i ≤ r) := by
  constructor
  · rintro ⟨C, h⟩
    exact finite_power_mixture_rate w eig r C hw heig hr h
  · intro h
    exact ⟨∑ i, w i, finite_power_mixture_envelope w eig r hw heig hr h⟩

/-- Euclidean physical-time 2na autocovariances and nonnegative spectral
weights: a common exponential mass rate excludes all visible lower energies. -/
theorem finite_energy_covariance_iff {I : Type*} [Fintype I]
    (w E : I → ℝ) (a m : ℝ) (ha : 0 < a) (hw : ∀ i, 0 ≤ w i) :
    (∃ C : ℝ, ∀ n : ℕ,
      (∑ i, w i * Real.exp ((n:ℝ) * (-(2*a*E i)))) ≤
        C * Real.exp ((n:ℝ) * (-(2*a*m)))) ↔
    (∀ i, 0 < w i → m ≤ E i) := by
  simp only [Real.exp_natCast_mul]
  rw [finite_power_mixture_iff w (fun i => Real.exp (-(2*a*E i)))
    (Real.exp (-(2*a*m))) hw (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le]
  constructor
  · intro h i hi
    have he := Real.exp_le_exp.mp (h i hi)
    by_contra! hn
    have hh := mul_pos (show 0 < 2*a by positivity) (sub_pos.mpr hn)
    nlinarith
  · intro h i hi
    apply Real.exp_le_exp.mpr
    have hh := mul_nonneg (show 0 ≤ 2*a by positivity) (sub_nonneg.mpr (h i hi))
    nlinarith

#print axioms one_mode_eventual_rate
#print axioms one_mode_rate
#print axioms finite_power_mixture_rate
#print axioms finite_power_mixture_envelope
#print axioms finite_power_mixture_iff
#print axioms finite_energy_covariance_iff
end NeoYMSpectralCurriculum


namespace MassGapFull

/- Exact actual Neo-selected conditional absorption (native worker receipt
   from course 17; independent Lean check, standard axioms only).
   This is an implication. In physical theory hV, hQ, hd, hmargin, h1 and h2
   must be supplied by actual definitions/proofs, not by this theorem.
   Author explicitly references the supplied margin (unused in the original
   weak inequality) for a warning-free proof; the statement is unchanged. -/
theorem ctl_C02_neo17 (V W Q b d R A E : ℝ)
    (hV : V = W + Q) (hQ : 0 ≤ Q) (hd : 0 ≤ d)
    (hmargin : d < b)
    (h1 : b*V + (6601719 / 66017200000 : ℝ) ≤
      R+d*W + (6601719 / 66017200000 : ℝ))
    (h2 : R ≤ A*E) : (b-d)*V ≤ A*E := by
  have hm : 0 < b-d := sub_pos.mpr hmargin
  have hp := mul_nonneg hd hQ
  nlinarith [hm]

/-- Actual Neo worker C01 picked this finite-sum proof. Padded coordinates
are only a conditional summation control, not the actual source lower. -/
theorem ctl_C01_class_sum (x y : Fin 684 → ℝ)
    (h : ∀ i, x i ≤ y i) : (∑ i, x i) ≤ ∑ i, y i := by
  exact Finset.sum_le_sum fun i _ => h i

/-- C03: model top action failed; exhaustive existing action library found
action 3 (linarith) native accepted. The premises remain explicit. -/
theorem ctl_C03_intermediate (D d0 eta J : ℝ)
    (h1 : eta*J ≤ d0) (h2 : d0 ≤ D) : eta*J ≤ D := by
  linarith

/- C04–C10 are author-formalized algebraic bridges for the user's scaffold,
not learned Neo successes. Their actual source premises remain missing. -/
theorem ctl_C04_resolvent_scalar (lam t : ℝ)
    (hl : 0 ≤ lam) (ht : 0 < t) (h : lam ≤ t) :
    1 ≤ 2*t/(lam+t) := by
  exact (le_div_iff₀ (by linarith : 0 < lam+t)).2 (by linarith)

theorem ctl_C05_mass_subtraction (D L rho eta J : ℝ)
    (hD : rho*J ≤ D) (hL : L ≤ (rho-eta)*J) :
    eta*J ≤ D-L := by
  nlinarith

theorem ctl_C06_band_energy (t M E eta J : ℝ)
    (ht : 0 ≤ t) (hM : eta*J ≤ M) (hE : t*M ≤ E) :
    t*(eta*J) ≤ E := by
  exact (mul_le_mul_of_nonneg_left hM ht).trans hE

theorem ctl_C07_paid_decrement (D d0 eps E t eta J : ℝ)
    (hd0 : 0 ≤ d0) (heps : 0 ≤ eps)
    (hD : d0+eps*E ≤ D) (hE : t*(eta*J) ≤ E) :
    eps*(t*(eta*J)) ≤ D := by
  have h := mul_le_mul_of_nonneg_left hE heps
  linarith

theorem ctl_C08_one_step (Jold Jnew D delta : ℝ)
    (hD : D=Jold-Jnew) (h : delta*Jnew ≤ D) :
    (1+delta)*Jnew ≤ Jold := by
  nlinarith

theorem ctl_C09_two_step (J0 J1 J2 d0 d1 : ℝ)
    (hd : 0 ≤ d0) (h0 : (1+d0)*J1 ≤ J0)
    (h1 : (1+d1)*J2 ≤ J1) :
    ((1+d0)*(1+d1))*J2 ≤ J0 := by
  calc
    ((1+d0)*(1+d1))*J2 = (1+d0)*((1+d1)*J2) := by ring
    _ ≤ (1+d0)*J1 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ J0 := h0

theorem ctl_C10_outgoing_transfer (Jout Jgraph B : ℝ)
    (h1 : Jout ≤ Jgraph) (h2 : Jgraph ≤ B) : Jout ≤ B :=
  h1.trans h2

/-- Actual physical interpretation is EXTERNAL to this numerical interface.
J = surviving exterior squared norm; d0 = intermediate exact zero-atom
decrement; dStar = remaining residual norm squared. T/K is actual compressed
spectral first moment only after model identification. -/
structure ShellQuantities where
  oldJ : ℝ
  J : ℝ
  midJ : ℝ
  D : ℝ
  d0 : ℝ
  dStar : ℝ
  epsilon : ℝ
  K : ℕ
  T : ℝ
  spectralEnergy : ℝ

/-- G07,G13,G14: exact analytical ledger identities as explicit proof
inputs. Proofs of them for arbitrary numbers are not asserted. -/
structure ShellExactInputs (x : ShellQuantities) : Prop where
  survival_nonneg : 0 ≤ x.J
  zero_atom_nonneg : 0 ≤ x.d0
  residual_nonneg : 0 ≤ x.dStar
  epsilon_nonneg : 0 ≤ x.epsilon
  nonempty_classes : 0 < x.K
  class_coverage_cap : x.K ≤ 684
  decrement : x.D = x.oldJ-x.J
  intermediate : x.d0 = x.midJ-x.J
  orthogonal_split : x.D = x.d0+x.dStar
  normalized_energy : x.T/(x.K:ℝ) = x.spectralEnergy
  paid_decrement : x.d0+x.epsilon*x.spectralEnergy ≤ x.D

/-- S01 direct branch: actual positive intermediate fraction is OPEN. -/
theorem intermediate_source_branch (x : ShellQuantities)
    (h : ShellExactInputs x) (eta : ℝ)
    (actual_fraction : eta*x.J ≤ x.d0) : eta*x.J ≤ x.D := by
  exact actual_fraction.trans (by linarith [h.orthogonal_split, h.residual_nonneg])

structure BandQuantities where
  threshold : ℝ
  rho : ℝ
  eta : ℝ
  lowMass : ℝ
  positiveMass : ℝ
  regularizedLowLoss : ℝ

/-- Missing physical premises S02/S03/M01/M02 are explicitly named. S04/S06
are positive spectral integration bridges requiring the actual spectral measure.
No positive-band lower is inferred merely from removal of an exact zero atom. -/
structure PositiveBandInputs (x : ShellQuantities) (a : BandQuantities) : Prop where
  threshold_pos : 0 < a.threshold
  fraction_pos : 0 < a.eta
  epsilon_pos : 0 < x.epsilon
  actual_source_mass_lower : a.rho*x.J ≤ x.dStar
  actual_low_loss_upper : 2*a.regularizedLowLoss ≤ (a.rho-a.eta)*x.J
  integrated_pointwise_kernel_bound : a.lowMass ≤ 2*a.regularizedLowLoss
  positive_mass_split : x.dStar = a.lowMass+a.positiveMass
  spectral_band_energy : a.threshold*a.positiveMass ≤ x.spectralEnergy

theorem conditional_positive_band_mass (x : ShellQuantities) (a : BandQuantities)
    (h : PositiveBandInputs x a) : a.eta*x.J ≤ a.positiveMass := by
  have hlo := h.integrated_pointwise_kernel_bound.trans h.actual_low_loss_upper
  have hm := ctl_C05_mass_subtraction x.dStar a.lowMass a.rho a.eta x.J
    h.actual_source_mass_lower hlo
  linarith [h.positive_mass_split]

theorem conditional_positive_band_energy (x : ShellQuantities) (a : BandQuantities)
    (h : PositiveBandInputs x a) :
    a.threshold*(a.eta*x.J) ≤ x.spectralEnergy :=
  ctl_C06_band_energy a.threshold a.positiveMass x.spectralEnergy a.eta x.J
    (le_of_lt h.threshold_pos) (conditional_positive_band_mass x a h) h.spectral_band_energy

def relativeMargin (x : ShellQuantities) (a : BandQuantities) : ℝ :=
  x.epsilon*(a.threshold*a.eta)

/-- Conditional source-relative shell margin. The actual inequalities in
PositiveBandInputs are not established by this implication. -/
theorem conditional_shell_margin (x : ShellQuantities) (a : BandQuantities)
    (h : ShellExactInputs x) (hb : PositiveBandInputs x a) :
    0 < relativeMargin x a ∧ relativeMargin x a*x.J ≤ x.D := by
  constructor
  · exact mul_pos hb.epsilon_pos (mul_pos hb.threshold_pos hb.fraction_pos)
  · have hc := ctl_C07_paid_decrement x.D x.d0 x.epsilon x.spectralEnergy
      a.threshold a.eta x.J h.zero_atom_nonneg h.epsilon_nonneg
      h.paid_decrement (conditional_positive_band_energy x a hb)
    simpa only [relativeMargin, mul_assoc] using hc

/-- T02 algebra: if the source-relative bound has truly been supplied,
one obtains the step recurrence. Cutoff compatibility is not proved. -/
theorem conditional_shell_recurrence (x : ShellQuantities) (delta : ℝ)
    (h : ShellExactInputs x) (hsource : delta*x.J ≤ x.D) :
    (1+delta)*x.J ≤ x.oldJ :=
  ctl_C08_one_step x.oldJ x.J x.D delta h.decrement hsource

/-- T03 finite conditional iteration. No bound on the physical product is
obtained without the actual rate schedule. -/
theorem conditional_product_profile (J delta : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ delta n)
    (hstep : ∀ n, (1+delta n)*J (n+1) ≤ J n) :
    ∀ n, (∏ i ∈ Finset.range n, (1+delta i))*J n ≤ J 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hp : 0 ≤ (∏ i ∈ Finset.range n, (1+delta i)) :=
        Finset.prod_nonneg fun i _ => by linarith [hd i]
      rw [Finset.prod_range_succ]
      calc
        ((∏ i ∈ Finset.range n, (1+delta i))*(1+delta n))*J (n+1) =
          (∏ i ∈ Finset.range n, (1+delta i))*((1+delta n)*J (n+1)) := by ring
        _ ≤ (∏ i ∈ Finset.range n, (1+delta i))*J n :=
          mul_le_mul_of_nonneg_left (hstep n) hp
        _ ≤ J 0 := ih

/- These are uninstantiated statements to be formalized with actual canonical
Wilson probability, operators and physical geometry. Providing arbitrary True
propositions would NOT identify the required theory. The record is an interface
for explicit future definitions and proofs, not a completed construction. -/
structure PhysicalOpenStatements where
  h00_actualAbsorptionBinding : Prop
  g14_actualPaidDecrementIdentification : Prop
  s01_intermediateRelativeSource : Prop
  s02_residualRelativeSource : Prop
  s03_canonicalLowLossBound : Prop
  m01_admissibleMarginSchedule : Prop
  t01_cutoffTrajectoryNormalization : Prop
  t04_physicalShellCoverage : Prop
  t05_summedPhysicalDecay : Prop
  z01_fullFieldHiddenRecovery : Prop
  z02_continuumTheoryIdentification : Prop

structure PhysicalOpenProofs (p : PhysicalOpenStatements) : Prop where
  source_route_identification :
    p.h00_actualAbsorptionBinding ∨ p.g14_actualPaidDecrementIdentification
  actual_source_margin_branch :
    p.s01_intermediateRelativeSource ∨
      (p.s02_residualRelativeSource ∧ p.s03_canonicalLowLossBound)
  m01 : p.m01_admissibleMarginSchedule
  t01 : p.t01_cutoffTrajectoryNormalization
  t04 : p.t04_physicalShellCoverage
  t05 : p.t05_summedPhysicalDecay
  z01 : p.z01_fullFieldHiddenRecovery
  z02 : p.z02_continuumTheoryIdentification

def sourceGraphOpenIDs : List String :=
  ["H00","S01","S02","S03","M01","T01","T04"]

def sourceGraphBlockedApplicationIDs : List String :=
  ["S04","S05","S06","S07","M02","M03","T02","T03","T05","T06","T07","Z01","Z02","Z03"]

/-- Core recovery/limit inequality (continuum ledger C48), mathematically
conditional on BOTH actual cutoff bound and matching energy and
vacuum-relative norm convergence. No reflection positivity or reconstruction
is derived from these scalar sequences. -/
theorem form_lower_bound_limit {energy normSq : ℕ → ℝ} {e n m : ℝ}
    (he : Tendsto energy atTop (𝓝 e))
    (hn : Tendsto normSq atTop (𝓝 n))
    (hcut : ∀ k, m*normSq k ≤ energy k) : m*n ≤ e := by
  have hh : Tendsto (fun k => m*normSq k) atTop (𝓝 (m*n)) :=
    tendsto_const_nhds.mul hn
  exact le_of_tendsto_of_tendsto hh he (Eventually.of_forall hcut)

/-- Comparison data only: actual continuum Hilbert space, physical Hamiltonian,
form domain and vacuum must separately be constructed and identified. -/
structure FormComparison (State : Type*) where
  cutoffEnergy : ℕ → State → ℝ
  cutoffVacuumRelativeNormSq : ℕ → State → ℝ
  limitEnergy : State → ℝ
  limitVacuumRelativeNormSq : State → ℝ
  mass : ℝ

structure FormComparisonInputs {State : Type*} (x : FormComparison State) : Prop where
  mass_pos : 0 < x.mass
  uniform_cutoff_form_bound : ∀ k v, x.mass*x.cutoffVacuumRelativeNormSq k v ≤ x.cutoffEnergy k v
  actual_energy_recovery : ∀ v, Tendsto (fun k => x.cutoffEnergy k v) atTop (𝓝 (x.limitEnergy v))
  actual_vacuum_relative_norm_recovery : ∀ v,
    Tendsto (fun k => x.cutoffVacuumRelativeNormSq k v) atTop (𝓝 (x.limitVacuumRelativeNormSq v))

/-- Conditional numerical continuum form bound, NOT a construction or
proof of the Clay statement. The full physical model and all comparison
hypotheses remain to be supplied. -/
theorem conditional_limit_form_gap {State : Type*} (x : FormComparison State)
    (h : FormComparisonInputs x) :
    0 < x.mass ∧ ∀ v, x.mass*x.limitVacuumRelativeNormSq v ≤ x.limitEnergy v := by
  refine ⟨h.mass_pos, ?_⟩
  intro v
  exact form_lower_bound_limit (h.actual_energy_recovery v)
    (h.actual_vacuum_relative_norm_recovery v) (fun k => h.uniform_cutoff_form_bound k v)

/- Continuum acceptance map, 52 stable IDs (Axiom evidence/ym-continuum-atomic-map/README.md).
I = inherited mathematical method at stated assumptions; C = conditional join;
O = actual model input open in the ledger. These Prop fields name all the
requested interfaces, not definitions of actual Wilson measures or fields.
They are not silently assumed; each proof field below must be supplied. -/
structure LegacyConditionalContinuumStatements where
  /-- C01 [I]. Dependencies: compact G, continuous finite action. Finite compact-link Wilson partition function Z is finite and positive; normalized measure exists relative to product Haar. -/
  c01_finiteWilsonNormalization : Prop
  /-- C02 [I]. Dependencies: C01. Exact lattice gauge transformation on links preserves Haar and all plaquette trace factors, hence the law. -/
  c02_latticeGaugeInvariance : Prop
  /-- C03 [I at stated discretization]. Dependencies: Wilson reflection-positive discretization; actual boundary/reflection compatibility. Appropriate time-link and time-site reflection quadratic forms are nonnegative on physical positive-time cylinders. -/
  c03_latticeReflectionPositivity : Prop
  /-- C04 [I, fixed cutoff]. Dependencies: C01–03, strict kernel positivity and spectral construction. Normalized symmetric positive transfer on the physical fixed-volume space has the specified stationary top singlet state; its time step is a. -/
  c04_fixedCutoffTransferVacuum : Prop
  /-- C05 [I]. Dependencies: C01, compactness/projection consistency. At fixed cutoff, a consistent subsequence of increasing boxes has a local weak limit on the countably indexed product of compact link spaces. -/
  c05_fixedCutoffSpatialSubsequence : Prop
  /-- C06 [C]. Dependencies: C02–03,C05; continuous local tests. Local weak limit preserves cylinder reflection positivity, gauge symmetry and supported inherited translations. -/
  c06_inheritedCylinderPositivity : Prop
  /-- C07 [O; subsequential compactness does not prove uniqueness]. Dependencies: C04–06. Select a cutoff stationary state family whose spatial limit is translation invariant and boundary independent on all declared observables. -/
  c07_cutoffStationaryFamilyUniqueness : Prop
  /-- C08 [I/C for exact pushforward; O for physical matching identifications]. Dependencies: C02–04; actual block maps. Exact blocking pushforward, source measures, gauge equivariance and retained/complement spaces are identified at every scale. -/
  c08_exactBlockingAndModelMatching : Prop
  /-- C09 [O]. Dependencies: C08; H.13/H.19. Derive uniform one-step relevant/marginal/stable coordinate estimates from actual pushed-forward Wilson interactions; sum all multiscale exceptional histories with uniform constants. -/
  c09_uniformRGMultiscaleEstimates : Prop
  /-- C10 [O]. Dependencies: C09; H.23. Prove chosen gauge-invariant relevant/marginal coordinates exhaustive and remaining interactions contract. -/
  c10_completeRelevantMarginalCoordinates : Prop
  /-- C11 [O]. Dependencies: C09–10; I.33, J.33, K.43. Tune and match an RG family with a single physical calibration, universal asymptotically free coefficients and controlled remainders across horizons. -/
  c11_tunedPhysicalCalibration : Prop
  /-- C12 [O; local raw-loop result does not fill this]. Dependencies: C11; H.33–35; J.33 plus either J.10/J.18 or J.23/J.27. Prove terminal physical form gap, discarded-sector coercivity and reverse-transfer losses leaving a common strictly positive margin. -/
  c12_terminalPhysicalGapAndComplement : Prop
  /-- C13 [C; conditional on open C12 and J.35]. Dependencies: C12; J.35. On every sufficiently fine selected cutoff and all volumes, H_a,V form dominates m_*||(I−P_a,V)u||² with the same m_*>0. This interface remains blocked until the physical premises are established. -/
  c13_uniformCutoffEnergyFormBound : Prop
  /-- C14 [O]. Dependencies: C07,C11; K.8. Every fixed positive-resolution observable is a specified gauge-invariant smeared/regularized coordinate with cutoff-independent target topology; local unflowed fields are a separate family. -/
  c14_specifiedRegularizedObservables : Prop
  /-- C15 [O]. Dependencies: C14; K.8. For every ε>0 choose a compact subset in the joint regularized state space with probability ≥1−ε uniformly over selected cutoff states. -/
  c15_uniformTightness : Prop
  /-- C16 [C]. Dependencies: C15 and topology hypotheses. Prokhorov/subsequence gives joint Radon law on that space with weak convergence for bounded continuous tests. -/
  c16_jointRadonLimit : Prop
  /-- C17 [O]. Dependencies: C14; K.12. For every regularized label tuple and Schwartz test, obtain seminorm-based uniform moment bounds of order high enough for uniform integrability. -/
  c17_uniformMomentBounds : Prop
  /-- C18 [C]. Dependencies: C16–17; uniform integrability and continuity. Regularized polynomial moments converge on common tests, define tempered distribution tensors and inherit permutation symmetry. -/
  c18_regularizedSchwingerTensors : Prop
  /-- C19 [O]. Dependencies: C18; K.19–20. Lattice approximations to arbitrary physical translations converge consistently, and rotations in compact subsets of O(4) have vanishing anisotropy error. -/
  c19_physicalTranslationRotationMatching : Prop
  /-- C20 [C]. Dependencies: C18–19. Full Euclidean covariance of regularized Schwinger tensors follows by density and convergence. -/
  c20_regularizedEuclideanCovariance : Prop
  /-- C21 [O]. Dependencies: C03,C18; K.23 premises. Reflection action on regularized insertions respects time-support/reflection-compatible approximants; reflected polynomial evaluations converge. -/
  c21_reflectionCompatibleApproximants : Prop
  /-- C22 [C]. Dependencies: C21. Regularized continuum reflection positivity follows by limit on finite positive-time polynomial tests. -/
  c22_regularizedReflectionPositivity : Prop
  /-- C23 [O]. Dependencies: C17–18; K.29/K.35. Supply uniform factorial/order-controlled bound across n using a fixed continuous Hilbertian Schwartz seminorm; regularized positive OS norm and higher connected witness survive. -/
  c23_regularizedGrowthAndWitness : Prop
  /-- C24 [O]. Dependencies: C11; K.42/K.43. Construct actual renormalized unflowed O_P,a for generating gauge-invariant local differential curvature-polynomial labels P with fixed tensor conjugations and mixing prescriptions. -/
  c24_renormalizedLocalComposites : Prop
  /-- C25 [O]. Dependencies: C24, selected state family C07. For each local field tuple, renormalized joint distributions converge on Schwartz tests flat to all orders on every coincidence diagonal. -/
  c25_separatedLocalDistributionLimit : Prop
  /-- C26 [O]. Dependencies: C25; independent K.43 data. Construct a specified full-Schwartz extension and prove convergence to it, with consistent contact counterterms. -/
  c26_coincidenceContactExtension : Prop
  /-- C27 [O]. Dependencies: C26; distribution seminorm estimates. Full local distributions are tempered and normalized at degree 0; form a continuous functional on the finite-word Borchers-Uhlmann test algebra. -/
  c27_temperedFullLocalDistributions : Prop
  /-- C28 [O]. Dependencies: C26–27. Tensor permutation symmetry, conjugation and Euclidean covariance hold on full local tests including contacts, not only separated tests. -/
  c28_fullLocalCovarianceConjugation : Prop
  /-- C29 [O for local family]. Dependencies: C26–28; actual reflection-compatible contact extension. For every finite collection of positive-time test words F_i and complex c_i, sum conj(c_i)c_j S(Θ F_i F_j)≥0. -/
  c29_localReflectionPositivity : Prop
  /-- C30 [O]. Dependencies: C27; M.6/B.11. The local corrected OS growth criterion holds, e.g. source's sufficient factorial bound with uniform order controls. -/
  c30_localOSGrowth : Prop
  /-- C31 [O]. Dependencies: C26–30; actual uniform clustering or independent proof. For each local finite test word pair F,G with separated translated supports, S(F τ_xG)→S(F)S(G) along the required Euclidean directions. -/
  c31_localClustering : Prop
  /-- C32 [O]. Dependencies: C24–28; K.43. Gauge Ward rows, curvature/Bianchi and differential descendants pass on all Schwartz tests with predetermined contact terms; no disappearing identities at diagonals. -/
  c32_gaugeWardAndBianchi : Prop
  /-- C33 [O]. Dependencies: C24–28,C32. Fix operator mixing by nondegenerate renormalization conditions and match curvature-square/action coefficient, short-distance/OPE/asymptotic freedom predictions to C11. -/
  c33_operatorMixingAndActionMatching : Prop
  /-- C34 [O]. Dependencies: C24–26,C33. For every auxiliary regulator or relevant/marginal deformation, prove vanishing FULL local Schwinger differences by insertion estimates; small bare coefficients alone insufficient. -/
  c34_regulatorIndependence : Prop
  /-- C35 [O]. Dependencies: C32–34,C39 below. Construct conserved normalized local stress tensor with Ward/contact relations, and reconstruct its charges as the translation generators on their stated domain. -/
  c35_stressTensorTranslationCharges : Prop
  /-- C36 [O]. Dependencies: C26,C29; witnesses independent of C23. A centered positive-time local test word has strictly positive local OS norm; at least one separated-support higher connected local correlator is nonzero. -/
  c36_nonzeroLocalWitness : Prop
  /-- C37 [O]. Dependencies: C24,C32–36. Local field family generates intended physical cyclic sector and separates local states; specify all additional field labels if needed. -/
  c37_localFieldCompleteness : Prop
  /-- C38 [C]. Dependencies: C29; C30; positivity Cauchy–Schwarz. Positive reflected sesquilinear form yields null-space quotient and completed physical Hilbert space; unit gives norm-one vacuum. -/
  c38_physicalHilbertQuotient : Prop
  /-- C39 [I/C]. Dependencies: C27–31,C38; established reconstruction theorem. Corrected OS reconstruction gives strongly continuous Poincaré action, positive energy, common invariant dense field domain, local commuting fields on that domain, cyclic invariant vacuum and nonnegative self-adjoint H_loc. -/
  c39_correctedOSReconstruction : Prop
  /-- C40 [O; optional stronger net, not automatic]. Dependencies: C39; B.13 explicitly extra. If required, promote weak domain locality to local bounded operator algebras via essential self-adjointness and strong commutation of spacelike separated closures, plus covariance and cyclicity. -/
  c40_strongLocalNetIfRequired : Prop
  /-- C41 [O]. Dependencies: C07,C11,C37; L.37. A common bounded gauge-invariant positive-time algebra C has quotient images dense in every cutoff physical Hilbert space and its continuum bounded space. -/
  c41_commonDenseCutoffContinuumCore : Prop
  /-- C42 [O]. Dependencies: C41; L.37. Reflection norm pairings converge for every F,G in C, including common unit vector normalized in all spaces. -/
  c42_convergenceOfReflectionPairings : Prop
  /-- C43 [O]. Dependencies: C41–42; L.37. For every fixed physical t≥0 and F,G∈C, ⟨[F]_a,S_a(t)[G]_a⟩→⟨[F],S_b(t)[G]⟩. S_b is strongly continuous symmetric contraction semigroup with invariant unit; cutoff/continuum use same physical time. -/
  c43_physicalTimeSemigroupPairings : Prop
  /-- C44 [C]. Dependencies: C41–43, self-adjoint semigroups. From convergence of core pairings and semigroup composition, weak plus norm convergence yields intrinsic strong semigroup convergence; extend to all convergent vectors by contractivity. -/
  c44_strongSemigroupConvergence : Prop
  /-- C45 [I/C]. Dependencies: C44; L.35–36, L.39. Generalized Mosco recovery for closed nonnegative physical energy forms follows from that strong semigroup convergence; the common normalized unit gives strongly convergent vacuum projections. -/
  c45_energyFormRecoveryAndVacuum : Prop
  /-- C46 [O; equivalent to gap once spectral theorem applied]. Dependencies: C12, or independent genuine physical estimate. Alternative common-rate route: cutoff dense centered vectors satisfy ⟨v,S_a(t)v⟩≤C_a,v exp(−m_*t) for all t≥0, one volume/cutoff-independent m_*>0. -/
  c46_commonCutoffAutocovarianceRate : Prop
  /-- C47 [C]. Dependencies: C46; spectral theorem. For each spectral interval (0,r] with r<m_*, positivity of spectral measure and C46 force spectral weight zero on dense centered core, hence everywhere. -/
  c47_denseSpectralExclusion : Prop
  /-- C48 [C]. Dependencies: C13 or C47; C45. Cutoff form lower bound passes through recovery: E_a(u_a)→E(u), u_a→u and P_a u_a→Pu imply E(u)≥m_*||(I−P)u||². The conditional scalar result does not establish actual cutoff bounds or recovery. -/
  c48_continuumEnergyLowerBound : Prop
  /-- C49 [O (central independent interface)]. Dependencies: C37,C39,C41–43; M.29/K.43. Construct onto vacuum-preserving unitary W from full bounded comparison Hilbert space onto the cyclic local reconstruction, intertwining semigroups for every physical t≥0. -/
  c49_ontoBoundedLocalIntertwiner : Prop
  /-- C50 [C]. Dependencies: C49,C48. Equality of generators and domains under W follows from semigroup uniqueness, so C48 transfers to actual local H_loc. -/
  c50_localGeneratorTransfer : Prop
  /-- C51 [C]. Dependencies: C36,C50; spectral theorem. The reconstructed physical kernel consists only of the vacuum via C50 and invariant unit; positive local witness ensures nonzero complement, hence finite positive bottom of positive spectrum ≥m_*. -/
  c51_uniqueVacuumNonzeroComplement : Prop
  /-- C52 [O, final target]. Dependencies: C01–51; Clay §4. All above statements hold for each compact simple G with same theory identification, physical units, unbounded spatial exhaustion and required axiomatic endpoint. -/
  c52_allCompactSimpleGroupsEndpoint : Prop

structure LegacyConditionalContinuumAcceptance (p : LegacyConditionalContinuumStatements) : Prop where
  c01 : p.c01_finiteWilsonNormalization
  c02 : p.c02_latticeGaugeInvariance
  c03 : p.c03_latticeReflectionPositivity
  c04 : p.c04_fixedCutoffTransferVacuum
  c05 : p.c05_fixedCutoffSpatialSubsequence
  c06 : p.c06_inheritedCylinderPositivity
  c07 : p.c07_cutoffStationaryFamilyUniqueness
  c08 : p.c08_exactBlockingAndModelMatching
  c09 : p.c09_uniformRGMultiscaleEstimates
  c10 : p.c10_completeRelevantMarginalCoordinates
  c11 : p.c11_tunedPhysicalCalibration
  c12 : p.c12_terminalPhysicalGapAndComplement
  c13 : p.c13_uniformCutoffEnergyFormBound
  c14 : p.c14_specifiedRegularizedObservables
  c15 : p.c15_uniformTightness
  c16 : p.c16_jointRadonLimit
  c17 : p.c17_uniformMomentBounds
  c18 : p.c18_regularizedSchwingerTensors
  c19 : p.c19_physicalTranslationRotationMatching
  c20 : p.c20_regularizedEuclideanCovariance
  c21 : p.c21_reflectionCompatibleApproximants
  c22 : p.c22_regularizedReflectionPositivity
  c23 : p.c23_regularizedGrowthAndWitness
  c24 : p.c24_renormalizedLocalComposites
  c25 : p.c25_separatedLocalDistributionLimit
  c26 : p.c26_coincidenceContactExtension
  c27 : p.c27_temperedFullLocalDistributions
  c28 : p.c28_fullLocalCovarianceConjugation
  c29 : p.c29_localReflectionPositivity
  c30 : p.c30_localOSGrowth
  c31 : p.c31_localClustering
  c32 : p.c32_gaugeWardAndBianchi
  c33 : p.c33_operatorMixingAndActionMatching
  c34 : p.c34_regulatorIndependence
  c35 : p.c35_stressTensorTranslationCharges
  c36 : p.c36_nonzeroLocalWitness
  c37 : p.c37_localFieldCompleteness
  c38 : p.c38_physicalHilbertQuotient
  c39 : p.c39_correctedOSReconstruction
  c40 : p.c40_strongLocalNetIfRequired
  c41 : p.c41_commonDenseCutoffContinuumCore
  c42 : p.c42_convergenceOfReflectionPairings
  c43 : p.c43_physicalTimeSemigroupPairings
  c44 : p.c44_strongSemigroupConvergence
  c45 : p.c45_energyFormRecoveryAndVacuum
  c46 : p.c46_commonCutoffAutocovarianceRate
  c47 : p.c47_denseSpectralExclusion
  c48 : p.c48_continuumEnergyLowerBound
  c49 : p.c49_ontoBoundedLocalIntertwiner
  c50 : p.c50_localGeneratorTransfer
  c51 : p.c51_uniqueVacuumNonzeroComplement
  c52 : p.c52_allCompactSimpleGroupsEndpoint

def continuumLedgerOpenIDs : List String :=
  ["C07", "C08", "C09", "C10", "C11", "C12", "C14", "C15", "C17", "C19", "C21", "C23", "C24", "C25", "C26", "C27", "C28", "C29", "C30", "C31", "C32", "C33", "C34", "C35", "C36", "C37", "C40", "C41", "C42", "C43", "C46", "C49", "C52"]

/-- A conditional interface can be blocked by missing evidence without adding
an independent direct-open component to the 33-label source registry.
allOf lists required evidence; each group in oneOf requires at least one
alternative. This is a targeted audit of C13 and C48, not an exhaustive
transitive-closure ledger or a proof of any of their physical hypotheses. -/
structure ContinuumBlockedDependency where
  interfaceID : String
  allOf : List String
  oneOf : List (List String)

def continuumLedgerAuditedBlockedDependencies : List ContinuumBlockedDependency :=
  [{ interfaceID := "C13", allOf := ["C12", "J.35"], oneOf := [] },
   { interfaceID := "C48", allOf := ["C45"], oneOf := [["C13", "C47"]] }]

/-- These two audited conditional labels are deliberately distinct from the
33 direct-open component labels. This asserts only list size. -/
theorem continuum_audited_blocked_labels_count :
    continuumLedgerAuditedBlockedDependencies.length = 2 := by decide

/-- Machine-checkable dependency counts; counts are labels, not a proof-completion metric. -/
theorem continuum_open_labels_count : continuumLedgerOpenIDs.length = 33 := by decide
theorem source_open_labels_count : sourceGraphOpenIDs.length = 7 := by decide
theorem source_blocked_labels_count : sourceGraphBlockedApplicationIDs.length = 14 := by decide

#print axioms ctl_C01_class_sum
#print axioms ctl_C02_neo17
#print axioms ctl_C03_intermediate
#print axioms ctl_C04_resolvent_scalar
#print axioms ctl_C05_mass_subtraction
#print axioms ctl_C06_band_energy
#print axioms ctl_C07_paid_decrement
#print axioms ctl_C08_one_step
#print axioms ctl_C09_two_step
#print axioms ctl_C10_outgoing_transfer
#print axioms intermediate_source_branch
#print axioms conditional_positive_band_mass
#print axioms conditional_positive_band_energy
#print axioms conditional_shell_margin
#print axioms conditional_shell_recurrence
#print axioms conditional_product_profile
#print axioms form_lower_bound_limit
#print axioms conditional_limit_form_gap
#print axioms continuum_open_labels_count
#print axioms source_open_labels_count
#print axioms source_blocked_labels_count

end MassGapFull

/-! Archive M001: evidence/neo-research-frontiers/YangMillsFrontier.lean
Original Git blob b73488e0d6365e5dc491095316a4b240e3e2e7ab. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M001
/-!
# Yang–Mills research frontier: uniform physical gap transfer

Author: Uncle Ted.

This is a checked analytic bridge, NOT a formalization or solution of the full Clay
Yang–Mills existence and mass-gap problem. Jaffe–Witten's target requires a
nontrivial four-dimensional quantum Yang–Mills theory for every compact simple
gauge group, and a positive spectral gap for its Hamiltonian.

We isolate the missing uniform regulated coercivity and genuine continuum
construction/reconstruction rather than assuming those are already proved.
All limiting energies must be in the same physical units, and the state class
must correspond to physical, vacuum-orthogonal states of the genuine theory.
-/
open Filter Topology
namespace YangMillsFrontier

/-- A uniform lower bound survives simultaneous convergence of energies and squared norms. -/
theorem transfer_uniform_bound
    {energy normSq : ℕ → ℝ} {E N Δ : ℝ}
    (hE : Tendsto energy atTop (𝓝 E))
    (hN : Tendsto normSq atTop (𝓝 N))
    (hgap : ∀ k, Δ * normSq k ≤ energy k) :
    Δ * N ≤ E := by
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hN) hE
    (Eventually.of_forall hgap)

/-- Regulated energy and norm along a single physically specified limiting sequence. -/
structure RegulatedForms (State : Type*) where
  energy : ℕ → State → ℝ
  normSq : ℕ → State → ℝ
  continuumEnergy : State → ℝ
  continuumNormSq : State → ℝ
  physicalExcitation : State → Prop

/-- Open bound: the same strictly positive physical gap across all regulators. -/
def UniformPhysicalGap {State : Type*} (F : RegulatedForms State) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ k ψ, F.physicalExcitation ψ →
    Δ * F.normSq k ψ ≤ F.energy k ψ

/-- Open continuum bridge: convergence on the actual physical excitation domain. -/
def PhysicalFormConvergence {State : Type*} (F : RegulatedForms State) : Prop :=
  ∀ ψ, F.physicalExcitation ψ →
    Tendsto (fun k => F.energy k ψ) atTop (𝓝 (F.continuumEnergy ψ)) ∧
    Tendsto (fun k => F.normSq k ψ) atTop (𝓝 (F.continuumNormSq ψ))

/-- Explicit nonvacuity gate: the state domain really contains a nonzero excitation. -/
def NontrivialPhysicalDomain {State : Type*} (F : RegulatedForms State) : Prop :=
  ∃ ψ, F.physicalExcitation ψ ∧ 0 < F.continuumNormSq ψ

/-- Derived continuum quadratic-form gap, not a complete Hamiltonian spectral theorem. -/
def ContinuumCoercivity {State : Type*} (F : RegulatedForms State) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ ψ, F.physicalExcitation ψ →
    Δ * F.continuumNormSq ψ ≤ F.continuumEnergy ψ

theorem continuum_coercivity_of_verified_inputs
    {State : Type*} (F : RegulatedForms State)
    (hUniform : UniformPhysicalGap F)
    (hConvergence : PhysicalFormConvergence F) :
    ContinuumCoercivity F := by
  obtain ⟨Δ, hΔ, hgap⟩ := hUniform
  refine ⟨Δ, hΔ, ?_⟩
  intro ψ hp
  obtain ⟨hE, hN⟩ := hConvergence ψ hp
  exact transfer_uniform_bound hE hN (fun k => hgap k ψ hp)

theorem positive_energy_of_nonzero_excitation
    {State : Type*} (F : RegulatedForms State)
    (hC : ContinuumCoercivity F) (hn : NontrivialPhysicalDomain F) :
    ∃ ψ, F.physicalExcitation ψ ∧ 0 < F.continuumEnergy ψ := by
  obtain ⟨Δ, hΔ, hgap⟩ := hC
  obtain ⟨ψ, hp, hnorm⟩ := hn
  exact ⟨ψ, hp, lt_of_lt_of_le (mul_pos hΔ hnorm) (hgap ψ hp)⟩

/-!
Remaining research gates (not declared as axioms, not asserted proved):
1. Construct the actual gauge-invariant regulated Yang–Mills model in four dimensions.
2. Establish a uniform positive gap after the coupling and physical units are renormalized,
   across volume and regulator removal; a finite lattice gap alone is insufficient.
3. Prove the required continuum convergence, nontriviality and Euclidean QFT axioms.
4. Reconstruct the genuine Hilbert-space Hamiltonian and identify the limiting quadratic form
   with its closed form on the vacuum-orthogonal domain; pass coercivity to the spectrum.
5. Generalize to every compact simple gauge group in the Clay formulation.
-/
#print axioms transfer_uniform_bound
#print axioms continuum_coercivity_of_verified_inputs
#print axioms positive_energy_of_nonzero_excitation
end YangMillsFrontier

end MassGapArchive.M001

/-! Archive M002: evidence/neo-research-frontiers/distributed-curriculum/NeoYMBalanceLessonRules.lean
Original Git blob 862e0c38ac00bbf677dc11070f22d8798ae853c6. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M002

theorem lesson_rule_0 : ∀ w p q k : ℝ, 0 < p → 0 < q → p*(w*k/p) = q*(w*k/q) := by
  intros; field_simp -- formerly followed by <;> ring (no goals remained)
#print axioms lesson_rule_0

theorem lesson_rule_1 : ∀ w p k : ℝ, 0 < p → (w*k+p)-p = w*k := by
  intros; ring
#print axioms lesson_rule_1

end MassGapArchive.M002

/-! Archive M003: evidence/neo-research-frontiers/distributed-curriculum/NeoYMBalanceRetake.lean
Original Git blob d1a04a595d833c4fa10b81ba7c0a2e69275832e6. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M003
theorem neo_corrected_retake : ∀ w p q : ℝ, 0 < p → 0 < q → p*(w/p) = q*(w/q) := by
  intros; field_simp -- formerly followed by <;> ring (no goals remained)
#print axioms neo_corrected_retake

end MassGapArchive.M003

/-! Archive M004: evidence/neo-research-frontiers/distributed-curriculum/NeoYMExamStrict.lean
Original Git blob 58848044a9a5a7598eba914874d17ed1737b9d98. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M004
namespace NeoYMExamStrict

set_option maxHeartbeats 35000 in
theorem exam_cut_complement_invariance : ∀ p q c : ℝ, q = 1-p → p+q=1 → c*p*q = c*q*p := by
  intros; grind
#print axioms exam_cut_complement_invariance

set_option maxHeartbeats 35000 in
theorem exam_exp_positivity : ∀ t m : ℝ, 0 < Real.exp (-t*m) := by
  -- Original search retained for provenance:
  -- intros; exact?
  intros; expose_names; exact Real.exp_pos (-t * m)
#print axioms exam_exp_positivity

set_option maxHeartbeats 35000 in
theorem exam_scaled_gap_positive : ∀ a m : ℝ, 0 < a → 0 < m → 0 < (1-Real.exp (-a*m))/a := by
  intros; aesop
#print axioms exam_scaled_gap_positive

set_option maxHeartbeats 35000 in
theorem exam_variance_translation : ∀ x y z : ℝ, (x+z-(y+z))^2 = (x-y)^2 := by
  intros; linarith
#print axioms exam_variance_translation

theorem exam_exponential_contraction : ∀ t m : ℝ, 0 ≤ t → 0 ≤ m → Real.exp (-t*m) ≤ 1 := by
  intro t m ht hm; rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg ht hm]
#print axioms exam_exponential_contraction

theorem exam_transfer_semigroup : ∀ s t m : ℝ, Real.exp (-(s+t)*m) = Real.exp (-s*m) * Real.exp (-t*m) := by
  intros; rw [← Real.exp_add]; congr 1; ring
#print axioms exam_transfer_semigroup

theorem exam_generator_dominance : ∀ x : ℝ, 0 ≤ x → 1 - Real.exp (-x) ≤ x := by
  intro x hx; have h := Real.add_one_le_exp (-x); linarith
#print axioms exam_generator_dominance

theorem exam_sector_norm_coercivity : ∀ a b c x y : ℝ, c ≤ a → c ≤ b → c*(x^2+y^2) ≤ a*x^2+b*y^2 := by
  intros; rw [mul_add]; gcongr
#print axioms exam_sector_norm_coercivity

theorem exam_perturbation_margin : ∀ a r b x : ℝ, r < a → 0 ≤ x → a*x ≤ b → (a-r)*x ≤ b-r*x := by
  intros; rw [sub_mul]; linarith
#print axioms exam_perturbation_margin

theorem exam_two_step_loss : ∀ a b r s m : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 1 → b ≤ 1 → 0 ≤ m → 0 ≤ r → 0 ≤ s → (a*b)*m-s-r ≤ a*(b*m-r)-s := by
  intro a b r s m h0a h0b ha hb hm hr hs; have h := mul_le_mul_of_nonneg_right ha hr; nlinarith
#print axioms exam_two_step_loss

theorem exam_reversible_balance : ∀ w p q : ℝ, 0 < p → 0 < q → p*(w/p) = q*(w/q) := by
  intros; field_simp -- formerly followed by <;> ring (no goals remained)
#print axioms exam_reversible_balance

theorem exam_scaled_time_order : ∀ a m₁ m₂ : ℝ, 0 < a → m₁ ≤ m₂ → (1-Real.exp (-a*m₁))/a ≤ (1-Real.exp (-a*m₂))/a := by
  intro a m₁ m₂ ha hm; apply (div_le_div_iff_of_pos_right ha).mpr; have h : Real.exp (-a*m₂) ≤ Real.exp (-a*m₁) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hm) ha.le]); linarith
#print axioms exam_scaled_time_order

end NeoYMExamStrict
end MassGapArchive.M004

/-! Archive M005: evidence/neo-research-frontiers/distributed-curriculum/NeoYMExamStrictClean.lean
Original Git blob 18abf3bb3a8e429ead6bb3ffae54069df0d07d71. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M005
namespace NeoYMExamStrict

set_option maxHeartbeats 35000 in
theorem exam_cut_complement_invariance : ∀ p q c : ℝ, q = 1-p → p+q=1 → c*p*q = c*q*p := by
  intros; grind
#print axioms exam_cut_complement_invariance

set_option maxHeartbeats 35000 in
theorem exam_exp_positivity : ∀ t m : ℝ, 0 < Real.exp (-t*m) := by
  -- Original search retained for provenance:
  -- intros; exact?
  intros; expose_names; exact M004.NeoYMExamStrict.exam_exp_positivity t m
#print axioms exam_exp_positivity

set_option maxHeartbeats 35000 in
theorem exam_scaled_gap_positive : ∀ a m : ℝ, 0 < a → 0 < m → 0 < (1-Real.exp (-a*m))/a := by
  intros; aesop
#print axioms exam_scaled_gap_positive

set_option maxHeartbeats 35000 in
theorem exam_variance_translation : ∀ x y z : ℝ, (x+z-(y+z))^2 = (x-y)^2 := by
  intros; linarith
#print axioms exam_variance_translation

theorem exam_exponential_contraction : ∀ t m : ℝ, 0 ≤ t → 0 ≤ m → Real.exp (-t*m) ≤ 1 := by
  intro t m ht hm; rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg ht hm]
#print axioms exam_exponential_contraction

theorem exam_transfer_semigroup : ∀ s t m : ℝ, Real.exp (-(s+t)*m) = Real.exp (-s*m) * Real.exp (-t*m) := by
  intros; rw [← Real.exp_add]; congr 1; ring
#print axioms exam_transfer_semigroup

theorem exam_generator_dominance : ∀ x : ℝ, 0 ≤ x → 1 - Real.exp (-x) ≤ x := by
  intro x hx; have h := Real.add_one_le_exp (-x); linarith
#print axioms exam_generator_dominance

theorem exam_sector_norm_coercivity : ∀ a b c x y : ℝ, c ≤ a → c ≤ b → c*(x^2+y^2) ≤ a*x^2+b*y^2 := by
  intros; rw [mul_add]; gcongr
#print axioms exam_sector_norm_coercivity

theorem exam_perturbation_margin : ∀ a r b x : ℝ, r < a → 0 ≤ x → a*x ≤ b → (a-r)*x ≤ b-r*x := by
  intros; rw [sub_mul]; linarith
#print axioms exam_perturbation_margin

theorem exam_two_step_loss : ∀ a b r s m : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 1 → b ≤ 1 → 0 ≤ m → 0 ≤ r → 0 ≤ s → (a*b)*m-s-r ≤ a*(b*m-r)-s := by
  intro a b r s m h0a h0b ha hb hm hr hs; have h := mul_le_mul_of_nonneg_right ha hr; nlinarith
#print axioms exam_two_step_loss

theorem exam_reversible_balance : ∀ w p q : ℝ, 0 < p → 0 < q → p*(w/p) = q*(w/q) := by
  intros; field_simp
#print axioms exam_reversible_balance

theorem exam_scaled_time_order : ∀ a m₁ m₂ : ℝ, 0 < a → m₁ ≤ m₂ → (1-Real.exp (-a*m₁))/a ≤ (1-Real.exp (-a*m₂))/a := by
  intro a m₁ m₂ ha hm; apply (div_le_div_iff_of_pos_right ha).mpr; have h : Real.exp (-a*m₂) ≤ Real.exp (-a*m₁) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hm) ha.le]); linarith
#print axioms exam_scaled_time_order

end NeoYMExamStrict
end MassGapArchive.M005

/-! Archive M006: evidence/neo-research-frontiers/distributed-curriculum/NeoYMGeneratorBoundRetake.lean
Original Git blob 4f903d733fa9bb9a815a80c48bf22fb6a1b54d6a. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M006
theorem neo_generator_retake : ∀ x : ℝ, 0 ≤ x → 1 - Real.exp (-x) ≤ x := by
  intro x hx; have h := Real.add_one_le_exp (-x); linarith
#print axioms neo_generator_retake

end MassGapArchive.M006

/-! Archive M007: evidence/neo-research-frontiers/distributed-curriculum/NeoYMGeneratorLessonRules.lean
Original Git blob 45ce4dc046512a088aae240e0b8cd90073e18652. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M007

theorem generator_rule_0 : ∀ x k : ℝ, 0 ≤ x → 0 < k → 1 - Real.exp (-(x*k)) ≤ x*k := by
  intro x k hx hk; have h := Real.add_one_le_exp (-(x*k)); linarith
#print axioms generator_rule_0

theorem generator_rule_1 : ∀ x k : ℝ, 0 ≤ x → 0 < k → 1 + -(x*k) ≤ Real.exp (-(x*k)) := by
  intro x k hx hk; simpa [add_comm] using Real.add_one_le_exp (-(x*k))
#print axioms generator_rule_1

end MassGapArchive.M007

/-! Archive M008: evidence/neo-research-frontiers/distributed-curriculum/NeoYMMillionLessonRetake.lean
Original Git blob f571789ad69a4a65e3f198abf726a2cd4bc9474f. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M008
theorem neo_exp_retake : ∀ t m : ℝ, 0 ≤ t → 0 ≤ m → Real.exp (-t*m) ≤ 1 := by
  intro t m ht hm; rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg ht hm]
#print axioms neo_exp_retake

end MassGapArchive.M008

/-! Archive M009: evidence/neo-research-frontiers/distributed-curriculum/NeoYMMillionLessonRules.lean
Original Git blob 386e18ce237da398e16651fa7c3bfc83d58ec809. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M009
namespace NeoYMMillionLessonRules

theorem rule_0_0 : ∀ t m k : ℝ, 0 ≤ t → 0 ≤ m → 0 < k → Real.exp (-(k*t*m)) ≤ 1 := by
  intro t m k ht hm hk; rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; exact neg_nonpos.mpr (by positivity)
#print axioms rule_0_0

theorem rule_0_1 : ∀ t m k : ℝ, 0 ≤ t → 0 ≤ m → 0 < k → Real.exp (-(k*t*m)) ≤ Real.exp 0 := by
  intro t m k ht hm hk; apply Real.exp_le_exp.mpr; exact neg_nonpos.mpr (by positivity)
#print axioms rule_0_1

theorem rule_1_0 : ∀ t m k : ℝ, 0 ≤ t → 0 ≤ m → 0 < k → Real.exp (-(t*m*k)) ≤ 1 := by
  intro t m k ht hm hk; rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; exact neg_nonpos.mpr (by positivity)
#print axioms rule_1_0

theorem rule_1_1 : ∀ t m k : ℝ, 0 ≤ t → 0 ≤ m → 0 < k → Real.exp (-(t*m*k)) ≤ Real.exp 0 := by
  intro t m k ht hm hk; apply Real.exp_le_exp.mpr; exact neg_nonpos.mpr (by positivity)
#print axioms rule_1_1

theorem rule_2_0 : ∀ t m k : ℝ, 0 ≤ t → 0 ≤ m → 0 < k → Real.exp (-(t*m/k)) ≤ 1 := by
  intro t m k ht hm hk; rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; exact neg_nonpos.mpr (by positivity)
#print axioms rule_2_0

theorem rule_2_1 : ∀ t m k : ℝ, 0 ≤ t → 0 ≤ m → 0 < k → Real.exp (-(t*m/k)) ≤ Real.exp 0 := by
  intro t m k ht hm hk; apply Real.exp_le_exp.mpr; exact neg_nonpos.mpr (by positivity)
#print axioms rule_2_1

theorem rule_3_0 : ∀ t m k : ℝ, 0 ≤ t → 0 ≤ m → 0 < k → Real.exp (-((t+m)*k)) ≤ 1 := by
  intro t m k ht hm hk; rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; exact neg_nonpos.mpr (by positivity)
#print axioms rule_3_0

theorem rule_3_1 : ∀ t m k : ℝ, 0 ≤ t → 0 ≤ m → 0 < k → Real.exp (-((t+m)*k)) ≤ Real.exp 0 := by
  intro t m k ht hm hk; apply Real.exp_le_exp.mpr; exact neg_nonpos.mpr (by positivity)
#print axioms rule_3_1

end NeoYMMillionLessonRules
end MassGapArchive.M009

/-! Archive M010: evidence/neo-research-frontiers/distributed-curriculum/NeoYMPerturbationLessonRules.lean
Original Git blob 1b880e1d4a39af7e2fed6dd96a8227491df68349. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M010

theorem lesson_rule_0 : ∀ a r b x k : ℝ, r < a → 0 ≤ x → a*(k*x) ≤ b → (a-r)*(k*x) ≤ b-r*(k*x) := by
  intros; rw [sub_mul]; linarith
#print axioms lesson_rule_0

theorem lesson_rule_1 : ∀ a r b x k : ℝ, r < a → 0 ≤ x → a*(k*x) ≤ b → a*(k*x)-r*(k*x) ≤ b-r*(k*x) := by
  intros; linarith
#print axioms lesson_rule_1

end MassGapArchive.M010

/-! Archive M011: evidence/neo-research-frontiers/distributed-curriculum/NeoYMPerturbationRetake.lean
Original Git blob b6b735e5874c1a288d7863d146aa8a7ef30b5a23. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M011
theorem neo_final_retake : ∀ a r b x : ℝ, r < a → 0 ≤ x → a*x ≤ b → (a-r)*x ≤ b-r*x := by
  intros; rw [sub_mul]; linarith
#print axioms neo_final_retake

end MassGapArchive.M011

/-! Archive M012: evidence/neo-research-frontiers/distributed-curriculum/NeoYMReverseLossLessonRules.lean
Original Git blob 8be1a00a548e064cf48cb2f4895c74d163d76582. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M012

theorem lesson_rule_0 : ∀ a b r s m k : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 1 → b ≤ 1 → 0 ≤ m → 0 ≤ r → 0 ≤ s → (a*b)*(k*m)-s-r ≤ a*(b*(k*m)-r)-s := by
  intro a b r s m k h0a h0b ha hb hm hr hs; have h := mul_le_mul_of_nonneg_right ha hr; nlinarith
#print axioms lesson_rule_0

theorem lesson_rule_1 : ∀ a b r s m k : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 1 → b ≤ 1 → 0 ≤ m → 0 ≤ r → 0 ≤ s → (a*b)*(k*m)-s-r ≤ (a*b)*(k*m)-a*r-s := by
  intro a b r s m k h0a h0b ha hb hm hr hs; have h := mul_le_mul_of_nonneg_right ha hr; linarith
#print axioms lesson_rule_1

end MassGapArchive.M012

/-! Archive M013: evidence/neo-research-frontiers/distributed-curriculum/NeoYMReverseLossRetake.lean
Original Git blob 7d6b4defaa17e9a6a30e8e8c1fdd2b99022eb655. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M013
theorem neo_final_retake : ∀ a b r s m : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 1 → b ≤ 1 → 0 ≤ m → 0 ≤ r → 0 ≤ s → (a*b)*m-s-r ≤ a*(b*m-r)-s := by
  intro a b r s m h0a h0b ha hb hm hr hs; have h := mul_le_mul_of_nonneg_right ha hr; nlinarith
#print axioms neo_final_retake

end MassGapArchive.M013

/-! Archive M014: evidence/neo-research-frontiers/distributed-curriculum/NeoYMScaledTimeLessonRules.lean
Original Git blob e75b4f8104a28884918736166104e108f1d68351. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M014

theorem lesson_rule_0 : ∀ a m₁ m₂ k : ℝ, 0 < a → 0 < k → m₁ ≤ m₂ → (1-Real.exp (-a*m₁*k))/a ≤ (1-Real.exp (-a*m₂*k))/a := by
  intro a m₁ m₂ k ha hk hm; apply (div_le_div_iff_of_pos_right ha).mpr; have h : Real.exp (-a*m₂*k) ≤ Real.exp (-a*m₁*k) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg ha.le hk.le)]); linarith
#print axioms lesson_rule_0

theorem lesson_rule_1 : ∀ a m₁ m₂ k : ℝ, 0 < a → 0 < k → m₁ ≤ m₂ → Real.exp (-a*m₂*k) ≤ Real.exp (-a*m₁*k) := by
  intro a m₁ m₂ k ha hk hm; apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg ha.le hk.le)]
#print axioms lesson_rule_1

end MassGapArchive.M014

/-! Archive M015: evidence/neo-research-frontiers/distributed-curriculum/NeoYMScaledTimeRetake.lean
Original Git blob f15453fc70455251add3c18a23b248ec666f402f. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M015
theorem neo_corrected_retake : ∀ a m₁ m₂ : ℝ, 0 < a → m₁ ≤ m₂ → (1-Real.exp (-a*m₁))/a ≤ (1-Real.exp (-a*m₂))/a := by
  intro a m₁ m₂ ha hm; apply (div_le_div_iff_of_pos_right ha).mpr; have h : Real.exp (-a*m₂) ≤ Real.exp (-a*m₁) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hm) ha.le]); linarith
#print axioms neo_corrected_retake

end MassGapArchive.M015

/-! Archive M016: evidence/neo-research-frontiers/distributed-curriculum/NeoYMSectorCoercivityRetake.lean
Original Git blob cf9c7c957b96bad77dc73a365e252c3e32e9b380. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M016
theorem neo_sector_retake : ∀ a b c x y : ℝ, c ≤ a → c ≤ b → c*(x^2+y^2) ≤ a*x^2+b*y^2 := by
  intros; rw [mul_add]; gcongr
#print axioms neo_sector_retake

end MassGapArchive.M016

/-! Archive M017: evidence/neo-research-frontiers/distributed-curriculum/NeoYMSectorLessonRules.lean
Original Git blob db9f4c7ff45373d8d12d9e12dc10c7f151ad169f. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M017

theorem sector_rule_0 : ∀ a b c x y k : ℝ, c ≤ a → c ≤ b → c*((k*x)^2+y^2) ≤ a*(k*x)^2+b*y^2 := by
  intros; rw [mul_add]; gcongr
#print axioms sector_rule_0

theorem sector_rule_1 : ∀ a b c x y k : ℝ, c ≤ a → c ≤ b → c*(k*x)^2+c*y^2 ≤ a*(k*x)^2+b*y^2 := by
  intros; gcongr
#print axioms sector_rule_1

end MassGapArchive.M017

/-! Archive M018: evidence/neo-research-frontiers/distributed-curriculum/NeoYMSemigroupLessonRules.lean
Original Git blob ad9cd049bde1b38bbebb0b2ecec3831bedda3ad0. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M018

theorem semigroup_rule_0 : ∀ s t m k : ℝ, Real.exp (-(s+t)*m*k) = Real.exp (-s*m*k) * Real.exp (-t*m*k) := by
  intros; rw [← Real.exp_add]; congr 1; ring
#print axioms semigroup_rule_0

theorem semigroup_rule_1 : ∀ s t m k : ℝ, Real.exp ((-s*m*k)+(-t*m*k)) = Real.exp (-s*m*k)*Real.exp (-t*m*k) := by
  intros; rw [Real.exp_add]
#print axioms semigroup_rule_1

end MassGapArchive.M018

/-! Archive M019: evidence/neo-research-frontiers/distributed-curriculum/NeoYMSemigroupRetake.lean
Original Git blob 9fe2782688bd8c8db1d0e77687e4c8b413442499. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M019
theorem neo_semigroup_retake : ∀ s t m : ℝ, Real.exp (-(s+t)*m) = Real.exp (-s*m) * Real.exp (-t*m) := by
  intros; rw [← Real.exp_add]; congr 1; ring
#print axioms neo_semigroup_retake

end MassGapArchive.M019

/-! PORTABILITY ARCHIVE M020: source requires an external restored reference module unavailable in standard Mathlib. Entire prior source is retained below, inactive. Its previously proven local-reference statements are not removed from the research provenance or asserted as Mathlib-only theorems. -/
-- /-! Archive M020: evidence/neo-research-frontiers/physical-ym/doob-escape/NeoWilsonDoobEscape.lean
-- Original Git blob c412b04f6e5bb7e6b2147e382b136bb6ba1ffa85. Redundant imports lifted; source statements/proofs preserved.
-- Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
-- namespace MassGapArchive.M020
-- 
-- /-!
-- Author: Uncle Ted.
-- Actual archived Wilson reference Doob row and projected-cell escape formula.
-- The missing physical lower bound is left explicit; these are conditional
-- deductions on the original kernel, not a synthetic replacement.
-- -/
-- open MeasureTheory ProbabilityTheory Set Filter
-- open scoped ProbabilityTheory ENNReal BigOperators
-- noncomputable section
-- namespace NeoWilsonDoobEscape
-- 
-- section Projected
-- variable {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
-- variable {π : Measure X} [IsProbabilityMeasure π]
-- variable (C : YM.Variance.Cells π I) (K : Kernel X X) [IsMarkovKernel K]
-- 
-- /-- Actual set of configurations belonging to selected matching cells. -/
-- def cellUnion (G : Finset I) : Set X := C.label ⁻¹' (G : Set I)
-- 
-- omit [Fintype I] [DecidableEq I] [IsProbabilityMeasure π] in
-- theorem cellUnion_measurable (G : Finset I) : MeasurableSet (cellUnion C G) := by
--   unfold cellUnion
--   rw [C.label_preimage]
--   exact G.measurableSet_biUnion fun i _ => C.meas i
-- 
-- omit [Fintype I] [DecidableEq I] in
-- /-- Exact archive projected mass-flow formula with no division by a point mass. -/
-- theorem projected_row_mass (i : I) (G : Finset I) :
--     C.mass i * (∑ j ∈ G, C.projected K i j) =
--       (π ⊗ₘ K).real (C.cell i ×ˢ cellUnion C G) := by
--   have h := C.union_flow K ({i} : Finset I) G
--   simp only [Finset.coe_singleton, C.label_fiber, Finset.sum_singleton, ← Finset.mul_sum] at h
--   exact h.symm
-- 
-- omit [Fintype I] [DecidableEq I] in
-- /-- Disintegrate the true edge law over the positive-mass conditioning cell. -/
-- theorem projected_row_disintegration (i : I) (G : Finset I) :
--     (∑ j ∈ G, C.projected K i j) =
--       (∫⁻ x in C.cell i, K x (cellUnion C G) ∂π).toReal / C.mass i := by
--   have h := projected_row_mass C K i G
--   unfold Measure.real at h
--   rw [Measure.compProd_apply_prod (C.meas i) (cellUnion_measurable C G)] at h
--   apply (eq_div_iff (C.mass_pos i).ne').2
--   linarith [mul_comm (C.mass i) (∑ j ∈ G, C.projected K i j)]
-- 
-- omit [Fintype I] [DecidableEq I] in
-- /-- The weakest convenient input is the conditional integrated row bound;
--     no lower bound on individual fine states is necessary. -/
-- theorem projected_escape_of_integrated_bound (i : I) (G : Finset I) {ε : ℝ}
--     (hε : 0 ≤ ε)
--     (h : ENNReal.ofReal ε * π (C.cell i) ≤
--       ∫⁻ x in C.cell i, K x (cellUnion C G) ∂π) :
--     ε ≤ ∑ j ∈ G, C.projected K i j := by
--   rw [← Measure.compProd_apply_prod (C.meas i) (cellUnion_measurable C G)] at h
--   have hr := ENNReal.toReal_mono (measure_ne_top (π ⊗ₘ K) _) h
--   rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] at hr
--   change ε * C.mass i ≤ (π ⊗ₘ K).real (C.cell i ×ˢ cellUnion C G) at hr
--   rw [← projected_row_mass C K i G] at hr
--   exact le_of_mul_le_mul_right (by simpa [mul_comm] using hr) (C.mass_pos i)
-- 
-- omit [Fintype I] [DecidableEq I] in
-- theorem projected_escape_of_ae_bound (i : I) (G : Finset I) {ε : ℝ}
--     (hε : 0 ≤ ε)
--     (h : ∀ᵐ x ∂π.restrict (C.cell i), ENNReal.ofReal ε ≤ K x (cellUnion C G)) :
--     ε ≤ ∑ j ∈ G, C.projected K i j := by
--   apply projected_escape_of_integrated_bound C K i G hε
--   calc
--     _ = ∫⁻ _ in C.cell i, ENNReal.ofReal ε ∂π := by rw [lintegral_const, Measure.restrict_apply_univ]
--     _ ≤ _ := lintegral_mono_ae h
-- 
-- end Projected
-- 
-- section Doob
-- variable {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
-- variable (μ : Measure X) [IsProbabilityMeasure μ]
-- variable (Ω : X → ℝ) (k : X × X → ℝ)
-- variable (hΩ : Measurable Ω) (hk : Measurable k)
-- variable [IsProbabilityMeasure (YM.Doob.law μ Ω)]
-- 
-- /-- Actual destination-ground-state-weighted Wilson row measure. -/
-- def weightedRow (x : X) (D : Set X) : ℝ≥0∞ :=
--   ∫⁻ y in D, ENNReal.ofReal (Ω y * k (x,y)) ∂μ
-- 
-- omit [IsProbabilityMeasure μ] [IsProbabilityMeasure (YM.Doob.law μ Ω)] in
-- include hΩ hk in
-- /-- The source-state Ω(x) cancels in ratios within a row. The destination
--     Ω(y) remains, so gauge invariance/strict positivity alone is insufficient. -/
-- theorem doob_weighted_row_identity (x : X) (D : Set X) (hx : 0 < Ω x) :
--     (∫⁻ y in D, YM.Doob.transitionDensity Ω k x y ∂μ) =
--       ENNReal.ofReal (1 / Ω x) * weightedRow μ Ω k x D := by
--   have hm : Measurable (fun y => ENNReal.ofReal (Ω y * k (x,y))) :=
--     (hΩ.mul (hk.comp measurable_prodMk_left)).ennreal_ofReal
--   unfold weightedRow
--   rw [← lintegral_const_mul _ hm]
--   apply lintegral_congr
--   intro y
--   rw [YM.Doob.transitionDensity, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Ω x)]
--   congr 1
--   ring
-- 
-- omit [IsProbabilityMeasure μ] [IsProbabilityMeasure (YM.Doob.law μ Ω)] in
-- include hΩ hk in
-- /-- A destination-weighted relative-row lower bound implies the original
--     Doob row probability lower bound, with source amplitude cancelled. -/
-- theorem doob_escape_of_relative_weighted_row (x : X) (D : Set X) (hx : 0 < Ω x)
--     (hnorm : (∫⁻ y, YM.Doob.transitionDensity Ω k x y ∂μ) = 1)
--     (e : ℝ≥0∞)
--     (hrel : e * weightedRow μ Ω k x Set.univ ≤ weightedRow μ Ω k x D) :
--     e ≤ ∫⁻ y in D, YM.Doob.transitionDensity Ω k x y ∂μ := by
--   have htot := doob_weighted_row_identity μ Ω k hΩ hk x Set.univ hx
--   rw [Measure.restrict_univ, hnorm] at htot
--   calc
--     e = e * 1 := by simp
--     _ = e * (ENNReal.ofReal (1 / Ω x) * weightedRow μ Ω k x Set.univ) := by rw [← htot]
--     _ = ENNReal.ofReal (1 / Ω x) * (e * weightedRow μ Ω k x Set.univ) := by ac_rfl
--     _ ≤ ENNReal.ofReal (1 / Ω x) * weightedRow μ Ω k x D := by gcongr
--     _ = _ := (doob_weighted_row_identity μ Ω k hΩ hk x D hx).symm
-- 
-- variable (rows : ∀ᵐ x ∂μ, (∫⁻ y, YM.Doob.transitionDensity Ω k x y ∂μ) = 1)
-- variable (pos : ∀ᵐ x ∂μ, 0 < Ω x)
-- variable (C : YM.Variance.Cells (YM.Doob.law μ Ω) I)
-- 
-- omit [Fintype I] [DecidableEq I] in
-- include rows pos in
-- /-- Exact source Doob edge density / stationary cell mass ratio. -/
-- theorem projected_doob_edge_ratio (i : I) (G : Finset I) :
--     (∑ j ∈ G, C.projected (YM.Doob.transition μ Ω k hΩ hk) i j) =
--       (((μ.prod μ).withDensity (YM.Doob.edgeDensity Ω k)).real
--         (C.cell i ×ˢ cellUnion C G)) / C.mass i := by
--   have h := projected_row_mass C (YM.Doob.transition μ Ω k hΩ hk) i G
--   rw [YM.Doob.transition_edge μ Ω k hΩ hk rows pos] at h
--   apply (eq_div_iff (C.mass_pos i).ne').2
--   linarith [mul_comm (C.mass i) (∑ j ∈ G, C.projected (YM.Doob.transition μ Ω k hΩ hk) i j)]
-- 
-- omit [Fintype I] [DecidableEq I] in
-- include rows in
-- /-- Actual cell-averaged Doob row: the fallback rows are a.e. irrelevant
--     under the vacuum law because it is absolutely continuous to base Haar. -/
-- theorem projected_doob_disintegration (i : I) (G : Finset I) :
--     (∑ j ∈ G, C.projected (YM.Doob.transition μ Ω k hΩ hk) i j) =
--       (∫⁻ x in C.cell i, ∫⁻ y in cellUnion C G,
--         YM.Doob.transitionDensity Ω k x y ∂μ ∂YM.Doob.law μ Ω).toReal / C.mass i := by
--   rw [projected_row_disintegration C (YM.Doob.transition μ Ω k hΩ hk) i G]
--   congr 2
--   apply lintegral_congr_ae
--   have h := (YM.Doob.law_ac μ Ω).ae_le (YM.Doob.transition_ae μ Ω k hΩ hk rows)
--   filter_upwards [ae_restrict_of_ae h] with x hx
--   rw [hx, withDensity_apply _ (cellUnion_measurable C G)]
-- 
-- omit [Fintype I] [DecidableEq I] in
-- include rows pos in
-- /-- Physical sufficient condition as an actual source row inequality,
--     allowing any regulator-dependent good-cell set G. -/
-- theorem projected_doob_escape_of_relative_rows (i : I) (G : Finset I) {ε : ℝ}
--     (hε : 0 ≤ ε)
--     (hrel : ∀ᵐ x ∂(YM.Doob.law μ Ω).restrict (C.cell i),
--       ENNReal.ofReal ε * weightedRow μ Ω k x Set.univ ≤
--         weightedRow μ Ω k x (cellUnion C G)) :
--     ε ≤ ∑ j ∈ G, C.projected (YM.Doob.transition μ Ω k hΩ hk) i j := by
--   apply projected_escape_of_ae_bound C (YM.Doob.transition μ Ω k hΩ hk) i G hε
--   have hrow := (YM.Doob.law_ac μ Ω).ae_le rows
--   have hpos := (YM.Doob.law_ac μ Ω).ae_le pos
--   have hae := (YM.Doob.law_ac μ Ω).ae_le (YM.Doob.transition_ae μ Ω k hΩ hk rows)
--   filter_upwards [ae_restrict_of_ae hrow, ae_restrict_of_ae hpos, ae_restrict_of_ae hae, hrel]
--     with x hn hp ht hr
--   rw [ht, withDensity_apply _ (cellUnion_measurable C G)]
--   exact doob_escape_of_relative_weighted_row μ Ω k hΩ hk x (cellUnion C G) hp hn _ hr
-- 
-- end Doob
-- 
-- section DefectThreshold
-- variable {I : Type*} [Fintype I] [DecidableEq I]
-- 
-- /-- Cells with bounded nonnegative defect fraction; not the vanishingly rare
--     event that every plaquette is good. -/
-- def goodCells (d : I → ℝ) (s : ℝ) : Finset I :=
--   Finset.univ.filter fun j => d j ≤ s
-- 
-- /-- Finite probability Markov inequality in the actual cell weights. -/
-- theorem defect_threshold_mass (w d : I → ℝ) (s u : ℝ)
--     (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1)
--     (hd : ∀ j, 0 ≤ d j) (hs : 0 < s)
--     (hu : ∑ j, w j * d j ≤ u) :
--     1-u/s ≤ ∑ j ∈ goodCells d s, w j := by
--   classical
--   let G := goodCells d s
--   have hsplit : (∑ j ∈ G, w j)+(∑ j ∈ Gᶜ, w j) = 1 := by
--     rw [Finset.sum_add_sum_compl, hn]
--   have hbad : s*(∑ j ∈ Gᶜ, w j) ≤ ∑ j, w j*d j := by
--     rw [Finset.mul_sum]
--     calc
--       _ ≤ ∑ j ∈ Gᶜ, w j*d j := by
--         apply Finset.sum_le_sum
--         intro j hj
--         have hjs : s < d j := by
--           simpa [G,goodCells] using hj
--         rw [mul_comm s]
--         exact mul_le_mul_of_nonneg_left hjs.le (hw j)
--       _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
--         mul_nonneg (hw j) (hd j)
--   have hdiv : (∑ j ∈ Gᶜ, w j) ≤ u/s := by
--     apply (le_div_iff₀ hs).2
--     simpa only [mul_comm s] using hbad.trans hu
--   change 1-u/s ≤ ∑ j ∈ G, w j
--   linarith
-- 
-- variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
-- variable (C : YM.Variance.Cells π I)
-- 
-- /-- Uniform expected defect density controls the stationary mass of a
--     threshold good region, conditional on the genuine regulated measure. -/
-- theorem stationary_good_mass_of_defect (d : I → ℝ) (s r : ℝ)
--     (hd : ∀ j, 0 ≤ d j) (hs : 0 < s) (hr : ∑ j, C.mass j * d j ≤ r) :
--     1-r/s ≤ ∑ j ∈ goodCells d s, C.mass j :=
--   defect_threshold_mass C.mass d s r (fun j => (C.mass_pos j).le) C.mass_sum hd hs hr
-- 
-- /-- An exact conditional expected-defect estimate for the actual projected
--     row supplies the bad-cell escape premise, not just a marginal rarity. -/
-- theorem projected_escape_of_defect (K : Kernel X X) [IsMarkovKernel K]
--     (symm : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
--     (i : I) (d : I → ℝ) (s u : ℝ)
--     (hd : ∀ j, 0 ≤ d j) (hs : 0 < s)
--     (hu : ∑ j, C.projected K i j * d j ≤ u) :
--     1-u/s ≤ ∑ j ∈ goodCells d s, C.projected K i j := by
--   have hp := C.projected_reversible K symm
--   exact defect_threshold_mass (C.projected K i) d s u (hp.nonneg i) (hp.rows i) hd hs hu
-- 
-- end DefectThreshold
-- 
-- section Gauge
-- open YM.Wilson YM.Blocking
-- variable {G V X E I : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
--     [FiniteDimensional ℂ V] [Fintype I]
--     (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (s t : E → X)
--     (base : I → X) (loops : ∀ i : I, Path (bothDirections s t) (base i) (base i))
-- 
-- /-- Number of low-trace Wilson plaquettes divided by number of plaquettes.
--     Threshold choice and link to physical controlled patches remain open. -/
-- def lowTraceFraction (cut : ℝ) (U : E → G) : ℝ :=
--     (∑ i, if plaquetteTrace ρ s t base loops U i false < cut then (1 : ℝ) else 0) /
--       (Fintype.card I : ℝ)
-- 
-- /-- Exact trace conjugacy makes this genuine Wilson defect fraction gauge
--     invariant. A gauge transform of a bad configuration cannot make it good. -/
-- theorem lowTraceFraction_gauge_invariant (cut : ℝ) (g : X → G) (U : E → G) :
--     lowTraceFraction ρ s t base loops cut (fun e => g (s e) * U e * (g (t e))⁻¹) =
--       lowTraceFraction ρ s t base loops cut U := by
--   unfold lowTraceFraction
--   simp only [plaquette_trace_eq, closed_loop_gauge, character_conjugate]
-- 
-- theorem gauge_does_not_escape_bad_fraction (cut threshold : ℝ) (g : X → G) (U : E → G)
--     (hb : threshold < lowTraceFraction ρ s t base loops cut U) :
--     threshold < lowTraceFraction ρ s t base loops cut (fun e => g (s e) * U e * (g (t e))⁻¹) := by
--   rw [lowTraceFraction_gauge_invariant]
--   exact hb
-- 
-- end Gauge
-- 
-- #print axioms cellUnion_measurable
-- #print axioms projected_row_mass
-- #print axioms projected_row_disintegration
-- #print axioms projected_escape_of_integrated_bound
-- #print axioms projected_escape_of_ae_bound
-- #print axioms doob_weighted_row_identity
-- #print axioms doob_escape_of_relative_weighted_row
-- #print axioms projected_doob_edge_ratio
-- #print axioms projected_doob_disintegration
-- #print axioms projected_doob_escape_of_relative_rows
-- #print axioms defect_threshold_mass
-- #print axioms stationary_good_mass_of_defect
-- #print axioms projected_escape_of_defect
-- #print axioms lowTraceFraction_gauge_invariant
-- #print axioms gauge_does_not_escape_bad_fraction
-- 
-- end NeoWilsonDoobEscape
-- 
-- 
-- end
-- end MassGapArchive.M020
-- 
/-! PORTABILITY ARCHIVE M021: source requires an external restored reference module unavailable in standard Mathlib. Entire prior source is retained below, inactive. Its previously proven local-reference statements are not removed from the research provenance or asserted as Mathlib-only theorems. -/
-- /-! Archive M021: evidence/neo-research-frontiers/physical-ym/measured-bridge/NeoWilsonMeasuredBridge.lean
-- Original Git blob af7cea46a48e38224929a3bbc7b2b097f8ddc939. Redundant imports lifted; source statements/proofs preserved.
-- Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
-- namespace MassGapArchive.M021
-- 
-- /-!
-- Author: Uncle Ted.
-- Measure-level bridge ingredients on the actual source stationary edge measure.
-- No finite discretization of the gauge configuration space is substituted.
-- The actual within-cell Poincare estimates remain open.
-- -/
-- open MeasureTheory ProbabilityTheory Set
-- open scoped ENNReal ProbabilityTheory BigOperators
-- noncomputable section
-- namespace NeoWilsonMeasuredBridge
-- 
-- variable {X : Type*} [MeasurableSpace X]
-- variable (μ : Measure X) [IsProbabilityMeasure μ]
-- variable (K : Kernel X X) [IsMarkovKernel K]
-- 
-- /-- Integrate a source-only nonnegative observable over a true edge rectangle. -/
-- theorem rectangle_source_lintegral (S T : Set X) (hS : MeasurableSet S)
--     (hT : MeasurableSet T) (a : X → ℝ≥0∞) (ha : Measurable a) :
--     (∫⁻ p in S ×ˢ T, a p.1 ∂(μ ⊗ₘ K)) =
--       ∫⁻ x in S, a x * K x T ∂μ := by
--   rw [← lintegral_indicator (hS.prod hT),
--     Measure.lintegral_compProd (show Measurable (fun p : X × X => (S ×ˢ T).indicator (fun p => a p.1) p) from (ha.comp measurable_fst).indicator (hS.prod hT)),
--     ← lintegral_indicator hS]
--   apply lintegral_congr
--   intro x
--   by_cases hx : x ∈ S
--   · rw [indicator_of_mem hx]
--     have he : (fun y => (S ×ˢ T).indicator (fun p : X × X => a p.1) (x,y)) =
--         T.indicator (fun _ => a x) := by
--       funext y
--       by_cases hy : y ∈ T <;> simp [hx,hy,indicator]
--     rw [he, lintegral_indicator hT, lintegral_const, Measure.restrict_apply_univ]
--   · rw [indicator_of_notMem hx]
--     have he : (fun y => (S ×ˢ T).indicator (fun p : X × X => a p.1) (x,y)) = 0 := by
--       funext y
--       simp [hx,indicator]
--     rw [he]
--     change (∫⁻ y : X, (0:ℝ≥0∞) ∂K x) = 0
--     exact lintegral_zero
-- 
-- /-- Within-cell deviation integrated along departing edges consumes at most
--     gamma times the actual stationary within-cell deviation. -/
-- theorem cross_source_capacity (S : Set X) (hS : MeasurableSet S)
--     (a : X → ℝ≥0∞) (ha : Measurable a) (γ : ℝ≥0∞)
--     (hγ : ∀ᵐ x ∂μ.restrict S, K x Sᶜ ≤ γ) :
--     (∫⁻ p in S ×ˢ Sᶜ, a p.1 ∂(μ ⊗ₘ K)) ≤
--       γ * ∫⁻ x in S, a x ∂μ := by
--   rw [rectangle_source_lintegral μ K S Sᶜ hS hS.compl a ha,
--     ← lintegral_const_mul _ ha]
--   apply lintegral_mono_ae
--   filter_upwards [hγ] with x hx
--   calc
--     _ ≤ a x * γ := by gcongr
--     _ = _ := mul_comm _ _
-- 
-- /-- The reflected restriction holds a rejected exit at its current state. -/
-- def reflectedRow (S : Set X) (x : X) : Measure X :=
--   (K x).restrict S + K x Sᶜ • Measure.dirac x
-- 
-- theorem reflectedRow_probability (S : Set X) (hS : MeasurableSet S) (x : X) :
--     reflectedRow K S x univ = 1 := by
--   unfold reflectedRow
--   rw [add_apply, Measure.restrict_apply_univ, smul_apply]
--   simp only [Measure.dirac_apply_of_mem (mem_univ x), smul_eq_mul, mul_one]
--   exact (measure_add_measure_compl hS).trans measure_univ
-- 
-- omit [IsMarkovKernel K] in
-- /-- Holding an attempted exit adds no jump energy, for any measurable real
--     observable on the full configuration space. -/
-- theorem reflectedRow_energy (S : Set X) (x : X) (f : X → ℝ) (hf : Measurable f) :
--     (∫⁻ y, ENNReal.ofReal ((f x-f y)^2) ∂reflectedRow K S x) =
--       ∫⁻ y in S, ENNReal.ofReal ((f x-f y)^2) ∂K x := by
--   have hm : Measurable (fun y => ENNReal.ofReal ((f x-f y)^2)) :=
--     ((measurable_const.sub hf).pow_const 2).ennreal_ofReal
--   unfold reflectedRow
--   rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' x hm]
--   simp
-- 
-- theorem three_point_square (a b u v : ℝ) :
--     (a-b)^2 ≤ 3*((a-u)^2+(u-v)^2+(v-b)^2) := by
--   nlinarith [sq_nonneg ((a-u)-(u-v)), sq_nonneg ((a-u)-(v-b)),
--     sq_nonneg ((u-v)-(v-b))]
-- 
-- omit [IsProbabilityMeasure μ] [IsMarkovKernel K] in
-- /-- Exact three-term bridge over a measured edge rectangle, with arbitrary
--     constants a,b, not a numerical representative sample of the continuum. -/
-- theorem rectangle_three_term (S T : Set X) (f : X → ℝ) (hf : Measurable f)
--     (a b : ℝ) :
--     ENNReal.ofReal ((a-b)^2) * (μ ⊗ₘ K) (S ×ˢ T) ≤
--       3 * ((∫⁻ p in S ×ˢ T, ENNReal.ofReal ((a-f p.1)^2) ∂(μ ⊗ₘ K)) +
--            (∫⁻ p in S ×ˢ T, ENNReal.ofReal ((f p.1-f p.2)^2) ∂(μ ⊗ₘ K)) +
--            (∫⁻ p in S ×ˢ T, ENNReal.ofReal ((f p.2-b)^2) ∂(μ ⊗ₘ K))) := by
--   let Q := (μ ⊗ₘ K).restrict (S ×ˢ T)
--   let A := fun p : X × X => ENNReal.ofReal ((a-f p.1)^2)
--   let D := fun p : X × X => ENNReal.ofReal ((f p.1-f p.2)^2)
--   let B := fun p : X × X => ENNReal.ofReal ((f p.2-b)^2)
--   have hA : Measurable A := ((measurable_const.sub (hf.comp measurable_fst)).pow_const 2).ennreal_ofReal
--   have hD : Measurable D := (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal
--   have hB : Measurable B := (((hf.comp measurable_snd).sub measurable_const).pow_const 2).ennreal_ofReal
--   have hpoint (p : X × X) : ENNReal.ofReal ((a-b)^2) ≤ 3*(A p+D p+B p) := by
--     dsimp [A,D,B]
--     rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
--       ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)]
--     change ENNReal.ofReal ((a-b)^2) ≤ ENNReal.ofReal 3 * ENNReal.ofReal _
--     rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
--     exact ENNReal.ofReal_le_ofReal (three_point_square a b (f p.1) (f p.2))
--   change _ ≤ 3*((∫⁻ p, A p ∂Q)+(∫⁻ p, D p ∂Q)+(∫⁻ p, B p ∂Q))
--   calc
--     _ = ∫⁻ _, ENNReal.ofReal ((a-b)^2) ∂Q := by rw [lintegral_const, Measure.restrict_apply_univ]
--     _ ≤ ∫⁻ p, 3*(A p+D p+B p) ∂Q := lintegral_mono hpoint
--     _ = _ := by
--       rw [lintegral_const_mul _ (show Measurable (fun p => A p+D p+B p) from (hA.add hD).add hB),
--         lintegral_add_left (show Measurable (fun p => A p+D p) from hA.add hD) B, lintegral_add_left hA D]
-- 
-- variable {I : Type*} [Fintype I] [DecidableEq I]
-- variable (C : YM.Variance.Cells μ I)
-- 
-- omit [Fintype I] [DecidableEq I] in
-- /-- Apply the measured bridge to the genuine original projected edge mass. -/
-- theorem projected_rectangle_three_term (i j : I) (f : X → ℝ) (hf : Measurable f)
--     (m : I → ℝ) :
--     ENNReal.ofReal (C.mass i * C.projected K i j) * ENNReal.ofReal ((m i-m j)^2) ≤
--       3 * ((∫⁻ p in C.cell i ×ˢ C.cell j, ENNReal.ofReal ((m i-f p.1)^2) ∂(μ ⊗ₘ K)) +
--            (∫⁻ p in C.cell i ×ˢ C.cell j, ENNReal.ofReal ((f p.1-f p.2)^2) ∂(μ ⊗ₘ K)) +
--            (∫⁻ p in C.cell i ×ˢ C.cell j, ENNReal.ofReal ((f p.2-m j)^2) ∂(μ ⊗ₘ K))) := by
--   rw [C.projected_flow K i j]
--   unfold Measure.real
--   rw [ENNReal.ofReal_toReal (measure_ne_top (μ ⊗ₘ K) _), mul_comm]
--   exact rectangle_three_term μ K (C.cell i) (C.cell j) f hf (m i) (m j)
-- 
-- omit [IsProbabilityMeasure μ] [IsMarkovKernel K] in
-- /-- Exact swap identity for destination-only deviation over edge rectangles. -/
-- theorem swapped_destination_lintegral
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
--     (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T)
--     (a : X → ℝ≥0∞) (ha : Measurable a) :
--     (∫⁻ p in S ×ˢ T, a p.2 ∂(μ ⊗ₘ K)) =
--       ∫⁻ p in T ×ˢ S, a p.1 ∂(μ ⊗ₘ K) := by
--   let Q := μ ⊗ₘ K
--   have hpres : MeasurePreserving Prod.swap Q Q := ⟨measurable_swap, symm⟩
--   let g : X × X → ℝ≥0∞ := (T ×ˢ S).indicator (fun p => a p.1)
--   have hg : Measurable g := (ha.comp measurable_fst).indicator (hT.prod hS)
--   rw [← lintegral_indicator (hS.prod hT), ← lintegral_indicator (hT.prod hS)]
--   have he : (fun p : X × X => (S ×ˢ T).indicator (fun p => a p.2) p) = g ∘ Prod.swap := by
--     funext p
--     rcases p with ⟨x,y⟩
--     by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [g,hx,hy,indicator]
--   rw [he]
--   exact hpres.lintegral_comp hg
-- 
-- omit [IsProbabilityMeasure μ] in
-- /-- Exact union of all cross rectangles, leaving one selected cell out. -/
-- theorem cell_other_union (i : I) :
--     (⋃ j ∈ Finset.univ.erase i, C.cell j) = (C.cell i)ᶜ := by
--   ext x
--   simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_compl_iff]
--   constructor
--   · rintro ⟨j, hji, hx⟩ hi
--     exact Set.disjoint_left.mp (C.disj hji) hx hi
--   · intro hi
--     obtain ⟨j, hj⟩ := C.exists_label x
--     have hji : j ≠ i := by
--       intro he
--       exact hi (he ▸ hj)
--     exact ⟨j,hji,hj⟩
-- 
-- /-- Summing the exact cross-rectangle source capacities loses no factor
--     equal to the number of cells. -/
-- theorem summed_cross_source_capacity (a : I → X → ℝ≥0∞) (ha : ∀ i, Measurable (a i))
--     (γ : ℝ≥0∞)
--     (hγ : ∀ i, ∀ᵐ x ∂μ.restrict (C.cell i), K x (C.cell i)ᶜ ≤ γ) :
--     (∑ i, ∑ j ∈ Finset.univ.erase i,
--       ∫⁻ p in C.cell i ×ˢ C.cell j, a i p.1 ∂(μ ⊗ₘ K)) ≤
--       γ * ∑ i, ∫⁻ x in C.cell i, a i x ∂μ := by
--   rw [Finset.mul_sum]
--   apply Finset.sum_le_sum
--   intro i _
--   have hd : Set.PairwiseDisjoint (↑(Finset.univ.erase i) : Set I)
--       (fun j => C.cell i ×ˢ C.cell j) := by
--     intro j _ l _ hjl
--     exact Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp (C.disj hjl) hp.2 hq.2
--   have hm : ∀ j ∈ Finset.univ.erase i, MeasurableSet (C.cell i ×ˢ C.cell j) :=
--     fun j _ => (C.meas i).prod (C.meas j)
--   have he := lintegral_biUnion_finset (μ := μ ⊗ₘ K) hd hm (fun p => a i p.1)
--   rw [← he]
--   have hset : (⋃ j ∈ Finset.univ.erase i, C.cell i ×ˢ C.cell j) =
--       C.cell i ×ˢ (C.cell i)ᶜ := by
--     rw [← cell_other_union μ C i]
--     ext p
--     simp only [Set.mem_iUnion, Set.mem_prod]
--     tauto
--   rw [hset]
--   exact cross_source_capacity μ K (C.cell i) (C.meas i) (a i) (ha i) γ (hγ i)
-- 
-- /-- Off-diagonal finite sum is invariant under transposing indices. -/
-- theorem offdiag_swap (F : I → I → ℝ≥0∞) :
--     (∑ i, ∑ j ∈ Finset.univ.erase i, F j i) =
--       ∑ i, ∑ j ∈ Finset.univ.erase i, F i j := by
--   have he (i : I) : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by
--     ext j
--     simp
--   simp_rw [he, Finset.sum_filter]
--   rw [Finset.sum_comm]
--   apply Finset.sum_congr rfl
--   intro i _
--   apply Finset.sum_congr rfl
--   intro j _
--   by_cases hij : i=j
--   · simp [hij]
--   · simp [hij, Ne.symm hij]
-- 
-- /-- Cross-cell projected form before its common factor 1/2. -/
-- def coarseCross (m : I → ℝ) : ℝ≥0∞ :=
--   ∑ i, ∑ j ∈ Finset.univ.erase i,
--     ENNReal.ofReal (C.mass i * C.projected K i j) * ENNReal.ofReal ((m i-m j)^2)
-- 
-- def actualCross (f : X → ℝ) : ℝ≥0∞ :=
--   ∑ i, ∑ j ∈ Finset.univ.erase i,
--     ∫⁻ p in C.cell i ×ˢ C.cell j, ENNReal.ofReal ((f p.1-f p.2)^2) ∂(μ ⊗ₘ K)
-- 
-- def withinDeviation (f : X → ℝ) (m : I → ℝ) : ℝ≥0∞ :=
--   ∑ i, ∫⁻ x in C.cell i, ENNReal.ofReal ((m i-f x)^2) ∂μ
-- 
-- /-- Exact measurable-cell three-term bridge for the original joint edge law.
--     No conditioning on point masses, no independence assumption. The caller
--     may choose the actual conditional means as m. -/
-- theorem measured_cross_bridge
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
--     (f : X → ℝ) (hf : Measurable f) (m : I → ℝ) (γ : ℝ≥0∞)
--     (hγ : ∀ i, ∀ᵐ x ∂μ.restrict (C.cell i), K x (C.cell i)ᶜ ≤ γ) :
--     coarseCross μ K C m ≤
--       3 * (actualCross μ K C f + 2 * (γ * withinDeviation μ C f m)) := by
--   let A := fun i j : I => ∫⁻ p in C.cell i ×ˢ C.cell j,
--     ENNReal.ofReal ((m i-f p.1)^2) ∂(μ ⊗ₘ K)
--   let B := fun i j : I => ∫⁻ p in C.cell i ×ˢ C.cell j,
--     ENNReal.ofReal ((f p.2-m j)^2) ∂(μ ⊗ₘ K)
--   let D := fun i j : I => ∫⁻ p in C.cell i ×ˢ C.cell j,
--     ENNReal.ofReal ((f p.1-f p.2)^2) ∂(μ ⊗ₘ K)
--   let L := ∑ i, ∑ j ∈ Finset.univ.erase i, A i j
--   let R := ∑ i, ∑ j ∈ Finset.univ.erase i, B i j
--   have hL : L ≤ γ * withinDeviation μ C f m := by
--     exact summed_cross_source_capacity μ K C (fun i x => ENNReal.ofReal ((m i-f x)^2))
--       (fun i => ((measurable_const.sub hf).pow_const 2).ennreal_ofReal) γ hγ
--   have hBA (i j : I) : B i j = A j i := by
--     dsimp [B,A]
--     rw [swapped_destination_lintegral μ K symm (C.cell i) (C.cell j)
--       (C.meas i) (C.meas j) (fun x => ENNReal.ofReal ((f x-m j)^2))
--       (((hf.sub measurable_const).pow_const 2).ennreal_ofReal)]
--     congr 1
--     funext p
--     congr 1
--     ring
--   have hR : R = L := by
--     dsimp [R,L]
--     simp_rw [hBA]
--     exact offdiag_swap A
--   have hbridge : coarseCross μ K C m ≤ 3*(L+actualCross μ K C f+R) := by
--     unfold coarseCross
--     calc
--       _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, 3*(A i j+D i j+B i j) :=
--         Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
--           projected_rectangle_three_term μ K C i j f hf m
--       _ = _ := by
--         simp only [L,R,actualCross,D]
--         simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
--   rw [hR] at hbridge
--   calc
--     _ ≤ _ := hbridge
--     _ ≤ 3*((γ*withinDeviation μ C f m)+actualCross μ K C f+
--       (γ*withinDeviation μ C f m)) := by gcongr
--     _ = _ := by rw [two_mul]; ac_rfl
-- 
-- #print axioms rectangle_source_lintegral
-- #print axioms cross_source_capacity
-- #print axioms reflectedRow_probability
-- #print axioms reflectedRow_energy
-- #print axioms three_point_square
-- #print axioms rectangle_three_term
-- #print axioms projected_rectangle_three_term
-- #print axioms swapped_destination_lintegral
-- #print axioms cell_other_union
-- #print axioms summed_cross_source_capacity
-- #print axioms offdiag_swap
-- #print axioms measured_cross_bridge
-- end NeoWilsonMeasuredBridge
-- 
-- 
-- end
-- end MassGapArchive.M021
-- 
/-! PORTABILITY ARCHIVE M022: source requires an external restored reference module unavailable in standard Mathlib. Entire prior source is retained below, inactive. Its previously proven local-reference statements are not removed from the research provenance or asserted as Mathlib-only theorems. -/
-- /-! Archive M022: evidence/neo-research-frontiers/physical-ym/mixed-cuts/NeoWilsonMixedCuts.lean
-- Original Git blob c8d4cacf6f5b0c043a1e796ab5a6e3733ffd9a76. Redundant imports lifted; source statements/proofs preserved.
-- Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
-- namespace MassGapArchive.M022
-- 
-- /-!
-- Author: Uncle Ted.
-- A conditional sufficient criterion for the exact projected-conductance predicate
-- from the Wilson reference archive. The good/bad separation estimates are still
-- physical obligations; no Yang–Mills gap or continuum construction is claimed.
-- -/
-- open MeasureTheory ProbabilityTheory Finset
-- open scoped BigOperators
-- noncomputable section
-- namespace NeoWilsonMixedCuts
-- 
-- variable {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
-- variable {μ : Measure X} [IsProbabilityMeasure μ]
-- variable (C : YM.Variance.Cells μ I) (P : I → I → ℝ)
-- 
-- def massSet (S : Finset I) : ℝ := ∑ i ∈ S, C.mass i
-- 
-- def flow (S T : Finset I) : ℝ := ∑ i ∈ S, ∑ j ∈ T, C.mass i * P i j
-- 
-- omit [Fintype I] [DecidableEq I] in
-- theorem mass_nonnegative (S : Finset I) : 0 ≤ massSet C S :=
--   Finset.sum_nonneg fun i _ => (C.mass_pos i).le
-- 
-- omit [Fintype I] [DecidableEq I] in
-- theorem mass_mono {S T : Finset I} (h : S ⊆ T) : massSet C S ≤ massSet C T := by
--   unfold massSet
--   exact Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => (C.mass_pos i).le
-- 
-- omit [Fintype I] [IsProbabilityMeasure μ] in
-- theorem mass_split (S G : Finset I) :
--     massSet C (S ∩ G) + massSet C (S \ G) = massSet C S := by
--   unfold massSet
--   have hs : S ∩ G ⊆ S := Finset.inter_subset_left
--   have he : S \ (S ∩ G) = S \ G := by
--     ext i
--     simp only [Finset.mem_sdiff, Finset.mem_inter]
--     tauto
--   have h := Finset.sum_sdiff (f := C.mass) hs
--   rw [he] at h
--   linarith
-- 
-- omit [DecidableEq I] in
-- theorem flow_mono_left (hP : C.Reversible P) {S T U : Finset I} (h : S ⊆ T) :
--     flow C P S U ≤ flow C P T U := by
--   unfold flow
--   exact Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ =>
--     Finset.sum_nonneg fun j _ => mul_nonneg (C.mass_pos i).le (hP.nonneg i j)
-- 
-- omit [DecidableEq I] in
-- theorem flow_mono_right (hP : C.Reversible P) {S T U : Finset I} (h : T ⊆ U) :
--     flow C P S T ≤ flow C P S U := by
--   unfold flow
--   apply Finset.sum_le_sum
--   intro i _
--   exact Finset.sum_le_sum_of_subset_of_nonneg h fun j _ _ =>
--     mul_nonneg (C.mass_pos i).le (hP.nonneg i j)
-- 
-- omit [Fintype I] [IsProbabilityMeasure μ] in
-- theorem flow_right_split (S G A : Finset I) :
--     flow C P S (G ∩ A) + flow C P S (G \ A) = flow C P S G := by
--   unfold flow
--   rw [← Finset.sum_add_distrib]
--   refine Finset.sum_congr rfl ?_
--   intro i _
--   have hs : G ∩ A ⊆ G := Finset.inter_subset_left
--   have he : G \ (G ∩ A) = G \ A := by
--     ext j
--     simp only [Finset.mem_sdiff, Finset.mem_inter]
--     tauto
--   have h := Finset.sum_sdiff (f := fun j => C.mass i * P i j) hs
--   rw [he] at h
--   linarith
-- 
-- omit [DecidableEq I] in
-- theorem incoming_le_mass (hP : C.Reversible P) (S T : Finset I) :
--     flow C P S T ≤ massSet C T := by
--   calc
--     _ ≤ flow C P Finset.univ T := flow_mono_left C P hP (Finset.subset_univ S)
--     _ = _ := by
--       unfold flow massSet
--       rw [Finset.sum_comm]
--       exact Finset.sum_congr rfl fun j _ => C.invariant hP j
-- 
-- theorem escape_minus_incoming (hP : C.Reversible P) (A G : Finset I) {ε : ℝ}
--     (hbad : ∀ i ∈ A \ G, ε ≤ ∑ j ∈ G, P i j) :
--     ε * massSet C (A \ G) - massSet C (A ∩ G) ≤ flow C P A Aᶜ := by
--   have hb : ε * massSet C (A \ G) ≤ flow C P (A \ G) G := by
--     unfold massSet flow
--     rw [Finset.mul_sum]
--     refine Finset.sum_le_sum fun i hi => ?_
--     rw [← Finset.mul_sum, mul_comm ε (C.mass i)]
--     exact mul_le_mul_of_nonneg_left (hbad i hi) (C.mass_pos i).le
--   have hs := flow_right_split C P (A \ G) G A
--   have hi := incoming_le_mass C P hP (A \ G) (G ∩ A)
--   rw [Finset.inter_comm G A] at hi hs
--   have hsub : G \ A ⊆ Aᶜ := by
--     intro j hj
--     exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
--   have hmono := (flow_mono_left C P hP (Finset.sdiff_subset : A \ G ⊆ A)).trans
--     (flow_mono_right C P hP (S := A) hsub)
--   linarith
-- 
-- theorem controlled_cut_visible (hP : C.Reversible P) (A G : Finset I) :
--     flow C P (A ∩ G) (G \ A) ≤ flow C P A Aᶜ := by
--   have hsub : G \ A ⊆ Aᶜ := by
--     intro j hj
--     exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
--   exact (flow_mono_left C P hP (Finset.inter_subset_left : A ∩ G ⊆ A)).trans
--     (flow_mono_right C P hP (S := A) hsub)
-- 
-- /-- Exact scalar case split. β captures the restriction estimate after the
--     controlled-region mass correction, independent of regulator. -/
-- theorem mixed_cut_scalar {g b q ε β : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b)
--     (hε : 0 < ε) (hβ : 0 < β) (h₁ : ε*b-g ≤ q) (h₂ : β*g ≤ q) :
--     min 1 β * (ε/(2+ε)) * (g+b) ≤ q := by
--   have hden : 0 < 2+ε := by linarith
--   have hfrac : 0 ≤ ε/(2+ε) := div_nonneg hε.le hden.le
--   have hmin : 0 ≤ min 1 β := le_min (by norm_num) hβ.le
--   by_cases hs : g ≤ ε/2*b
--   · have hbound : ε/(2+ε)*(g+b) ≤ ε/2*b := by
--       rw [div_mul_eq_mul_div₀]
--       apply (div_le_iff₀ hden).2
--       nlinarith [mul_le_mul_of_nonneg_left hs hε.le]
--     have hm : min 1 β * (ε/(2+ε)*(g+b)) ≤ ε/(2+ε)*(g+b) := by
--       simpa using mul_le_mul_of_nonneg_right (min_le_left 1 β) (mul_nonneg hfrac (add_nonneg hg hb))
--     calc
--       _ = min 1 β * (ε/(2+ε)*(g+b)) := by ring
--       _ ≤ _ := hm
--       _ ≤ _ := hbound
--       _ ≤ q := by linarith
--   · have hh : ε/(2+ε)*(g+b) ≤ g := by
--       rw [div_mul_eq_mul_div₀]
--       apply (div_le_iff₀ hden).2
--       nlinarith
--     calc
--       _ = min 1 β * (ε/(2+ε)*(g+b)) := by ring
--       _ ≤ min 1 β * g := mul_le_mul_of_nonneg_left hh hmin
--       _ ≤ β*g := mul_le_mul_of_nonneg_right (min_le_right 1 β) hg
--       _ ≤ q := h₂
-- 
-- /-- Two local physical estimates suffice for the exact source finite projected
--     matrix: return out of the bad region, and expansion inside the good region.
--     The good region may vary with the regulator. -/
-- theorem two_region_all_cuts (hP : C.Reversible P) (G : Finset I)
--     {δ ε h : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1/2)
--     (hε : 0 < ε) (hh : 0 < h)
--     (hmass : 1-δ ≤ massSet C G)
--     (hbad : ∀ i ∉ G, ε ≤ ∑ j ∈ G, P i j)
--     (hgood : ∀ S : Finset I, S ⊆ G →
--       h * min (massSet C S) (massSet C G-massSet C S) ≤ flow C P S (G \ S)) :
--     ∀ A : Finset I, 0 < massSet C A → massSet C A ≤ 1/2 →
--       (min 1 (h*(1-2*δ)) * (ε/(2+ε))) * massSet C A ≤ flow C P A Aᶜ := by
--   intro A _ ha
--   let g := massSet C (A ∩ G)
--   let b := massSet C (A \ G)
--   have hg : 0 ≤ g := mass_nonnegative C _
--   have hb : 0 ≤ b := mass_nonnegative C _
--   have hsplit : g+b = massSet C A := mass_split C A G
--   have hghalf : g ≤ 1/2 := by linarith
--   have hfactor : 0 < 1-2*δ := by linarith
--   have hmin : (1-2*δ)*g ≤ min g (massSet C G-g) := by
--     apply le_min
--     · nlinarith [mul_nonneg hδ₀ hg]
--     · nlinarith [mul_nonneg hδ₀ (sub_nonneg.mpr hghalf)]
--   have hhgood := hgood (A ∩ G) Finset.inter_subset_right
--   have he : G \ (A ∩ G) = G \ A := by
--     ext j
--     simp only [Finset.mem_sdiff, Finset.mem_inter]
--     tauto
--   rw [he] at hhgood
--   have h₂ : (h*(1-2*δ))*g ≤ flow C P A Aᶜ := by
--     calc
--       _ = h*((1-2*δ)*g) := by ring
--       _ ≤ h*min g (massSet C G-g) := mul_le_mul_of_nonneg_left hmin hh.le
--       _ ≤ flow C P (A ∩ G) (G \ A) := hhgood
--       _ ≤ _ := controlled_cut_visible C P hP A G
--   have h₁ : ε*b-g ≤ flow C P A Aᶜ := escape_minus_incoming C P hP A G
--     (fun i hi => hbad i (Finset.mem_sdiff.mp hi).2)
--   rw [← hsplit]
--   exact mixed_cut_scalar hg hb hε (mul_pos hh hfactor) h₁ h₂
-- 
-- /-- Conclusion is the archive's genuine ProjectedConductance, not a replacement
--     finite exercise. Still conditional on missing Wilson estimates. -/
-- theorem exact_projected_conductance (K : Kernel X X) [IsMarkovKernel K]
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) (G : Finset I)
--     {δ ε h : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1/2)
--     (hε : 0 < ε) (hh : 0 < h)
--     (hmass : 1-δ ≤ massSet C G)
--     (hbad : ∀ i ∉ G, ε ≤ ∑ j ∈ G, C.projected K i j)
--     (hgood : ∀ S : Finset I, S ⊆ G →
--       h * min (massSet C S) (massSet C G-massSet C S) ≤ flow C (C.projected K) S (G \ S)) :
--     C.ProjectedConductance K (min 1 (h*(1-2*δ)) * (ε/(2+ε))) := by
--   rw [C.projectedConductance_iff K]
--   exact two_region_all_cuts C (C.projected K) (C.projected_reversible K symm)
--     G hδ₀ hδ hε hh hmass hbad hgood
-- 
-- /-- Uniform conclusion across the actual regulator-dependent Wilson slice
-- family once the SAME positive physical estimates have been established. -/
-- theorem uniform_exact_projected_conductance
--     {A : Type*} {Y Cell : A → Type*} [∀ a, MeasurableSpace (Y a)]
--     [∀ a, Fintype (Cell a)] [∀ a, DecidableEq (Cell a)]
--     (ν : ∀ a, Measure (Y a)) [∀ a, IsProbabilityMeasure (ν a)]
--     (D : ∀ a, YM.Variance.Cells (ν a) (Cell a))
--     (K : ∀ a, Kernel (Y a) (Y a)) [∀ a, IsMarkovKernel (K a)]
--     (symm : ∀ a, (ν a ⊗ₘ K a).map Prod.swap = ν a ⊗ₘ K a)
--     (G : ∀ a, Finset (Cell a))
--     {δ ε h : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1/2)
--     (hε : 0 < ε) (hh : 0 < h)
--     (hmass : ∀ a, 1-δ ≤ massSet (D a) (G a))
--     (hbad : ∀ a i, i ∉ G a → ε ≤ ∑ j ∈ G a, (D a).projected (K a) i j)
--     (hgood : ∀ a (S : Finset (Cell a)), S ⊆ G a →
--       h * min (massSet (D a) S) (massSet (D a) (G a)-massSet (D a) S) ≤
--         flow (D a) ((D a).projected (K a)) S (G a \ S)) :
--     ∃ c : ℝ, 0 < c ∧ ∀ a, (D a).ProjectedConductance (K a) c := by
--   have hfactor : 0 < 1-2*δ := by linarith
--   have hden : 0 < 2+ε := by linarith
--   refine ⟨min 1 (h*(1-2*δ)) * (ε/(2+ε)),
--     mul_pos (lt_min (by norm_num) (mul_pos hh hfactor)) (div_pos hε hden), ?_⟩
--   intro a
--   exact exact_projected_conductance (D a) (K a) (symm a) (G a)
--     hδ₀ hδ hε hh (hmass a) (hbad a) (hgood a)
-- 
-- omit [DecidableEq I] [IsProbabilityMeasure μ] in
-- /-- Reverse flow equality for the source's actual reversible matrix. -/
-- theorem flow_symmetric (hP : C.Reversible P) (S T : Finset I) :
--     flow C P S T = flow C P T S := by
--   unfold flow
--   rw [Finset.sum_comm]
--   exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hP.balance i j
-- 
-- /-- Distinct incoming origin sets consume the same column capacity. -/
-- theorem incoming_disjoint_capacity (hP : C.Reversible P) (S T U : Finset I)
--     (hd : Disjoint S T) :
--     flow C P S U + flow C P T U ≤ massSet C U := by
--   have hsum : flow C P (S ∪ T) U = flow C P S U + flow C P T U := by
--     unfold flow
--     exact Finset.sum_union hd
--   rw [← hsum]
--   exact incoming_le_mass C P hP _ _
-- 
-- /-- The controlled and large-field contributions both escape through the
--     same complement; use reversibility to charge the controlled crossing
--     to incoming capacity. -/
-- theorem capacity_cut_bound (hP : C.Reversible P) (A G : Finset I) {ε : ℝ}
--     (hbad : ∀ i ∈ A \ G, ε ≤ ∑ j ∈ G, P i j) :
--     ε * massSet C (A \ G) - massSet C (A ∩ G) +
--       2 * flow C P (A ∩ G) (G \ A) ≤ flow C P A Aᶜ := by
--   have hb : ε * massSet C (A \ G) ≤ flow C P (A \ G) G := by
--     unfold massSet flow
--     rw [Finset.mul_sum]
--     refine Finset.sum_le_sum fun i hi => ?_
--     rw [← Finset.mul_sum, mul_comm ε (C.mass i)]
--     exact mul_le_mul_of_nonneg_left (hbad i hi) (C.mass_pos i).le
--   have hsplit := flow_right_split C P (A \ G) G A
--   rw [Finset.inter_comm G A] at hsplit
--   have hd : Disjoint (A \ G) (G \ A) :=
--     Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
--   have hcap := incoming_disjoint_capacity C P hP (A \ G) (G \ A) (A ∩ G) hd
--   rw [flow_symmetric C P hP (G \ A) (A ∩ G)] at hcap
--   have hleft : flow C P (A ∩ G) (G \ A) + flow C P (A \ G) (G \ A) =
--       flow C P A (G \ A) := by
--     unfold flow
--     exact Finset.sum_inter_add_sum_sdiff A G _
--   have hsub : G \ A ⊆ Aᶜ := by
--     intro j hj
--     exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
--   have hmono := flow_mono_right C P hP (S := A) hsub
--   linarith
-- 
-- /-- Stronger scalar estimate from both capacity inequalities. -/
-- theorem sharp_capacity_scalar {g b q ε α : ℝ}
--     (hg : 0 ≤ g) (hb : 0 ≤ b) (hε : 0 < ε)
--     (hα : 0 < α) (hα1 : α ≤ 1)
--     (h₁ : α*g ≤ q) (h₂ : ε*b-g+2*α*g ≤ q) :
--     min ε (α*ε/(1+ε-α)) * (g+b) ≤ q := by
--   have hden : 0 < 1+ε-α := by linarith
--   have hmass : 0 ≤ g+b := add_nonneg hg hb
--   by_cases hd : 0 ≤ 1+ε-2*α
--   · have hA := mul_le_mul_of_nonneg_left h₁ hd
--     have hB := mul_le_mul_of_nonneg_left h₂ hα.le
--     have hh : (α*ε/(1+ε-α))*(g+b) ≤ q := by
--       rw [div_mul_eq_mul_div₀]
--       apply (div_le_iff₀ hden).2
--       nlinarith
--     exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmass).trans hh
--   · have hh : ε*(g+b) ≤ q := by
--       have hlt : 1+ε-2*α < 0 := lt_of_not_ge hd
--       have hneg : 0 ≤ -(1+ε-2*α) := by linarith
--       nlinarith [mul_nonneg hneg hg]
--     exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hmass).trans hh
-- 
-- /-- Sharper projected-conductance criterion using the same missing physical
--     estimates, with α≤1 (can always weaken the good constant to ≤1). -/
-- theorem sharp_exact_projected_conductance (K : Kernel X X) [IsMarkovKernel K]
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) (G : Finset I)
--     {δ ε h : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1/2)
--     (hε : 0 < ε) (hh : 0 < h) (hα1 : h*(1-2*δ) ≤ 1)
--     (hmass : 1-δ ≤ massSet C G)
--     (hbad : ∀ i ∉ G, ε ≤ ∑ j ∈ G, C.projected K i j)
--     (hgood : ∀ S : Finset I, S ⊆ G →
--       h * min (massSet C S) (massSet C G-massSet C S) ≤ flow C (C.projected K) S (G \ S)) :
--     C.ProjectedConductance K
--       (min ε ((h*(1-2*δ))*ε/(1+ε-h*(1-2*δ)))) := by
--   rw [C.projectedConductance_iff K]
--   intro A _ ha
--   let P := C.projected K
--   let g := massSet C (A ∩ G)
--   let b := massSet C (A \ G)
--   let α := h*(1-2*δ)
--   have hP : C.Reversible P := C.projected_reversible K symm
--   have hg : 0 ≤ g := mass_nonnegative C _
--   have hb : 0 ≤ b := mass_nonnegative C _
--   have hsplit : g+b = massSet C A := mass_split C A G
--   have hamass : massSet C A ≤ 1/2 := ha
--   have hghalf : g ≤ 1/2 := by linarith
--   have hfactor : 0 < 1-2*δ := by linarith
--   have hmin : (1-2*δ)*g ≤ min g (massSet C G-g) := by
--     apply le_min
--     · nlinarith [mul_nonneg hδ₀ hg]
--     · nlinarith [mul_nonneg hδ₀ (sub_nonneg.mpr hghalf)]
--   have hhgood := hgood (A ∩ G) Finset.inter_subset_right
--   have he : G \ (A ∩ G) = G \ A := by
--     ext j
--     simp only [Finset.mem_sdiff, Finset.mem_inter]
--     tauto
--   rw [he] at hhgood
--   have hcontrol : α*g ≤ flow C P (A ∩ G) (G \ A) := by
--     calc
--       _ = h*((1-2*δ)*g) := by dsimp [α]; ring
--       _ ≤ h*min g (massSet C G-g) := mul_le_mul_of_nonneg_left hmin hh.le
--       _ ≤ _ := hhgood
--   have h₁ := hcontrol.trans (controlled_cut_visible C P hP A G)
--   have hcap : ε*b-g+2*flow C P (A ∩ G) (G \ A) ≤ flow C P A Aᶜ :=
--     capacity_cut_bound C P hP A G (fun i hi => hbad i (Finset.mem_sdiff.mp hi).2)
--   have h₂ : ε*b-g+2*α*g ≤ flow C P A Aᶜ := by linarith
--   have hs := sharp_capacity_scalar hg hb hε (mul_pos hh hfactor) hα1 h₁ h₂
--   rw [hsplit] at hs
--   exact hs
-- 
-- /-- Positive sharpened constant, common to every admissible cutoff. -/
-- theorem sharp_rate_positive {δ ε h : ℝ} (hδ : δ < 1/2) (hε : 0 < ε)
--     (hh : 0 < h) (hα1 : h*(1-2*δ) ≤ 1) :
--     0 < min ε ((h*(1-2*δ))*ε/(1+ε-h*(1-2*δ))) := by
--   have hfactor : 0 < 1-2*δ := by linarith
--   have hden : 0 < 1+ε-h*(1-2*δ) := by linarith
--   exact lt_min hε (div_pos (mul_pos (mul_pos hh hfactor) hε) hden)
-- 
-- /-- Uniform stronger bound using the exact original projected-conductance
-- predicate. This conditional theorem still requires actual Wilson data. -/
-- theorem uniform_sharp_exact_projected_conductance
--     {A : Type*} {Y Cell : A → Type*} [∀ a, MeasurableSpace (Y a)]
--     [∀ a, Fintype (Cell a)] [∀ a, DecidableEq (Cell a)]
--     (ν : ∀ a, Measure (Y a)) [∀ a, IsProbabilityMeasure (ν a)]
--     (D : ∀ a, YM.Variance.Cells (ν a) (Cell a))
--     (K : ∀ a, Kernel (Y a) (Y a)) [∀ a, IsMarkovKernel (K a)]
--     (symm : ∀ a, (ν a ⊗ₘ K a).map Prod.swap = ν a ⊗ₘ K a)
--     (G : ∀ a, Finset (Cell a))
--     {δ ε h : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1/2)
--     (hε : 0 < ε) (hh : 0 < h) (hα1 : h*(1-2*δ) ≤ 1)
--     (hmass : ∀ a, 1-δ ≤ massSet (D a) (G a))
--     (hbad : ∀ a i, i ∉ G a → ε ≤ ∑ j ∈ G a, (D a).projected (K a) i j)
--     (hgood : ∀ a (S : Finset (Cell a)), S ⊆ G a →
--       h * min (massSet (D a) S) (massSet (D a) (G a)-massSet (D a) S) ≤
--         flow (D a) ((D a).projected (K a)) S (G a \ S)) :
--     ∃ c : ℝ, 0 < c ∧ ∀ a, (D a).ProjectedConductance (K a) c := by
--   refine ⟨min ε ((h*(1-2*δ))*ε/(1+ε-h*(1-2*δ))),
--     sharp_rate_positive hδ hε hh hα1, ?_⟩
--   intro a
--   exact sharp_exact_projected_conductance (D a) (K a) (symm a) (G a)
--     hδ₀ hδ hε hh hα1 (hmass a) (hbad a) (hgood a)
-- 
-- #print axioms mass_nonnegative
-- #print axioms mass_mono
-- #print axioms mass_split
-- #print axioms flow_mono_left
-- #print axioms flow_mono_right
-- #print axioms flow_right_split
-- #print axioms incoming_le_mass
-- #print axioms controlled_cut_visible
-- #print axioms flow_symmetric
-- #print axioms incoming_disjoint_capacity
-- #print axioms escape_minus_incoming
-- #print axioms mixed_cut_scalar
-- #print axioms two_region_all_cuts
-- #print axioms exact_projected_conductance
-- #print axioms uniform_exact_projected_conductance
-- #print axioms capacity_cut_bound
-- #print axioms sharp_capacity_scalar
-- #print axioms sharp_exact_projected_conductance
-- #print axioms sharp_rate_positive
-- #print axioms uniform_sharp_exact_projected_conductance
-- end NeoWilsonMixedCuts
-- 
-- 
-- end
-- end MassGapArchive.M022
-- 
/-! PORTABILITY ARCHIVE M023: source requires an external restored reference module unavailable in standard Mathlib. Entire prior source is retained below, inactive. Its previously proven local-reference statements are not removed from the research provenance or asserted as Mathlib-only theorems. -/
-- /-! Archive M023: evidence/neo-research-frontiers/physical-ym/reference-replay/NeoWilsonReferenceFrontier.lean
-- Original Git blob 246fddcf531c1a5f1074d033a44256f688c51e86. Redundant imports lifted; source statements/proofs preserved.
-- Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
-- namespace MassGapArchive.M023
-- 
-- /-!
-- Author: Uncle Ted.
-- Statement interface, using actual reconstructed source definitions from the
-- Shabir–Gunara–Faizal conditional archive v1.0.0 (arXiv:2612.30552).
-- The tuned physical Wilson inputs and uniform estimate are NOT asserted here.
-- -/
-- open MeasureTheory ProbabilityTheory
-- namespace NeoWilsonReferenceFrontier
-- 
-- variable {A : Type*} {X Cell : A → Type*} [∀ a, MeasurableSpace (X a)]
-- 
-- /-- Uniform crossing bound on the genuine source predicate, across all
-- admissible volume/cutoff indices. The real Wilson measures and kernels
-- must be supplied by the physical construction. This is an open obligation. -/
-- def UniformWilsonProjectedConductance
--     (μ : ∀ a, Measure (X a))
--     (C : ∀ a, YM.Variance.Cells (μ a) (Cell a))
--     (K : ∀ a, Kernel (X a) (X a)) : Prop :=
--   ∃ c : ℝ, 0 < c ∧ ∀ a, (C a).ProjectedConductance (K a) c
-- 
-- #check UniformWilsonProjectedConductance
-- #check YM.Variance.Cells.projectedConductance_iff
-- #check YM.Doob.transition_edge
-- #print axioms YM.Variance.Cells.projectedConductance_iff
-- #print axioms YM.Doob.transition_edge
-- 
-- end NeoWilsonReferenceFrontier
-- 
-- end MassGapArchive.M023
-- 
/-! PORTABILITY ARCHIVE M024: source requires an external restored reference module unavailable in standard Mathlib. Entire prior source is retained below, inactive. Its previously proven local-reference statements are not removed from the research provenance or asserted as Mathlib-only theorems. -/
-- /-! Archive M024: evidence/neo-research-frontiers/physical-ym/reflected-restriction/NeoWilsonReflection.lean
-- Original Git blob c779cdee8300fcc22b0d79ef9c5e503bbb45c0aa. Redundant imports lifted; source statements/proofs preserved.
-- Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
-- namespace MassGapArchive.M024
-- 
-- /-!
-- Author: Uncle Ted.
-- Actual reflected restriction of the original reversible edge law.
-- Holding exits is diagonal and produces no new within-cell motion.
-- No physical within-cell Poincare inequality is asserted.
-- -/
-- open MeasureTheory ProbabilityTheory Set
-- open scoped ENNReal ProbabilityTheory
-- noncomputable section
-- namespace NeoWilsonReflection
-- 
-- variable {X : Type*} [MeasurableSpace X]
-- variable (μ : Measure X) [IsProbabilityMeasure μ]
-- variable (K : Kernel X X) [IsMarkovKernel K]
-- variable (S : Set X) (hS : MeasurableSet S)
-- 
-- /-- Measurable kernel with actual restricted row plus a hold atom. -/
-- def reflectedKernel : Kernel X X where
--   toFun x := (K x).restrict S + K x Sᶜ • Measure.dirac x
--   measurable' := by
--     refine Measure.measurable_of_measurable_coe _ fun T hT => ?_
--     simp_rw [add_apply, Measure.restrict_apply hT, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hT]
--     exact (K.measurable_coe (hT.inter hS)).add ((K.measurable_coe hS.compl).mul
--       (measurable_const.indicator hT))
-- 
-- omit [IsMarkovKernel K] in
-- theorem reflected_apply (x : X) :
--     reflectedKernel K S hS x = (K x).restrict S + K x Sᶜ • Measure.dirac x := rfl
-- 
-- instance reflected_markov : IsMarkovKernel (reflectedKernel K S hS) := by
--   constructor
--   intro x
--   constructor
--   rw [reflected_apply, add_apply, Measure.restrict_apply_univ, smul_apply]
--   simp only [Measure.dirac_apply_of_mem (mem_univ x), smul_eq_mul, mul_one]
--   exact (measure_add_measure_compl hS).trans measure_univ
-- 
-- /-- Restricted joint law is original joint law on S×S plus a diagonal hold
--     contribution. On rectangles this is exact, including rare cells. -/
-- theorem reflected_joint_rectangle (A B : Set X)
--     (hA : MeasurableSet A) (hB : MeasurableSet B) :
--     (μ.restrict S ⊗ₘ reflectedKernel K S hS) (A ×ˢ B) =
--       (μ ⊗ₘ K) ((A ∩ S) ×ˢ (B ∩ S)) +
--         ∫⁻ x in B ∩ (A ∩ S), K x Sᶜ ∂μ := by
--   rw [Measure.compProd_apply_prod hA hB, Measure.restrict_restrict hA]
--   simp_rw [reflected_apply, add_apply, Measure.restrict_apply hB, smul_apply, smul_eq_mul]
--   rw [lintegral_add_left (K.measurable_coe (hB.inter hS)),
--     ← Measure.compProd_apply_prod (hA.inter hS) (hB.inter hS)]
--   congr 1
--   have he : (fun x => K x Sᶜ * Measure.dirac x B) =
--       B.indicator (fun x => K x Sᶜ) := by
--     funext x
--     by_cases hx : x ∈ B <;> simp [Measure.dirac_apply' _ hB,hx,indicator]
--   rw [he, lintegral_indicator hB, Measure.restrict_restrict hB]
-- 
-- /-- Reversibility is inherited by the exact reflected kernel with respect
--     to the unnormalized stationary restriction. -/
-- theorem reflected_joint_symmetric
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) :
--     ((μ.restrict S) ⊗ₘ reflectedKernel K S hS).map Prod.swap =
--        (μ.restrict S) ⊗ₘ reflectedKernel K S hS := by
--   apply Measure.ext_prod
--   intro A B hA hB
--   rw [Measure.map_apply measurable_swap (hA.prod hB)]
--   have swapAB : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by
--     ext p
--     simp [and_comm]
--   rw [swapAB, reflected_joint_rectangle μ K S hS B A hB hA,
--     reflected_joint_rectangle μ K S hS A B hA hB]
--   have h := congrArg (fun M : Measure (X × X) => M ((A ∩ S) ×ˢ (B ∩ S))) symm
--   rw [Measure.map_apply measurable_swap ((hA.inter hS).prod (hB.inter hS))] at h
--   have he : Prod.swap ⁻¹' ((A ∩ S) ×ˢ (B ∩ S)) = (B ∩ S) ×ˢ (A ∩ S) := by
--     ext p
--     simp [and_comm]
--   rw [he] at h
--   have hs : A ∩ (B ∩ S) = B ∩ (A ∩ S) := by
--     ext x
--     simp only [mem_inter_iff]
--     tauto
--   rw [h, hs]
-- 
-- /-- Normalize the source restricted law; reversibility is not lost. -/
-- theorem reflected_conditional_symmetric
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) :
--     ((ProbabilityTheory.cond μ S) ⊗ₘ reflectedKernel K S hS).map Prod.swap =
--       (ProbabilityTheory.cond μ S) ⊗ₘ reflectedKernel K S hS := by
--   unfold ProbabilityTheory.cond
--   rw [Measure.compProd_smul_left, Measure.map_smul _ measurable_swap.aemeasurable, reflected_joint_symmetric μ K S hS symm]
-- 
-- /-- Expressed on the actual archive conditional cell measure. -/
-- theorem reflected_actual_cell_symmetric
--     {I : Type*} [Fintype I] (C : YM.Variance.Cells μ I) (i : I)
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) :
--     ((C.law i) ⊗ₘ reflectedKernel K (C.cell i) (C.meas i)).map Prod.swap =
--       C.law i ⊗ₘ reflectedKernel K (C.cell i) (C.meas i) :=
--   reflected_conditional_symmetric μ K (C.cell i) (C.meas i) symm
-- 
-- /-- Actual conditional stationary second marginal. -/
-- theorem reflected_actual_cell_stationary
--     {I : Type*} [Fintype I] (C : YM.Variance.Cells μ I) (i : I)
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) :
--     ((C.law i) ⊗ₘ reflectedKernel K (C.cell i) (C.meas i)).snd = C.law i := by
--   have h := congrArg Measure.fst (reflected_actual_cell_symmetric μ K C i symm)
--   rw [Measure.fst_map_swap, Measure.fst_compProd] at h
--   exact h
-- 
-- #print axioms reflected_apply
-- #print axioms reflected_joint_rectangle
-- #print axioms reflected_joint_symmetric
-- #print axioms reflected_conditional_symmetric
-- #print axioms reflected_actual_cell_symmetric
-- #print axioms reflected_actual_cell_stationary
-- end NeoWilsonReflection
-- 
-- 
-- end
-- end MassGapArchive.M024
-- 
/-! Archive M025: evidence/neo-research-frontiers/physical-ym/row-moment-lessons/NeoWilsonRowMoment.lean
Original Git blob 713f1a43832cdee480f023a24b32013ec91346d8. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M025

/-!
Author: Uncle Ted.
Measure-level row-tilt moment lesson for the actual Doob escape route.
It is conditional; the genuine raw Wilson conditional measure and uniform
moments must be supplied separately.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace NeoWilsonRowMoment
variable {X : Type*} [MeasurableSpace X]
variable (r : Measure X) [IsProbabilityMeasure r]
variable (f : X → ℝ)

theorem weighted_cut_square (B : Set X) (hB : MeasurableSet B)
    (hf : MemLp f 2 r) (hn : 0 ≤ᵐ[r] f) :
    (∫ x in B, f x ∂r)^2 ≤ (∫ x, (f x)^2 ∂r) * r.real B := by
  let g : X → ℝ := B.indicator (fun _ => 1)
  have hg : MemLp g 2 r :=
    memLp_indicator_const _ hB.nullMeasurableSet _ (.inr (measure_ne_top _ _))
  have hgn : 0 ≤ᵐ[r] g := .of_forall fun x => by
    by_cases hx : x ∈ B <;> simp [g,hx]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hn hgn
    (show MemLp f (ENNReal.ofReal 2) r by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) r by simpa using hg)
  have he : (fun x => f x * g x) = B.indicator f := by
    funext x
    by_cases hx : x ∈ B <;> simp [g,hx]
  have hg2 : (fun x => g x^2) = g := by
    funext x
    by_cases hx : x ∈ B <;> simp [g,hx]
  have hgi : (∫ x, g x ∂r) = r.real B := by
    simp [g, integral_indicator hB, measureReal_def]
  rw [he, integral_indicator hB] at h
  simp only [Real.rpow_two, hg2, hgi, ← Real.sqrt_eq_rpow] at h
  have h0 : 0 ≤ ∫ x in B, f x ∂r := integral_nonneg_of_ae (ae_restrict_of_ae hn)
  have hF : 0 ≤ ∫ x, (f x)^2 ∂r := integral_nonneg fun x => sq_nonneg _
  have hp := pow_le_pow_left₀ h0 h 2
  rw [mul_pow, Real.sq_sqrt hF, Real.sq_sqrt measureReal_nonneg] at hp
  exact hp

/-- The conditional weighted probability of bad configurations is controlled
    by a relative L² moment and an unweighted reference tail. -/
theorem tilted_bad_probability_le (B : Set X) (hB : MeasurableSet B)
    (hf : MemLp f 2 r) (hn : 0 ≤ᵐ[r] f) {M p : ℝ}
    (hmean : 0 < ∫ x, f x ∂r)
    (hM0 : 0 ≤ M) (hp0 : 0 ≤ p)
    (hM : (∫ x, (f x)^2 ∂r) ≤ M*(∫ x, f x ∂r)^2)
    (hp : r.real B ≤ p) :
    (∫ x in B, f x ∂r)/(∫ x, f x ∂r) ≤ Real.sqrt (M*p) := by
  have hsq := weighted_cut_square r f B hB hf hn
  have hprod := mul_le_mul hM hp measureReal_nonneg (mul_nonneg hM0 (sq_nonneg _))
  have h2 : ((∫ x in B, f x ∂r)/(∫ x, f x ∂r))^2 ≤ M*p := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hmean)).2
    have hh := hsq.trans hprod
    nlinarith
  have ha : 0 ≤ (∫ x in B, f x ∂r)/(∫ x, f x ∂r) :=
    div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hn)) hmean.le
  apply (sq_le_sq₀ ha (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg hM0 hp0)]
  exact h2

/-- Positive escape constant when the relative moment times the raw tail
    stays strictly below one. -/
theorem positive_escape_constant {M p : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p)
    (hsmall : M*p < 1) : 0 < 1-Real.sqrt (M*p) := by
  have hsq := Real.sq_sqrt (mul_nonneg hM hp)
  have h0 := Real.sqrt_nonneg (M*p)
  nlinarith

#print axioms weighted_cut_square
#print axioms tilted_bad_probability_le
#print axioms positive_escape_constant
end NeoWilsonRowMoment


end
end MassGapArchive.M025

/-! PORTABILITY ARCHIVE M026: source requires an external restored reference module unavailable in standard Mathlib. Entire prior source is retained below, inactive. Its previously proven local-reference statements are not removed from the research provenance or asserted as Mathlib-only theorems. -/
-- /-! Archive M026: evidence/neo-research-frontiers/physical-ym/sequential-projection/NeoWilsonSequentialProjection.lean
-- Original Git blob aeedf712ceb000acb4bad8aa45c21255dc8c5dae. Redundant imports lifted; source statements/proofs preserved.
-- Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
-- namespace MassGapArchive.M026
-- 
-- /-!
-- Author: Uncle Ted.
-- Sufficient sequential conditional factorization criterion for the original
-- projected Wilson matrix, with a uniform loss budget. No independence assumed,
-- no claim the factorization/loss hypothesis holds in physical theory.
-- -/
-- open MeasureTheory ProbabilityTheory Finset
-- open scoped BigOperators ProbabilityTheory
-- noncomputable section
-- namespace NeoWilsonSequentialProjection
-- 
-- theorem exp_loss_le_one_sub {z : ℝ} (hz : 0 ≤ z) (hz2 : z ≤ 1/2) :
--     Real.exp (-2*z) ≤ 1-z := by
--   have hp : 0 ≤ 1-z := by linarith
--   have he : 1+2*z ≤ Real.exp (2*z) := by
--     linarith [Real.add_one_le_exp (2*z)]
--   have hprod := mul_le_mul_of_nonneg_left he hp
--   have h1 : 1 ≤ (1-z)*Real.exp (2*z) := by
--     nlinarith [mul_nonneg hz (sub_nonneg.mpr hz2)]
--   rw [show -2*z = -(2*z) by ring, Real.exp_neg, ← one_div]
--   exact (div_le_iff₀ (Real.exp_pos _)).2 h1
-- 
-- theorem product_retention_of_budget {R : Type*} [Fintype R]
--     (η : R → ℝ) {L : ℝ} (hη0 : ∀ r, 0 ≤ η r)
--     (hη2 : ∀ r, η r ≤ 1/2) (hbudget : ∑ r, η r ≤ L) :
--     Real.exp (-2*L) ≤ ∏ r, (1-η r) := by
--   calc
--     _ ≤ Real.exp (-2 * ∑ r, η r) := Real.exp_le_exp.mpr (by linarith)
--     _ = ∏ r, Real.exp (-2*η r) := by rw [← Real.exp_sum, Finset.mul_sum]
--     _ ≤ _ := Finset.prod_le_prod₀ (fun r _ => (Real.exp_pos _).le)
--       (fun r _ => exp_loss_le_one_sub (hη0 r) (hη2 r))
-- 
-- theorem factorized_minorization {R : Type*} [Fintype R]
--     (p q η : R → ℝ) {L : ℝ}
--     (_hp : ∀ r, 0 ≤ p r) (hq : ∀ r, 0 ≤ q r)
--     (hη0 : ∀ r, 0 ≤ η r) (hη2 : ∀ r, η r ≤ 1/2)
--     (hbudget : ∑ r, η r ≤ L)
--     (hlocal : ∀ r, (1-η r)*q r ≤ p r) :
--     Real.exp (-2*L) * (∏ r, q r) ≤ ∏ r, p r := by
--   have hqprod : 0 ≤ ∏ r, q r := Finset.prod_nonneg fun r _ => hq r
--   calc
--     _ ≤ (∏ r, (1-η r))*(∏ r, q r) :=
--       mul_le_mul_of_nonneg_right (product_retention_of_budget η hη0 hη2 hbudget) hqprod
--     _ = ∏ r, (1-η r)*q r := (Finset.prod_mul_distrib).symm
--     _ ≤ _ := Finset.prod_le_prod₀ (fun r _ => mul_nonneg (by linarith [hη2 r]) (hq r))
--       (fun r _ => hlocal r)
-- 
-- variable {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
-- variable {μ : Measure X} [IsProbabilityMeasure μ]
-- variable (C : YM.Variance.Cells μ I) (K : Kernel X X) [IsMarkovKernel K]
-- 
-- /-- Exact source all-cut criterion under a joint projected row minorization. -/
-- theorem projected_conductance_of_minorization {c : ℝ} (hc : 0 ≤ c)
--     (hminor : ∀ i j, c*C.mass j ≤ C.projected K i j) :
--     C.ProjectedConductance K (c/2) := by
--   rw [C.projectedConductance_iff K]
--   intro S hs0 hs
--   have hsum : (∑ i ∈ S, C.mass i) + (∑ j ∈ Sᶜ, C.mass j) = 1 := by
--     rw [Finset.sum_add_sum_compl, C.mass_sum]
--   have hcomp : 1/2 ≤ ∑ j ∈ Sᶜ, C.mass j := by linarith
--   calc
--     _ = (c*(∑ i ∈ S, C.mass i))*(1/2) := by ring
--     _ ≤ (c*(∑ i ∈ S, C.mass i))*(∑ j ∈ Sᶜ, C.mass j) :=
--       mul_le_mul_of_nonneg_left hcomp (mul_nonneg hc hs0.le)
--     _ = (∑ i ∈ S, C.mass i)*(c*(∑ j ∈ Sᶜ, C.mass j)) := by ring
--     _ = ∑ i ∈ S, C.mass i*(c*(∑ j ∈ Sᶜ, C.mass j)) := by rw [Finset.sum_mul]
--     _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, C.mass i*(c*C.mass j) := by
--       refine Finset.sum_congr rfl fun i _ => ?_
--       rw [Finset.mul_sum, Finset.mul_sum]
--     _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
--       mul_le_mul_of_nonneg_left (hminor i j) (C.mass_pos i).le
-- 
-- /-- The p and q factors are conditional probabilities for the same output
--     history, supplied by genuine disintegration; exact factorizations
--     required. Marginal minorization does not imply this hypothesis. -/
-- theorem projected_sequential_conductance {R : Type*} [Fintype R]
--     (p : I → I → R → ℝ) (q : I → R → ℝ) (η : R → ℝ) {L : ℝ}
--     (hp : ∀ i j r, 0 ≤ p i j r) (hq : ∀ j r, 0 ≤ q j r)
--     (hη0 : ∀ r, 0 ≤ η r) (hη2 : ∀ r, η r ≤ 1/2)
--     (hbudget : ∑ r, η r ≤ L)
--     (hP : ∀ i j, C.projected K i j = ∏ r, p i j r)
--     (hπ : ∀ j, C.mass j = ∏ r, q j r)
--     (hlocal : ∀ i j r, (1-η r)*q j r ≤ p i j r) :
--     C.ProjectedConductance K (Real.exp (-2*L)/2) := by
--   apply projected_conductance_of_minorization C K (Real.exp_pos _).le
--   intro i j
--   rw [hP i j, hπ j]
--   exact factorized_minorization (p i j) (q j) η (hp i j) (hq j)
--     hη0 hη2 hbudget (hlocal i j)
-- 
-- /-- Uniform statement across varying volume/cutoff indices, block counts,
--     and finite cells, with one common summable conditional-loss budget. -/
-- theorem uniform_projected_sequential_conductance
--     {A : Type*} {Y Cell Block : A → Type*} [∀ a, MeasurableSpace (Y a)]
--     [∀ a, Fintype (Cell a)] [∀ a, DecidableEq (Cell a)] [∀ a, Fintype (Block a)]
--     (ν : ∀ a, Measure (Y a)) [∀ a, IsProbabilityMeasure (ν a)]
--     (D : ∀ a, YM.Variance.Cells (ν a) (Cell a))
--     (T : ∀ a, Kernel (Y a) (Y a)) [∀ a, IsMarkovKernel (T a)]
--     (p : ∀ a, Cell a → Cell a → Block a → ℝ)
--     (q : ∀ a, Cell a → Block a → ℝ) (η : ∀ a, Block a → ℝ) {L : ℝ}
--     (hp : ∀ a i j r, 0 ≤ p a i j r) (hq : ∀ a j r, 0 ≤ q a j r)
--     (hη0 : ∀ a r, 0 ≤ η a r) (hη2 : ∀ a r, η a r ≤ 1/2)
--     (hbudget : ∀ a, ∑ r, η a r ≤ L)
--     (hP : ∀ a i j, (D a).projected (T a) i j = ∏ r, p a i j r)
--     (hπ : ∀ a j, (D a).mass j = ∏ r, q a j r)
--     (hlocal : ∀ a i j r, (1-η a r)*q a j r ≤ p a i j r) :
--     ∃ c : ℝ, 0 < c ∧ ∀ a, (D a).ProjectedConductance (T a) c := by
--   refine ⟨Real.exp (-2*L)/2, by positivity, ?_⟩
--   intro a
--   exact projected_sequential_conductance (D a) (T a) (p a) (q a) (η a)
--     (hp a) (hq a) (hη0 a) (hη2 a) (hbudget a) (hP a) (hπ a) (hlocal a)
-- 
-- omit [DecidableEq I] in
-- /-- Actual stationary cell mass lower bound from a joint-observable
-- minorization and original reversibility, not from marginal independence. -/
-- theorem stationary_mass_lower_of_joint_minorization
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
--     (w : I → ℝ) {a : ℝ}
--     (hminor : ∀ i j, a*w j ≤ C.projected K i j) (U : Finset I) :
--     a*(∑ j ∈ U,w j) ≤ ∑ j ∈ U,C.mass j := by
--   have hp := C.projected_reversible K symm
--   rw [Finset.mul_sum]
--   refine Finset.sum_le_sum fun j _ => ?_
--   calc
--     _ = (∑ i,C.mass i)*(a*w j) := by rw [C.mass_sum,one_mul]
--     _ = ∑ i,C.mass i*(a*w j) := by rw [Finset.sum_mul]
--     _ ≤ ∑ i,C.mass i*C.projected K i j :=
--       Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hminor i j) (C.mass_pos i).le
--     _ = _ := C.invariant hp j
-- 
-- omit [Fintype I] [DecidableEq I] [IsProbabilityMeasure μ] [IsMarkovKernel K] in
-- /-- Quantitative stay probability in a fixed local-bin cell. -/
-- theorem projected_stay_lower_of_joint_minorization
--     (w : I → ℝ) {a : ℝ}
--     (hminor : ∀ i j, a*w j ≤ C.projected K i j) (i : I) (S : Finset I) :
--     a*(∑ j ∈ S, w j) ≤ ∑ j ∈ S,C.projected K i j := by
--   rw [Finset.mul_sum]
--   exact Finset.sum_le_sum fun j _ => hminor i j
-- 
-- /-- Stationary marginal upper bound derived via complementary joint minorization. -/
-- theorem stationary_mass_upper_of_joint_minorization
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
--     (w : I → ℝ) (hw : ∑ j,w j = 1) {a : ℝ}
--     (hminor : ∀ i j, a*w j ≤ C.projected K i j) (U : Finset I) :
--     (∑ j ∈ U,C.mass j) ≤ a*(∑ j ∈ U,w j)+(1-a) := by
--   have hc := stationary_mass_lower_of_joint_minorization C K symm w hminor Uᶜ
--   have hsC : (∑ j ∈ U,C.mass j)+(∑ j ∈ Uᶜ,C.mass j) = 1 := by
--     rw [Finset.sum_add_sum_compl,C.mass_sum]
--   have hsw : (∑ j ∈ U,w j)+(∑ j ∈ Uᶜ,w j) = 1 := by
--     rw [Finset.sum_add_sum_compl,hw]
--   have hweighted := congrArg (fun x : ℝ => a*x) hsw
--   rw [mul_add,mul_one] at hweighted
--   linarith
-- 
-- /-- Actual reflected conditional LOCAL-OBSERVABLE projection: for S a fixed
-- positive-reference-mass cell on the joint observable labels, all cuts A⊆S
-- with mass at most half the cell have original inside-S flow at least
-- (a*referenceMass(S))/4 times their mass. Dividing by mass(S) gives the
-- same conductance constant for the reflected conditional projection.
-- Diagonal holds contribute no cut flow. This gives no high-mode full-cell gap. -/
-- theorem fixed_cell_projected_escape
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
--     (w : I → ℝ) (hw : ∑ j,w j = 1) {a : ℝ}
--     (hminor : ∀ i j, a*w j ≤ C.projected K i j) (S A : Finset I)
--     (hA : A ⊆ S)
--     (hhalf : (∑ i ∈ A,C.mass i) ≤ (∑ i ∈ S,C.mass i)/2)
--     (hloss : 1-a ≤ a*(∑ j ∈ S,w j)/4) :
--     a*(∑ j ∈ S,w j)/4 * (∑ i ∈ A,C.mass i) ≤
--       ∑ i ∈ A, ∑ j ∈ S \ A,C.mass i*C.projected K i j := by
--   have hlower := stationary_mass_lower_of_joint_minorization C K symm w hminor S
--   have hupper := stationary_mass_upper_of_joint_minorization C K symm w hw hminor (S \ A)
--   have hs : (∑ i ∈ S \ A,C.mass i)+(∑ i ∈ A,C.mass i) = ∑ i ∈ S,C.mass i :=
--     Finset.sum_sdiff hA
--   have hcut : a*(∑ j ∈ S,w j)/4 ≤ a*(∑ j ∈ S \ A,w j) := by linarith
--   rw [Finset.mul_sum]
--   refine Finset.sum_le_sum fun i _ => ?_
--   rw [← Finset.mul_sum, mul_comm (a*(∑ j ∈ S,w j)/4)]
--   exact mul_le_mul_of_nonneg_left
--     (hcut.trans (projected_stay_lower_of_joint_minorization C K w hminor i (S \ A)))
--     (C.mass_pos i).le
-- 
-- /-- Normalized conditional cut form for actual original inside-cell flows. -/
-- theorem fixed_cell_conditional_cut
--     (symm : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
--     (w : I → ℝ) (hw : ∑ j,w j = 1) {a : ℝ}
--     (hminor : ∀ i j, a*w j ≤ C.projected K i j) (S A : Finset I)
--     (hA : A ⊆ S) (hS : 0 < ∑ i ∈ S,C.mass i)
--     (hhalf : (∑ i ∈ A,C.mass i) ≤ (∑ i ∈ S,C.mass i)/2)
--     (hloss : 1-a ≤ a*(∑ j ∈ S,w j)/4) :
--     (a*(∑ j ∈ S,w j)/4) * ((∑ i ∈ A,C.mass i)/(∑ i ∈ S,C.mass i)) ≤
--       (∑ i ∈ A, ∑ j ∈ S \ A,C.mass i*C.projected K i j)/(∑ i ∈ S,C.mass i) := by
--   calc
--     _ = ((a*(∑ j ∈ S,w j)/4)*(∑ i ∈ A,C.mass i))/(∑ i ∈ S,C.mass i) := by ring
--     _ ≤ _ := div_le_div_of_nonneg_right
--       (fixed_cell_projected_escape C K symm w hw hminor S A hA hhalf hloss) hS.le
-- 
-- #print axioms exp_loss_le_one_sub
-- #print axioms product_retention_of_budget
-- #print axioms factorized_minorization
-- #print axioms projected_conductance_of_minorization
-- #print axioms projected_sequential_conductance
-- #print axioms uniform_projected_sequential_conductance
-- #print axioms stationary_mass_lower_of_joint_minorization
-- #print axioms projected_stay_lower_of_joint_minorization
-- #print axioms stationary_mass_upper_of_joint_minorization
-- #print axioms fixed_cell_projected_escape
-- #print axioms fixed_cell_conditional_cut
-- end NeoWilsonSequentialProjection
-- 
-- 
-- end
-- end MassGapArchive.M026
-- 
/-! Archive M027: evidence/neo-research-frontiers/physical-ym/teacher-conditional-dynamics-v1/teacher-native-requests/task-20070.lean
Original Git blob 458c91a95053bcccdd3809c36224f0c3210fe1d7. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M027
open scoped BigOperators
set_option maxHeartbeats 120000
def Rate {I : Type*} (m f : I → ℝ) (q c : ℝ) : Prop := ∀ i, 0 < m i → m i ≤ q → c*m i ≤ f i
namespace WilsonMillion
variable {I : Type*} (mass flow ref : I → ℝ)
theorem teacher_dispatch_20070 : ∀ c d : ℝ, d ≤ c → Rate mass flow (3020072 / 6040146 : ℝ) c → Rate mass flow (3020072 / 6040146 : ℝ) d := by intro c d hd hc i hm hh; exact (mul_le_mul_of_nonneg_right hd hm.le).trans (hc i hm hh)
#print axioms teacher_dispatch_20070
end WilsonMillion

end MassGapArchive.M027

/-! Archive M028: evidence/neo-research-frontiers/physical-ym/teacher-conditional-dynamics-v1/teacher-native-requests/task-20071.lean
Original Git blob a2a7ab172b69ded05eefa4a04061c840237020f2. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M028
open scoped BigOperators
set_option maxHeartbeats 120000
def Rate {I : Type*} (m f : I → ℝ) (q c : ℝ) : Prop := ∀ i, 0 < m i → m i ≤ q → c*m i ≤ f i
namespace WilsonMillion
variable {I : Type*} (mass flow ref : I → ℝ)
theorem teacher_dispatch_20071 : ∀ (V W Q b d R A E : ℝ), V=W+Q → 0≤Q → 0≤d → d<b → b*V + (3020073 / 30200740000 : ℝ) ≤ R+d*W + (3020073 / 30200740000 : ℝ) → R≤A*E → (b-d)*V≤A*E := by intro V W Q b d R A E hV hQ hd hmargin h1 h2; have hp := mul_nonneg hd hQ; nlinarith
#print axioms teacher_dispatch_20071
end WilsonMillion

end MassGapArchive.M028

/-! Archive M029: evidence/neo-research-frontiers/physical-ym/teacher-conditional-dynamics-v1/teacher-native-requests/task-20072.lean
Original Git blob a55cc05359394f9c324ba32b38e21fddc03b4ba8. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M029
open scoped BigOperators
set_option maxHeartbeats 120000
def Rate {I : Type*} (m f : I → ℝ) (q c : ℝ) : Prop := ∀ i, 0 < m i → m i ≤ q → c*m i ≤ f i
namespace WilsonMillion
variable {I : Type*} (mass flow ref : I → ℝ)
theorem teacher_dispatch_20072 : ∀ c d : ℝ, d ≤ c → Rate mass flow (3020074 / 6040150 : ℝ) c → Rate mass flow (3020074 / 6040150 : ℝ) d := by intro c d hd hc i hm hh; exact (mul_le_mul_of_nonneg_right hd hm.le).trans (hc i hm hh)
#print axioms teacher_dispatch_20072
end WilsonMillion

end MassGapArchive.M029

/-! Archive M030: evidence/neo-research-frontiers/physical-ym/teacher-native-acceptance-pilot-v1/acceptance-pilot.lean
Original Git blob db7214a8508dcd74695743bbb7202fb1167c76e2. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M030
open scoped BigOperators
set_option maxHeartbeats 120000
def Rate {I : Type*} (m f : I → ℝ) (q c : ℝ) : Prop := ∀ i, 0 < m i → m i ≤ q → c*m i ≤ f i
namespace WilsonMillion
variable {I : Type*} (mass flow ref : I → ℝ)
theorem pilot_practice_0_0 : ∀ (lesson_referenceRate lesson_reducedRate lesson_positiveMass lesson_observedFlow : ℝ), 0 < lesson_positiveMass → lesson_reducedRate ≤ lesson_referenceRate → lesson_referenceRate*lesson_positiveMass + (4100001 / 41000020000 : ℝ) ≤ lesson_observedFlow → lesson_reducedRate*lesson_positiveMass + (4100001 / 41000020000 : ℝ) ≤ lesson_observedFlow := by intro c d m f hm hd hf; have hmul := mul_nonneg (sub_nonneg.mpr hd) (le_of_lt hm); nlinarith
#print axioms pilot_practice_0_0
theorem pilot_practice_0_1 : ∀ (sample_referenceRate sample_reducedRate sample_positiveMass sample_observedFlow : ℝ), 0 < sample_positiveMass → sample_reducedRate ≤ sample_referenceRate → sample_referenceRate*sample_positiveMass + (4100018 / 41000190000 : ℝ) ≤ sample_observedFlow → sample_reducedRate*sample_positiveMass + (4100018 / 41000190000 : ℝ) ≤ sample_observedFlow := by intro c d m f hm hd hf; have hmul := mul_nonneg (sub_nonneg.mpr hd) (le_of_lt hm); nlinarith
#print axioms pilot_practice_0_1
theorem pilot_practice_1_0 : ∀ (lesson_positiveMass lesson_referenceRate lesson_observedFlow lesson_cutMassCap : ℝ), 0 < lesson_positiveMass → 0 < lesson_referenceRate → lesson_positiveMass ≤ lesson_cutMassCap → lesson_referenceRate*lesson_positiveMass*(1-lesson_positiveMass) + (4100104 / 41001050000 : ℝ) ≤ lesson_observedFlow → lesson_referenceRate*(1-lesson_cutMassCap)*lesson_positiveMass + (4100104 / 41001050000 : ℝ) ≤ lesson_observedFlow := by intro m c f q hm hc hq hf; have hmul := mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hm)) (sub_nonneg.mpr hq); nlinarith
#print axioms pilot_practice_1_0
theorem pilot_practice_1_1 : ∀ (sample_positiveMass sample_referenceRate sample_observedFlow sample_cutMassCap : ℝ), 0 < sample_positiveMass → 0 < sample_referenceRate → sample_positiveMass ≤ sample_cutMassCap → sample_referenceRate*sample_positiveMass*(1-sample_positiveMass) + (4100121 / 41001220000 : ℝ) ≤ sample_observedFlow → sample_referenceRate*(1-sample_cutMassCap)*sample_positiveMass + (4100121 / 41001220000 : ℝ) ≤ sample_observedFlow := by intro m c f q hm hc hq hf; have hmul := mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hm)) (sub_nonneg.mpr hq); nlinarith
#print axioms pilot_practice_1_1
theorem pilot_practice_2_0 : ∀ (lesson_positiveMass lesson_referenceFlow lesson_measuredFlow lesson_referenceRate lesson_discrepancy : ℝ), 0 < lesson_positiveMass → 0 ≤ lesson_discrepancy → lesson_discrepancy < lesson_referenceRate → lesson_referenceRate*lesson_positiveMass + (4100207 / 41002080000 : ℝ) ≤ lesson_referenceFlow → lesson_referenceFlow - lesson_discrepancy*lesson_positiveMass - (4100207 / 41002080000 : ℝ) ≤ lesson_measuredFlow → 0 < lesson_referenceRate-lesson_discrepancy ∧ (lesson_referenceRate-lesson_discrepancy)*lesson_positiveMass ≤ lesson_measuredFlow := by intro m ref flow c delta hm hd hc h1 h2; constructor; linarith; nlinarith
#print axioms pilot_practice_2_0
theorem pilot_practice_2_1 : ∀ (sample_positiveMass sample_referenceFlow sample_measuredFlow sample_referenceRate sample_discrepancy : ℝ), 0 < sample_positiveMass → 0 ≤ sample_discrepancy → sample_discrepancy < sample_referenceRate → sample_referenceRate*sample_positiveMass + (4100224 / 41002250000 : ℝ) ≤ sample_referenceFlow → sample_referenceFlow - sample_discrepancy*sample_positiveMass - (4100224 / 41002250000 : ℝ) ≤ sample_measuredFlow → 0 < sample_referenceRate-sample_discrepancy ∧ (sample_referenceRate-sample_discrepancy)*sample_positiveMass ≤ sample_measuredFlow := by intro m ref flow c delta hm hd hc h1 h2; constructor; linarith; nlinarith
#print axioms pilot_practice_2_1
theorem pilot_practice_3_0 : ∀ (lesson_positiveMass lesson_referenceRate lesson_observedFlow : ℝ), 0 < lesson_positiveMass → lesson_observedFlow + (4100310 / 41003110000 : ℝ) < lesson_referenceRate*lesson_positiveMass → ¬ lesson_referenceRate*lesson_positiveMass ≤ lesson_observedFlow + (4100310 / 41003110000 : ℝ) := by intro m c f hm hf hc; linarith
#print axioms pilot_practice_3_0
theorem pilot_practice_3_1 : ∀ (sample_positiveMass sample_referenceRate sample_observedFlow : ℝ), 0 < sample_positiveMass → sample_observedFlow + (4100327 / 41003280000 : ℝ) < sample_referenceRate*sample_positiveMass → ¬ sample_referenceRate*sample_positiveMass ≤ sample_observedFlow + (4100327 / 41003280000 : ℝ) := by intro m c f hm hf hc; linarith
#print axioms pilot_practice_3_1
theorem pilot_practice_4_0 : ∀ (lesson_positiveMass lesson_observedFlow lesson_referenceRate : ℝ), 0 < lesson_positiveMass → lesson_referenceRate*lesson_positiveMass ≤ lesson_observedFlow + (4100413 / 41004140000 : ℝ) → lesson_referenceRate ≤ (lesson_observedFlow + (4100413 / 41004140000 : ℝ)) / lesson_positiveMass := by intro m f c hm hf; exact (le_div_iff₀ hm).2 hf
#print axioms pilot_practice_4_0
theorem pilot_practice_4_1 : ∀ (sample_positiveMass sample_observedFlow sample_referenceRate : ℝ), 0 < sample_positiveMass → sample_referenceRate*sample_positiveMass ≤ sample_observedFlow + (4100430 / 41004310000 : ℝ) → sample_referenceRate ≤ (sample_observedFlow + (4100430 / 41004310000 : ℝ)) / sample_positiveMass := by intro m f c hm hf; exact (le_div_iff₀ hm).2 hf
#print axioms pilot_practice_4_1
theorem pilot_practice_5_0 : ∀ (lesson_totalVariance lesson_withinVariance lesson_betweenVariance lesson_referenceRate lesson_reducedRate lesson_energyBound : ℝ), lesson_totalVariance = lesson_withinVariance+lesson_betweenVariance → 0 ≤ lesson_betweenVariance → 0 ≤ lesson_reducedRate → lesson_reducedRate < lesson_referenceRate → lesson_referenceRate*lesson_totalVariance + (4100516 / 41005170000 : ℝ) ≤ lesson_energyBound+lesson_reducedRate*lesson_withinVariance + (4100516 / 41005170000 : ℝ) → 0 < lesson_referenceRate-lesson_reducedRate ∧ (lesson_referenceRate-lesson_reducedRate)*lesson_totalVariance ≤ lesson_energyBound := by intro V W Q c d E hV hQ hd hm hE; constructor; linarith; have hmul := mul_nonneg hd hQ; nlinarith
#print axioms pilot_practice_5_0
theorem pilot_practice_5_1 : ∀ (sample_totalVariance sample_withinVariance sample_betweenVariance sample_referenceRate sample_reducedRate sample_energyBound : ℝ), sample_totalVariance = sample_withinVariance+sample_betweenVariance → 0 ≤ sample_betweenVariance → 0 ≤ sample_reducedRate → sample_reducedRate < sample_referenceRate → sample_referenceRate*sample_totalVariance + (4100533 / 41005340000 : ℝ) ≤ sample_energyBound+sample_reducedRate*sample_withinVariance + (4100533 / 41005340000 : ℝ) → 0 < sample_referenceRate-sample_reducedRate ∧ (sample_referenceRate-sample_reducedRate)*sample_totalVariance ≤ sample_energyBound := by intro V W Q c d E hV hQ hd hm hE; constructor; linarith; have hmul := mul_nonneg hd hQ; nlinarith
#print axioms pilot_practice_5_1
theorem pilot_practice_6_0 : ∀ lesson_referenceRate lesson_reducedRate : ℝ, lesson_reducedRate ≤ lesson_referenceRate → Rate mass flow (4100619 / 8201240 : ℝ) lesson_referenceRate → Rate mass flow (4100619 / 8201240 : ℝ) lesson_reducedRate := by intro c d hd hc i hm hh; exact (mul_le_mul_of_nonneg_right hd hm.le).trans (hc i hm hh)
#print axioms pilot_practice_6_0
theorem pilot_practice_6_1 : ∀ sample_referenceRate sample_reducedRate : ℝ, sample_reducedRate ≤ sample_referenceRate → Rate mass flow (4100636 / 8201274 : ℝ) sample_referenceRate → Rate mass flow (4100636 / 8201274 : ℝ) sample_reducedRate := by intro c d hd hc i hm hh; exact (mul_le_mul_of_nonneg_right hd hm.le).trans (hc i hm hh)
#print axioms pilot_practice_6_1
theorem pilot_practice_7_0 : ∀ lesson_minorizationRate : ℝ, 0 < lesson_minorizationRate → (∀ lesson_cellIndex, 0 < mass lesson_cellIndex → mass lesson_cellIndex ≤ (4100722 / 8201446 : ℝ) → lesson_minorizationRate * mass lesson_cellIndex * (1-mass lesson_cellIndex) ≤ flow lesson_cellIndex) → Rate mass flow (4100722 / 8201446 : ℝ) (lesson_minorizationRate*(1-(4100722 / 8201446 : ℝ))) := by intro e he h i hm hh; have hp := mul_nonneg (mul_nonneg he.le hm.le) (sub_nonneg.mpr hh); have hf := h i hm hh; nlinarith
#print axioms pilot_practice_7_0
theorem pilot_practice_7_1 : ∀ sample_minorizationRate : ℝ, 0 < sample_minorizationRate → (∀ sample_cellIndex, 0 < mass sample_cellIndex → mass sample_cellIndex ≤ (4100739 / 8201480 : ℝ) → sample_minorizationRate * mass sample_cellIndex * (1-mass sample_cellIndex) ≤ flow sample_cellIndex) → Rate mass flow (4100739 / 8201480 : ℝ) (sample_minorizationRate*(1-(4100739 / 8201480 : ℝ))) := by intro e he h i hm hh; have hp := mul_nonneg (mul_nonneg he.le hm.le) (sub_nonneg.mpr hh); have hf := h i hm hh; nlinarith
#print axioms pilot_practice_7_1
theorem pilot_practice_8_0 : ∀ lesson_referenceRate lesson_reducedRate : ℝ, lesson_reducedRate < lesson_referenceRate → Rate mass ref (4100825 / 8201652 : ℝ) lesson_referenceRate → (∀ lesson_cellIndex, 0 < mass lesson_cellIndex → mass lesson_cellIndex ≤ (4100825 / 8201652 : ℝ) → ref lesson_cellIndex-lesson_reducedRate*mass lesson_cellIndex ≤ flow lesson_cellIndex) → 0 < lesson_referenceRate-lesson_reducedRate ∧ Rate mass flow (4100825 / 8201652 : ℝ) (lesson_referenceRate-lesson_reducedRate) := by intro c d hd hr h; refine ⟨by linarith, ?_⟩; intro i hm hh; have hx := hr i hm hh; have hy := h i hm hh; nlinarith
#print axioms pilot_practice_8_0
theorem pilot_practice_8_1 : ∀ sample_referenceRate sample_reducedRate : ℝ, sample_reducedRate < sample_referenceRate → Rate mass ref (4100842 / 8201686 : ℝ) sample_referenceRate → (∀ sample_cellIndex, 0 < mass sample_cellIndex → mass sample_cellIndex ≤ (4100842 / 8201686 : ℝ) → ref sample_cellIndex-sample_reducedRate*mass sample_cellIndex ≤ flow sample_cellIndex) → 0 < sample_referenceRate-sample_reducedRate ∧ Rate mass flow (4100842 / 8201686 : ℝ) (sample_referenceRate-sample_reducedRate) := by intro c d hd hr h; refine ⟨by linarith, ?_⟩; intro i hm hh; have hx := hr i hm hh; have hy := h i hm hh; nlinarith
#print axioms pilot_practice_8_1
theorem pilot_practice_9_0 : ∀ (lesson_referenceRate : ℝ) (lesson_cellIndex : I), 0 < mass lesson_cellIndex → mass lesson_cellIndex ≤ (4100928 / 8201858 : ℝ) → flow lesson_cellIndex < lesson_referenceRate*mass lesson_cellIndex → ¬ Rate mass flow (4100928 / 8201858 : ℝ) lesson_referenceRate := by intro c i hm hh hf hc; exact (not_lt_of_ge (hc i hm hh)) hf
#print axioms pilot_practice_9_0
theorem pilot_practice_9_1 : ∀ (sample_referenceRate : ℝ) (sample_cellIndex : I), 0 < mass sample_cellIndex → mass sample_cellIndex ≤ (4100945 / 8201892 : ℝ) → flow sample_cellIndex < sample_referenceRate*mass sample_cellIndex → ¬ Rate mass flow (4100945 / 8201892 : ℝ) sample_referenceRate := by intro c i hm hh hf hc; exact (not_lt_of_ge (hc i hm hh)) hf
#print axioms pilot_practice_9_1
theorem pilot_practice_10_0 : ∀ (lesson_referenceRate : ℝ) (lesson_cellIndex : I), 0 < mass lesson_cellIndex → mass lesson_cellIndex ≤ (4101031 / 8202064 : ℝ) → Rate mass flow (4101031 / 8202064 : ℝ) lesson_referenceRate → lesson_referenceRate ≤ flow lesson_cellIndex / mass lesson_cellIndex := by intro c i hm hh hc; exact (le_div_iff₀ hm).2 (hc i hm hh)
#print axioms pilot_practice_10_0
theorem pilot_practice_10_1 : ∀ (sample_referenceRate : ℝ) (sample_cellIndex : I), 0 < mass sample_cellIndex → mass sample_cellIndex ≤ (4101048 / 8202098 : ℝ) → Rate mass flow (4101048 / 8202098 : ℝ) sample_referenceRate → sample_referenceRate ≤ flow sample_cellIndex / mass sample_cellIndex := by intro c i hm hh hc; exact (le_div_iff₀ hm).2 (hc i hm hh)
#print axioms pilot_practice_10_1
theorem pilot_practice_11_0 : ∀ lesson_firstValue lesson_secondValue : ℝ, (lesson_firstValue+lesson_secondValue)^2 ≤ 2*(lesson_firstValue^2+lesson_secondValue^2) + (4101134 / 41011350000 : ℝ) := by intro x y; nlinarith [sq_nonneg (x-y)]
#print axioms pilot_practice_11_0
theorem pilot_practice_11_1 : ∀ sample_firstValue sample_secondValue : ℝ, (sample_firstValue+sample_secondValue)^2 ≤ 2*(sample_firstValue^2+sample_secondValue^2) + (4101151 / 41011520000 : ℝ) := by intro x y; nlinarith [sq_nonneg (x-y)]
#print axioms pilot_practice_11_1
theorem pilot_practice_12_0 : ∀ (lesson_firstValue lesson_secondValue : Fin 4101237 → ℝ), (∀ lesson_cellIndex, lesson_firstValue lesson_cellIndex ≤ lesson_secondValue lesson_cellIndex) → (∑ lesson_cellIndex, lesson_firstValue lesson_cellIndex) ≤ ∑ lesson_cellIndex, lesson_secondValue lesson_cellIndex := by intro x y h; exact Finset.sum_le_sum fun i _ => h i
#print axioms pilot_practice_12_0
theorem pilot_practice_12_1 : ∀ (sample_firstValue sample_secondValue : Fin 4101254 → ℝ), (∀ sample_cellIndex, sample_firstValue sample_cellIndex ≤ sample_secondValue sample_cellIndex) → (∑ sample_cellIndex, sample_firstValue sample_cellIndex) ≤ ∑ sample_cellIndex, sample_secondValue sample_cellIndex := by intro x y h; exact Finset.sum_le_sum fun i _ => h i
#print axioms pilot_practice_12_1
theorem pilot_practice_13_0 : ∀ (lesson_payloadAmount lesson_minimalOverlap lesson_actualOverlap : ℝ), 0 ≤ lesson_payloadAmount → 0 < lesson_minimalOverlap → lesson_minimalOverlap ≤ lesson_actualOverlap → lesson_payloadAmount/lesson_actualOverlap ≤ lesson_payloadAmount/lesson_minimalOverlap + (4101340 / 41013410000 : ℝ) := by intro payload α overlap hp ha ho; have h := div_le_div_of_nonneg_left hp ha ho; linarith
#print axioms pilot_practice_13_0
theorem pilot_practice_13_1 : ∀ (sample_payloadAmount sample_minimalOverlap sample_actualOverlap : ℝ), 0 ≤ sample_payloadAmount → 0 < sample_minimalOverlap → sample_minimalOverlap ≤ sample_actualOverlap → sample_payloadAmount/sample_actualOverlap ≤ sample_payloadAmount/sample_minimalOverlap + (4101357 / 41013580000 : ℝ) := by intro payload α overlap hp ha ho; have h := div_le_div_of_nonneg_left hp ha ho; linarith
#print axioms pilot_practice_13_1
theorem pilot_practice_14_0 : ∀ (lesson_nonnegativeWeight lesson_spectralLower lesson_spectralUpper : ℝ) (lesson_powerIndex : ℕ), 0 ≤ lesson_nonnegativeWeight → 0 ≤ lesson_spectralLower → lesson_spectralLower ≤ lesson_spectralUpper → lesson_nonnegativeWeight * lesson_spectralLower^lesson_powerIndex ≤ lesson_nonnegativeWeight * lesson_spectralUpper^lesson_powerIndex + (4101443 / 41014440000 : ℝ) := by intro M ell r n hM hell hl; have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell hl n) hM; linarith
#print axioms pilot_practice_14_0
theorem pilot_practice_14_1 : ∀ (sample_nonnegativeWeight sample_spectralLower sample_spectralUpper : ℝ) (sample_powerIndex : ℕ), 0 ≤ sample_nonnegativeWeight → 0 ≤ sample_spectralLower → sample_spectralLower ≤ sample_spectralUpper → sample_nonnegativeWeight * sample_spectralLower^sample_powerIndex ≤ sample_nonnegativeWeight * sample_spectralUpper^sample_powerIndex + (4101460 / 41014610000 : ℝ) := by intro M ell r n hM hell hl; have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell hl n) hM; linarith
#print axioms pilot_practice_14_1
theorem pilot_practice_15_0 : ∀ (lesson_spectralWeight lesson_spectralLower : Fin 4101546 → ℝ) (lesson_spectralUpper : ℝ) (lesson_powerIndex : ℕ), (∀ lesson_cellIndex, 0 ≤ lesson_spectralWeight lesson_cellIndex) → (∀ lesson_cellIndex, 0 ≤ lesson_spectralLower lesson_cellIndex) → (∀ lesson_cellIndex, lesson_spectralLower lesson_cellIndex ≤ lesson_spectralUpper) → (∑ lesson_cellIndex, lesson_spectralWeight lesson_cellIndex * (lesson_spectralLower lesson_cellIndex)^lesson_powerIndex) ≤ ∑ lesson_cellIndex, lesson_spectralWeight lesson_cellIndex * lesson_spectralUpper^lesson_powerIndex := by intro w ell r n hw hl hcap; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl i) (hcap i) n) (hw i)
#print axioms pilot_practice_15_0
theorem pilot_practice_15_1 : ∀ (sample_spectralWeight sample_spectralLower : Fin 4101563 → ℝ) (sample_spectralUpper : ℝ) (sample_powerIndex : ℕ), (∀ sample_cellIndex, 0 ≤ sample_spectralWeight sample_cellIndex) → (∀ sample_cellIndex, 0 ≤ sample_spectralLower sample_cellIndex) → (∀ sample_cellIndex, sample_spectralLower sample_cellIndex ≤ sample_spectralUpper) → (∑ sample_cellIndex, sample_spectralWeight sample_cellIndex * (sample_spectralLower sample_cellIndex)^sample_powerIndex) ≤ ∑ sample_cellIndex, sample_spectralWeight sample_cellIndex * sample_spectralUpper^sample_powerIndex := by intro w ell r n hw hl hcap; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl i) (hcap i) n) (hw i)
#print axioms pilot_practice_15_1
theorem pilot_practice_16_0 : ∀ (lesson_positiveMass lesson_referenceFlow lesson_intermediateFlow lesson_observedFlow lesson_referenceRate lesson_firstLoss lesson_secondLoss : ℝ), 0 < lesson_positiveMass → 0 ≤ lesson_firstLoss → 0 ≤ lesson_secondLoss → lesson_firstLoss+lesson_secondLoss < lesson_referenceRate → lesson_referenceRate*lesson_positiveMass + (4101649 / 41016500000 : ℝ) ≤ lesson_referenceFlow → lesson_referenceFlow-lesson_firstLoss*lesson_positiveMass ≤ lesson_intermediateFlow → lesson_intermediateFlow-lesson_secondLoss*lesson_positiveMass-(4101649 / 41016500000 : ℝ) ≤ lesson_observedFlow → 0 < lesson_referenceRate-lesson_firstLoss-lesson_secondLoss ∧ (lesson_referenceRate-lesson_firstLoss-lesson_secondLoss)*lesson_positiveMass ≤ lesson_observedFlow := by intro m ref mid f c d1 d2 hm h1 h2 hmargin hR hS hT; constructor; linarith; nlinarith
#print axioms pilot_practice_16_0
theorem pilot_practice_16_1 : ∀ (sample_positiveMass sample_referenceFlow sample_intermediateFlow sample_observedFlow sample_referenceRate sample_firstLoss sample_secondLoss : ℝ), 0 < sample_positiveMass → 0 ≤ sample_firstLoss → 0 ≤ sample_secondLoss → sample_firstLoss+sample_secondLoss < sample_referenceRate → sample_referenceRate*sample_positiveMass + (4101666 / 41016670000 : ℝ) ≤ sample_referenceFlow → sample_referenceFlow-sample_firstLoss*sample_positiveMass ≤ sample_intermediateFlow → sample_intermediateFlow-sample_secondLoss*sample_positiveMass-(4101666 / 41016670000 : ℝ) ≤ sample_observedFlow → 0 < sample_referenceRate-sample_firstLoss-sample_secondLoss ∧ (sample_referenceRate-sample_firstLoss-sample_secondLoss)*sample_positiveMass ≤ sample_observedFlow := by intro m ref mid f c d1 d2 hm h1 h2 hmargin hR hS hT; constructor; linarith; nlinarith
#print axioms pilot_practice_16_1
theorem pilot_practice_17_0 : ∀ (lesson_totalVariance lesson_withinVariance lesson_betweenVariance lesson_baseRate lesson_reducedRate lesson_referenceValue lesson_energyScale lesson_energyBound : ℝ), lesson_totalVariance=lesson_withinVariance+lesson_betweenVariance → 0≤lesson_betweenVariance → 0≤lesson_reducedRate → lesson_reducedRate<lesson_baseRate → lesson_baseRate*lesson_totalVariance + (4101752 / 41017530000 : ℝ) ≤ lesson_referenceValue+lesson_reducedRate*lesson_withinVariance + (4101752 / 41017530000 : ℝ) → lesson_referenceValue≤lesson_energyScale*lesson_energyBound → (lesson_baseRate-lesson_reducedRate)*lesson_totalVariance≤lesson_energyScale*lesson_energyBound := by intro V W Q b d R A E hV hQ hd hmargin h1 h2; have hp := mul_nonneg hd hQ; nlinarith
#print axioms pilot_practice_17_0
theorem pilot_practice_17_1 : ∀ (sample_totalVariance sample_withinVariance sample_betweenVariance sample_baseRate sample_reducedRate sample_referenceValue sample_energyScale sample_energyBound : ℝ), sample_totalVariance=sample_withinVariance+sample_betweenVariance → 0≤sample_betweenVariance → 0≤sample_reducedRate → sample_reducedRate<sample_baseRate → sample_baseRate*sample_totalVariance + (4101769 / 41017700000 : ℝ) ≤ sample_referenceValue+sample_reducedRate*sample_withinVariance + (4101769 / 41017700000 : ℝ) → sample_referenceValue≤sample_energyScale*sample_energyBound → (sample_baseRate-sample_reducedRate)*sample_totalVariance≤sample_energyScale*sample_energyBound := by intro V W Q b d R A E hV hQ hd hmargin h1 h2; have hp := mul_nonneg hd hQ; nlinarith
#print axioms pilot_practice_17_1
theorem pilot_cal_0_act_0 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro c d m f hm hd hf; have hmul := mul_nonneg (sub_nonneg.mpr hd) (le_of_lt hm); nlinarith
#print axioms pilot_cal_0_act_0
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_1; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_1 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro m c f q hm hc hq hf; have hmul := mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hm)) (sub_nonneg.mpr hq); nlinarith
-- #print axioms pilot_cal_0_act_1
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_2; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_2 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro m ref flow c delta hm hd hc h1 h2; constructor; linarith; nlinarith
-- #print axioms pilot_cal_0_act_2
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_3; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_3 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro m c f hm hf hc; linarith
-- #print axioms pilot_cal_0_act_3
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_4; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_4 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro m f c hm hf; exact (le_div_iff₀ hm).2 hf
-- #print axioms pilot_cal_0_act_4
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_5; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_5 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro V W Q c d E hV hQ hd hm hE; constructor; linarith; have hmul := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_0_act_5
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_6; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_6 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro c d hd hc i hm hh; exact (mul_le_mul_of_nonneg_right hd hm.le).trans (hc i hm hh)
-- #print axioms pilot_cal_0_act_6
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_7; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_7 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro e he h i hm hh; have hp := mul_nonneg (mul_nonneg he.le hm.le) (sub_nonneg.mpr hh); have hf := h i hm hh; nlinarith
-- #print axioms pilot_cal_0_act_7
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_8; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_8 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro c d hd hr h; refine ⟨by linarith, ?_⟩; intro i hm hh; have hx := hr i hm hh; have hy := h i hm hh; nlinarith
-- #print axioms pilot_cal_0_act_8
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_9; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_9 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro c i hm hh hf hc; exact (not_lt_of_ge (hc i hm hh)) hf
-- #print axioms pilot_cal_0_act_9
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_10; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_10 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro c i hm hh hc; exact (le_div_iff₀ hm).2 (hc i hm hh)
-- #print axioms pilot_cal_0_act_10
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_11; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_11 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro x y; nlinarith [sq_nonneg (x-y)]
-- #print axioms pilot_cal_0_act_11
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_12; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_12 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro x y h; exact Finset.sum_le_sum fun i _ => h i
-- #print axioms pilot_cal_0_act_12
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_13; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_13 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro payload α overlap hp ha ho; have h := div_le_div_of_nonneg_left hp ha ho; linarith
-- #print axioms pilot_cal_0_act_13
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_14; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_14 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro M ell r n hM hell hl; have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell hl n) hM; linarith
-- #print axioms pilot_cal_0_act_14
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_15; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_15 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro w ell r n hw hl hcap; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl i) (hcap i) n) (hw i)
-- #print axioms pilot_cal_0_act_15
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_16; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_16 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro m ref mid f c d1 d2 hm h1 h2 hmargin hR hS hT; constructor; linarith; nlinarith
-- #print axioms pilot_cal_0_act_16
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_0_act_17; exact historical source follows, not an active declaration.
-- theorem pilot_cal_0_act_17 : ∀ (retake_referenceRate retake_reducedRate retake_positiveMass retake_observedFlow : ℝ), 0 < retake_positiveMass → retake_reducedRate ≤ retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow → retake_reducedRate*retake_positiveMass + (4200001 / 42000020000 : ℝ) ≤ retake_observedFlow := by intro V W Q b d R A E hV hQ hd hmargin h1 h2; have hp := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_0_act_17
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_0; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_0 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro c d m f hm hd hf; have hmul := mul_nonneg (sub_nonneg.mpr hd) (le_of_lt hm); nlinarith
-- #print axioms pilot_cal_1_act_0
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_1; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_1 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro m c f q hm hc hq hf; have hmul := mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hm)) (sub_nonneg.mpr hq); nlinarith
-- #print axioms pilot_cal_1_act_1
theorem pilot_cal_1_act_2 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro m ref flow c delta hm hd hc h1 h2; constructor; linarith; nlinarith
#print axioms pilot_cal_1_act_2
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_3; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_3 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro m c f hm hf hc; linarith
-- #print axioms pilot_cal_1_act_3
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_4; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_4 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro m f c hm hf; exact (le_div_iff₀ hm).2 hf
-- #print axioms pilot_cal_1_act_4
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_5; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_5 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro V W Q c d E hV hQ hd hm hE; constructor; linarith; have hmul := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_1_act_5
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_6; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_6 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro c d hd hc i hm hh; exact (mul_le_mul_of_nonneg_right hd hm.le).trans (hc i hm hh)
-- #print axioms pilot_cal_1_act_6
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_7; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_7 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro e he h i hm hh; have hp := mul_nonneg (mul_nonneg he.le hm.le) (sub_nonneg.mpr hh); have hf := h i hm hh; nlinarith
-- #print axioms pilot_cal_1_act_7
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_8; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_8 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro c d hd hr h; refine ⟨by linarith, ?_⟩; intro i hm hh; have hx := hr i hm hh; have hy := h i hm hh; nlinarith
-- #print axioms pilot_cal_1_act_8
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_9; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_9 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro c i hm hh hf hc; exact (not_lt_of_ge (hc i hm hh)) hf
-- #print axioms pilot_cal_1_act_9
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_10; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_10 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro c i hm hh hc; exact (le_div_iff₀ hm).2 (hc i hm hh)
-- #print axioms pilot_cal_1_act_10
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_11; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_11 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro x y; nlinarith [sq_nonneg (x-y)]
-- #print axioms pilot_cal_1_act_11
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_12; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_12 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro x y h; exact Finset.sum_le_sum fun i _ => h i
-- #print axioms pilot_cal_1_act_12
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_13; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_13 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro payload α overlap hp ha ho; have h := div_le_div_of_nonneg_left hp ha ho; linarith
-- #print axioms pilot_cal_1_act_13
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_14; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_14 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro M ell r n hM hell hl; have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell hl n) hM; linarith
-- #print axioms pilot_cal_1_act_14
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_15; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_15 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro w ell r n hw hl hcap; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl i) (hcap i) n) (hw i)
-- #print axioms pilot_cal_1_act_15
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_16; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_16 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro m ref mid f c d1 d2 hm h1 h2 hmargin hR hS hT; constructor; linarith; nlinarith
-- #print axioms pilot_cal_1_act_16
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_1_act_17; exact historical source follows, not an active declaration.
-- theorem pilot_cal_1_act_17 : ∀ (retake_positiveMass retake_referenceFlow retake_measuredFlow retake_referenceRate retake_discrepancy : ℝ), 0 < retake_positiveMass → 0 ≤ retake_discrepancy → retake_discrepancy < retake_referenceRate → retake_referenceRate*retake_positiveMass + (4200207 / 42002080000 : ℝ) ≤ retake_referenceFlow → retake_referenceFlow - retake_discrepancy*retake_positiveMass - (4200207 / 42002080000 : ℝ) ≤ retake_measuredFlow → 0 < retake_referenceRate-retake_discrepancy ∧ (retake_referenceRate-retake_discrepancy)*retake_positiveMass ≤ retake_measuredFlow := by intro V W Q b d R A E hV hQ hd hmargin h1 h2; have hp := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_1_act_17
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_0; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_0 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro c d m f hm hd hf; have hmul := mul_nonneg (sub_nonneg.mpr hd) (le_of_lt hm); nlinarith
-- #print axioms pilot_cal_2_act_0
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_1; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_1 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro m c f q hm hc hq hf; have hmul := mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hm)) (sub_nonneg.mpr hq); nlinarith
-- #print axioms pilot_cal_2_act_1
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_2; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_2 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro m ref flow c delta hm hd hc h1 h2; constructor; linarith; nlinarith
-- #print axioms pilot_cal_2_act_2
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_3; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_3 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro m c f hm hf hc; linarith
-- #print axioms pilot_cal_2_act_3
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_4; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_4 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro m f c hm hf; exact (le_div_iff₀ hm).2 hf
-- #print axioms pilot_cal_2_act_4
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_5; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_5 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro V W Q c d E hV hQ hd hm hE; constructor; linarith; have hmul := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_2_act_5
theorem pilot_cal_2_act_6 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro c d hd hc i hm hh; exact (mul_le_mul_of_nonneg_right hd hm.le).trans (hc i hm hh)
#print axioms pilot_cal_2_act_6
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_7; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_7 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro e he h i hm hh; have hp := mul_nonneg (mul_nonneg he.le hm.le) (sub_nonneg.mpr hh); have hf := h i hm hh; nlinarith
-- #print axioms pilot_cal_2_act_7
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_8; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_8 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro c d hd hr h; refine ⟨by linarith, ?_⟩; intro i hm hh; have hx := hr i hm hh; have hy := h i hm hh; nlinarith
-- #print axioms pilot_cal_2_act_8
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_9; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_9 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro c i hm hh hf hc; exact (not_lt_of_ge (hc i hm hh)) hf
-- #print axioms pilot_cal_2_act_9
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_10; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_10 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro c i hm hh hc; exact (le_div_iff₀ hm).2 (hc i hm hh)
-- #print axioms pilot_cal_2_act_10
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_11; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_11 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro x y; nlinarith [sq_nonneg (x-y)]
-- #print axioms pilot_cal_2_act_11
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_12; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_12 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro x y h; exact Finset.sum_le_sum fun i _ => h i
-- #print axioms pilot_cal_2_act_12
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_13; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_13 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro payload α overlap hp ha ho; have h := div_le_div_of_nonneg_left hp ha ho; linarith
-- #print axioms pilot_cal_2_act_13
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_14; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_14 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro M ell r n hM hell hl; have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell hl n) hM; linarith
-- #print axioms pilot_cal_2_act_14
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_15; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_15 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro w ell r n hw hl hcap; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl i) (hcap i) n) (hw i)
-- #print axioms pilot_cal_2_act_15
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_16; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_16 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro m ref mid f c d1 d2 hm h1 h2 hmargin hR hS hT; constructor; linarith; nlinarith
-- #print axioms pilot_cal_2_act_16
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_2_act_17; exact historical source follows, not an active declaration.
-- theorem pilot_cal_2_act_17 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate ≤ retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_referenceRate → Rate mass flow (4200619 / 8401240 : ℝ) retake_reducedRate := by intro V W Q b d R A E hV hQ hd hmargin h1 h2; have hp := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_2_act_17
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_0; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_0 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro c d m f hm hd hf; have hmul := mul_nonneg (sub_nonneg.mpr hd) (le_of_lt hm); nlinarith
-- #print axioms pilot_cal_3_act_0
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_1; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_1 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro m c f q hm hc hq hf; have hmul := mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hm)) (sub_nonneg.mpr hq); nlinarith
-- #print axioms pilot_cal_3_act_1
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_2; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_2 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro m ref flow c delta hm hd hc h1 h2; constructor; linarith; nlinarith
-- #print axioms pilot_cal_3_act_2
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_3; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_3 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro m c f hm hf hc; linarith
-- #print axioms pilot_cal_3_act_3
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_4; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_4 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro m f c hm hf; exact (le_div_iff₀ hm).2 hf
-- #print axioms pilot_cal_3_act_4
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_5; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_5 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro V W Q c d E hV hQ hd hm hE; constructor; linarith; have hmul := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_3_act_5
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_6; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_6 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro c d hd hc i hm hh; exact (mul_le_mul_of_nonneg_right hd hm.le).trans (hc i hm hh)
-- #print axioms pilot_cal_3_act_6
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_7; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_7 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro e he h i hm hh; have hp := mul_nonneg (mul_nonneg he.le hm.le) (sub_nonneg.mpr hh); have hf := h i hm hh; nlinarith
-- #print axioms pilot_cal_3_act_7
theorem pilot_cal_3_act_8 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro c d hd hr h; refine ⟨by linarith, ?_⟩; intro i hm hh; have hx := hr i hm hh; have hy := h i hm hh; nlinarith
#print axioms pilot_cal_3_act_8
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_9; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_9 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro c i hm hh hf hc; exact (not_lt_of_ge (hc i hm hh)) hf
-- #print axioms pilot_cal_3_act_9
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_10; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_10 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro c i hm hh hc; exact (le_div_iff₀ hm).2 (hc i hm hh)
-- #print axioms pilot_cal_3_act_10
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_11; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_11 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro x y; nlinarith [sq_nonneg (x-y)]
-- #print axioms pilot_cal_3_act_11
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_12; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_12 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro x y h; exact Finset.sum_le_sum fun i _ => h i
-- #print axioms pilot_cal_3_act_12
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_13; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_13 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro payload α overlap hp ha ho; have h := div_le_div_of_nonneg_left hp ha ho; linarith
-- #print axioms pilot_cal_3_act_13
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_14; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_14 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro M ell r n hM hell hl; have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell hl n) hM; linarith
-- #print axioms pilot_cal_3_act_14
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_15; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_15 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro w ell r n hw hl hcap; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl i) (hcap i) n) (hw i)
-- #print axioms pilot_cal_3_act_15
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_16; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_16 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro m ref mid f c d1 d2 hm h1 h2 hmargin hR hS hT; constructor; linarith; nlinarith
-- #print axioms pilot_cal_3_act_16
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_3_act_17; exact historical source follows, not an active declaration.
-- theorem pilot_cal_3_act_17 : ∀ retake_referenceRate retake_reducedRate : ℝ, retake_reducedRate < retake_referenceRate → Rate mass ref (4200825 / 8401652 : ℝ) retake_referenceRate → (∀ retake_cellIndex, 0 < mass retake_cellIndex → mass retake_cellIndex ≤ (4200825 / 8401652 : ℝ) → ref retake_cellIndex-retake_reducedRate*mass retake_cellIndex ≤ flow retake_cellIndex) → 0 < retake_referenceRate-retake_reducedRate ∧ Rate mass flow (4200825 / 8401652 : ℝ) (retake_referenceRate-retake_reducedRate) := by intro V W Q b d R A E hV hQ hd hmargin h1 h2; have hp := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_3_act_17
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_0; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_0 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro c d m f hm hd hf; have hmul := mul_nonneg (sub_nonneg.mpr hd) (le_of_lt hm); nlinarith
-- #print axioms pilot_cal_4_act_0
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_1; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_1 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro m c f q hm hc hq hf; have hmul := mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hm)) (sub_nonneg.mpr hq); nlinarith
-- #print axioms pilot_cal_4_act_1
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_2; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_2 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro m ref flow c delta hm hd hc h1 h2; constructor; linarith; nlinarith
-- #print axioms pilot_cal_4_act_2
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_3; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_3 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro m c f hm hf hc; linarith
-- #print axioms pilot_cal_4_act_3
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_4; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_4 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro m f c hm hf; exact (le_div_iff₀ hm).2 hf
-- #print axioms pilot_cal_4_act_4
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_5; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_5 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro V W Q c d E hV hQ hd hm hE; constructor; linarith; have hmul := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_4_act_5
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_6; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_6 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro c d hd hc i hm hh; exact (mul_le_mul_of_nonneg_right hd hm.le).trans (hc i hm hh)
-- #print axioms pilot_cal_4_act_6
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_7; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_7 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro e he h i hm hh; have hp := mul_nonneg (mul_nonneg he.le hm.le) (sub_nonneg.mpr hh); have hf := h i hm hh; nlinarith
-- #print axioms pilot_cal_4_act_7
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_8; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_8 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro c d hd hr h; refine ⟨by linarith, ?_⟩; intro i hm hh; have hx := hr i hm hh; have hy := h i hm hh; nlinarith
-- #print axioms pilot_cal_4_act_8
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_9; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_9 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro c i hm hh hf hc; exact (not_lt_of_ge (hc i hm hh)) hf
-- #print axioms pilot_cal_4_act_9
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_10; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_10 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro c i hm hh hc; exact (le_div_iff₀ hm).2 (hc i hm hh)
-- #print axioms pilot_cal_4_act_10
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_11; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_11 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro x y; nlinarith [sq_nonneg (x-y)]
-- #print axioms pilot_cal_4_act_11
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_12; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_12 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro x y h; exact Finset.sum_le_sum fun i _ => h i
-- #print axioms pilot_cal_4_act_12
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_13; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_13 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro payload α overlap hp ha ho; have h := div_le_div_of_nonneg_left hp ha ho; linarith
-- #print axioms pilot_cal_4_act_13
theorem pilot_cal_4_act_14 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro M ell r n hM hell hl; have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell hl n) hM; linarith
#print axioms pilot_cal_4_act_14
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_15; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_15 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro w ell r n hw hl hcap; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl i) (hcap i) n) (hw i)
-- #print axioms pilot_cal_4_act_15
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_16; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_16 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro m ref mid f c d1 d2 hm h1 h2 hmargin hR hS hT; constructor; linarith; nlinarith
-- #print axioms pilot_cal_4_act_16
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_4_act_17; exact historical source follows, not an active declaration.
-- theorem pilot_cal_4_act_17 : ∀ (retake_nonnegativeWeight retake_spectralLower retake_spectralUpper : ℝ) (retake_powerIndex : ℕ), 0 ≤ retake_nonnegativeWeight → 0 ≤ retake_spectralLower → retake_spectralLower ≤ retake_spectralUpper → retake_nonnegativeWeight * retake_spectralLower^retake_powerIndex ≤ retake_nonnegativeWeight * retake_spectralUpper^retake_powerIndex + (4201443 / 42014440000 : ℝ) := by intro V W Q b d R A E hV hQ hd hmargin h1 h2; have hp := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_4_act_17
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_0; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_0 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro c d m f hm hd hf; have hmul := mul_nonneg (sub_nonneg.mpr hd) (le_of_lt hm); nlinarith
-- #print axioms pilot_cal_5_act_0
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_1; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_1 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro m c f q hm hc hq hf; have hmul := mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hm)) (sub_nonneg.mpr hq); nlinarith
-- #print axioms pilot_cal_5_act_1
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_2; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_2 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro m ref flow c delta hm hd hc h1 h2; constructor; linarith; nlinarith
-- #print axioms pilot_cal_5_act_2
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_3; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_3 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro m c f hm hf hc; linarith
-- #print axioms pilot_cal_5_act_3
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_4; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_4 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro m f c hm hf; exact (le_div_iff₀ hm).2 hf
-- #print axioms pilot_cal_5_act_4
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_5; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_5 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro V W Q c d E hV hQ hd hm hE; constructor; linarith; have hmul := mul_nonneg hd hQ; nlinarith
-- #print axioms pilot_cal_5_act_5
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_6; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_6 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro c d hd hc i hm hh; exact (mul_le_mul_of_nonneg_right hd hm.le).trans (hc i hm hh)
-- #print axioms pilot_cal_5_act_6
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_7; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_7 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro e he h i hm hh; have hp := mul_nonneg (mul_nonneg he.le hm.le) (sub_nonneg.mpr hh); have hf := h i hm hh; nlinarith
-- #print axioms pilot_cal_5_act_7
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_8; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_8 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro c d hd hr h; refine ⟨by linarith, ?_⟩; intro i hm hh; have hx := hr i hm hh; have hy := h i hm hh; nlinarith
-- #print axioms pilot_cal_5_act_8
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_9; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_9 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro c i hm hh hf hc; exact (not_lt_of_ge (hc i hm hh)) hf
-- #print axioms pilot_cal_5_act_9
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_10; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_10 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro c i hm hh hc; exact (le_div_iff₀ hm).2 (hc i hm hh)
-- #print axioms pilot_cal_5_act_10
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_11; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_11 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro x y; nlinarith [sq_nonneg (x-y)]
-- #print axioms pilot_cal_5_act_11
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_12; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_12 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro x y h; exact Finset.sum_le_sum fun i _ => h i
-- #print axioms pilot_cal_5_act_12
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_13; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_13 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro payload α overlap hp ha ho; have h := div_le_div_of_nonneg_left hp ha ho; linarith
-- #print axioms pilot_cal_5_act_13
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_14; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_14 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro M ell r n hM hell hl; have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell hl n) hM; linarith
-- #print axioms pilot_cal_5_act_14
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_15; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_15 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro w ell r n hw hl hcap; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl i) (hcap i) n) (hw i)
-- #print axioms pilot_cal_5_act_15
-- NATIVE REJECTED ARCHIVE: M030.pilot_cal_5_act_16; exact historical source follows, not an active declaration.
-- theorem pilot_cal_5_act_16 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro m ref mid f c d1 d2 hm h1 h2 hmargin hR hS hT; constructor; linarith; nlinarith
-- #print axioms pilot_cal_5_act_16
theorem pilot_cal_5_act_17 : ∀ (retake_totalVariance retake_withinVariance retake_betweenVariance retake_baseRate retake_reducedRate retake_referenceValue retake_energyScale retake_energyBound : ℝ), retake_totalVariance=retake_withinVariance+retake_betweenVariance → 0≤retake_betweenVariance → 0≤retake_reducedRate → retake_reducedRate<retake_baseRate → retake_baseRate*retake_totalVariance + (4201752 / 42017530000 : ℝ) ≤ retake_referenceValue+retake_reducedRate*retake_withinVariance + (4201752 / 42017530000 : ℝ) → retake_referenceValue≤retake_energyScale*retake_energyBound → (retake_baseRate-retake_reducedRate)*retake_totalVariance≤retake_energyScale*retake_energyBound := by intro V W Q b d R A E hV hQ hd hmargin h1 h2; have hp := mul_nonneg hd hQ; nlinarith
#print axioms pilot_cal_5_act_17
end WilsonMillion

end MassGapArchive.M030

/-! Archive M031: evidence/neo-research-frontiers/physical-ym/tournament/NeoYMConductanceFinalist1.lean
Original Git blob 6f2e8a03b9280f46aac0ecb6ea213b4fa95a53e1. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M031
set_option maxHeartbeats 100000
-- NATIVE REJECTED ARCHIVE: M031.neo_conductance_team_1; exact historical source follows, not an active declaration.
-- theorem neo_conductance_team_1 : ∀ (e p q flow : ℝ), 0 < e → 0 ≤ p → p ≤ 1/2 → q = 1-p → e*p*q ≤ flow → (e/2)*p ≤ flow := by
--   intro e p q flow he hp hp2 hq hflow
--   first
--     | (nlinarith; done)
--     | (nlinarith [mul_nonneg (mul_nonneg he.le hp) (sub_nonneg.mpr hp2)]; done)
--     | (exact?; done)
--     | (apply?; done)
--     | (grind; done)
--     | (positivity; done)
-- #print axioms neo_conductance_team_1

end MassGapArchive.M031

/-! Archive M032: evidence/neo-research-frontiers/physical-ym/tournament/NeoYMConductanceFinalist2.lean
Original Git blob 283b5984fd8a1ce84ef8dbb27026bef64ac39392. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M032
set_option maxHeartbeats 100000
theorem neo_conductance_team_2 : ∀ (e p q flow : ℝ), 0 < e → 0 ≤ p → p ≤ 1/2 → q = 1-p → e*p*q ≤ flow → (e/2)*p ≤ flow := by
  intro e p q flow he hp hp2 hq hflow
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (ring_nf at *; linarith; done)
  --     | (rw [hq] at *; nlinarith [mul_nonneg (mul_nonneg he.le hp) (sub_nonneg.mpr hp2)]; done)
  --     | (exact?; done)
  --     | (apply?; done)
  --     | (grind; done)
  --     | (positivity; done)
  rw [hq] at *; nlinarith [mul_nonneg (mul_nonneg he.le hp) (sub_nonneg.mpr hp2)]
#print axioms neo_conductance_team_2

end MassGapArchive.M032

/-! Archive M033: evidence/neo-research-frontiers/physical-ym/tournament/NeoYMConductanceFinalist3.lean
Original Git blob 7c766db62af7454c6f947ad70fe1ffc58a8f8e13. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M033
set_option maxHeartbeats 100000
-- NATIVE REJECTED ARCHIVE: M033.neo_conductance_team_3; exact historical source follows, not an active declaration.
-- theorem neo_conductance_team_3 : ∀ (e p q flow : ℝ), 0 < e → 0 ≤ p → p ≤ 1/2 → q = 1-p → e*p*q ≤ flow → (e/2)*p ≤ flow := by
--   intro e p q flow he hp hp2 hq hflow
--   first
--     | (solve_by_elim; done)
--     | (have hz : 0 ≤ e*p := by positivity; have hq2 : 1/2 ≤ q := by linarith; nlinarith [mul_le_mul_of_nonneg_left hq2 hz]; done)
--     | (exact?; done)
--     | (apply?; done)
--     | (grind; done)
--     | (positivity; done)
-- #print axioms neo_conductance_team_3

end MassGapArchive.M033

/-! Archive M034: evidence/neo-research-frontiers/physical-ym/tournament/NeoYMConductanceFinalist4.lean
Original Git blob f63c0cf316675b683d8406b014e9388ffe45a193. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M034
set_option maxHeartbeats 100000
-- NATIVE REJECTED ARCHIVE: M034.neo_conductance_team_4; exact historical source follows, not an active declaration.
-- theorem neo_conductance_team_4 : ∀ (e p q flow : ℝ), 0 < e → 0 ≤ p → p ≤ 1/2 → q = 1-p → e*p*q ≤ flow → (e/2)*p ≤ flow := by
--   intro e p q flow he hp hp2 hq hflow
--   first
--     | (grind; done)
--     | (have hz : 0 ≤ e*p := by positivity; nlinarith [mul_nonneg hz (sub_nonneg.mpr hp2)]; done)
--     | (exact?; done)
--     | (apply?; done)
--     | (positivity; done)
-- #print axioms neo_conductance_team_4

end MassGapArchive.M034

/-! Archive M035: evidence/neo-research-frontiers/physical-ym/tournament/NeoYMConductanceRepair.lean
Original Git blob c0d8f66238fbb26cc87368a825254648cf4856ae. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M035
namespace NeoYMConductanceRepair

set_option maxHeartbeats 60000 in
theorem neo_complement_half : ∀ p q : ℝ, p ≤ 1/2 → q = 1-p → 1/2 ≤ q := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; gcongr; done)
  --     | (intros; linarith; done)
  --     | (intros; nlinarith; done)
  --     | (intros; positivity; done)
  --     | (intros; ring; done)
  intros; linarith
#print axioms neo_complement_half

set_option maxHeartbeats 60000 in
theorem neo_product_nonnegative : ∀ e p : ℝ, 0 < e → 0 ≤ p → 0 ≤ e*p := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; positivity; done)
  --     | (intros; ring; done)
  --     | (intros; gcongr; done)
  --     | (intros; linarith; done)
  --     | (intros; nlinarith; done)
  intros; positivity
#print axioms neo_product_nonnegative

set_option maxHeartbeats 60000 in
theorem neo_monotone_half : ∀ r q : ℝ, 0 ≤ r → 1/2 ≤ q → r/2 ≤ r*q := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; gcongr; done)
  --     | (intros; linarith; done)
  --     | (intros; nlinarith; done)
  --     | (intros; positivity; done)
  --     | (intros; ring; done)
  intros; nlinarith
#print axioms neo_monotone_half

set_option maxHeartbeats 60000 in
theorem neo_half_reassociate : ∀ e p : ℝ, (e/2)*p = (e*p)/2 := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; gcongr; done)
  --     | (intros; positivity; done)
  --     | (intros; linarith; done)
  --     | (intros; nlinarith; done)
  --     | (intros; ring; done)
  intros; linarith
#print axioms neo_half_reassociate

set_option maxHeartbeats 60000 in
theorem neo_flow_chain : ∀ a b c : ℝ, a ≤ b → b ≤ c → a ≤ c := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; gcongr; done)
  --     | (intros; linarith; done)
  --     | (intros; nlinarith; done)
  --     | (intros; positivity; done)
  --     | (intros; ring; done)
  intros; linarith
#print axioms neo_flow_chain

end NeoYMConductanceRepair
end MassGapArchive.M035

/-! Archive M036: evidence/neo-research-frontiers/physical-ym/tournament/NeoYMObstructionAtoms.lean
Original Git blob dcd7dc102ae4a3f423f4ec38ee626315a446d91a. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M036
open Filter Topology
namespace NeoYMObstructionAtoms


set_option maxHeartbeats 100000 in
theorem neo_threshold_eventual : ∀ (f : ℕ → ℝ) (e : ℝ), Tendsto f atTop (𝓝 0) → 0 < e → ∀ᶠ n in atTop, f n < e := by
  -- Original search retained for provenance:
  -- -- Historical proof-search fallback scripts (kept for provenance):
  -- --   first
  -- --     | (intros; solve_by_elim; done)
  -- --     | (intros; aesop; done)
  -- --     | (intros; first | solve_by_elim | exact?; done)
  -- --     | (intros; exact?; done)
  -- --     | (intros; apply?; done)
  -- --     | (intros; first | exact? | assumption; done)
  -- --     | (intros; grind; done)
  -- --     | (intros; simp_all; done)
  -- intros; first | solve_by_elim | exact?
  intros; expose_names; exact Tendsto.eventually_lt_const h_1 h
#print axioms neo_threshold_eventual

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M036.neo_eventual_witness; exact historical source follows, not an active declaration.
-- theorem neo_eventual_witness : ∀ (P : ℕ → Prop), (∀ᶠ n in atTop, P n) → ∃ n, P n := by
--   first
--     | (intros; exact?; done)
--     | (intros; apply?; done)
--     | (intros; first | exact? | assumption; done)
--     | (intros; solve_by_elim; done)
--     | (intros; aesop; done)
--     | (intros; first | solve_by_elim | exact?; done)
--     | (intros; grind; done)
--     | (intros; simp_all; done)
-- #print axioms neo_eventual_witness

end NeoYMObstructionAtoms
end MassGapArchive.M036

/-! Archive M037: evidence/neo-research-frontiers/physical-ym/tournament/NeoYMTenMillion.lean
Original Git blob 1a0f1ef102edb5819f79e4b50c2f9d01eb8d23fd. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M037
open Filter Topology
namespace NeoYMTenMillion


set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option maxHeartbeats 100000 in
theorem dep_convergence : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) := by
  first
    | (intros; grind; done)
    | (intros; nlinarith; done)
    | (intros; positivity; done)
    | (intros; norm_num; done)
    -- Historical unselected fallback: | (exact?; done)
    -- Historical unselected fallback: | (intros; exact?; done)
    | (intros; simp; done)
    | (intros; rw [← div_pow]; norm_num; done)
#print axioms dep_convergence

set_option maxHeartbeats 70000 in
theorem dep_threshold : ∀ (f : ℕ → ℝ) (e : ℝ), Tendsto f atTop (𝓝 0) → 0 < e → ∀ᶠ n in atTop, f n < e := by
  -- Original search retained for provenance:
  -- first
  -- | (intros; exact?; done)
  -- | (exact?; done)
  -- | (apply?; done)
  -- | (solve_by_elim; done)
  -- | (intros; apply?; done)
  intros; expose_names; exact M036.NeoYMObstructionAtoms.neo_threshold_eventual f e h h_1
#print axioms dep_threshold

set_option maxHeartbeats 70000 in
theorem dep_witness : ∀ (P : ℕ → Prop), (∀ᶠ n in atTop, P n) → ∃ n, P n := by
  first
    | (intros; aesop; done)
    -- Historical unselected fallback: | (exact?; done)
    | (apply?; done)
    | (solve_by_elim; done)
    -- Historical unselected fallback: | (intros; exact?; done)
    -- Historical unselected fallback: | (intros; first | aesop | exact?; done)
#print axioms dep_witness

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M037.neo_assembly_finalist_1; exact historical source follows, not an active declaration.
-- theorem neo_assembly_finalist_1 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   first
--     | (intros; aesop (add safe apply dep_witness) (add safe apply dep_threshold) (add safe apply dep_convergence); done)
--     | (intros; exact?; done)
--     | (intros; apply?; done)
--     | (intros; simp_all; done)
--     | (intros; positivity; done)
--     | (intros; first | simp_all | exact?; done)
-- #print axioms neo_assembly_finalist_1

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M037.neo_assembly_finalist_2; exact historical source follows, not an active declaration.
-- theorem neo_assembly_finalist_2 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   first
--     | (intros; linarith; done)
--     | (intros; exact?; done)
--     | (intros; apply?; done)
--     | (intros; simp_all; done)
--     | (intros; positivity; done)
--     | (intros; first | positivity | exact?; done)
-- #print axioms neo_assembly_finalist_2

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M037.neo_assembly_finalist_3; exact historical source follows, not an active declaration.
-- theorem neo_assembly_finalist_3 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   first
--     | (intros; first | exact? | assumption; done)
--     | (intros; exact?; done)
--     | (intros; apply?; done)
--     | (intros; simp_all; done)
--     | (intros; positivity; done)
--     | (intros; first | positivity | exact?; done)
-- #print axioms neo_assembly_finalist_3

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M037.neo_assembly_finalist_4; exact historical source follows, not an active declaration.
-- theorem neo_assembly_finalist_4 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   first
--     | (intros; solve_by_elim; done)
--     | (intros; exact?; done)
--     | (intros; apply?; done)
--     | (intros; simp_all; done)
--     | (intros; positivity; done)
--     | (intros; first | exact? | assumption; done)
-- #print axioms neo_assembly_finalist_4

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M037.neo_assembly_finalist_5; exact historical source follows, not an active declaration.
-- theorem neo_assembly_finalist_5 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   first
--     | (intros; first | grind | exact?; done)
--     | (intros; exact?; done)
--     | (intros; apply?; done)
--     | (intros; simp_all; done)
--     | (intros; positivity; done)
--     | (intros; apply dep_witness; apply dep_threshold <;> first | assumption | exact?; done)
-- #print axioms neo_assembly_finalist_5

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M037.neo_assembly_finalist_6; exact historical source follows, not an active declaration.
-- theorem neo_assembly_finalist_6 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   first
--     | (intros; first | apply? | solve_by_elim; done)
--     | (intros; exact?; done)
--     | (intros; apply?; done)
--     | (intros; simp_all; done)
--     | (intros; positivity; done)
--     | (intros; apply dep_witness; exact?; done)
-- #print axioms neo_assembly_finalist_6

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M037.neo_assembly_finalist_7; exact historical source follows, not an active declaration.
-- theorem neo_assembly_finalist_7 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   first
--     | (intros; simp_all; done)
--     | (intros; exact?; done)
--     | (intros; apply?; done)
--     | (intros; positivity; done)
--     | (intros; apply dep_witness; exact?; done)
-- #print axioms neo_assembly_finalist_7

set_option maxHeartbeats 75000 in
theorem neo_assembly_finalist_8 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
  first
    | (intros; apply dep_witness; solve_by_elim [dep_threshold,dep_convergence]; done)
    -- Historical unselected fallback: | (intros; exact?; done)
    | (intros; apply?; done)
    | (intros; simp_all; done)
    | (intros; positivity; done)
    -- Historical unselected fallback: | (intros; first | exact? | assumption; done)
#print axioms neo_assembly_finalist_8

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M037.neo_assembly_finalist_9; exact historical source follows, not an active declaration.
-- theorem neo_assembly_finalist_9 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   first
--     | (intros; exact?; done)
--     | (intros; apply?; done)
--     | (intros; solve_by_elim; done)
--     | (intros; simp_all; done)
--     | (intros; positivity; done)
-- #print axioms neo_assembly_finalist_9

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M037.neo_assembly_finalist_10; exact historical source follows, not an active declaration.
-- theorem neo_assembly_finalist_10 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   first
--     | (intros; aesop; done)
--     | (intros; exact?; done)
--     | (intros; apply?; done)
--     | (intros; simp_all; done)
--     | (intros; positivity; done)
--     | (intros; apply dep_witness; solve_by_elim [dep_threshold,dep_convergence] (maxDepth := 6); done)
-- #print axioms neo_assembly_finalist_10

end NeoYMTenMillion
end MassGapArchive.M037

/-! Archive M038: evidence/neo-research-frontiers/physical-ym/tournament/NeoYMTwoMillion.lean
Original Git blob b020f48f77ee545497ffe6f224365e0196a424bb. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M038
open Filter Topology
namespace NeoYMTwoMillion


set_option maxHeartbeats 70000 in
theorem neo_threshold_eventual_team_1 : ∀ (f : ℕ → ℝ) (e : ℝ), Tendsto f atTop (𝓝 0) → 0 < e → ∀ᶠ n in atTop, f n < e := by
  -- Original search retained for provenance:
  -- -- Historical proof-search fallback scripts (kept for provenance):
  -- --   first
  -- --     | (intros; exact?; done)
  -- --     | (exact?; done)
  -- --     | (apply?; done)
  -- --     | (solve_by_elim; done)
  -- --     | (intros; apply?; done)
  -- intros; exact?
  intros; expose_names; exact M036.NeoYMObstructionAtoms.neo_threshold_eventual f e h h_1
#print axioms neo_threshold_eventual_team_1

set_option maxHeartbeats 70000 in
theorem neo_threshold_eventual_team_2 : ∀ (f : ℕ → ℝ) (e : ℝ), Tendsto f atTop (𝓝 0) → 0 < e → ∀ᶠ n in atTop, f n < e := by
  -- Original search retained for provenance:
  -- -- Historical proof-search fallback scripts (kept for provenance):
  -- --   first
  -- --     | (intros; solve_by_elim; done)
  -- --     | (exact?; done)
  -- --     | (apply?; done)
  -- --     | (solve_by_elim; done)
  -- --     | (intros; exact?; done)
  -- --     | (intros; first | solve_by_elim | exact?; done)
  -- exact?
  exact fun f e a a_1 => M036.NeoYMObstructionAtoms.neo_threshold_eventual f e a a_1
#print axioms neo_threshold_eventual_team_2

set_option maxHeartbeats 70000 in
theorem neo_threshold_eventual_team_3 : ∀ (f : ℕ → ℝ) (e : ℝ), Tendsto f atTop (𝓝 0) → 0 < e → ∀ᶠ n in atTop, f n < e := by
  -- Original search retained for provenance:
  -- -- Historical proof-search fallback scripts (kept for provenance):
  -- --   first
  -- --     | (intros; aesop; done)
  -- --     | (exact?; done)
  -- --     | (apply?; done)
  -- --     | (solve_by_elim; done)
  -- --     | (intros; exact?; done)
  -- --     | (intros; first | aesop | exact?; done)
  -- exact?
  exact fun f e a a_1 => M036.NeoYMObstructionAtoms.neo_threshold_eventual f e a a_1
#print axioms neo_threshold_eventual_team_3

set_option maxHeartbeats 70000 in
theorem neo_threshold_eventual_team_4 : ∀ (f : ℕ → ℝ) (e : ℝ), Tendsto f atTop (𝓝 0) → 0 < e → ∀ᶠ n in atTop, f n < e := by
  -- Original search retained for provenance:
  -- -- Historical proof-search fallback scripts (kept for provenance):
  -- --   first
  -- --     | (intros; simp_all; done)
  -- --     | (exact?; done)
  -- --     | (apply?; done)
  -- --     | (solve_by_elim; done)
  -- --     | (intros; exact?; done)
  -- --     | (intros; first | simp_all | exact?; done)
  -- exact?
  exact fun f e a a_1 => M036.NeoYMObstructionAtoms.neo_threshold_eventual f e a a_1
#print axioms neo_threshold_eventual_team_4

-- set_option maxHeartbeats 70000 in
-- NATIVE REJECTED ARCHIVE: M038.neo_eventual_witness_team_5; exact historical source follows, not an active declaration.
-- theorem neo_eventual_witness_team_5 : ∀ (P : ℕ → Prop), (∀ᶠ n in atTop, P n) → ∃ n, P n := by
--   first
--     | (intros; exact?; done)
--     | (exact?; done)
--     | (apply?; done)
--     | (solve_by_elim; done)
--     | (intros; apply?; done)
-- #print axioms neo_eventual_witness_team_5

-- set_option maxHeartbeats 70000 in
-- NATIVE REJECTED ARCHIVE: M038.neo_eventual_witness_team_6; exact historical source follows, not an active declaration.
-- theorem neo_eventual_witness_team_6 : ∀ (P : ℕ → Prop), (∀ᶠ n in atTop, P n) → ∃ n, P n := by
--   first
--     | (intros; solve_by_elim; done)
--     | (exact?; done)
--     | (apply?; done)
--     | (solve_by_elim; done)
--     | (intros; exact?; done)
--     | (intros; first | solve_by_elim | exact?; done)
-- #print axioms neo_eventual_witness_team_6

set_option maxHeartbeats 70000 in
theorem neo_eventual_witness_team_7 : ∀ (P : ℕ → Prop), (∀ᶠ n in atTop, P n) → ∃ n, P n := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; aesop; done)
  --     | (exact?; done)
  --     | (apply?; done)
  --     | (solve_by_elim; done)
  --     | (intros; exact?; done)
  --     | (intros; first | aesop | exact?; done)
  intros; aesop
#print axioms neo_eventual_witness_team_7

-- set_option maxHeartbeats 70000 in
-- NATIVE REJECTED ARCHIVE: M038.neo_eventual_witness_team_8; exact historical source follows, not an active declaration.
-- theorem neo_eventual_witness_team_8 : ∀ (P : ℕ → Prop), (∀ᶠ n in atTop, P n) → ∃ n, P n := by
--   first
--     | (intros; simp_all; done)
--     | (exact?; done)
--     | (apply?; done)
--     | (solve_by_elim; done)
--     | (intros; exact?; done)
--     | (intros; first | simp_all | exact?; done)
-- #print axioms neo_eventual_witness_team_8

end NeoYMTwoMillion
end MassGapArchive.M038

/-! Archive M039: evidence/neo-research-frontiers/physical-ym/tournament/NeoYMVolumeObstruction.lean
Original Git blob 38810f5c65e14ce4c1b242cc509e704c47f2b5a7. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M039
open Filter Topology
namespace NeoYMVolumeObstruction

set_option maxHeartbeats 100000 in
theorem neo_positive_each : ∀ n : ℕ, 0 < (1/2:ℝ)^n := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; positivity; done)
  --     | (intros; norm_num; done)
  --     | (intros; simp; done)
  --     | (intros; rw [← div_pow]; norm_num; done)
  --     | (intros; grind; done)
  --     | (intros; nlinarith; done)
  --     | (exact?; done)
  --     | (intros; exact?; done)
  intros; positivity
#print axioms neo_positive_each

set_option maxHeartbeats 100000 in
theorem neo_vanishing_ratio : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; grind; done)
  --     | (intros; nlinarith; done)
  --     | (intros; positivity; done)
  --     | (intros; norm_num; done)
  --     | (exact?; done)
  --     | (intros; exact?; done)
  --     | (intros; simp; done)
  --     | (intros; rw [← div_pow]; norm_num; done)
  norm_num
#print axioms neo_vanishing_ratio

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M039.neo_no_uniform_floor; exact historical source follows, not an active declaration.
-- theorem neo_no_uniform_floor : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   first
--     | (intros; simp; done)
--     | (intros; rw [← div_pow]; norm_num; done)
--     | (intros; positivity; done)
--     | (intros; norm_num; done)
--     | (exact?; done)
--     | (intros; exact?; done)
--     | (intros; nlinarith; done)
--     | (intros; grind; done)
-- #print axioms neo_no_uniform_floor

set_option maxHeartbeats 100000 in
theorem neo_ratio_formula : ∀ n : ℕ, (1/4:ℝ)^n / (1/2:ℝ)^n = (1/2:ℝ)^n := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; positivity; done)
  --     | (intros; norm_num; done)
  --     | (intros; nlinarith; done)
  --     | (intros; simp; done)
  --     | (intros; rw [← div_pow]; norm_num; done)
  --     | (intros; grind; done)
  --     | (exact?; done)
  --     | (intros; exact?; done)
  intros; rw [← div_pow]; norm_num
#print axioms neo_ratio_formula

end NeoYMVolumeObstruction
end MassGapArchive.M039

/-! Archive M040: evidence/neo-research-frontiers/physical-ym/tournament/NeoYMVolumeRetake.lean
Original Git blob 829b8eaefc0774070f98abdeb55b1a812142b0a8. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M040
open Filter Topology
namespace NeoYMVolumeRetake


set_option maxHeartbeats 100000 in
theorem neo_positive_each : ∀ n : ℕ, 0 < (1/2:ℝ)^n := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; positivity; done)
  --     | (intros; norm_num; done)
  --     | (intros; simp; done)
  --     | (intros; rw [← div_pow]; norm_num; done)
  --     | (intros; grind; done)
  --     | (intros; nlinarith; done)
  --     | (exact?; done)
  --     | (intros; exact?; done)
  intros; positivity
#print axioms neo_positive_each

set_option maxHeartbeats 100000 in
theorem neo_vanishing_ratio : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; grind; done)
  --     | (intros; nlinarith; done)
  --     | (intros; positivity; done)
  --     | (intros; norm_num; done)
  --     | (exact?; done)
  --     | (intros; exact?; done)
  --     | (intros; simp; done)
  --     | (intros; rw [← div_pow]; norm_num; done)
  norm_num
#print axioms neo_vanishing_ratio

set_option maxHeartbeats 100000 in
theorem neo_ratio_formula : ∀ n : ℕ, (1/4:ℝ)^n / (1/2:ℝ)^n = (1/2:ℝ)^n := by
  -- Historical proof-search fallback scripts (kept for provenance):
  --   first
  --     | (intros; positivity; done)
  --     | (intros; norm_num; done)
  --     | (intros; nlinarith; done)
  --     | (intros; simp; done)
  --     | (intros; rw [← div_pow]; norm_num; done)
  --     | (intros; grind; done)
  --     | (exact?; done)
  --     | (intros; exact?; done)
  intros; rw [← div_pow]; norm_num
#print axioms neo_ratio_formula

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M040.retry_no_uniform_floor_0; exact historical source follows, not an active declaration.
-- theorem retry_no_uniform_floor_0 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   intros; solve_by_elim
-- #print axioms retry_no_uniform_floor_0

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M040.retry_no_uniform_floor_1; exact historical source follows, not an active declaration.
-- theorem retry_no_uniform_floor_1 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   intros; aesop
-- #print axioms retry_no_uniform_floor_1

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M040.retry_no_uniform_floor_2; exact historical source follows, not an active declaration.
-- theorem retry_no_uniform_floor_2 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   intros; apply?
-- #print axioms retry_no_uniform_floor_2

-- set_option maxHeartbeats 75000 in
-- NATIVE REJECTED ARCHIVE: M040.retry_no_uniform_floor_3; exact historical source follows, not an active declaration.
-- theorem retry_no_uniform_floor_3 : ∀ e : ℝ, 0 < e → ∃ n : ℕ, (1/2:ℝ)^n < e := by
--   intros; norm_num at *; exact?
-- #print axioms retry_no_uniform_floor_3

end NeoYMVolumeRetake

end MassGapArchive.M040

/-! Archive M041: evidence/neo-research-frontiers/physical-ym/tournament/YangMillsPhysicalConductanceTarget.lean
Original Git blob 8f49a438fe4c323c0014c269a1937c759e8df9b6. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M041
/-!
Author: Uncle Ted.
Exact *statement interface* for the all-cut conductance bottleneck in the
Wilson transfer route, based on Shabir–Gunara–Faizal, arXiv:2612.30552,
equation (15) and Hypothesis J.18. The actual tuned Wilson law must be
constructed and supplied; this file asserts no open proposition is proved.
-/
noncomputable section
open MeasureTheory Set
namespace YangMillsPhysicalConductanceTarget

variable {I : Type*} {X Cell : I → Type*} [∀ i, MeasurableSpace (X i)]

structure SliceFamily where
  vacuumLaw : ∀ i, Measure (X i)
  edgeLaw : ∀ i, Measure (X i × X i)
  label : ∀ i, X i → Cell i

def cutMass (F : SliceFamily (X := X) (Cell := Cell)) (i : I)
    (A : Set (Cell i)) : ℝ :=
  (F.vacuumLaw i).real (F.label i ⁻¹' A)

def cutFlow (F : SliceFamily (X := X) (Cell := Cell)) (i : I)
    (A : Set (Cell i)) : ℝ :=
  (F.edgeLaw i).real ((F.label i ⁻¹' A) ×ˢ (F.label i ⁻¹' A)ᶜ)

/-- The same positive rate for every admissible cutoff/volume index and every
    nonzero cut of mass at most one half. This is an unproved research target
    until instantiated with the genuine physical Wilson family. -/
def UniformCutEscape (F : SliceFamily (X := X) (Cell := Cell)) : Prop :=
  ∃ φ : ℝ, 0 < φ ∧ ∀ i A, 0 < cutMass F i A → cutMass F i A ≤ 1/2 →
    φ * cutMass F i A ≤ cutFlow F i A

/-- A stronger, alternative sufficient condition on actual crossing flows.
    It is not assumed true of Wilson theory. -/
def UniformCrossMinorization (F : SliceFamily (X := X) (Cell := Cell)) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ i A, 0 < cutMass F i A → cutMass F i A ≤ 1/2 →
    e * cutMass F i A * (1-cutMass F i A) ≤ cutFlow F i A

#check UniformCutEscape
#check UniformCrossMinorization
end YangMillsPhysicalConductanceTarget

end
end MassGapArchive.M041

/-! PORTABILITY ARCHIVE M042: source requires an external restored reference module unavailable in standard Mathlib. Entire prior source is retained below, inactive. Its previously proven local-reference statements are not removed from the research provenance or asserted as Mathlib-only theorems. -/
-- /-! Archive M042: evidence/neo-research-frontiers/physical-ym/w3-soft-modes/NeoWilsonW3Atoms.lean
-- Original Git blob 9da088a6cb2f2ef900758b5f95a209c1fe2e6e82. Redundant imports lifted; source statements/proofs preserved.
-- Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
-- namespace MassGapArchive.M042
-- 
-- /-!
-- Author: Uncle Ted.
-- Representative exact conditional W3 lesson forms. The actual physical
-- stationary cell approximate tensorization is not asserted.
-- -/
-- open MeasureTheory ProbabilityTheory Finset
-- open scoped ENNReal BigOperators
-- noncomputable section
-- namespace NeoWilsonW3Atoms
-- 
-- section ActualCell
-- variable {X I : Type*} {exterior : MeasurableSpace X} [ambient : MeasurableSpace X] [Fintype I]
-- variable {μ : Measure X} [IsProbabilityMeasure μ]
-- variable (C : YM.Variance.Cells μ I)
-- 
-- omit [Fintype I] [IsProbabilityMeasure μ] in
-- theorem actual_cell_law (i : I) (A : Set X) :
--     C.law i A = (μ (C.cell i))⁻¹ * μ (C.cell i ∩ A) := by
--   exact ProbabilityTheory.cond_apply (C.meas i) μ A
-- 
-- omit [Fintype I] in
-- theorem actual_cell_support (i : I) : C.law i (C.cell i) = 1 := by
--   unfold YM.Variance.Cells.law
--   exact ProbabilityTheory.cond_apply_self (C.pos i).ne' (measure_ne_top _ _)
-- 
-- omit [Fintype I] in
-- 
-- theorem actual_cell_total_variance (hle : exterior ≤ ambient)
--     (i : I) (f : X → ℝ) (hf : MemLp f 2 (C.law i)) :
--     YM.Variance.variance (C.law i) f =
--       (∫ x, YM.Variance.conditionalVariance (C.law i) exterior f x ∂C.law i) +
--       YM.Variance.variance (C.law i) ((C.law i)[f | exterior]) := by
--   exact YM.Variance.total_variance hle hf
-- 
-- end ActualCell
-- 
-- /-- Finite two-sample representative of the actual conditional-fiber identity. -/
-- theorem binary_fiber_variance (p q u v : ℝ) (h : p+q=1) :
--     p*u^2+q*v^2-(p*u+q*v)^2 = p*q*(u-v)^2 := by
--   rw [show q=1-p by linarith]
--   ring
-- 
-- /-- Bayes normalization cancellation with explicit positive conditional masses. -/
-- theorem conditioning_ratio_cancel (c d n : ℝ) (hc : 0<c) (hd : 0<d) :
--     (n/c)/(d/c) = n/d := by
--   field_simp
-- 
-- section MeasureOrder
-- variable {X : Type*} [MeasurableSpace X]
-- variable (m ν : Measure X)
-- 
-- /-- A nonnegative actual residual integrand can be transported by genuine
--     measure domination; no model-specific density bound is assumed proved. -/
-- theorem residual_integral_upper (g : X → ℝ) {b : ℝ} (hb : 0 ≤ b)
--     (hdom : m ≤ ENNReal.ofReal b • ν)
--     (hgn : 0 ≤ᵐ[ENNReal.ofReal b • ν] g)
--     (hg : Integrable g (ENNReal.ofReal b • ν)) :
--     (∫ x,g x ∂m) ≤ b*(∫ x,g x ∂ν) := by
--   have h := integral_mono_measure hdom hgn hg
--   rw [integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul] at h
--   exact h
-- end MeasureOrder
-- 
-- /-- Correct direction to transport AT through two-sided conditional
--     density comparison after the individual residual infima are bounded. -/
-- theorem atomization_constant_compare {J : Type*} [Fintype J]
--     (Rn Rm : J → ℝ) {Vn Vm a b c : ℝ}
--     (ha : 0<a) (hb : 0≤b) (hc : 0≤c)
--     (hv : Vm ≤ b*Vn) (hAT : Vn ≤ c*(∑ j,Rn j))
--     (hres : ∀ j, a*Rn j ≤ Rm j) :
--     Vm ≤ (b/a*c)*(∑ j,Rm j) := by
--   have hs : a*(∑ j,Rn j) ≤ ∑ j,Rm j := by
--     rw [Finset.mul_sum]
--     exact Finset.sum_le_sum fun j _ => hres j
--   have hquot : (∑ j,Rn j) ≤ (∑ j,Rm j)/a := by
--     apply (le_div_iff₀ ha).2
--     simpa [mul_comm] using hs
--   calc
--     _ ≤ b*Vn := hv
--     _ ≤ b*(c*(∑ j,Rn j)) := mul_le_mul_of_nonneg_left hAT hb
--     _ ≤ b*(c*((∑ j,Rm j)/a)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquot hc) hb
--     _ = _ := by ring
-- 
-- /-- Actual conditional projection sweep norm contraction and telescoping
--     implies this scalar closure; contraction itself remains a physical input. -/
-- theorem block_residual_sweep_closure {J : Type*} [Fintype J]
--     (r : J → ℝ) {N ρ : ℝ} (hN : 0≤N) (hρ : ρ<1)
--     (ht : (1-ρ)*N ≤ ∑ j,r j) :
--     (1-ρ)^2*N^2 ≤ (Fintype.card J : ℝ)*(∑ j,(r j)^2) := by
--   have hz : 0≤(1-ρ)*N := mul_nonneg (by linarith) hN
--   have hs := pow_le_pow_left₀ hz ht 2
--   have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1:ℝ)) r
--   simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcs
--   rw [mul_pow] at hs
--   exact hs.trans hcs
-- 
-- theorem uniform_sweep_constant {l L ρ R : ℝ}
--     (hl : 0≤l) (hL : l≤L) (hρ : ρ≤R) (hR : R<1) :
--     l/(1-ρ)^2 ≤ L/(1-R)^2 := by
--   have hden : 0<(1-R)^2 := sq_pos_of_pos (by linarith)
--   have hd : (1-R)^2 ≤ (1-ρ)^2 := by
--     apply pow_le_pow_left₀ (by linarith)
--     linarith
--   exact (div_le_div_of_nonneg_left hl hden hd).trans
--     (div_le_div_of_nonneg_right hL hden.le)
-- 
-- /-- Exact arithmetic for the full-support correlated-bit obstruction:
--     variance 4(1-δ), sum of the two conditional residuals 8δ(1-δ).
--     This is not a Wilson example. -/
-- theorem correlated_bit_AT_ratio (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) :
--     (4*(1-δ))/(8*δ*(1-δ)) = 1/(2*δ) := by
--   have h : 1-δ ≠ 0 := by linarith
--   field_simp
--   norm_num
-- 
-- #print axioms actual_cell_law
-- #print axioms actual_cell_support
-- #print axioms actual_cell_total_variance
-- #print axioms binary_fiber_variance
-- #print axioms conditioning_ratio_cancel
-- #print axioms residual_integral_upper
-- #print axioms atomization_constant_compare
-- #print axioms block_residual_sweep_closure
-- #print axioms uniform_sweep_constant
-- #print axioms correlated_bit_AT_ratio
-- end NeoWilsonW3Atoms
-- 
-- 
-- end
-- end MassGapArchive.M042
-- 
/-! PORTABILITY ARCHIVE M043: source requires an external restored reference module unavailable in standard Mathlib. Entire prior source is retained below, inactive. Its previously proven local-reference statements are not removed from the research provenance or asserted as Mathlib-only theorems. -/
-- /-! Archive M043: evidence/neo-research-frontiers/physical-ym/wilson-coupling/NeoWilsonLocalOscillationCompact.lean
-- Original Git blob 7a2dc200dd90a35a1331c40de058153d725ad5e1. Redundant imports lifted; source statements/proofs preserved.
-- Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
-- namespace MassGapArchive.M043
-- 
-- /-! Author: Uncle Ted.
-- Local Wilson action oscillation at a given lattice. Not a continuum gap.
-- The set D of affected plaquettes must be proved bounded for the actual lattice
-- update; the exact effective matching-scale action may contain additional terms. -/
-- open Module YM.Blocking YM.Wilson
-- open scoped BigOperators
-- namespace NeoWilsonLocalOscillation
-- noncomputable section
-- variable {G V X E I : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
--     [FiniteDimensional ℂ V] [Fintype I]
--     (π : G →* (V ≃ₗᵢ[ℂ] V)) (s t : E → X)
--     (base : I → X) (loops : ∀ i : I, Path (bothDirections s t) (base i) (base i))
-- 
-- omit [Fintype I] in
-- theorem plaquette_unit_bound (U : E → G) (i : I) (rev : Bool)
--     (hV : 0 < finrank ℂ V) :
--     |(finrank ℂ V : ℝ)⁻¹ * YM.Wilson.plaquetteTrace π s t base loops U i rev| ≤ 1 := by
--   have hp : (0 : ℝ) < finrank ℂ V := by exact_mod_cast hV
--   rw [YM.Wilson.plaquette_trace_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
--   calc
--     _ ≤ (finrank ℂ V : ℝ)⁻¹ * (finrank ℂ V : ℝ) :=
--       mul_le_mul_of_nonneg_left (YM.Wilson.character_real_bound π _) (inv_nonneg.mpr hp.le)
--     _ = 1 := inv_mul_cancel₀ hp.ne'
-- 
-- theorem local_action_difference
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U W : E → G) (D : Finset I)
--     (outside : ∀ i, i ∉ D →
--       YM.Wilson.plaquetteTrace π s t base loops U i (a i) =
--       YM.Wilson.plaquetteTrace π s t base loops W i (a i)) :
--     |YM.Wilson.plaquetteAction π s t base loops β a U -
--       YM.Wilson.plaquetteAction π s t base loops β a W| ≤ 2 * β * D.card := by
--   classical
--   let f : I → ℝ := fun i =>
--     (1 - (finrank ℂ V : ℝ)⁻¹ * YM.Wilson.plaquetteTrace π s t base loops U i (a i)) -
--     (1 - (finrank ℂ V : ℝ)⁻¹ * YM.Wilson.plaquetteTrace π s t base loops W i (a i))
--   have hs : (∑ i : I, f i) = ∑ i ∈ D, f i := by
--     symm
--     apply Finset.sum_subset (Finset.subset_univ D)
--     intro i _ hi
--     simp [f, outside i hi]
--   have hb (i : I) : |f i| ≤ 2 := by
--     have h1 := abs_le.mp (plaquette_unit_bound π s t base loops U i (a i) hV)
--     have h2 := abs_le.mp (plaquette_unit_bound π s t base loops W i (a i) hV)
--     apply abs_le.mpr
--     dsimp [f]
--     constructor <;> linarith
--   unfold YM.Wilson.plaquetteAction
--   rw [← mul_sub, ← Finset.sum_sub_distrib]
--   change |β * ∑ i : I, f i| ≤ _
--   rw [hs, abs_mul, abs_of_nonneg hβ]
--   calc
--     _ ≤ β * ∑ i ∈ D, |f i| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ
--     _ ≤ β * ∑ _i ∈ D, (2 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i) hβ
--     _ = 2 * β * D.card := by simp; ring
-- 
-- theorem local_boltzmann_comparison
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U W : E → G) (D : Finset I)
--     (outside : ∀ i, i ∉ D →
--       YM.Wilson.plaquetteTrace π s t base loops U i (a i) =
--       YM.Wilson.plaquetteTrace π s t base loops W i (a i)) :
--     Real.exp (-(2 * β * D.card)) * Real.exp (-YM.Wilson.plaquetteAction π s t base loops β a W)
--       ≤ Real.exp (-YM.Wilson.plaquetteAction π s t base loops β a U) := by
--   have h := (abs_le.mp (local_action_difference π s t base loops β hβ hV a U W D outside)).2
--   rw [← Real.exp_add]
--   apply Real.exp_le_exp.mpr
--   linarith
-- 
-- 
-- /-- Actual holonomy agrees on an unchanged closed link path. -/
-- theorem holonomy_agree (U W : E → G) (l : List (E × Bool))
--     (h : ∀ e ∈ l, U e.1 = W e.1) :
--     holonomy (linkConfiguration s t U).val l =
--       holonomy (linkConfiguration s t W).val l := by
--   induction l with
--   | nil => rfl
--   | cons e l ih =>
--     rw [holonomy_cons, holonomy_cons, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
--     have he := h e (by simp)
--     congr 1
--     change (if e.2 then (U e.1)⁻¹ else U e.1) = (if e.2 then (W e.1)⁻¹ else W e.1)
--     rw [he]
-- 
-- /-- A one-link change only affects loops actually containing that link.
-- The theorem does not assume trace equality. -/
-- theorem one_link_action_difference [DecidableEq E]
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U W : E → G) (e : E)
--     (h : ∀ j, j ≠ e → U j = W j) :
--     |plaquetteAction π s t base loops β a U -
--       plaquetteAction π s t base loops β a W| ≤
--       2 * β * (Finset.univ.filter (fun i => e ∈ (loops i).edges.map Prod.fst)).card := by
--   classical
--   apply local_action_difference π s t base loops β hβ hV a U W
--   intro i hi
--   have hnot : e ∉ (loops i).edges.map Prod.fst := by simpa using hi
--   rw [plaquette_trace_eq, plaquette_trace_eq]
--   rw [holonomy_agree s t U W (loops i).edges]
--   intro j hj
--   apply h j.1
--   intro he
--   apply hnot
--   exact List.mem_map.mpr ⟨j, hj, he⟩
-- 
-- open MeasureTheory in
-- /-- If every pair of weights in a conditional cell has the local ratio
-- bound, normalization against a probability reference gives an actual
-- density floor. Integrability is an explicit analytic requirement. -/
-- theorem normalize_weight_floor {Y : Type*} [MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
--     [MeasureTheory.IsProbabilityMeasure μ]
--     (w : Y → ℝ) (c : ℝ)
--     (hw : MeasureTheory.Integrable w μ)
--     (hZ : 0 < ∫ y, w y ∂μ)
--     (hpair : ∀ x y, c * w y ≤ w x) (x : Y) :
--     c ≤ w x / (∫ y, w y ∂μ) := by
--   apply (le_div_iff₀ hZ).mpr
--   have hi : (∫ y, c * w y ∂μ) ≤ ∫ _y, w x ∂μ :=
--     integral_mono (hw.const_mul c) (integrable_const _) (hpair x)
--   simpa [integral_const_mul] using hi
-- 
-- 
-- open MeasureTheory in
-- /-- The normalized Wilson conditional density of one updated link has a
-- local uniform Haar floor on compact normalized Haar if its weight is
-- integrable and the normalizer positive.  This is the Gibbs conditional,
-- not the physical vacuum-weighted time-slice transfer. -/
-- theorem one_link_conditional_density_floor [DecidableEq E] [MeasurableSpace G]
--     (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ]
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U : E → G) (e : E)
--     (hw : MeasureTheory.Integrable (fun g =>
--       Real.exp (-plaquetteAction π s t base loops β a (Function.update U e g))) μ)
--     (hZ : 0 < ∫ g, Real.exp (-plaquetteAction π s t base loops β a (Function.update U e g)) ∂μ)
--     (x : G) :
--     Real.exp (-(2 * β * (Finset.univ.filter (fun i => e ∈ (loops i).edges.map Prod.fst)).card))
--       ≤ Real.exp (-plaquetteAction π s t base loops β a (Function.update U e x)) /
--       (∫ g, Real.exp (-plaquetteAction π s t base loops β a (Function.update U e g)) ∂μ) := by
--   apply normalize_weight_floor μ _ _ hw hZ
--   intro g h
--   have hsame : ∀ j, j ≠ e → (Function.update U e g) j = (Function.update U e h) j := by
--     intro j hj
--     simp [Function.update_of_ne hj]
--   have hosc := (abs_le.mp (one_link_action_difference π s t base loops β hβ hV a
--     (Function.update U e g) (Function.update U e h) e hsame)).2
--   rw [← Real.exp_add]
--   apply Real.exp_le_exp.mpr
--   linarith
-- 
-- 
-- open MeasureTheory in
-- /-- On compact link group, continuity supplies both analytic prerequisites
-- of the one-link conditional density floor. No coercivity axiom is added. -/
-- theorem compact_one_link_conditional_density_floor [DecidableEq E]
--     [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
--     [MeasurableSpace G] [BorelSpace G]
--     (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ]
--     (hπ : ∀ x : V, Continuous (fun g => π g x))
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U : E → G) (e : E) (x : G) :
--     Real.exp (-(2 * β * (Finset.univ.filter (fun i => e ∈ (loops i).edges.map Prod.fst)).card))
--       ≤ Real.exp (-plaquetteAction π s t base loops β a (Function.update U e x)) /
--       (∫ g, Real.exp (-plaquetteAction π s t base loops β a (Function.update U e g)) ∂μ) := by
--   have hu : Continuous (fun g : G => Function.update U e g) := continuous_const.update e continuous_id
--   have hS := (action_continuous π s t base loops β hπ a).comp hu
--   have hw : Continuous (fun g : G =>
--       Real.exp (-plaquetteAction π s t base loops β a (Function.update U e g))) := hS.neg.rexp
--   have hi := hw.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
--   exact one_link_conditional_density_floor π s t base loops μ β hβ hV a U e hi (integral_exp_pos hi) x
-- 
-- #print axioms compact_one_link_conditional_density_floor
-- #print axioms one_link_conditional_density_floor
-- #print axioms plaquette_unit_bound
-- #print axioms holonomy_agree
-- #print axioms one_link_action_difference
-- #print axioms normalize_weight_floor
-- #print axioms local_action_difference
-- #print axioms local_boltzmann_comparison
-- end
-- end NeoWilsonLocalOscillation
-- 
-- 
-- end MassGapArchive.M043
-- 
/-! PORTABILITY ARCHIVE M044: source requires an external restored reference module unavailable in standard Mathlib. Entire prior source is retained below, inactive. Its previously proven local-reference statements are not removed from the research provenance or asserted as Mathlib-only theorems. -/
-- /-! Archive M044: evidence/neo-research-frontiers/physical-ym/wilson-coupling/NeoWilsonMixedInfluence.lean
-- Original Git blob 9d433282fda4a53b75e368d2665817b30c95ea6d. Redundant imports lifted; source statements/proofs preserved.
-- Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
-- namespace MassGapArchive.M044
-- 
-- /-! Author: Uncle Ted.
-- Local Wilson action oscillation at a given lattice. Not a continuum gap.
-- The set D of affected plaquettes must be proved bounded for the actual lattice
-- update; the exact effective matching-scale action may contain additional terms. -/
-- open Module YM.Blocking YM.Wilson
-- open scoped BigOperators
-- namespace NeoWilsonLocalOscillation
-- noncomputable section
-- variable {G V X E I : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
--     [FiniteDimensional ℂ V] [Fintype I]
--     (π : G →* (V ≃ₗᵢ[ℂ] V)) (s t : E → X)
--     (base : I → X) (loops : ∀ i : I, Path (bothDirections s t) (base i) (base i))
-- 
-- omit [Fintype I] in
-- theorem plaquette_unit_bound (U : E → G) (i : I) (rev : Bool)
--     (hV : 0 < finrank ℂ V) :
--     |(finrank ℂ V : ℝ)⁻¹ * YM.Wilson.plaquetteTrace π s t base loops U i rev| ≤ 1 := by
--   have hp : (0 : ℝ) < finrank ℂ V := by exact_mod_cast hV
--   rw [YM.Wilson.plaquette_trace_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
--   calc
--     _ ≤ (finrank ℂ V : ℝ)⁻¹ * (finrank ℂ V : ℝ) :=
--       mul_le_mul_of_nonneg_left (YM.Wilson.character_real_bound π _) (inv_nonneg.mpr hp.le)
--     _ = 1 := inv_mul_cancel₀ hp.ne'
-- 
-- theorem local_action_difference
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U W : E → G) (D : Finset I)
--     (outside : ∀ i, i ∉ D →
--       YM.Wilson.plaquetteTrace π s t base loops U i (a i) =
--       YM.Wilson.plaquetteTrace π s t base loops W i (a i)) :
--     |YM.Wilson.plaquetteAction π s t base loops β a U -
--       YM.Wilson.plaquetteAction π s t base loops β a W| ≤ 2 * β * D.card := by
--   classical
--   let f : I → ℝ := fun i =>
--     (1 - (finrank ℂ V : ℝ)⁻¹ * YM.Wilson.plaquetteTrace π s t base loops U i (a i)) -
--     (1 - (finrank ℂ V : ℝ)⁻¹ * YM.Wilson.plaquetteTrace π s t base loops W i (a i))
--   have hs : (∑ i : I, f i) = ∑ i ∈ D, f i := by
--     symm
--     apply Finset.sum_subset (Finset.subset_univ D)
--     intro i _ hi
--     simp [f, outside i hi]
--   have hb (i : I) : |f i| ≤ 2 := by
--     have h1 := abs_le.mp (plaquette_unit_bound π s t base loops U i (a i) hV)
--     have h2 := abs_le.mp (plaquette_unit_bound π s t base loops W i (a i) hV)
--     apply abs_le.mpr
--     dsimp [f]
--     constructor <;> linarith
--   unfold YM.Wilson.plaquetteAction
--   rw [← mul_sub, ← Finset.sum_sub_distrib]
--   change |β * ∑ i : I, f i| ≤ _
--   rw [hs, abs_mul, abs_of_nonneg hβ]
--   calc
--     _ ≤ β * ∑ i ∈ D, |f i| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ
--     _ ≤ β * ∑ _i ∈ D, (2 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i) hβ
--     _ = 2 * β * D.card := by simp; ring
-- 
-- theorem local_boltzmann_comparison
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U W : E → G) (D : Finset I)
--     (outside : ∀ i, i ∉ D →
--       YM.Wilson.plaquetteTrace π s t base loops U i (a i) =
--       YM.Wilson.plaquetteTrace π s t base loops W i (a i)) :
--     Real.exp (-(2 * β * D.card)) * Real.exp (-YM.Wilson.plaquetteAction π s t base loops β a W)
--       ≤ Real.exp (-YM.Wilson.plaquetteAction π s t base loops β a U) := by
--   have h := (abs_le.mp (local_action_difference π s t base loops β hβ hV a U W D outside)).2
--   rw [← Real.exp_add]
--   apply Real.exp_le_exp.mpr
--   linarith
-- 
-- 
-- /-- Actual holonomy agrees on an unchanged closed link path. -/
-- theorem holonomy_agree (U W : E → G) (l : List (E × Bool))
--     (h : ∀ e ∈ l, U e.1 = W e.1) :
--     holonomy (linkConfiguration s t U).val l =
--       holonomy (linkConfiguration s t W).val l := by
--   induction l with
--   | nil => rfl
--   | cons e l ih =>
--     rw [holonomy_cons, holonomy_cons, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
--     have he := h e (by simp)
--     congr 1
--     change (if e.2 then (U e.1)⁻¹ else U e.1) = (if e.2 then (W e.1)⁻¹ else W e.1)
--     rw [he]
-- 
-- /-- A one-link change only affects loops actually containing that link.
-- The theorem does not assume trace equality. -/
-- theorem one_link_action_difference [DecidableEq E]
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U W : E → G) (e : E)
--     (h : ∀ j, j ≠ e → U j = W j) :
--     |plaquetteAction π s t base loops β a U -
--       plaquetteAction π s t base loops β a W| ≤
--       2 * β * (Finset.univ.filter (fun i => e ∈ (loops i).edges.map Prod.fst)).card := by
--   classical
--   apply local_action_difference π s t base loops β hβ hV a U W
--   intro i hi
--   have hnot : e ∉ (loops i).edges.map Prod.fst := by simpa using hi
--   rw [plaquette_trace_eq, plaquette_trace_eq]
--   rw [holonomy_agree s t U W (loops i).edges]
--   intro j hj
--   apply h j.1
--   intro he
--   apply hnot
--   exact List.mem_map.mpr ⟨j, hj, he⟩
-- 
-- open MeasureTheory in
-- /-- If every pair of weights in a conditional cell has the local ratio
-- bound, normalization against a probability reference gives an actual
-- density floor. Integrability is an explicit analytic requirement. -/
-- theorem normalize_weight_floor {Y : Type*} [MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
--     [MeasureTheory.IsProbabilityMeasure μ]
--     (w : Y → ℝ) (c : ℝ)
--     (hw : MeasureTheory.Integrable w μ)
--     (hZ : 0 < ∫ y, w y ∂μ)
--     (hpair : ∀ x y, c * w y ≤ w x) (x : Y) :
--     c ≤ w x / (∫ y, w y ∂μ) := by
--   apply (le_div_iff₀ hZ).mpr
--   have hi : (∫ y, c * w y ∂μ) ≤ ∫ _y, w x ∂μ :=
--     integral_mono (hw.const_mul c) (integrable_const _) (hpair x)
--   simpa [integral_const_mul] using hi
-- 
-- 
-- open MeasureTheory in
-- /-- The normalized Wilson conditional density of one updated link has a
-- local uniform Haar floor on compact normalized Haar if its weight is
-- integrable and the normalizer positive.  This is the Gibbs conditional,
-- not the physical vacuum-weighted time-slice transfer. -/
-- theorem one_link_conditional_density_floor [DecidableEq E] [MeasurableSpace G]
--     (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ]
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U : E → G) (e : E)
--     (hw : MeasureTheory.Integrable (fun g =>
--       Real.exp (-plaquetteAction π s t base loops β a (Function.update U e g))) μ)
--     (hZ : 0 < ∫ g, Real.exp (-plaquetteAction π s t base loops β a (Function.update U e g)) ∂μ)
--     (x : G) :
--     Real.exp (-(2 * β * (Finset.univ.filter (fun i => e ∈ (loops i).edges.map Prod.fst)).card))
--       ≤ Real.exp (-plaquetteAction π s t base loops β a (Function.update U e x)) /
--       (∫ g, Real.exp (-plaquetteAction π s t base loops β a (Function.update U e g)) ∂μ) := by
--   apply normalize_weight_floor μ _ _ hw hZ
--   intro g h
--   have hsame : ∀ j, j ≠ e → (Function.update U e g) j = (Function.update U e h) j := by
--     intro j hj
--     simp [Function.update_of_ne hj]
--   have hosc := (abs_le.mp (one_link_action_difference π s t base loops β hβ hV a
--     (Function.update U e g) (Function.update U e h) e hsame)).2
--   rw [← Real.exp_add]
--   apply Real.exp_le_exp.mpr
--   linarith
-- 
-- 
-- open MeasureTheory in
-- /-- On compact link group, continuity supplies both analytic prerequisites
-- of the one-link conditional density floor. No coercivity axiom is added. -/
-- theorem compact_one_link_conditional_density_floor [DecidableEq E]
--     [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
--     [MeasurableSpace G] [BorelSpace G]
--     (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ]
--     (hπ : ∀ x : V, Continuous (fun g => π g x))
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U : E → G) (e : E) (x : G) :
--     Real.exp (-(2 * β * (Finset.univ.filter (fun i => e ∈ (loops i).edges.map Prod.fst)).card))
--       ≤ Real.exp (-plaquetteAction π s t base loops β a (Function.update U e x)) /
--       (∫ g, Real.exp (-plaquetteAction π s t base loops β a (Function.update U e g)) ∂μ) := by
--   have hu : Continuous (fun g : G => Function.update U e g) := continuous_const.update e continuous_id
--   have hS := (action_continuous π s t base loops β hπ a).comp hu
--   have hw : Continuous (fun g : G =>
--       Real.exp (-plaquetteAction π s t base loops β a (Function.update U e g))) := hS.neg.rexp
--   have hi := hw.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
--   exact one_link_conditional_density_floor π s t base loops μ β hβ hV a U e hi (integral_exp_pos hi) x
-- 
-- 
-- /- Agreement on the positively oriented edges of a plaquette preserves its
-- actual normalized Wilson trace, including reverse orientation. -/
-- omit [Fintype I] in
-- theorem trace_agree_on_path (U W : E → G) (k : I) (a : Bool)
--     (h : ∀ q ∈ (loops k).edges, U q.1 = W q.1) :
--     plaquetteTrace π s t base loops U k a = plaquetteTrace π s t base loops W k a := by
--   rw [plaquette_trace_eq, plaquette_trace_eq, holonomy_agree s t U W _ h]
-- 
-- /-- Four-corner mixed Wilson action oscillation: only plaquettes touching
-- both edited links contribute. This is the actual nearest interaction term
-- needed to bound changes to a one-link conditional Gibbs law. -/
-- theorem mixed_link_action_difference [DecidableEq E]
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U : E → G) (i j : E) (g g' h h' : G) :
--     let S : G → G → ℝ := fun u v =>
--       plaquetteAction π s t base loops β a (Function.update (Function.update U i u) j v)
--     |(S g h - S g h') - (S g' h - S g' h')| ≤
--       4 * β * (Finset.univ.filter (fun k =>
--         i ∈ (loops k).edges.map Prod.fst ∧ j ∈ (loops k).edges.map Prod.fst)).card := by
--   classical
--   intro S
--   let D : Finset I := Finset.univ.filter (fun k =>
--     i ∈ (loops k).edges.map Prod.fst ∧ j ∈ (loops k).edges.map Prod.fst)
--   let U' : G → G → E → G := fun u v => Function.update (Function.update U i u) j v
--   let p : G → G → I → ℝ := fun u v k =>
--     1 - (finrank ℂ V : ℝ)⁻¹ * plaquetteTrace π s t base loops (U' u v) k (a k)
--   let f : I → ℝ := fun k => (p g h k - p g h' k) - (p g' h k - p g' h' k)
--   have sameI (k : I) (hi : i ∉ (loops k).edges.map Prod.fst) (u u' v : G) :
--       p u v k = p u' v k := by
--     have eq := trace_agree_on_path π s t base loops (U' u v) (U' u' v) k (a k) (by
--       intro q hq
--       have hqi : q.1 ≠ i := by
--         intro he
--         exact hi (List.mem_map.mpr ⟨q,hq,he⟩)
--       by_cases hqj : q.1 = j
--       · simp [U', hqj]
--       · simp [U', Function.update_of_ne hqj, Function.update_of_ne hqi])
--     simp only [p, eq]
--   have sameJ (k : I) (hj : j ∉ (loops k).edges.map Prod.fst) (u v v' : G) :
--       p u v k = p u v' k := by
--     have eq := trace_agree_on_path π s t base loops (U' u v) (U' u v') k (a k) (by
--       intro q hq
--       have hqj : q.1 ≠ j := by
--         intro he
--         exact hj (List.mem_map.mpr ⟨q,hq,he⟩)
--       simp [U', Function.update_of_ne hqj])
--     simp only [p, eq]
--   have hs : (∑ k : I, f k) = ∑ k ∈ D, f k := by
--     symm
--     apply Finset.sum_subset (Finset.subset_univ D)
--     intro k _ hk
--     by_cases hi : i ∈ (loops k).edges.map Prod.fst
--     · have hj : j ∉ (loops k).edges.map Prod.fst := by
--         intro hyes
--         exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hyes⟩)
--       simp [f, sameJ k hj g h h', sameJ k hj g' h h']
--     · simp [f, sameI k hi g g' h, sameI k hi g g' h']
--   have pb (u v : G) (k : I) : 0 ≤ p u v k ∧ p u v k ≤ 2 := by
--     have hh := abs_le.mp (plaquette_unit_bound π s t base loops (U' u v) k (a k) hV)
--     dsimp [p]
--     constructor <;> linarith
--   have fb (k : I) : |f k| ≤ 4 := by
--     obtain ⟨a₀,a₁⟩ := pb g h k
--     obtain ⟨b₀,b₁⟩ := pb g h' k
--     obtain ⟨c₀,c₁⟩ := pb g' h k
--     obtain ⟨d₀,d₁⟩ := pb g' h' k
--     apply abs_le.mpr
--     dsimp [f]
--     constructor <;> linarith
--   change |(β * ∑ k, p g h k - β * ∑ k, p g h' k) -
--     (β * ∑ k, p g' h k - β * ∑ k, p g' h' k)| ≤ 4 * β * D.card
--   rw [← mul_sub, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
--     ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
--   change |β * ∑ k : I, f k| ≤ _
--   rw [hs, abs_mul, abs_of_nonneg hβ]
--   calc
--     _ ≤ β * ∑ k ∈ D, |f k| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ
--     _ ≤ β * ∑ _k ∈ D, (4 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => fb k) hβ
--     _ = 4 * β * D.card := by simp; ring
-- 
-- open MeasureTheory in
-- /-- Integrating a joint pointwise cross-ratio inequality normalizes both
-- conditional weights against the same reference probability. -/
-- theorem normalized_cross_floor {Y : Type*} [MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
--     [MeasureTheory.IsProbabilityMeasure μ] (w v : Y → ℝ) (c : ℝ)
--     (hw : Integrable w μ) (hv : Integrable v μ)
--     (hW : 0 < ∫ y, w y ∂μ) (hV : 0 < ∫ y, v y ∂μ)
--     (cross : ∀ x y, c * w x * v y ≤ v x * w y) (x : Y) :
--     c * (w x / (∫ y, w y ∂μ)) ≤ v x / (∫ y, v y ∂μ) := by
--   have hi := integral_mono (hv.const_mul (c * w x)) (hw.const_mul (v x)) (cross x)
--   rw [integral_const_mul, integral_const_mul] at hi
--   rw [← mul_div_assoc]
--   exact (div_le_div_iff₀ hW hV).mpr hi
-- 
-- open MeasureTheory in
-- /-- Actual nearest-interaction conditional density comparison: changing an
-- exterior link j only changes the normalized Gibbs row on link i through
-- the set of plaquette paths containing both links. This proof integrates
-- the cross ratio instead of paying the entire cell action oscillation. -/
-- theorem wilson_neighbor_conditional_comparison [DecidableEq E]
--     [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
--     [MeasurableSpace G] [BorelSpace G]
--     (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ]
--     (hπ : ∀ x : V, Continuous (fun g => π g x))
--     (β : ℝ) (hβ : 0 ≤ β) (hV : 0 < finrank ℂ V)
--     (a : I → Bool) (U : E → G) (i j : E) (h h' x : G) :
--     let W : G → G → ℝ := fun g v =>
--       Real.exp (-plaquetteAction π s t base loops β a (Function.update (Function.update U i g) j v))
--     let c := Real.exp (-(4 * β * (Finset.univ.filter (fun k =>
--       i ∈ (loops k).edges.map Prod.fst ∧ j ∈ (loops k).edges.map Prod.fst)).card))
--     c * (W x h / (∫ g, W g h ∂μ)) ≤ W x h' / (∫ g, W g h' ∂μ) := by
--   intro W c
--   have wc (v : G) : Continuous (fun g => W g v) := by
--     have hu : Continuous (fun g : G => Function.update U i g) :=
--       continuous_const.update i continuous_id
--     have huv : Continuous (fun g : G => Function.update (Function.update U i g) j v) :=
--       hu.update j continuous_const
--     exact ((action_continuous π s t base loops β hπ a).comp huv).neg.rexp
--   have wi (v : G) : Integrable (fun g => W g v) μ :=
--     (wc v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
--   have wp (v : G) : 0 < ∫ g, W g v ∂μ := integral_exp_pos (wi v)
--   apply normalized_cross_floor μ _ _ c (wi h) (wi h') (wp h) (wp h')
--   intro g g'
--   dsimp [W,c]
--   rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
--   apply Real.exp_le_exp.mpr
--   have he := (abs_le.mp (mixed_link_action_difference π s t base loops β hβ hV a U i j g g' h h')).1
--   linarith
-- #print axioms normalized_cross_floor
-- #print axioms wilson_neighbor_conditional_comparison
-- 
-- #print axioms trace_agree_on_path
-- #print axioms mixed_link_action_difference
-- 
-- #print axioms compact_one_link_conditional_density_floor
-- #print axioms one_link_conditional_density_floor
-- #print axioms plaquette_unit_bound
-- #print axioms holonomy_agree
-- #print axioms one_link_action_difference
-- #print axioms normalize_weight_floor
-- #print axioms local_action_difference
-- #print axioms local_boltzmann_comparison
-- end
-- end NeoWilsonLocalOscillation
-- 
-- 
-- end MassGapArchive.M044
-- 
/-! Archive M045: evidence/neo-research-frontiers/physical-ym/wilson-coupling/NeoYMSpectralCurriculum.lean
Original Git blob 697238d218ba528acd3011e40d94f4bc9e767aa1. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M045

/-! Author: Uncle Ted.
Spectral/correlation curriculum: exact nonnegative finite spectral mixtures.
These lemmas are not the Wilson correlation estimate or a Yang–Mills gap.
Only autocovariance/positive spectral weights are used; cancellation in
signed cross-correlations cannot justify a spectral lower edge. -/
open Filter Topology
open scoped BigOperators
namespace NeoYMSpectralCurriculum

/-- A positive spectral coefficient cannot hide a slower geometric rate
behind an arbitrary finite prefactor, provided the bound holds for all n. -/
theorem one_mode_rate {w eig r C : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (h : ∀ n : ℕ, w * eig^n ≤ C * r^n) : eig ≤ r := by
  by_contra! hlt
  have heig : 0 < eig := hr.trans_lt hlt
  have hratio : r / eig < 1 := (div_lt_one heig).mpr hlt
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr heig.le) hratio
  have hlimC : Tendsto (fun n : ℕ => C * (r / eig)^n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlim
  have hlo (n : ℕ) : w ≤ C * (r / eig)^n := by
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos heig n)).mpr (h n)
  exact hw.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlimC (Eventually.of_forall hlo))

theorem one_mode_eventual_rate {w eig r C : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (h : ∀ᶠ n : ℕ in atTop, w * eig^n ≤ C * r^n) : eig ≤ r := by
  by_contra! hlt
  have heig : 0 < eig := hr.trans_lt hlt
  have hratio : r / eig < 1 := (div_lt_one heig).mpr hlt
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr heig.le) hratio
  have hlimC : Tendsto (fun n : ℕ => C * (r / eig)^n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlim
  have hlo : ∀ᶠ n : ℕ in atTop, w ≤ C * (r / eig)^n := by
    filter_upwards [h] with n hn
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos heig n)).mpr hn
  exact hw.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlimC hlo)

/-- Every positive-weight eigencomponent inherits a common covariance
decay envelope; no assumption that every eigencomponent has positive weight. -/
theorem finite_power_mixture_rate {I : Type*} [Fintype I]
    (w eig : I → ℝ) (r C : ℝ) (hw : ∀ i, 0 ≤ w i)
    (heig : ∀ i, 0 ≤ eig i) (hr : 0 ≤ r)
    (h : ∀ n : ℕ, (∑ i, w i * (eig i)^n) ≤ C * r^n) :
    ∀ i, 0 < w i → eig i ≤ r := by
  classical
  intro i hi
  apply one_mode_rate hi hr
  intro n
  exact (Finset.single_le_sum (f := fun j => w j * (eig j)^n)
    (fun j _ => mul_nonneg (hw j) (pow_nonneg (heig j) _))
    (Finset.mem_univ i)).trans (h n)

/-- Converse: total spectral weight is a valid prefactor. -/
theorem finite_power_mixture_envelope {I : Type*} [Fintype I]
    (w eig : I → ℝ) (r : ℝ) (hw : ∀ i, 0 ≤ w i)
    (heig : ∀ i, 0 ≤ eig i) (_hr : 0 ≤ r)
    (h : ∀ i, 0 < w i → eig i ≤ r) (n : ℕ) :
    (∑ i, w i * (eig i)^n) ≤ (∑ i, w i) * r^n := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : w i = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (heig i) (h i (lt_of_le_of_ne (hw i) (Ne.symm hz))) n) (hw i)

/-- Equivalent finite transfer spectral criterion, exact all-time decay. -/
theorem finite_power_mixture_iff {I : Type*} [Fintype I]
    (w eig : I → ℝ) (r : ℝ) (hw : ∀ i, 0 ≤ w i)
    (heig : ∀ i, 0 ≤ eig i) (hr : 0 ≤ r) :
    (∃ C : ℝ, ∀ n : ℕ, (∑ i, w i * (eig i)^n) ≤ C * r^n) ↔
    (∀ i, 0 < w i → eig i ≤ r) := by
  constructor
  · rintro ⟨C, h⟩
    exact finite_power_mixture_rate w eig r C hw heig hr h
  · intro h
    exact ⟨∑ i, w i, finite_power_mixture_envelope w eig r hw heig hr h⟩

/-- Euclidean physical-time 2na autocovariances and nonnegative spectral
weights: a common exponential mass rate excludes all visible lower energies. -/
theorem finite_energy_covariance_iff {I : Type*} [Fintype I]
    (w E : I → ℝ) (a m : ℝ) (ha : 0 < a) (hw : ∀ i, 0 ≤ w i) :
    (∃ C : ℝ, ∀ n : ℕ,
      (∑ i, w i * Real.exp ((n:ℝ) * (-(2*a*E i)))) ≤
        C * Real.exp ((n:ℝ) * (-(2*a*m)))) ↔
    (∀ i, 0 < w i → m ≤ E i) := by
  simp only [Real.exp_natCast_mul]
  rw [finite_power_mixture_iff w (fun i => Real.exp (-(2*a*E i)))
    (Real.exp (-(2*a*m))) hw (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le]
  constructor
  · intro h i hi
    have he := Real.exp_le_exp.mp (h i hi)
    by_contra! hn
    have hh := mul_pos (show 0 < 2*a by positivity) (sub_pos.mpr hn)
    nlinarith
  · intro h i hi
    apply Real.exp_le_exp.mpr
    have hh := mul_nonneg (show 0 ≤ 2*a by positivity) (sub_nonneg.mpr (h i hi))
    nlinarith

#print axioms one_mode_eventual_rate
#print axioms one_mode_rate
#print axioms finite_power_mixture_rate
#print axioms finite_power_mixture_envelope
#print axioms finite_power_mixture_iff
#print axioms finite_energy_covariance_iff
end NeoYMSpectralCurriculum


end MassGapArchive.M045

/-! Archive M046: evidence/neo-research-frontiers/ym-tournament/YangMillsGapRoutes.lean
Original Git blob 20a98d23837dd3f8a53d5b1fe2f6e90b31da9113. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M046

/-!
Author: Uncle Ted.
Four algebraic candidate routes for the *shifted* regulated form gap.
These are conditional bridges, not proofs of the Yang–Mills estimates.
K,V are expectations of the kinetic and magnetic terms, E0 is vacuum energy,
N is squared norm. All estimates must hold on the physical excitation domain
uniformly in the actual regulators. No physical bound is assumed proved.
-/
namespace YangMillsGapRoutes

theorem route_kinetic_domination {K V E0 N δ ε : ℝ}
    (hK : δ * N ≤ K) (hV : -ε * N ≤ V - E0 * N) :
    (δ - ε) * N ≤ K + V - E0 * N := by
  nlinarith

theorem route_relative_form {K V E0 N δ a b : ℝ}
    (hK : δ * N ≤ K) (ha : 0 ≤ 1 - a)
    (hV : -(a * K + b * N) ≤ V - E0 * N) :
    ((1 - a) * δ - b) * N ≤ K + V - E0 * N := by
  have h := mul_le_mul_of_nonneg_left hK ha
  nlinarith

theorem route_vacuum_shift {K V E0 N δ k0 v0 : ℝ}
    (hE : E0 = k0 + v0)
    (hK : δ * N ≤ K - k0 * N)
    (hV : 0 ≤ V - v0 * N) :
    δ * N ≤ K + V - E0 * N := by
  rw [hE]
  nlinarith

theorem route_sector_decomposition {K V E0 N N1 N2 δ : ℝ}
    (hN : N = N1 + N2)
    (hK : δ * N1 ≤ K)
    (hV : δ * N2 ≤ V - E0 * N) :
    δ * N ≤ K + V - E0 * N := by
  have hadd : δ * N1 + δ * N2 ≤ K + (V - E0 * N) := add_le_add hK hV
  have heq : δ * N = δ * N1 + δ * N2 := by rw [hN, mul_add]
  rw [heq]
  linarith

-- Exact two-level counterexample: H0=diag(0,1), V=diag(1,0).
-- Both V eigenvalues are nonnegative, but H0+V=diag(1,1).
-- Excitation above the shifted vacuum energy is exactly zero.
theorem positive_perturbation_can_close_gap :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 1 - 0 ∧ (1 : ℝ) + 0 - (0 + 1) = 0 := by
  norm_num

#print axioms route_kinetic_domination
#print axioms route_relative_form
#print axioms route_vacuum_shift
#print axioms route_sector_decomposition
#print axioms positive_perturbation_can_close_gap
end YangMillsGapRoutes

end MassGapArchive.M046

/-! Archive M047: evidence/neo-research-frontiers/ym-tournament/YangMillsToyChain.lean
Original Git blob 91eab604b7e24c7328ea215a784fb10382dc8208. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M047

/-!
Author: Uncle Ted.
Uniform finite-cutoff quadratic-form lower bound on the codimension-one
subspace of a real tridiagonal toy Hamiltonian with x(0)=0.
This is not the four-dimensional Yang–Mills lattice or continuum construction.
-/
noncomputable section
namespace YangMillsToyChain
def weight (n : ℕ) : ℝ := if n ≤ 2 then 1/5 else 1
def normSq (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => normSq x n + x (n+1)^2
def energy (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => energy x n + ((n:ℝ)+1)*((n:ℝ)+3)*x (n+1)^2 - 2*x n*x (n+1)

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  split <;> norm_num

theorem edge_bound (n : ℕ) (x y : ℝ) :
    2*x*y ≤ weight n*x^2 + (1/weight n)*y^2 := by
  by_cases h : n ≤ 2
  · simp only [weight, ite_eq_left h]
    norm_num
    nlinarith [sq_nonneg (x-5*y)]
  · simp only [weight, ite_eq_right h]
    norm_num
    nlinarith [sq_nonneg (x-y)]

theorem row_bound (n : ℕ) (hn : 1 ≤ n) :
    (14/5:ℝ) + weight (n+1) + 1/weight n ≤ ((n:ℝ)+1)*((n:ℝ)+3) := by
  by_cases h1 : n = 1
  · subst n
    norm_num [weight]
  by_cases h2 : n = 2
  · subst n
    norm_num [weight]
  have h3 : 3 ≤ n := by omega
  have h4 : ¬ n ≤ 2 := by omega
  have h5 : ¬ n+1 ≤ 2 := by omega
  simp only [weight, ite_eq_right h4, ite_eq_right h5]
  have hr : (3:ℝ) ≤ n := by exact_mod_cast h3
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (n:ℝ)+7 by linarith)]

theorem chain_with_credit (x : ℕ → ℝ) (hx : x 0 = 0) (n : ℕ) :
    (14/5:ℝ)*normSq x n + weight n*x n^2 ≤ energy x n := by
  induction n with
  | zero => simp [normSq, energy, hx]
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      norm_num [normSq, energy, weight, hx]
      nlinarith
    have hn : 1 ≤ n := by omega
    have he := edge_bound n (x n) (x (n+1))
    have hrow := mul_le_mul_of_nonneg_right (row_bound n hn) (sq_nonneg (x (n+1)))
    simp only [normSq, energy]
    linarith only [ih, he, hrow]

theorem uniform_cutoff_form (x : ℕ → ℝ) (hx : x 0 = 0) (n : ℕ) :
    (14/5:ℝ)*normSq x n ≤ energy x n := by
  have h := chain_with_credit x hx n
  have hc := mul_nonneg (weight_nonneg n) (sq_nonneg (x n))
  linarith

#print axioms weight_nonneg
#print axioms edge_bound
#print axioms row_bound
#print axioms chain_with_credit
#print axioms uniform_cutoff_form
end YangMillsToyChain

end
end MassGapArchive.M047

/-! Archive M048: evidence/neo-research-frontiers/ym-tournament/YangMillsToyGapCertificate.lean
Original Git blob 3baf879730eea72e53af1fb863725046b326bfce. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M048
/-!
Author: Uncle Ted.
Exact scalar certificate from four competing numerical searches.
H' = diag(k(k+2)) - adjacency, with A=B=1.
This certifies the local inequalities of the finite character-chain test model.
It does NOT establish a spectral theorem for the actual four-dimensional theory.
-/
namespace YangMillsToyGapCertificate

theorem young_first (x y : ℝ) :
    2*x*y ≤ (1/5:ℝ)*x^2 + 5*y^2 := by
  nlinarith [sq_nonneg (x - 5*y)]

theorem young_tail (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem first_row : (14/5:ℝ) = 3-1/5 := by norm_num

theorem second_row : (14/5:ℝ) ≤ 8-5-1/5 := by norm_num

theorem third_row : (14/5:ℝ) ≤ 15-5-1 := by norm_num

theorem later_rows (k : ℝ) (hk : 4 ≤ k) :
    (14/5:ℝ) ≤ k*(k+2)-2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k+6 by linarith)]

theorem vacuum_trial :
    (3*(151/500:ℝ)^2-2*(151/500:ℝ))/(1+(151/500:ℝ)^2)
      = -(82597/272801:ℝ) := by norm_num

theorem exact_candidate :
    (14/5:ℝ) - (-(82597/272801:ℝ)) = (4232199/1364005:ℝ) := by
  norm_num

theorem candidate_exceeds_three : (3:ℝ) < (4232199/1364005:ℝ) := by
  norm_num

#print axioms young_first
#print axioms young_tail
#print axioms first_row
#print axioms second_row
#print axioms third_row
#print axioms later_rows
#print axioms vacuum_trial
#print axioms exact_candidate
#print axioms candidate_exceeds_three
end YangMillsToyGapCertificate

end MassGapArchive.M048

/-! Archive M049: evidence/neo-research-frontiers/ym-tournament/instances/NeoYMAssemblyInstances.lean
Original Git blob e90d57eba914d88e3dca37f665b8370cacc30239. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M049
noncomputable section
namespace NeoYMAssemblyInstances
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = d) (i j : Fin d)


theorem sq_step : ∀ a : ℝ, 0 ≤ a^2 := by
  -- Original search retained for provenance:
  -- exact?
  exact fun a => sq_nonneg a
#print axioms sq_step

theorem mul_step : ∀ a b z : ℝ, a ≤ b → 0 ≤ z → a*z ≤ b*z := by
  intros; nlinarith
#print axioms mul_step

theorem join_step : ∀ a b l0 l1 : ℝ, l0*a^2 ≤ l1*a^2 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  -- Original search retained for provenance:
  -- intros; rw [mul_add]; exact? 
  intros; rw [mul_add]; expose_names; exact add_le_add_left h (l1 * b ^ 2)
#print axioms join_step

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M049.neo_assembled_retrieval; exact historical source follows, not an active declaration.
-- theorem neo_assembled_retrieval : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
--   intros; exact?
-- #print axioms neo_assembled_retrieval

set_option maxHeartbeats 100000 in
theorem neo_assembled_dependency_search : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  intros; solve_by_elim [join_step,mul_step,sq_step]
#print axioms neo_assembled_dependency_search

set_option maxHeartbeats 100000 in
theorem neo_assembled_guided_search : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  intros; apply join_step; solve_by_elim [mul_step,sq_step]
#print axioms neo_assembled_guided_search

set_option maxHeartbeats 100000 in
theorem neo_assembled_rewriting : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  intros; rw [mul_add]; gcongr
#print axioms neo_assembled_rewriting

set_option maxHeartbeats 100000 in
theorem neo_assembled_positivity_search : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  intros; apply join_step; apply mul_step <;> first | assumption | positivity
#print axioms neo_assembled_positivity_search

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M049.neo_assembled_normal_form; exact historical source follows, not an active declaration.
-- theorem neo_assembled_normal_form : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
--   intros; ring_nf at *; linarith
-- #print axioms neo_assembled_normal_form

set_option maxHeartbeats 100000 in
theorem neo_assembled_nonlinear : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  intros; nlinarith
#print axioms neo_assembled_nonlinear

set_option maxHeartbeats 100000 in
theorem neo_assembled_automation : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  intros; aesop (add safe apply join_step) (add safe apply mul_step) (add safe apply sq_step)
#print axioms neo_assembled_automation

end NeoYMAssemblyInstances
end
end MassGapArchive.M049

/-! Archive M050: evidence/neo-research-frontiers/ym-tournament/instances/NeoYMJoinInstances.lean
Original Git blob 0ad968186deacc481dd6c67dc3fbd1e59676c3a6. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M050
noncomputable section
namespace NeoYMJoinInstances
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = d) (i j : Fin d)


set_option maxHeartbeats 100000 in
theorem neo_join_nonlinear : ∀ a b l0 l1 : ℝ, l0*a^2 ≤ l1*a^2 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  intros; nlinarith
#print axioms neo_join_nonlinear

set_option maxHeartbeats 100000 in
theorem neo_join_normalization : ∀ a b l0 l1 : ℝ, l0*a^2 ≤ l1*a^2 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  intros; ring_nf at *; linarith
#print axioms neo_join_normalization

set_option maxHeartbeats 100000 in
theorem neo_join_rewriting : ∀ a b l0 l1 : ℝ, l0*a^2 ≤ l1*a^2 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  intros; rw [mul_add]; gcongr
#print axioms neo_join_rewriting

set_option maxHeartbeats 100000 in
theorem neo_join_retrieval : ∀ a b l0 l1 : ℝ, l0*a^2 ≤ l1*a^2 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  -- Original search retained for provenance:
  -- intros; rw [mul_add]; exact? 
  intros; rw [mul_add]; expose_names; exact add_le_add_left h (l1 * b ^ 2)
#print axioms neo_join_retrieval

end NeoYMJoinInstances
end
end MassGapArchive.M050

/-! Archive M051: evidence/neo-research-frontiers/ym-tournament/instances/NeoYMSpectralFork.lean
Original Git blob ef0c63c19d6e2a9b54c7401f162fc3f01e77c093. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M051
noncomputable section
namespace NeoYMSpectralFork
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = d) (i j : Fin d)


set_option maxHeartbeats 100000 in
theorem neo_ordered_retry_retrieval : Antitone (hT.eigenvalues hn) := by
  -- Original search retained for provenance:
  -- exact?
  exact LinearMap.IsSymmetric.eigenvalues_antitone hT hn
#print axioms neo_ordered_retry_retrieval

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_ordered_retry_simp_retry; exact historical source follows, not an active declaration.
-- theorem neo_ordered_retry_simp_retry : Antitone (hT.eigenvalues hn) := by
--   simp_all
-- #print axioms neo_ordered_retry_simp_retry

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_ordered_retry_automation_retry; exact historical source follows, not an active declaration.
-- theorem neo_ordered_retry_automation_retry : Antitone (hT.eigenvalues hn) := by
--   intros; aesop
-- #print axioms neo_ordered_retry_automation_retry

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_ordered_retry_algebra_retry; exact historical source follows, not an active declaration.
-- theorem neo_ordered_retry_algebra_retry : Antitone (hT.eigenvalues hn) := by
--   intros; gcongr
-- #print axioms neo_ordered_retry_algebra_retry

set_option maxHeartbeats 100000 in
theorem neo_square_nonnegative_retrieval : ∀ a : ℝ, 0 ≤ a^2 := by
  -- Original search retained for provenance:
  -- exact?
  exact fun a => M049.NeoYMAssemblyInstances.sq_step a
#print axioms neo_square_nonnegative_retrieval

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_square_nonnegative_simp_retry; exact historical source follows, not an active declaration.
-- theorem neo_square_nonnegative_simp_retry : ∀ a : ℝ, 0 ≤ a^2 := by
--   simp_all
-- #print axioms neo_square_nonnegative_simp_retry

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_square_nonnegative_automation_retry; exact historical source follows, not an active declaration.
-- theorem neo_square_nonnegative_automation_retry : ∀ a : ℝ, 0 ≤ a^2 := by
--   intros; aesop
-- #print axioms neo_square_nonnegative_automation_retry

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_square_nonnegative_algebra_retry; exact historical source follows, not an active declaration.
-- theorem neo_square_nonnegative_algebra_retry : ∀ a : ℝ, 0 ≤ a^2 := by
--   intros; gcongr
-- #print axioms neo_square_nonnegative_algebra_retry

set_option maxHeartbeats 100000 in
theorem neo_multiply_bound_retrieval : ∀ a b z : ℝ, a ≤ b → 0 ≤ z → a*z ≤ b*z := by
  -- Original search retained for provenance:
  -- exact?
  exact fun a b z a_1 a_2 => M049.NeoYMAssemblyInstances.mul_step a b z a_1 a_2
#print axioms neo_multiply_bound_retrieval

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_multiply_bound_simp_retry; exact historical source follows, not an active declaration.
-- theorem neo_multiply_bound_simp_retry : ∀ a b z : ℝ, a ≤ b → 0 ≤ z → a*z ≤ b*z := by
--   simp_all
-- #print axioms neo_multiply_bound_simp_retry

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_multiply_bound_automation_retry; exact historical source follows, not an active declaration.
-- theorem neo_multiply_bound_automation_retry : ∀ a b z : ℝ, a ≤ b → 0 ≤ z → a*z ≤ b*z := by
--   intros; aesop
-- #print axioms neo_multiply_bound_automation_retry

set_option maxHeartbeats 100000 in
theorem neo_multiply_bound_algebra_retry : ∀ a b z : ℝ, a ≤ b → 0 ≤ z → a*z ≤ b*z := by
  intros; nlinarith
#print axioms neo_multiply_bound_algebra_retry

set_option maxHeartbeats 100000 in
theorem neo_weighted_join_retrieval : ∀ a b l0 l1 : ℝ, l0*a^2 ≤ l1*a^2 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  -- Original search retained for provenance:
  -- exact?
  exact fun a b l0 l1 a_1 => M049.NeoYMAssemblyInstances.join_step a b l0 l1 a_1
#print axioms neo_weighted_join_retrieval

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_weighted_join_simp_retry; exact historical source follows, not an active declaration.
-- theorem neo_weighted_join_simp_retry : ∀ a b l0 l1 : ℝ, l0*a^2 ≤ l1*a^2 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
--   simp_all
-- #print axioms neo_weighted_join_simp_retry

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_weighted_join_automation_retry; exact historical source follows, not an active declaration.
-- theorem neo_weighted_join_automation_retry : ∀ a b l0 l1 : ℝ, l0*a^2 ≤ l1*a^2 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
--   intros; aesop
-- #print axioms neo_weighted_join_automation_retry

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M051.neo_weighted_join_algebra_retry; exact historical source follows, not an active declaration.
-- theorem neo_weighted_join_algebra_retry : ∀ a b l0 l1 : ℝ, l0*a^2 ≤ l1*a^2 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
--   intros; gcongr
-- #print axioms neo_weighted_join_algebra_retry

end NeoYMSpectralFork

end
end MassGapArchive.M051

/-! Archive M052: evidence/neo-research-frontiers/ym-tournament/instances/NeoYMSpectralInstances.lean
Original Git blob 9cfd7e58f42b5a2202e923f64232f2ca3bb9206b. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M052
noncomputable section
namespace NeoYMSpectralInstances
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = d) (i j : Fin d)

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_sorted_spectrum_retrieval; exact historical source follows, not an active declaration.
-- theorem neo_sorted_spectrum_retrieval : Antitone (hT.eigenvalues hn) := by
--   solve_by_elim
-- #print axioms neo_sorted_spectrum_retrieval

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_sorted_spectrum_simplification; exact historical source follows, not an active declaration.
-- theorem neo_sorted_spectrum_simplification : Antitone (hT.eigenvalues hn) := by
--   simp
-- #print axioms neo_sorted_spectrum_simplification

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_sorted_spectrum_automation; exact historical source follows, not an active declaration.
-- theorem neo_sorted_spectrum_automation : Antitone (hT.eigenvalues hn) := by
--   aesop
-- #print axioms neo_sorted_spectrum_automation

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_sorted_spectrum_algebra; exact historical source follows, not an active declaration.
-- theorem neo_sorted_spectrum_algebra : Antitone (hT.eigenvalues hn) := by
--   intros; linarith
-- #print axioms neo_sorted_spectrum_algebra

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_eigenvector_action_retrieval; exact historical source follows, not an active declaration.
-- theorem neo_eigenvector_action_retrieval : T (hT.eigenvectorBasis hn i) = (hT.eigenvalues hn i : ℝ) • hT.eigenvectorBasis hn i := by
--   solve_by_elim
-- #print axioms neo_eigenvector_action_retrieval

set_option maxHeartbeats 100000 in
theorem neo_eigenvector_action_simplification : T (hT.eigenvectorBasis hn i) = (hT.eigenvalues hn i : ℝ) • hT.eigenvectorBasis hn i := by
  simp
#print axioms neo_eigenvector_action_simplification

set_option maxHeartbeats 100000 in
theorem neo_eigenvector_action_automation : T (hT.eigenvectorBasis hn i) = (hT.eigenvalues hn i : ℝ) • hT.eigenvectorBasis hn i := by
  aesop
#print axioms neo_eigenvector_action_automation

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_eigenvector_action_algebra; exact historical source follows, not an active declaration.
-- theorem neo_eigenvector_action_algebra : T (hT.eigenvectorBasis hn i) = (hT.eigenvalues hn i : ℝ) • hT.eigenvectorBasis hn i := by
--   intros; linarith
-- #print axioms neo_eigenvector_action_algebra

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_unit_eigenvector_retrieval; exact historical source follows, not an active declaration.
-- theorem neo_unit_eigenvector_retrieval : ‖hT.eigenvectorBasis hn i‖ = 1 := by
--   solve_by_elim
-- #print axioms neo_unit_eigenvector_retrieval

set_option maxHeartbeats 100000 in
theorem neo_unit_eigenvector_simplification : ‖hT.eigenvectorBasis hn i‖ = 1 := by
  simp
#print axioms neo_unit_eigenvector_simplification

set_option maxHeartbeats 100000 in
theorem neo_unit_eigenvector_automation : ‖hT.eigenvectorBasis hn i‖ = 1 := by
  aesop
#print axioms neo_unit_eigenvector_automation

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_unit_eigenvector_algebra; exact historical source follows, not an active declaration.
-- theorem neo_unit_eigenvector_algebra : ‖hT.eigenvectorBasis hn i‖ = 1 := by
--   intros; linarith
-- #print axioms neo_unit_eigenvector_algebra

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_orthogonal_pair_retrieval; exact historical source follows, not an active declaration.
-- theorem neo_orthogonal_pair_retrieval : i ≠ j → @inner ℝ E _ (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn j) = 0 := by
--   solve_by_elim
-- #print axioms neo_orthogonal_pair_retrieval

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_orthogonal_pair_simplification; exact historical source follows, not an active declaration.
-- theorem neo_orthogonal_pair_simplification : i ≠ j → @inner ℝ E _ (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn j) = 0 := by
--   simp
-- #print axioms neo_orthogonal_pair_simplification

set_option maxHeartbeats 100000 in
theorem neo_orthogonal_pair_automation : i ≠ j → @inner ℝ E _ (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn j) = 0 := by
  aesop
#print axioms neo_orthogonal_pair_automation

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_orthogonal_pair_algebra; exact historical source follows, not an active declaration.
-- theorem neo_orthogonal_pair_algebra : i ≠ j → @inner ℝ E _ (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn j) = 0 := by
--   intros; linarith
-- #print axioms neo_orthogonal_pair_algebra

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_coordinate_cancel_retrieval; exact historical source follows, not an active declaration.
-- theorem neo_coordinate_cancel_retrieval : ∀ u v : ℝ, v*u+(-u)*v=0 := by
--   solve_by_elim
-- #print axioms neo_coordinate_cancel_retrieval

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_coordinate_cancel_simplification; exact historical source follows, not an active declaration.
-- theorem neo_coordinate_cancel_simplification : ∀ u v : ℝ, v*u+(-u)*v=0 := by
--   simp
-- #print axioms neo_coordinate_cancel_simplification

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_coordinate_cancel_automation; exact historical source follows, not an active declaration.
-- theorem neo_coordinate_cancel_automation : ∀ u v : ℝ, v*u+(-u)*v=0 := by
--   aesop
-- #print axioms neo_coordinate_cancel_automation

set_option maxHeartbeats 100000 in
theorem neo_coordinate_cancel_algebra : ∀ u v : ℝ, v*u+(-u)*v=0 := by
  intros; ring
#print axioms neo_coordinate_cancel_algebra

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_weighted_upper_retrieval; exact historical source follows, not an active declaration.
-- theorem neo_weighted_upper_retrieval : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
--   solve_by_elim
-- #print axioms neo_weighted_upper_retrieval

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_weighted_upper_simplification; exact historical source follows, not an active declaration.
-- theorem neo_weighted_upper_simplification : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
--   simp
-- #print axioms neo_weighted_upper_simplification

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_weighted_upper_automation; exact historical source follows, not an active declaration.
-- theorem neo_weighted_upper_automation : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
--   aesop
-- #print axioms neo_weighted_upper_automation

-- set_option maxHeartbeats 100000 in
-- NATIVE REJECTED ARCHIVE: M052.neo_weighted_upper_algebra; exact historical source follows, not an active declaration.
-- theorem neo_weighted_upper_algebra : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
--   intros; linarith
-- #print axioms neo_weighted_upper_algebra

end NeoYMSpectralInstances

end
end MassGapArchive.M052

/-! Archive M053: evidence/neo-research-frontiers/ym-tournament/instances/NeoYMVerifiedInstances.lean
Original Git blob 0b431e08e24699301f2ece2fa758cf3a00d71605. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M053
noncomputable section
namespace NeoYMVerifiedInstances
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = d) (i j : Fin d)


theorem verified_eigenvector_action : T (hT.eigenvectorBasis hn i) = (hT.eigenvalues hn i : ℝ) • hT.eigenvectorBasis hn i := by
  aesop
#print axioms verified_eigenvector_action

theorem verified_unit_eigenvector : ‖hT.eigenvectorBasis hn i‖ = 1 := by
  aesop
#print axioms verified_unit_eigenvector

theorem verified_orthogonal_pair : i ≠ j → @inner ℝ E _ (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn j) = 0 := by
  aesop
#print axioms verified_orthogonal_pair

theorem verified_coordinate_cancel : ∀ u v : ℝ, v*u+(-u)*v=0 := by
  intros; ring
#print axioms verified_coordinate_cancel

theorem verified_sorted_spectrum : Antitone (hT.eigenvalues hn) := by
  -- Original search retained for provenance:
  -- exact?
  exact M051.NeoYMSpectralFork.neo_ordered_retry_retrieval hT hn
#print axioms verified_sorted_spectrum

theorem sq_step : ∀ a : ℝ, 0 ≤ a^2 := by
  -- Original search retained for provenance:
  -- exact?
  exact fun a => M049.NeoYMAssemblyInstances.sq_step a
#print axioms sq_step

theorem mul_step : ∀ a b z : ℝ, a ≤ b → 0 ≤ z → a*z ≤ b*z := by
  intros; nlinarith
#print axioms mul_step

theorem join_step : ∀ a b l0 l1 : ℝ, l0*a^2 ≤ l1*a^2 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  -- Original search retained for provenance:
  -- intros; rw [mul_add]; exact? 
  intros; rw [mul_add]; expose_names; exact add_le_add_left h (l1 * b ^ 2)
#print axioms join_step


theorem verified_weighted_upper : ∀ a b l0 l1 : ℝ, l0 ≤ l1 → l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  intros; solve_by_elim [join_step,mul_step,sq_step]
#print axioms verified_weighted_upper

end NeoYMVerifiedInstances

end
end MassGapArchive.M053

/-! Archive M054: evidence/neo-research-frontiers/ym-tournament/instances/YangMillsToyComplete.lean
Original Git blob 6a8b2bcc81aec777238b70ebfde2d0066a2ae3f4. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M054

/-!
Author: Uncle Ted.
Uniform finite-cutoff quadratic-form lower bound on the codimension-one
subspace of a real tridiagonal toy Hamiltonian with x(0)=0.
This is not the four-dimensional Yang–Mills lattice or continuum construction.
-/
noncomputable section
namespace YangMillsToyChain
def weight (n : ℕ) : ℝ := if n ≤ 2 then 1/5 else 1
def normSq (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => normSq x n + x (n+1)^2
def energy (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => energy x n + ((n:ℝ)+1)*((n:ℝ)+3)*x (n+1)^2 - 2*x n*x (n+1)

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  split <;> norm_num

theorem edge_bound (n : ℕ) (x y : ℝ) :
    2*x*y ≤ weight n*x^2 + (1/weight n)*y^2 := by
  by_cases h : n ≤ 2
  · simp only [weight, ite_eq_left h]
    norm_num
    nlinarith [sq_nonneg (x-5*y)]
  · simp only [weight, ite_eq_right h]
    norm_num
    nlinarith [sq_nonneg (x-y)]

theorem row_bound (n : ℕ) (hn : 1 ≤ n) :
    (14/5:ℝ) + weight (n+1) + 1/weight n ≤ ((n:ℝ)+1)*((n:ℝ)+3) := by
  by_cases h1 : n = 1
  · subst n
    norm_num [weight]
  by_cases h2 : n = 2
  · subst n
    norm_num [weight]
  have h3 : 3 ≤ n := by omega
  have h4 : ¬ n ≤ 2 := by omega
  have h5 : ¬ n+1 ≤ 2 := by omega
  simp only [weight, ite_eq_right h4, ite_eq_right h5]
  have hr : (3:ℝ) ≤ n := by exact_mod_cast h3
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (n:ℝ)+7 by linarith)]

theorem chain_with_credit (x : ℕ → ℝ) (hx : x 0 = 0) (n : ℕ) :
    (14/5:ℝ)*normSq x n + weight n*x n^2 ≤ energy x n := by
  induction n with
  | zero => simp [normSq, energy, hx]
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      norm_num [normSq, energy, weight, hx]
      nlinarith
    have hn : 1 ≤ n := by omega
    have he := edge_bound n (x n) (x (n+1))
    have hrow := mul_le_mul_of_nonneg_right (row_bound n hn) (sq_nonneg (x (n+1)))
    simp only [normSq, energy]
    linarith only [ih, he, hrow]

theorem uniform_cutoff_form (x : ℕ → ℝ) (hx : x 0 = 0) (n : ℕ) :
    (14/5:ℝ)*normSq x n ≤ energy x n := by
  have h := chain_with_credit x hx n
  have hc := mul_nonneg (weight_nonneg n) (sq_nonneg (x n))
  linarith

#print axioms weight_nonneg
#print axioms edge_bound
#print axioms row_bound
#print axioms chain_with_credit
#print axioms uniform_cutoff_form
end YangMillsToyChain


/-!
Author: Uncle Ted.
Atomic two-eigenvector variational comparison used in the finite-chain
model. Spectral expansion and lowest-eigenvalue variational inputs are
explicit, standard linear algebra obligations; no mass-gap assumption.
-/
namespace YangMillsToySpectralBridge

theorem cancel_coordinate (u v : ℝ) : v*u+(-u)*v=0 := by ring

theorem coefficient_nonzero (u v : ℝ) (hu : u ≠ 0) :
    0 < v^2+(-u)^2 := by
  have hp : 0 < u^2 := sq_pos_of_ne_zero hu
  nlinarith [sq_nonneg v]

theorem weighted_upper (a b l0 l1 : ℝ) (h : l0 ≤ l1) :
    l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  have hm := mul_le_mul_of_nonneg_right h (sq_nonneg a)
  nlinarith

theorem lower_second_eigenvalue (u v l0 l1 c : ℝ)
    (hord : l0 ≤ l1)
    (hform : ∀ a b : ℝ, a*u+b*v=0 →
      c*(a^2+b^2) ≤ l0*a^2+l1*b^2) :
    c ≤ l1 := by
  by_cases hu : u=0
  · have h := hform 1 0 (by simp [hu])
    norm_num at h
    exact h.trans hord
  · have h := hform v (-u) (cancel_coordinate u v)
    have hupper := weighted_upper v (-u) l0 l1 hord
    exact le_of_mul_le_mul_right (h.trans hupper) (coefficient_nonzero u v hu)

theorem bound_ground_from_trial (l0 : ℝ)
    (htrial : l0*(1+(151/500:ℝ)^2) ≤
      3*(151/500:ℝ)^2-2*(151/500:ℝ)) :
    l0 ≤ -(82597/272801:ℝ) := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+(151/500:ℝ)^2 by norm_num)
  norm_num at htrial ⊢
  linarith

theorem conditional_finite_gap (u v l0 l1 : ℝ)
    (hord : l0 ≤ l1)
    (hform : ∀ a b : ℝ, a*u+b*v=0 →
      (14/5:ℝ)*(a^2+b^2) ≤ l0*a^2+l1*b^2)
    (htrial : l0*(1+(151/500:ℝ)^2) ≤
      3*(151/500:ℝ)^2-2*(151/500:ℝ)) :
    (4232199/1364005:ℝ) ≤ l1-l0 := by
  have h1 := lower_second_eigenvalue u v l0 l1 (14/5) hord hform
  have h0 := bound_ground_from_trial l0 htrial
  linarith

#print axioms cancel_coordinate
#print axioms coefficient_nonzero
#print axioms weighted_upper
#print axioms lower_second_eigenvalue
#print axioms bound_ground_from_trial
#print axioms conditional_finite_gap
end YangMillsToySpectralBridge

namespace YangMillsToyComplete
open YangMillsToyChain YangMillsToySpectralBridge

def fullNorm (x : ℕ → ℝ) (n : ℕ) : ℝ := x 0^2 + normSq x n
def combination (u v : ℕ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  a*u k+b*v k
def trial (k : ℕ) : ℝ := if k=0 then 1 else if k=1 then 151/500 else 0

theorem trial_zero : trial 0 = 1 := by norm_num [trial]
theorem trial_one : trial 1 = 151/500 := by norm_num [trial]
theorem trial_tail (n : ℕ) (hn : 2 ≤ n) : trial n = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [trial, h0, h1]

theorem trial_norm (n : ℕ) (hn : 1 ≤ n) :
    normSq trial n = (151/500:ℝ)^2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n; simp [normSq, trial_one]
    · have hp : 1 ≤ n := by omega
      have ht : trial (n+1)=0 := trial_tail (n+1) (by omega)
      simp [normSq, ih hp, ht]

theorem trial_energy (n : ℕ) (hn : 1 ≤ n) :
    energy trial n = 3*(151/500:ℝ)^2-2*(151/500:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n; norm_num [energy, trial_zero, trial_one]
    · have hp : 1 ≤ n := by omega
      have ht : trial (n+1)=0 := trial_tail (n+1) (by omega)
      simp [energy, ih hp, ht]

-- Orthogonal eigenvectors provide the two expansion identities and the
-- ground eigenvalue provides the variational inequality. They do not
-- assume a positive gap. A concrete Hamiltonian eigenbasis remains to
-- be identified with these finite-sequence forms.
theorem finite_chain_gap_from_spectral_data
    (n : ℕ) (hn : 1 ≤ n) (u v : ℕ → ℝ) (l0 l1 : ℝ)
    (hord : l0 ≤ l1)
    (hNorm : ∀ a b, fullNorm (combination u v a b) n = a^2+b^2)
    (hEnergy : ∀ a b, energy (combination u v a b) n = l0*a^2+l1*b^2)
    (hGround : ∀ x, l0*fullNorm x n ≤ energy x n) :
    (4232199/1364005:ℝ) ≤ l1-l0 := by
  apply conditional_finite_gap (u 0) (v 0) l0 l1 hord
  · intro a b hz
    have hx : combination u v a b 0 = 0 := hz
    have h := uniform_cutoff_form (combination u v a b) hx n
    have hN := hNorm a b
    simp only [fullNorm, hx, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add] at hN
    rw [← hN, ← hEnergy a b]
    exact h
  · have h := hGround trial
    rw [fullNorm, trial_zero, trial_norm n hn, trial_energy n hn] at h
    norm_num at h ⊢
    exact h

#print axioms trial_zero
#print axioms trial_one
#print axioms trial_tail
#print axioms trial_norm
#print axioms trial_energy
#print axioms finite_chain_gap_from_spectral_data
end YangMillsToyComplete

end
end MassGapArchive.M054

/-! Archive M055: evidence/neo-research-frontiers/ym-tournament/instances/YangMillsToySpectralBridge.lean
Original Git blob ee54b8362166553b87b23fbba8be9b09becfb478. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M055

/-!
Author: Uncle Ted.
Atomic two-eigenvector variational comparison used in the finite-chain
model. Spectral expansion and lowest-eigenvalue variational inputs are
explicit, standard linear algebra obligations; no mass-gap assumption.
-/
namespace YangMillsToySpectralBridge

theorem cancel_coordinate (u v : ℝ) : v*u+(-u)*v=0 := by ring

theorem coefficient_nonzero (u v : ℝ) (hu : u ≠ 0) :
    0 < v^2+(-u)^2 := by
  have hp : 0 < u^2 := sq_pos_of_ne_zero hu
  nlinarith [sq_nonneg v]

theorem weighted_upper (a b l0 l1 : ℝ) (h : l0 ≤ l1) :
    l0*a^2+l1*b^2 ≤ l1*(a^2+b^2) := by
  have hm := mul_le_mul_of_nonneg_right h (sq_nonneg a)
  nlinarith

theorem lower_second_eigenvalue (u v l0 l1 c : ℝ)
    (hord : l0 ≤ l1)
    (hform : ∀ a b : ℝ, a*u+b*v=0 →
      c*(a^2+b^2) ≤ l0*a^2+l1*b^2) :
    c ≤ l1 := by
  by_cases hu : u=0
  · have h := hform 1 0 (by simp [hu])
    norm_num at h
    exact h.trans hord
  · have h := hform v (-u) (cancel_coordinate u v)
    have hupper := weighted_upper v (-u) l0 l1 hord
    exact le_of_mul_le_mul_right (h.trans hupper) (coefficient_nonzero u v hu)

theorem bound_ground_from_trial (l0 : ℝ)
    (htrial : l0*(1+(151/500:ℝ)^2) ≤
      3*(151/500:ℝ)^2-2*(151/500:ℝ)) :
    l0 ≤ -(82597/272801:ℝ) := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+(151/500:ℝ)^2 by norm_num)
  norm_num at htrial ⊢
  linarith

theorem conditional_finite_gap (u v l0 l1 : ℝ)
    (hord : l0 ≤ l1)
    (hform : ∀ a b : ℝ, a*u+b*v=0 →
      (14/5:ℝ)*(a^2+b^2) ≤ l0*a^2+l1*b^2)
    (htrial : l0*(1+(151/500:ℝ)^2) ≤
      3*(151/500:ℝ)^2-2*(151/500:ℝ)) :
    (4232199/1364005:ℝ) ≤ l1-l0 := by
  have h1 := lower_second_eigenvalue u v l0 l1 (14/5) hord hform
  have h0 := bound_ground_from_trial l0 htrial
  linarith

#print axioms cancel_coordinate
#print axioms coefficient_nonzero
#print axioms weighted_upper
#print axioms lower_second_eigenvalue
#print axioms bound_ground_from_trial
#print axioms conditional_finite_gap
end YangMillsToySpectralBridge

end MassGapArchive.M055

/-! PORTABILITY ARCHIVE M056: source requires an external restored reference module unavailable in standard Mathlib. Entire prior source is retained below, inactive. Its previously proven local-reference statements are not removed from the research provenance or asserted as Mathlib-only theorems. -/
-- /-! Archive M056: evidence/neo-wilson-backward-20-million-v1/dispatch_worker_1.lean
-- Original Git blob ce21a5142b73e4c54077c5f388c11e65dc6ef787. Redundant imports lifted; source statements/proofs preserved.
-- Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
-- namespace MassGapArchive.M056
-- 
-- /-! Author: Uncle Ted.
-- Structural training templates. These are local algebra and finite-sum
-- building blocks, not held-out exam questions or a physical Wilson estimate. -/
-- open scoped BigOperators
-- namespace YMTransfer.Training
-- 
-- -- ORDER_SPLIT_MIN + LINEAR_ARITH
-- theorem reciprocal_floor (v u L : ℝ)
--     (hvu : v ≤ L*u) (huv : u ≤ L*v) :
--     u+v ≤ (1+L)*min u v := by
--   by_cases huv' : u ≤ v
--   · rw [min_eq_left huv']
--     nlinarith
--   · rw [min_eq_right (le_of_not_ge huv')]
--     nlinarith
-- 
-- -- FINITE_SUM_MONOTONE + SUM_ADD + SCALAR_FACTOR
-- theorem restricted_mass_floor {Z : Type*} [Fintype Z]
--     (L s : ℝ) (v u : Z → ℝ)
--     (hstay₂ : s ≤ ∑ z, v z)
--     (hstay₁ : s ≤ ∑ z, u z)
--     (hratio₂ : ∀ z, v z ≤ L*u z)
--     (hratio₁ : ∀ z, u z ≤ L*v z) :
--     2*s ≤ (1+L)*(∑ z, min (u z) (v z)) := by
--   calc
--     _ ≤ (∑ z, u z)+(∑ z, v z) := by linarith
--     _ = ∑ z, (u z + v z) := by rw [Finset.sum_add_distrib]
--     _ ≤ ∑ z, (1+L)*min (u z) (v z) :=
--       Finset.sum_le_sum fun z _ => reciprocal_floor (v z) (u z) L (hratio₂ z) (hratio₁ z)
--     _ = _ := by rw [Finset.mul_sum]
-- 
-- -- ZERO_MASS + SINGLE_LE_SUM
-- theorem zero_loading {Z : Type*} [Fintype Z]
--     (z : Z) (m : Z → ℝ)
--     (hs : (∑ j, m j) = 0) (hm : ∀ j, 0 ≤ m j) :
--     m z = 0 := by
--   have h : m z ≤ ∑ j, m j :=
--     Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ z)
--   rw [hs] at h
--   exact le_antisymm h (hm z)
-- 
-- -- POSITIVE_DENOMINATORS + CROSS_PRODUCT + NONNEG_MULTIPLIER
-- theorem ratio_payload_bound (cap mass α total payload : ℝ)
--     (hmass : 0 ≤ mass) (hcap : 0 ≤ cap)
--     (hα : 0 < α) (hαtotal : α ≤ total)
--     (hp : payload ≤ cap) :
--     mass*(payload/total) ≤ mass*(cap/α) := by
--   have htotal : 0 < total := hα.trans_le hαtotal
--   have hcross : payload*α ≤ cap*total :=
--     (mul_le_mul_of_nonneg_right hp hα.le).trans
--       (mul_le_mul_of_nonneg_left hαtotal hcap)
--   exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ htotal hα).2 hcross) hmass
-- 
-- -- FINITE_SUM_MONOTONE + NONNEG_MULTIPLIER + SCALAR_FACTOR
-- theorem edge_weight_budget {E : Type*} [Fintype E]
--     (load weight budget : E → ℝ) (C : ℝ)
--     (hw : ∀ e, 0 ≤ weight e)
--     (hcap : ∀ e, load e ≤ C * budget e) :
--     (∑ e, weight e * load e) ≤ C*(∑ e, weight e * budget e) := by
--   calc
--     _ ≤ ∑ e, weight e*(C*budget e) :=
--       Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hcap e) (hw e)
--     _ = _ := by
--       rw [Finset.mul_sum]
--       apply Finset.sum_congr rfl
--       intro e _
--       ring
-- 
-- -- FINITE_SUM_MONOTONE + SQUARE_NONNEG + LINEAR_ARITH
-- theorem weighted_midpoint_budget {Z : Type*} [Fintype Z]
--     (right mid left weight : Z → ℝ)
--     (hw : ∀ z, 0 ≤ weight z) :
--     (∑ z, weight z*(left z-right z)^2) ≤
--       2*(∑ z, weight z*((left z-mid z)^2+(mid z-right z)^2)) := by
--   calc
--     _ ≤ ∑ z, weight z*(2*((left z-mid z)^2+(mid z-right z)^2)) := by
--       apply Finset.sum_le_sum
--       intro z _
--       apply mul_le_mul_of_nonneg_left _ (hw z)
--       nlinarith [sq_nonneg (left z+right z-2*mid z)]
--     _ = _ := by
--       rw [Finset.mul_sum]
--       apply Finset.sum_congr rfl
--       intro z _
--       ring
-- 
-- end YMTransfer.Training
-- 
-- 
-- /-! Author: Uncle Ted.
-- Spectral/correlation curriculum: exact nonnegative finite spectral mixtures.
-- These lemmas are not the Wilson correlation estimate or a Yang–Mills gap.
-- Only autocovariance/positive spectral weights are used; cancellation in
-- signed cross-correlations cannot justify a spectral lower edge. -/
-- open Filter Topology
-- open scoped BigOperators
-- namespace NeoYMSpectralCurriculum
-- 
-- /-- A positive spectral coefficient cannot hide a slower geometric rate
-- behind an arbitrary finite prefactor, provided the bound holds for all n. -/
-- theorem one_mode_rate {w eig r C : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
--     (h : ∀ n : ℕ, w * eig^n ≤ C * r^n) : eig ≤ r := by
--   by_contra! hlt
--   have heig : 0 < eig := hr.trans_lt hlt
--   have hratio : r / eig < 1 := (div_lt_one heig).mpr hlt
--   have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr heig.le) hratio
--   have hlimC : Tendsto (fun n : ℕ => C * (r / eig)^n) atTop (𝓝 0) := by
--     simpa using tendsto_const_nhds.mul hlim
--   have hlo (n : ℕ) : w ≤ C * (r / eig)^n := by
--     rw [div_pow, ← mul_div_assoc]
--     exact (le_div_iff₀ (pow_pos heig n)).mpr (h n)
--   exact hw.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlimC (Eventually.of_forall hlo))
-- 
-- theorem one_mode_eventual_rate {w eig r C : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
--     (h : ∀ᶠ n : ℕ in atTop, w * eig^n ≤ C * r^n) : eig ≤ r := by
--   by_contra! hlt
--   have heig : 0 < eig := hr.trans_lt hlt
--   have hratio : r / eig < 1 := (div_lt_one heig).mpr hlt
--   have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr heig.le) hratio
--   have hlimC : Tendsto (fun n : ℕ => C * (r / eig)^n) atTop (𝓝 0) := by
--     simpa using tendsto_const_nhds.mul hlim
--   have hlo : ∀ᶠ n : ℕ in atTop, w ≤ C * (r / eig)^n := by
--     filter_upwards [h] with n hn
--     rw [div_pow, ← mul_div_assoc]
--     exact (le_div_iff₀ (pow_pos heig n)).mpr hn
--   exact hw.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlimC hlo)
-- 
-- /-- Every positive-weight eigencomponent inherits a common covariance
-- decay envelope; no assumption that every eigencomponent has positive weight. -/
-- theorem finite_power_mixture_rate {I : Type*} [Fintype I]
--     (w eig : I → ℝ) (r C : ℝ) (hw : ∀ i, 0 ≤ w i)
--     (heig : ∀ i, 0 ≤ eig i) (hr : 0 ≤ r)
--     (h : ∀ n : ℕ, (∑ i, w i * (eig i)^n) ≤ C * r^n) :
--     ∀ i, 0 < w i → eig i ≤ r := by
--   classical
--   intro i hi
--   apply one_mode_rate hi hr
--   intro n
--   exact (Finset.single_le_sum (f := fun j => w j * (eig j)^n)
--     (fun j _ => mul_nonneg (hw j) (pow_nonneg (heig j) _))
--     (Finset.mem_univ i)).trans (h n)
-- 
-- /-- Converse: total spectral weight is a valid prefactor. -/
-- theorem finite_power_mixture_envelope {I : Type*} [Fintype I]
--     (w eig : I → ℝ) (r : ℝ) (hw : ∀ i, 0 ≤ w i)
--     (heig : ∀ i, 0 ≤ eig i) (_hr : 0 ≤ r)
--     (h : ∀ i, 0 < w i → eig i ≤ r) (n : ℕ) :
--     (∑ i, w i * (eig i)^n) ≤ (∑ i, w i) * r^n := by
--   classical
--   rw [Finset.sum_mul]
--   apply Finset.sum_le_sum
--   intro i _
--   by_cases hz : w i = 0
--   · simp [hz]
--   · exact mul_le_mul_of_nonneg_left
--       (pow_le_pow_left₀ (heig i) (h i (lt_of_le_of_ne (hw i) (Ne.symm hz))) n) (hw i)
-- 
-- /-- Equivalent finite transfer spectral criterion, exact all-time decay. -/
-- theorem finite_power_mixture_iff {I : Type*} [Fintype I]
--     (w eig : I → ℝ) (r : ℝ) (hw : ∀ i, 0 ≤ w i)
--     (heig : ∀ i, 0 ≤ eig i) (hr : 0 ≤ r) :
--     (∃ C : ℝ, ∀ n : ℕ, (∑ i, w i * (eig i)^n) ≤ C * r^n) ↔
--     (∀ i, 0 < w i → eig i ≤ r) := by
--   constructor
--   · rintro ⟨C, h⟩
--     exact finite_power_mixture_rate w eig r C hw heig hr h
--   · intro h
--     exact ⟨∑ i, w i, finite_power_mixture_envelope w eig r hw heig hr h⟩
-- 
-- /-- Euclidean physical-time 2na autocovariances and nonnegative spectral
-- weights: a common exponential mass rate excludes all visible lower energies. -/
-- theorem finite_energy_covariance_iff {I : Type*} [Fintype I]
--     (w E : I → ℝ) (a m : ℝ) (ha : 0 < a) (hw : ∀ i, 0 ≤ w i) :
--     (∃ C : ℝ, ∀ n : ℕ,
--       (∑ i, w i * Real.exp ((n:ℝ) * (-(2*a*E i)))) ≤
--         C * Real.exp ((n:ℝ) * (-(2*a*m)))) ↔
--     (∀ i, 0 < w i → m ≤ E i) := by
--   simp only [Real.exp_natCast_mul]
--   rw [finite_power_mixture_iff w (fun i => Real.exp (-(2*a*E i)))
--     (Real.exp (-(2*a*m))) hw (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le]
--   constructor
--   · intro h i hi
--     have he := Real.exp_le_exp.mp (h i hi)
--     by_contra! hn
--     have hh := mul_pos (show 0 < 2*a by positivity) (sub_pos.mpr hn)
--     nlinarith
--   · intro h i hi
--     apply Real.exp_le_exp.mpr
--     have hh := mul_nonneg (show 0 ≤ 2*a by positivity) (sub_nonneg.mpr (h i hi))
--     nlinarith
-- 
-- end NeoYMSpectralCurriculum
-- 
-- 
-- /-!
-- Author: Uncle Ted.
-- Actual archived Wilson reference Doob row and projected-cell escape formula.
-- The missing physical lower bound is left explicit; these are conditional
-- deductions on the original kernel, not a synthetic replacement.
-- -/
-- open MeasureTheory ProbabilityTheory Set Filter
-- open scoped ProbabilityTheory ENNReal BigOperators
-- noncomputable section
-- namespace NeoWilsonDoobEscape
-- 
-- section Projected
-- variable {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
-- variable {π : Measure X} [IsProbabilityMeasure π]
-- variable (C : YM.Variance.Cells π I) (K : Kernel X X) [IsMarkovKernel K]
-- 
-- /-- Actual set of configurations belonging to selected matching cells. -/
-- def cellUnion (G : Finset I) : Set X := C.label ⁻¹' (G : Set I)
-- 
-- omit [Fintype I] [DecidableEq I] [IsProbabilityMeasure π] in
-- theorem cellUnion_measurable (G : Finset I) : MeasurableSet (cellUnion C G) := by
--   unfold cellUnion
--   rw [C.label_preimage]
--   exact G.measurableSet_biUnion fun i _ => C.meas i
-- 
-- omit [Fintype I] [DecidableEq I] in
-- /-- Exact archive projected mass-flow formula with no division by a point mass. -/
-- theorem projected_row_mass (i : I) (G : Finset I) :
--     C.mass i * (∑ j ∈ G, C.projected K i j) =
--       (π ⊗ₘ K).real (C.cell i ×ˢ cellUnion C G) := by
--   have h := C.union_flow K ({i} : Finset I) G
--   simp only [Finset.coe_singleton, C.label_fiber, Finset.sum_singleton, ← Finset.mul_sum] at h
--   exact h.symm
-- 
-- omit [Fintype I] [DecidableEq I] in
-- /-- Disintegrate the true edge law over the positive-mass conditioning cell. -/
-- theorem projected_row_disintegration (i : I) (G : Finset I) :
--     (∑ j ∈ G, C.projected K i j) =
--       (∫⁻ x in C.cell i, K x (cellUnion C G) ∂π).toReal / C.mass i := by
--   have h := projected_row_mass C K i G
--   unfold Measure.real at h
--   rw [Measure.compProd_apply_prod (C.meas i) (cellUnion_measurable C G)] at h
--   apply (eq_div_iff (C.mass_pos i).ne').2
--   linarith [mul_comm (C.mass i) (∑ j ∈ G, C.projected K i j)]
-- 
-- omit [Fintype I] [DecidableEq I] in
-- /-- The weakest convenient input is the conditional integrated row bound;
--     no lower bound on individual fine states is necessary. -/
-- theorem projected_escape_of_integrated_bound (i : I) (G : Finset I) {ε : ℝ}
--     (hε : 0 ≤ ε)
--     (h : ENNReal.ofReal ε * π (C.cell i) ≤
--       ∫⁻ x in C.cell i, K x (cellUnion C G) ∂π) :
--     ε ≤ ∑ j ∈ G, C.projected K i j := by
--   rw [← Measure.compProd_apply_prod (C.meas i) (cellUnion_measurable C G)] at h
--   have hr := ENNReal.toReal_mono (measure_ne_top (π ⊗ₘ K) _) h
--   rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] at hr
--   change ε * C.mass i ≤ (π ⊗ₘ K).real (C.cell i ×ˢ cellUnion C G) at hr
--   rw [← projected_row_mass C K i G] at hr
--   exact le_of_mul_le_mul_right (by simpa [mul_comm] using hr) (C.mass_pos i)
-- 
-- omit [Fintype I] [DecidableEq I] in
-- theorem projected_escape_of_ae_bound (i : I) (G : Finset I) {ε : ℝ}
--     (hε : 0 ≤ ε)
--     (h : ∀ᵐ x ∂π.restrict (C.cell i), ENNReal.ofReal ε ≤ K x (cellUnion C G)) :
--     ε ≤ ∑ j ∈ G, C.projected K i j := by
--   apply projected_escape_of_integrated_bound C K i G hε
--   calc
--     _ = ∫⁻ _ in C.cell i, ENNReal.ofReal ε ∂π := by rw [lintegral_const, Measure.restrict_apply_univ]
--     _ ≤ _ := lintegral_mono_ae h
-- 
-- end Projected
-- 
-- section Doob
-- variable {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
-- variable (μ : Measure X) [IsProbabilityMeasure μ]
-- variable (Ω : X → ℝ) (k : X × X → ℝ)
-- variable (hΩ : Measurable Ω) (hk : Measurable k)
-- variable [IsProbabilityMeasure (YM.Doob.law μ Ω)]
-- 
-- /-- Actual destination-ground-state-weighted Wilson row measure. -/
-- def weightedRow (x : X) (D : Set X) : ℝ≥0∞ :=
--   ∫⁻ y in D, ENNReal.ofReal (Ω y * k (x,y)) ∂μ
-- 
-- omit [IsProbabilityMeasure μ] [IsProbabilityMeasure (YM.Doob.law μ Ω)] in
-- include hΩ hk in
-- /-- The source-state Ω(x) cancels in ratios within a row. The destination
--     Ω(y) remains, so gauge invariance/strict positivity alone is insufficient. -/
-- theorem doob_weighted_row_identity (x : X) (D : Set X) (hx : 0 < Ω x) :
--     (∫⁻ y in D, YM.Doob.transitionDensity Ω k x y ∂μ) =
--       ENNReal.ofReal (1 / Ω x) * weightedRow μ Ω k x D := by
--   have hm : Measurable (fun y => ENNReal.ofReal (Ω y * k (x,y))) :=
--     (hΩ.mul (hk.comp measurable_prodMk_left)).ennreal_ofReal
--   unfold weightedRow
--   rw [← lintegral_const_mul _ hm]
--   apply lintegral_congr
--   intro y
--   rw [YM.Doob.transitionDensity, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Ω x)]
--   congr 1
--   ring
-- 
-- omit [IsProbabilityMeasure μ] [IsProbabilityMeasure (YM.Doob.law μ Ω)] in
-- include hΩ hk in
-- /-- A destination-weighted relative-row lower bound implies the original
--     Doob row probability lower bound, with source amplitude cancelled. -/
-- theorem doob_escape_of_relative_weighted_row (x : X) (D : Set X) (hx : 0 < Ω x)
--     (hnorm : (∫⁻ y, YM.Doob.transitionDensity Ω k x y ∂μ) = 1)
--     (e : ℝ≥0∞)
--     (hrel : e * weightedRow μ Ω k x Set.univ ≤ weightedRow μ Ω k x D) :
--     e ≤ ∫⁻ y in D, YM.Doob.transitionDensity Ω k x y ∂μ := by
--   have htot := doob_weighted_row_identity μ Ω k hΩ hk x Set.univ hx
--   rw [Measure.restrict_univ, hnorm] at htot
--   calc
--     e = e * 1 := by simp
--     _ = e * (ENNReal.ofReal (1 / Ω x) * weightedRow μ Ω k x Set.univ) := by rw [← htot]
--     _ = ENNReal.ofReal (1 / Ω x) * (e * weightedRow μ Ω k x Set.univ) := by ac_rfl
--     _ ≤ ENNReal.ofReal (1 / Ω x) * weightedRow μ Ω k x D := by gcongr
--     _ = _ := (doob_weighted_row_identity μ Ω k hΩ hk x D hx).symm
-- 
-- variable (rows : ∀ᵐ x ∂μ, (∫⁻ y, YM.Doob.transitionDensity Ω k x y ∂μ) = 1)
-- variable (pos : ∀ᵐ x ∂μ, 0 < Ω x)
-- variable (C : YM.Variance.Cells (YM.Doob.law μ Ω) I)
-- 
-- omit [Fintype I] [DecidableEq I] in
-- include rows pos in
-- /-- Exact source Doob edge density / stationary cell mass ratio. -/
-- theorem projected_doob_edge_ratio (i : I) (G : Finset I) :
--     (∑ j ∈ G, C.projected (YM.Doob.transition μ Ω k hΩ hk) i j) =
--       (((μ.prod μ).withDensity (YM.Doob.edgeDensity Ω k)).real
--         (C.cell i ×ˢ cellUnion C G)) / C.mass i := by
--   have h := projected_row_mass C (YM.Doob.transition μ Ω k hΩ hk) i G
--   rw [YM.Doob.transition_edge μ Ω k hΩ hk rows pos] at h
--   apply (eq_div_iff (C.mass_pos i).ne').2
--   linarith [mul_comm (C.mass i) (∑ j ∈ G, C.projected (YM.Doob.transition μ Ω k hΩ hk) i j)]
-- 
-- omit [Fintype I] [DecidableEq I] in
-- include rows in
-- /-- Actual cell-averaged Doob row: the fallback rows are a.e. irrelevant
--     under the vacuum law because it is absolutely continuous to base Haar. -/
-- theorem projected_doob_disintegration (i : I) (G : Finset I) :
--     (∑ j ∈ G, C.projected (YM.Doob.transition μ Ω k hΩ hk) i j) =
--       (∫⁻ x in C.cell i, ∫⁻ y in cellUnion C G,
--         YM.Doob.transitionDensity Ω k x y ∂μ ∂YM.Doob.law μ Ω).toReal / C.mass i := by
--   rw [projected_row_disintegration C (YM.Doob.transition μ Ω k hΩ hk) i G]
--   congr 2
--   apply lintegral_congr_ae
--   have h := (YM.Doob.law_ac μ Ω).ae_le (YM.Doob.transition_ae μ Ω k hΩ hk rows)
--   filter_upwards [ae_restrict_of_ae h] with x hx
--   rw [hx, withDensity_apply _ (cellUnion_measurable C G)]
-- 
-- omit [Fintype I] [DecidableEq I] in
-- include rows pos in
-- /-- Physical sufficient condition as an actual source row inequality,
--     allowing any regulator-dependent good-cell set G. -/
-- theorem projected_doob_escape_of_relative_rows (i : I) (G : Finset I) {ε : ℝ}
--     (hε : 0 ≤ ε)
--     (hrel : ∀ᵐ x ∂(YM.Doob.law μ Ω).restrict (C.cell i),
--       ENNReal.ofReal ε * weightedRow μ Ω k x Set.univ ≤
--         weightedRow μ Ω k x (cellUnion C G)) :
--     ε ≤ ∑ j ∈ G, C.projected (YM.Doob.transition μ Ω k hΩ hk) i j := by
--   apply projected_escape_of_ae_bound C (YM.Doob.transition μ Ω k hΩ hk) i G hε
--   have hrow := (YM.Doob.law_ac μ Ω).ae_le rows
--   have hpos := (YM.Doob.law_ac μ Ω).ae_le pos
--   have hae := (YM.Doob.law_ac μ Ω).ae_le (YM.Doob.transition_ae μ Ω k hΩ hk rows)
--   filter_upwards [ae_restrict_of_ae hrow, ae_restrict_of_ae hpos, ae_restrict_of_ae hae, hrel]
--     with x hn hp ht hr
--   rw [ht, withDensity_apply _ (cellUnion_measurable C G)]
--   exact doob_escape_of_relative_weighted_row μ Ω k hΩ hk x (cellUnion C G) hp hn _ hr
-- 
-- end Doob
-- 
-- section DefectThreshold
-- variable {I : Type*} [Fintype I] [DecidableEq I]
-- 
-- /-- Cells with bounded nonnegative defect fraction; not the vanishingly rare
--     event that every plaquette is good. -/
-- def goodCells (d : I → ℝ) (s : ℝ) : Finset I :=
--   Finset.univ.filter fun j => d j ≤ s
-- 
-- /-- Finite probability Markov inequality in the actual cell weights. -/
-- theorem defect_threshold_mass (w d : I → ℝ) (s u : ℝ)
--     (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1)
--     (hd : ∀ j, 0 ≤ d j) (hs : 0 < s)
--     (hu : ∑ j, w j * d j ≤ u) :
--     1-u/s ≤ ∑ j ∈ goodCells d s, w j := by
--   classical
--   let G := goodCells d s
--   have hsplit : (∑ j ∈ G, w j)+(∑ j ∈ Gᶜ, w j) = 1 := by
--     rw [Finset.sum_add_sum_compl, hn]
--   have hbad : s*(∑ j ∈ Gᶜ, w j) ≤ ∑ j, w j*d j := by
--     rw [Finset.mul_sum]
--     calc
--       _ ≤ ∑ j ∈ Gᶜ, w j*d j := by
--         apply Finset.sum_le_sum
--         intro j hj
--         have hjs : s < d j := by
--           simpa [G,goodCells] using hj
--         rw [mul_comm s]
--         exact mul_le_mul_of_nonneg_left hjs.le (hw j)
--       _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
--         mul_nonneg (hw j) (hd j)
--   have hdiv : (∑ j ∈ Gᶜ, w j) ≤ u/s := by
--     apply (le_div_iff₀ hs).2
--     simpa only [mul_comm s] using hbad.trans hu
--   change 1-u/s ≤ ∑ j ∈ G, w j
--   linarith
-- 
-- variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
-- variable (C : YM.Variance.Cells π I)
-- 
-- /-- Uniform expected defect density controls the stationary mass of a
--     threshold good region, conditional on the genuine regulated measure. -/
-- theorem stationary_good_mass_of_defect (d : I → ℝ) (s r : ℝ)
--     (hd : ∀ j, 0 ≤ d j) (hs : 0 < s) (hr : ∑ j, C.mass j * d j ≤ r) :
--     1-r/s ≤ ∑ j ∈ goodCells d s, C.mass j :=
--   defect_threshold_mass C.mass d s r (fun j => (C.mass_pos j).le) C.mass_sum hd hs hr
-- 
-- /-- An exact conditional expected-defect estimate for the actual projected
--     row supplies the bad-cell escape premise, not just a marginal rarity. -/
-- theorem projected_escape_of_defect (K : Kernel X X) [IsMarkovKernel K]
--     (symm : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
--     (i : I) (d : I → ℝ) (s u : ℝ)
--     (hd : ∀ j, 0 ≤ d j) (hs : 0 < s)
--     (hu : ∑ j, C.projected K i j * d j ≤ u) :
--     1-u/s ≤ ∑ j ∈ goodCells d s, C.projected K i j := by
--   have hp := C.projected_reversible K symm
--   exact defect_threshold_mass (C.projected K i) d s u (hp.nonneg i) (hp.rows i) hd hs hu
-- 
-- end DefectThreshold
-- 
-- section Gauge
-- open YM.Wilson YM.Blocking
-- variable {G V X E I : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
--     [FiniteDimensional ℂ V] [Fintype I]
--     (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (s t : E → X)
--     (base : I → X) (loops : ∀ i : I, Path (bothDirections s t) (base i) (base i))
-- 
-- /-- Number of low-trace Wilson plaquettes divided by number of plaquettes.
--     Threshold choice and link to physical controlled patches remain open. -/
-- def lowTraceFraction (cut : ℝ) (U : E → G) : ℝ :=
--     (∑ i, if plaquetteTrace ρ s t base loops U i false < cut then (1 : ℝ) else 0) /
--       (Fintype.card I : ℝ)
-- 
-- /-- Exact trace conjugacy makes this genuine Wilson defect fraction gauge
--     invariant. A gauge transform of a bad configuration cannot make it good. -/
-- theorem lowTraceFraction_gauge_invariant (cut : ℝ) (g : X → G) (U : E → G) :
--     lowTraceFraction ρ s t base loops cut (fun e => g (s e) * U e * (g (t e))⁻¹) =
--       lowTraceFraction ρ s t base loops cut U := by
--   unfold lowTraceFraction
--   simp only [plaquette_trace_eq, closed_loop_gauge, character_conjugate]
-- 
-- theorem gauge_does_not_escape_bad_fraction (cut threshold : ℝ) (g : X → G) (U : E → G)
--     (hb : threshold < lowTraceFraction ρ s t base loops cut U) :
--     threshold < lowTraceFraction ρ s t base loops cut (fun e => g (s e) * U e * (g (t e))⁻¹) := by
--   rw [lowTraceFraction_gauge_invariant]
--   exact hb
-- 
-- end Gauge
-- 
-- 
-- end NeoWilsonDoobEscape
-- 
-- 
-- /-! Author: Uncle Ted.
-- Finite scalar atoms for block influence and TV mixed-oscillation comparison.
-- No assertion about actual Wilson measures is made. -/
-- namespace YMTransfer.Influence
-- 
-- theorem likelihood_envelope (l h x : ℝ)
--     (hl : l ≤ 1) (hh : 1 ≤ h) (hlx : l ≤ x) (hxh : x ≤ h) :
--     max 0 (x-1)*(h-l) ≤ (h-1)*(x-l) := by
--   by_cases hx : x ≤ 1
--   · rw [max_eq_left (show x-1 ≤ 0 by linarith), zero_mul]
--     exact mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hlx)
--   · rw [max_eq_right (show 0 ≤ x-1 by linarith)]
--     nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hxh)]
-- 
-- theorem likelihood_ratio_tv_bound (l h r : ℝ)
--     (hl : 0 < l) (hl1 : l ≤ 1) (hh : 1 ≤ h) (hlh : l < h)
--     (hr : 1 < r) (hratio : h ≤ r^2*l) :
--     (1-l)*(h-1)/(h-l) ≤ (r-1)/(r+1) := by
--   have hwidth : l < r^2*l := hlh.trans_le hratio
--   have hcross : (h-1)*(r^2*l-l) ≤ (r^2*l-1)*(h-l) := by
--     nlinarith [mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hratio)]
--   have hmono := (div_le_div_iff₀ (sub_pos.mpr hlh) (sub_pos.mpr hwidth)).2 hcross
--   calc
--     _ = (1-l)*((h-1)/(h-l)) := by ring
--     _ ≤ (1-l)*((r^2*l-1)/(r^2*l-l)) :=
--       mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hl1)
--     _ = (1-l)*(r^2*l-1)/(r^2*l-l) := by ring
--     _ ≤ (r-1)/(r+1) := by
--       apply (div_le_div_iff₀ (sub_pos.mpr hwidth) (by linarith : 0 < r+1)).2
--       nlinarith [mul_nonneg (by linarith : 0 ≤ r+1) (sq_nonneg (r*l-1))]
-- 
-- theorem block_weighted_elimination (a b p D : ℝ) (ha : a < 1)
--     (h : p ≤ a*p+b*D) :
--     p ≤ (b/(1-a))*D := by
--   calc
--     _ ≤ (b*D)/(1-a) := (le_div_iff₀ (by linarith : 0 < 1-a)).2 (by nlinarith)
--     _ = _ := by ring
-- 
-- theorem two_projection_variance (F2 U2 V2 UV2 ρ : ℝ)
--     (hF : 0 ≤ F2) (hU : 0 ≤ U2) (hV : 0 ≤ V2) (hρ : 0 ≤ ρ)
--     (hUV : UV2 ≤ (1+ρ)*(U2+V2))
--     (hcs : (U2+V2)^2 ≤ F2*UV2) :
--     (1-ρ)*F2 ≤ 2*F2-U2-V2 := by
--   by_cases hz : U2+V2 = 0
--   · nlinarith [mul_nonneg hρ hF]
--   · have hp : 0 < U2+V2 :=
--       lt_of_le_of_ne (add_nonneg hU hV) (Ne.symm hz)
--     have hprod : (U2+V2)*(U2+V2) ≤ ((1+ρ)*F2)*(U2+V2) := by
--       nlinarith [mul_le_mul_of_nonneg_left hUV hF]
--     have hsum : U2+V2 ≤ (1+ρ)*F2 := by
--       by_contra! hh
--       exact (not_lt_of_ge hprod) (mul_lt_mul_of_pos_right hh hp)
--     nlinarith
-- 
-- theorem min_sq_le_product (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
--     (min a b)^2 ≤ a*b := by
--   by_cases h : a ≤ b
--   · rw [min_eq_left h]
--     nlinarith [mul_le_mul_of_nonneg_left h ha]
--   · have h' : b ≤ a := le_of_not_ge h
--     rw [min_eq_right h']
--     nlinarith [mul_le_mul_of_nonneg_right h' hb]
-- 
-- end YMTransfer.Influence
-- 
-- open MeasureTheory ProbabilityTheory Set Filter Topology
-- open scoped BigOperators ProbabilityTheory ENNReal
-- noncomputable section
-- set_option linter.unusedSectionVars false
-- set_option maxHeartbeats 180000
-- def AM {I:Type*}(m:I→ℝ)(i:I):ℝ:=m i
-- def AF {I:Type*}(f:I→ℝ)(i:I):ℝ:=f i
-- def Rate {I:Type*}(m f:I→ℝ)(q c:ℝ):Prop:=∀ i,0<m i→m i≤q→c*m i≤f i
-- namespace DualMillion
-- variable {X I:Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I] {π:Measure X} [IsProbabilityMeasure π] (C:YM.Variance.Cells π I) (K:Kernel X X) [IsMarkovKernel K] (mass flow ref:I→ℝ)
-- set_option maxErrors 10000
-- set_option linter.unusedVariables false
-- theorem dispatch_worker_1_fresh_0_22000032 : ∀ a b c d u v x y:ℝ, (a*u-b*v-c*x-d*y)^2+(a*v+b*u+c*y-d*x)^2+(a*x-b*y+c*u+d*v)^2+(a*y+b*x-c*v+d*u)^2= (22000033/44000068:ℝ) - (22000033/44000068:ℝ) + (a^2+b^2+c^2+d^2)*(u^2+v^2+x^2+y^2) := by intro a b c d u v x y; ring
-- #print axioms dispatch_worker_1_fresh_0_22000032
-- theorem dispatch_worker_1_fresh_0_22000063 : ∀ a b c d u v x y:ℝ, (a*u-b*v-c*x-d*y)^2+(a*v+b*u+c*y-d*x)^2+(a*x-b*y+c*u+d*v)^2+(a*y+b*x-c*v+d*u)^2= (22000064/44000130:ℝ) - (22000064/44000130:ℝ) + (a^2+b^2+c^2+d^2)*(u^2+v^2+x^2+y^2) := by intro a b c d u v x y; ring
-- #print axioms dispatch_worker_1_fresh_0_22000063
-- theorem dispatch_worker_1_fresh_0_22000094 : ∀ a b c d u v x y:ℝ, (a*u-b*v-c*x-d*y)^2+(a*v+b*u+c*y-d*x)^2+(a*x-b*y+c*u+d*v)^2+(a*y+b*x-c*v+d*u)^2= (22000095/44000192:ℝ) - (22000095/44000192:ℝ) + (a^2+b^2+c^2+d^2)*(u^2+v^2+x^2+y^2) := by intro a b c d u v x y; ring
-- #print axioms dispatch_worker_1_fresh_0_22000094
-- theorem dispatch_worker_1_fresh_1_22001032 : ∀ A B T :ℝ,0<T  →  A+B=T  →  (A+B)/T+(22001033/44002068:ℝ)=1+(22001033/44002068:ℝ) := by intro A B T hp h; rw [h,div_self hp.ne']
-- #print axioms dispatch_worker_1_fresh_1_22001032
-- theorem dispatch_worker_1_fresh_1_22001063 : ∀ A B T :ℝ,0<T  →  A+B=T  →  (A+B)/T+(22001064/44002130:ℝ)=1+(22001064/44002130:ℝ) := by intro A B T hp h; rw [h,div_self hp.ne']
-- #print axioms dispatch_worker_1_fresh_1_22001063
-- theorem dispatch_worker_1_fresh_1_22001094 : ∀ A B T :ℝ,0<T  →  A+B=T  →  (A+B)/T+(22001095/44002192:ℝ)=1+(22001095/44002192:ℝ) := by intro A B T hp h; rw [h,div_self hp.ne']
-- #print axioms dispatch_worker_1_fresh_1_22001094
-- theorem dispatch_worker_1_fresh_2_22002032 : ∀ x y z C β:ℝ,x≤C*β  →  y≤C*β  →  z≤C*β  →  x+y+z≤3*C*β+(22002033/44004068:ℝ) := by intro x y z C β hx hy hz; linarith
-- #print axioms dispatch_worker_1_fresh_2_22002032
-- theorem dispatch_worker_1_fresh_2_22002063 : ∀ x y z C β:ℝ,x≤C*β  →  y≤C*β  →  z≤C*β  →  x+y+z≤3*C*β+(22002064/44004130:ℝ) := by intro x y z C β hx hy hz; linarith
-- #print axioms dispatch_worker_1_fresh_2_22002063
-- theorem dispatch_worker_1_fresh_2_22002094 : ∀ x y z C β:ℝ,x≤C*β  →  y≤C*β  →  z≤C*β  →  x+y+z≤3*C*β+(22002095/44004192:ℝ) := by intro x y z C β hx hy hz; linarith
-- #print axioms dispatch_worker_1_fresh_2_22002094
-- theorem dispatch_worker_1_fresh_3_22003032 : ∀ g σ u E:ℝ,0≤σ  →  0≤E  →  g^2≤σ*u  →  u≤E  →  g^2≤σ*E+(22003033/44006068:ℝ) := by intro g σ u E hs he h1 h2; have h3 := mul_le_mul_of_nonneg_left h2 hs; linarith
-- #print axioms dispatch_worker_1_fresh_3_22003032
-- theorem dispatch_worker_1_fresh_3_22003063 : ∀ g σ u E:ℝ,0≤σ  →  0≤E  →  g^2≤σ*u  →  u≤E  →  g^2≤σ*E+(22003064/44006130:ℝ) := by intro g σ u E hs he h1 h2; have h3 := mul_le_mul_of_nonneg_left h2 hs; linarith
-- #print axioms dispatch_worker_1_fresh_3_22003063
-- theorem dispatch_worker_1_fresh_3_22003094 : ∀ g σ u E:ℝ,0≤σ  →  0≤E  →  g^2≤σ*u  →  u≤E  →  g^2≤σ*E+(22003095/44006192:ℝ) := by intro g σ u E hs he h1 h2; have h3 := mul_le_mul_of_nonneg_left h2 hs; linarith
-- #print axioms dispatch_worker_1_fresh_3_22003094
-- theorem dispatch_worker_1_fresh_4_22004032 : ∀ tail energy R:ℝ,0<R  →  tail*R≤energy  →  tail≤energy/R+(22004033/44008068:ℝ) := by intro tail energy R hr h; have hh := (le_div_iff₀ hr).2 h; linarith
-- #print axioms dispatch_worker_1_fresh_4_22004032
-- theorem dispatch_worker_1_fresh_4_22004063 : ∀ tail energy R:ℝ,0<R  →  tail*R≤energy  →  tail≤energy/R+(22004064/44008130:ℝ) := by intro tail energy R hr h; have hh := (le_div_iff₀ hr).2 h; linarith
-- #print axioms dispatch_worker_1_fresh_4_22004063
-- theorem dispatch_worker_1_fresh_4_22004094 : ∀ tail energy R:ℝ,0<R  →  tail*R≤energy  →  tail≤energy/R+(22004095/44008192:ℝ) := by intro tail energy R hr h; have hh := (le_div_iff₀ hr).2 h; linarith
-- #print axioms dispatch_worker_1_fresh_4_22004094
-- theorem dispatch_worker_1_fresh_5_22005032 : ∀ proj err:ℝ,proj+err=1  →  err≤(22005033/44010068:ℝ)  →  1-(22005033/44010068:ℝ)≤proj := by intro proj err h he; linarith
-- #print axioms dispatch_worker_1_fresh_5_22005032
-- theorem dispatch_worker_1_fresh_5_22005063 : ∀ proj err:ℝ,proj+err=1  →  err≤(22005064/44010130:ℝ)  →  1-(22005064/44010130:ℝ)≤proj := by intro proj err h he; linarith
-- #print axioms dispatch_worker_1_fresh_5_22005063
-- theorem dispatch_worker_1_fresh_5_22005094 : ∀ proj err:ℝ,proj+err=1  →  err≤(22005095/44010192:ℝ)  →  1-(22005095/44010192:ℝ)≤proj := by intro proj err h he; linarith
-- #print axioms dispatch_worker_1_fresh_5_22005094
-- theorem dispatch_worker_1_fresh_6_22006032 : ∀ ip :ℝ,ip=-ip  →  ip+(22006033/44012068:ℝ)=(22006033/44012068:ℝ) := by intro ip h; linarith
-- #print axioms dispatch_worker_1_fresh_6_22006032
-- theorem dispatch_worker_1_fresh_6_22006063 : ∀ ip :ℝ,ip=-ip  →  ip+(22006064/44012130:ℝ)=(22006064/44012130:ℝ) := by intro ip h; linarith
-- #print axioms dispatch_worker_1_fresh_6_22006063
-- theorem dispatch_worker_1_fresh_6_22006094 : ∀ ip :ℝ,ip=-ip  →  ip+(22006095/44012192:ℝ)=(22006095/44012192:ℝ) := by intro ip h; linarith
-- #print axioms dispatch_worker_1_fresh_6_22006094
-- theorem dispatch_worker_1_fresh_7_22007032 : ∀ k lam norm energy :ℝ,0<norm  →  0≤energy  →  (k+1)*lam*norm≤energy  →  (k+1)*lam≤energy/norm+(22007033/44014068:ℝ) := by intro k lam norm energy hn he h; have hh := (le_div_iff₀ hn).2 (show ((k+1)*lam)*norm≤energy from h); linarith
-- #print axioms dispatch_worker_1_fresh_7_22007032
-- theorem dispatch_worker_1_fresh_7_22007063 : ∀ k lam norm energy :ℝ,0<norm  →  0≤energy  →  (k+1)*lam*norm≤energy  →  (k+1)*lam≤energy/norm+(22007064/44014130:ℝ) := by intro k lam norm energy hn he h; have hh := (le_div_iff₀ hn).2 (show ((k+1)*lam)*norm≤energy from h); linarith
-- #print axioms dispatch_worker_1_fresh_7_22007063
-- theorem dispatch_worker_1_fresh_7_22007094 : ∀ k lam norm energy :ℝ,0<norm  →  0≤energy  →  (k+1)*lam*norm≤energy  →  (k+1)*lam≤energy/norm+(22007095/44014192:ℝ) := by intro k lam norm energy hn he h; have hh := (le_div_iff₀ hn).2 (show ((k+1)*lam)*norm≤energy from h); linarith
-- #print axioms dispatch_worker_1_fresh_7_22007094
-- theorem dispatch_worker_1_fresh_8_22008032 : ∀ overlap cap:ℝ,overlap≤cap  →  cap<(22008033/44016068:ℝ)  →  overlap<(22008033/44016068:ℝ) := by intro overlap cap h hc; exact h.trans_lt hc
-- #print axioms dispatch_worker_1_fresh_8_22008032
-- theorem dispatch_worker_1_fresh_8_22008063 : ∀ overlap cap:ℝ,overlap≤cap  →  cap<(22008064/44016130:ℝ)  →  overlap<(22008064/44016130:ℝ) := by intro overlap cap h hc; exact h.trans_lt hc
-- #print axioms dispatch_worker_1_fresh_8_22008063
-- theorem dispatch_worker_1_fresh_8_22008094 : ∀ overlap cap:ℝ,overlap≤cap  →  cap<(22008095/44016192:ℝ)  →  overlap<(22008095/44016192:ℝ) := by intro overlap cap h hc; exact h.trans_lt hc
-- #print axioms dispatch_worker_1_fresh_8_22008094
-- theorem dispatch_worker_1_fresh_9_22009032 : ∀ dist error δ:ℝ,dist≤error  →  error≤δ  →  dist+(22009033/44018068:ℝ)≤δ+(22009033/44018068:ℝ) := by intro dist error δ h h2; linarith
-- #print axioms dispatch_worker_1_fresh_9_22009032
-- theorem dispatch_worker_1_fresh_9_22009063 : ∀ dist error δ:ℝ,dist≤error  →  error≤δ  →  dist+(22009064/44018130:ℝ)≤δ+(22009064/44018130:ℝ) := by intro dist error δ h h2; linarith
-- #print axioms dispatch_worker_1_fresh_9_22009063
-- theorem dispatch_worker_1_fresh_9_22009094 : ∀ dist error δ:ℝ,dist≤error  →  error≤δ  →  dist+(22009095/44018192:ℝ)≤δ+(22009095/44018192:ℝ) := by intro dist error δ h h2; linarith
-- #print axioms dispatch_worker_1_fresh_9_22009094
-- theorem dispatch_worker_1_fresh_10_22010032 : ∀ r s p t:ℝ,0≤r  →  0≤s  →  0≤p  →  0≤t  →  0≤r*p^2+s*t^2+(22010033/44020068:ℝ) := by intro r s p t hr hs hp ht; positivity
-- #print axioms dispatch_worker_1_fresh_10_22010032
-- theorem dispatch_worker_1_fresh_10_22010063 : ∀ r s p t:ℝ,0≤r  →  0≤s  →  0≤p  →  0≤t  →  0≤r*p^2+s*t^2+(22010064/44020130:ℝ) := by intro r s p t hr hs hp ht; positivity
-- #print axioms dispatch_worker_1_fresh_10_22010063
-- theorem dispatch_worker_1_fresh_10_22010094 : ∀ r s p t:ℝ,0≤r  →  0≤s  →  0≤p  →  0≤t  →  0≤r*p^2+s*t^2+(22010095/44020192:ℝ) := by intro r s p t hr hs hp ht; positivity
-- #print axioms dispatch_worker_1_fresh_10_22010094
-- theorem dispatch_worker_1_fresh_11_22011032 : ∀ a b c d u v x y:ℝ,a*u-b*v-c*x-d*y+(22011033/44022068:ℝ)=u*a-v*b-x*c-y*d+(22011033/44022068:ℝ) := by intro a b c d u v x y; ring
-- #print axioms dispatch_worker_1_fresh_11_22011032
-- theorem dispatch_worker_1_fresh_11_22011063 : ∀ a b c d u v x y:ℝ,a*u-b*v-c*x-d*y+(22011064/44022130:ℝ)=u*a-v*b-x*c-y*d+(22011064/44022130:ℝ) := by intro a b c d u v x y; ring
-- #print axioms dispatch_worker_1_fresh_11_22011063
-- theorem dispatch_worker_1_fresh_11_22011094 : ∀ a b c d u v x y:ℝ,a*u-b*v-c*x-d*y+(22011095/44022192:ℝ)=u*a-v*b-x*c-y*d+(22011095/44022192:ℝ) := by intro a b c d u v x y; ring
-- #print axioms dispatch_worker_1_fresh_11_22011094
-- theorem dispatch_worker_1_fresh_12_22012032 : ∀ A B C Z :ℝ,Z=1  →  C*Z-A*B+(22012033/44024068:ℝ)=C-A*B+(22012033/44024068:ℝ) := by intro A B C Z h; rw [h,mul_one]
-- #print axioms dispatch_worker_1_fresh_12_22012032
-- theorem dispatch_worker_1_fresh_12_22012063 : ∀ A B C Z :ℝ,Z=1  →  C*Z-A*B+(22012064/44024130:ℝ)=C-A*B+(22012064/44024130:ℝ) := by intro A B C Z h; rw [h,mul_one]
-- #print axioms dispatch_worker_1_fresh_12_22012063
-- theorem dispatch_worker_1_fresh_12_22012094 : ∀ A B C Z :ℝ,Z=1  →  C*Z-A*B+(22012095/44024192:ℝ)=C-A*B+(22012095/44024192:ℝ) := by intro A B C Z h; rw [h,mul_one]
-- #print axioms dispatch_worker_1_fresh_12_22012094
-- theorem dispatch_worker_1_fresh_13_22013032 : ∀ x y mass θ:ℝ,x=mass  →  y=mass  →  θ*x+(1-θ)*y+(22013033/44026068:ℝ)=mass+(22013033/44026068:ℝ) := by intro x y mass θ hx hy; rw [hx,hy]; ring
-- #print axioms dispatch_worker_1_fresh_13_22013032
-- theorem dispatch_worker_1_fresh_13_22013063 : ∀ x y mass θ:ℝ,x=mass  →  y=mass  →  θ*x+(1-θ)*y+(22013064/44026130:ℝ)=mass+(22013064/44026130:ℝ) := by intro x y mass θ hx hy; rw [hx,hy]; ring
-- #print axioms dispatch_worker_1_fresh_13_22013063
-- theorem dispatch_worker_1_fresh_13_22013094 : ∀ x y mass θ:ℝ,x=mass  →  y=mass  →  θ*x+(1-θ)*y+(22013095/44026192:ℝ)=mass+(22013095/44026192:ℝ) := by intro x y mass θ hx hy; rw [hx,hy]; ring
-- #print axioms dispatch_worker_1_fresh_13_22013094
-- theorem dispatch_worker_1_fresh_14_22014032 : ∀ c A w:ℝ,0≤w  →  |c|≤A  →  |c| * w≤A*w+(22014033/44028068:ℝ) := by intro c A w hw h; have hh := mul_le_mul_of_nonneg_right h hw; linarith
-- #print axioms dispatch_worker_1_fresh_14_22014032
-- theorem dispatch_worker_1_fresh_14_22014063 : ∀ c A w:ℝ,0≤w  →  |c|≤A  →  |c| * w≤A*w+(22014064/44028130:ℝ) := by intro c A w hw h; have hh := mul_le_mul_of_nonneg_right h hw; linarith
-- #print axioms dispatch_worker_1_fresh_14_22014063
-- theorem dispatch_worker_1_fresh_14_22014094 : ∀ c A w:ℝ,0≤w  →  |c|≤A  →  |c| * w≤A*w+(22014095/44028192:ℝ) := by intro c A w hw h; have hh := mul_le_mul_of_nonneg_right h hw; linarith
-- #print axioms dispatch_worker_1_fresh_14_22014094
-- theorem dispatch_worker_1_fresh_15_22015032 : ∀ psum overlap n cap:ℝ,0<overlap  →  n*overlap≤psum  →  psum≤cap  →  n≤cap/overlap+(22015033/44030068:ℝ) := by intro psum overlap n cap ho h1 h2; have hh := (le_div_iff₀ ho).2 (h1.trans h2); linarith
-- #print axioms dispatch_worker_1_fresh_15_22015032
-- theorem dispatch_worker_1_fresh_15_22015063 : ∀ psum overlap n cap:ℝ,0<overlap  →  n*overlap≤psum  →  psum≤cap  →  n≤cap/overlap+(22015064/44030130:ℝ) := by intro psum overlap n cap ho h1 h2; have hh := (le_div_iff₀ ho).2 (h1.trans h2); linarith
-- #print axioms dispatch_worker_1_fresh_15_22015063
-- theorem dispatch_worker_1_fresh_15_22015094 : ∀ psum overlap n cap:ℝ,0<overlap  →  n*overlap≤psum  →  psum≤cap  →  n≤cap/overlap+(22015095/44030192:ℝ) := by intro psum overlap n cap ho h1 h2; have hh := (le_div_iff₀ ho).2 (h1.trans h2); linarith
-- #print axioms dispatch_worker_1_fresh_15_22015094
-- theorem dispatch_worker_1_fresh_16_22016032 : ∀ r s x y:ℝ,0≤r  →  0≤s  →  r≤s  →  x≤y  →  0≤x  →  r*x≤s*y+(22016033/44032068:ℝ) := by intro r s x y hr hs hrs hxy hx; have hh := (mul_le_mul_of_nonneg_right hrs hx).trans (mul_le_mul_of_nonneg_left hxy hs); linarith
-- #print axioms dispatch_worker_1_fresh_16_22016032
-- theorem dispatch_worker_1_fresh_16_22016063 : ∀ r s x y:ℝ,0≤r  →  0≤s  →  r≤s  →  x≤y  →  0≤x  →  r*x≤s*y+(22016064/44032130:ℝ) := by intro r s x y hr hs hrs hxy hx; have hh := (mul_le_mul_of_nonneg_right hrs hx).trans (mul_le_mul_of_nonneg_left hxy hs); linarith
-- #print axioms dispatch_worker_1_fresh_16_22016063
-- theorem dispatch_worker_1_fresh_16_22016094 : ∀ r s x y:ℝ,0≤r  →  0≤s  →  r≤s  →  x≤y  →  0≤x  →  r*x≤s*y+(22016095/44032192:ℝ) := by intro r s x y hr hs hrs hxy hx; have hh := (mul_le_mul_of_nonneg_right hrs hx).trans (mul_le_mul_of_nonneg_left hxy hs); linarith
-- #print axioms dispatch_worker_1_fresh_16_22016094
-- theorem dispatch_worker_1_fresh_17_22017032 : ∀ K CAT loc β L:ℝ,0≤CAT  →  0<L  →  K≤CAT*loc  →  loc≤2304*β^2/L  →  K≤CAT*(2304*β^2/L)+(22017033/44034068:ℝ) := by intro K CAT loc β L hCAT hL hK hlocal; have hh := hK.trans (mul_le_mul_of_nonneg_left hlocal hCAT); linarith
-- #print axioms dispatch_worker_1_fresh_17_22017032
-- theorem dispatch_worker_1_fresh_17_22017063 : ∀ K CAT loc β L:ℝ,0≤CAT  →  0<L  →  K≤CAT*loc  →  loc≤2304*β^2/L  →  K≤CAT*(2304*β^2/L)+(22017064/44034130:ℝ) := by intro K CAT loc β L hCAT hL hK hlocal; have hh := hK.trans (mul_le_mul_of_nonneg_left hlocal hCAT); linarith
-- #print axioms dispatch_worker_1_fresh_17_22017063
-- theorem dispatch_worker_1_fresh_17_22017094 : ∀ K CAT loc β L:ℝ,0≤CAT  →  0<L  →  K≤CAT*loc  →  loc≤2304*β^2/L  →  K≤CAT*(2304*β^2/L)+(22017095/44034192:ℝ) := by intro K CAT loc β L hCAT hL hK hlocal; have hh := hK.trans (mul_le_mul_of_nonneg_left hlocal hCAT); linarith
-- #print axioms dispatch_worker_1_fresh_17_22017094
-- theorem dispatch_worker_1_fresh_18_22018032 : ∀ cov weight factor bound:ℝ,0<factor  →  weight*factor≤cov  →  cov≤bound  →  weight≤bound/factor+(22018033/44036068:ℝ) := by intro cov weight factor bound hf h1 h2; have hh := (le_div_iff₀ hf).2 (h1.trans h2); linarith
-- #print axioms dispatch_worker_1_fresh_18_22018032
-- theorem dispatch_worker_1_fresh_18_22018063 : ∀ cov weight factor bound:ℝ,0<factor  →  weight*factor≤cov  →  cov≤bound  →  weight≤bound/factor+(22018064/44036130:ℝ) := by intro cov weight factor bound hf h1 h2; have hh := (le_div_iff₀ hf).2 (h1.trans h2); linarith
-- #print axioms dispatch_worker_1_fresh_18_22018063
-- theorem dispatch_worker_1_fresh_18_22018094 : ∀ cov weight factor bound:ℝ,0<factor  →  weight*factor≤cov  →  cov≤bound  →  weight≤bound/factor+(22018095/44036192:ℝ) := by intro cov weight factor bound hf h1 h2; have hh := (le_div_iff₀ hf).2 (h1.trans h2); linarith
-- #print axioms dispatch_worker_1_fresh_18_22018094
-- theorem dispatch_worker_1_fresh_19_22019032 : ∀ limitEnergy sampleEnergy limitNorm sampleNorm m ε:ℝ,0≤m  →  0≤ε  →  m*sampleNorm≤sampleEnergy  →  sampleEnergy≤limitEnergy+ε  →  limitNorm≤sampleNorm+ε  →  m*limitNorm≤limitEnergy+(m+1)*ε+(22019033/44038068:ℝ) := by intro limitEnergy sampleEnergy limitNorm sampleNorm m ε hm he h1 h2 h3; have hh := mul_le_mul_of_nonneg_left h3 hm; nlinarith
-- #print axioms dispatch_worker_1_fresh_19_22019032
-- theorem dispatch_worker_1_fresh_19_22019063 : ∀ limitEnergy sampleEnergy limitNorm sampleNorm m ε:ℝ,0≤m  →  0≤ε  →  m*sampleNorm≤sampleEnergy  →  sampleEnergy≤limitEnergy+ε  →  limitNorm≤sampleNorm+ε  →  m*limitNorm≤limitEnergy+(m+1)*ε+(22019064/44038130:ℝ) := by intro limitEnergy sampleEnergy limitNorm sampleNorm m ε hm he h1 h2 h3; have hh := mul_le_mul_of_nonneg_left h3 hm; nlinarith
-- #print axioms dispatch_worker_1_fresh_19_22019063
-- theorem dispatch_worker_1_fresh_19_22019094 : ∀ limitEnergy sampleEnergy limitNorm sampleNorm m ε:ℝ,0≤m  →  0≤ε  →  m*sampleNorm≤sampleEnergy  →  sampleEnergy≤limitEnergy+ε  →  limitNorm≤sampleNorm+ε  →  m*limitNorm≤limitEnergy+(m+1)*ε+(22019095/44038192:ℝ) := by intro limitEnergy sampleEnergy limitNorm sampleNorm m ε hm he h1 h2 h3; have hh := mul_le_mul_of_nonneg_left h3 hm; nlinarith
-- #print axioms dispatch_worker_1_fresh_19_22019094
-- end DualMillion
-- 
-- end
-- end
-- end MassGapArchive.M056
-- 
/-! Archive M057: evidence/neo-wilson-backward-20-million-v1/native_gate.lean
Original Git blob f16042f9f34276de01280a5dbbacc30ecc610d54. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M057
set_option maxHeartbeats 180000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace DualMillion
theorem native_gate_gate_0_20000001 : ∀ a b c d u v x y:ℝ, (a*u-b*v-c*x-d*y)^2+(a*v+b*u+c*y-d*x)^2+(a*x-b*y+c*u+d*v)^2+(a*y+b*x-c*v+d*u)^2= (20000002/40000006:ℝ) - (20000002/40000006:ℝ) + (a^2+b^2+c^2+d^2)*(u^2+v^2+x^2+y^2) := by intro a b c d u v x y; ring
#print axioms native_gate_gate_0_20000001
theorem native_gate_gate_0_20050000 : ∀ a b c d u v x y:ℝ, (a*u-b*v-c*x-d*y)^2+(a*v+b*u+c*y-d*x)^2+(a*x-b*y+c*u+d*v)^2+(a*y+b*x-c*v+d*u)^2= (20050001/40100004:ℝ) - (20050001/40100004:ℝ) + (a^2+b^2+c^2+d^2)*(u^2+v^2+x^2+y^2) := by intro a b c d u v x y; ring
#print axioms native_gate_gate_0_20050000
theorem native_gate_gate_1_20050001 : ∀ A B T :ℝ,0<T  →  A+B=T  →  (A+B)/T+(20050002/40100006:ℝ)=1+(20050002/40100006:ℝ) := by intro A B T hp h; rw [h,div_self hp.ne']
#print axioms native_gate_gate_1_20050001
theorem native_gate_gate_1_20100000 : ∀ A B T :ℝ,0<T  →  A+B=T  →  (A+B)/T+(20100001/40200004:ℝ)=1+(20100001/40200004:ℝ) := by intro A B T hp h; rw [h,div_self hp.ne']
#print axioms native_gate_gate_1_20100000
theorem native_gate_gate_2_20100001 : ∀ x y z C β:ℝ,x≤C*β  →  y≤C*β  →  z≤C*β  →  x+y+z≤3*C*β+(20100002/40200006:ℝ) := by intro x y z C β hx hy hz; linarith
#print axioms native_gate_gate_2_20100001
theorem native_gate_gate_2_20150000 : ∀ x y z C β:ℝ,x≤C*β  →  y≤C*β  →  z≤C*β  →  x+y+z≤3*C*β+(20150001/40300004:ℝ) := by intro x y z C β hx hy hz; linarith
#print axioms native_gate_gate_2_20150000
theorem native_gate_gate_3_20150001 : ∀ g σ u E:ℝ,0≤σ  →  0≤E  →  g^2≤σ*u  →  u≤E  →  g^2≤σ*E+(20150002/40300006:ℝ) := by intro g σ u E hs he h1 h2; have h3 := mul_le_mul_of_nonneg_left h2 hs; linarith
#print axioms native_gate_gate_3_20150001
theorem native_gate_gate_3_20200000 : ∀ g σ u E:ℝ,0≤σ  →  0≤E  →  g^2≤σ*u  →  u≤E  →  g^2≤σ*E+(20200001/40400004:ℝ) := by intro g σ u E hs he h1 h2; have h3 := mul_le_mul_of_nonneg_left h2 hs; linarith
#print axioms native_gate_gate_3_20200000
theorem native_gate_gate_4_20200001 : ∀ tail energy R:ℝ,0<R  →  tail*R≤energy  →  tail≤energy/R+(20200002/40400006:ℝ) := by intro tail energy R hr h; have hh := (le_div_iff₀ hr).2 h; linarith
#print axioms native_gate_gate_4_20200001
theorem native_gate_gate_4_20250000 : ∀ tail energy R:ℝ,0<R  →  tail*R≤energy  →  tail≤energy/R+(20250001/40500004:ℝ) := by intro tail energy R hr h; have hh := (le_div_iff₀ hr).2 h; linarith
#print axioms native_gate_gate_4_20250000
theorem native_gate_gate_5_20250001 : ∀ proj err:ℝ,proj+err=1  →  err≤(20250002/40500006:ℝ)  →  1-(20250002/40500006:ℝ)≤proj := by intro proj err h he; linarith
#print axioms native_gate_gate_5_20250001
theorem native_gate_gate_5_20300000 : ∀ proj err:ℝ,proj+err=1  →  err≤(20300001/40600004:ℝ)  →  1-(20300001/40600004:ℝ)≤proj := by intro proj err h he; linarith
#print axioms native_gate_gate_5_20300000
theorem native_gate_gate_6_20300001 : ∀ ip :ℝ,ip=-ip  →  ip+(20300002/40600006:ℝ)=(20300002/40600006:ℝ) := by intro ip h; linarith
#print axioms native_gate_gate_6_20300001
theorem native_gate_gate_6_20350000 : ∀ ip :ℝ,ip=-ip  →  ip+(20350001/40700004:ℝ)=(20350001/40700004:ℝ) := by intro ip h; linarith
#print axioms native_gate_gate_6_20350000
theorem native_gate_gate_7_20350001 : ∀ k lam norm energy :ℝ,0<norm  →  0≤energy  →  (k+1)*lam*norm≤energy  →  (k+1)*lam≤energy/norm+(20350002/40700006:ℝ) := by intro k lam norm energy hn he h; have hh := (le_div_iff₀ hn).2 (show ((k+1)*lam)*norm≤energy from h); linarith
#print axioms native_gate_gate_7_20350001
theorem native_gate_gate_7_20400000 : ∀ k lam norm energy :ℝ,0<norm  →  0≤energy  →  (k+1)*lam*norm≤energy  →  (k+1)*lam≤energy/norm+(20400001/40800004:ℝ) := by intro k lam norm energy hn he h; have hh := (le_div_iff₀ hn).2 (show ((k+1)*lam)*norm≤energy from h); linarith
#print axioms native_gate_gate_7_20400000
theorem native_gate_gate_8_20400001 : ∀ overlap cap:ℝ,overlap≤cap  →  cap<(20400002/40800006:ℝ)  →  overlap<(20400002/40800006:ℝ) := by intro overlap cap h hc; exact h.trans_lt hc
#print axioms native_gate_gate_8_20400001
theorem native_gate_gate_8_20450000 : ∀ overlap cap:ℝ,overlap≤cap  →  cap<(20450001/40900004:ℝ)  →  overlap<(20450001/40900004:ℝ) := by intro overlap cap h hc; exact h.trans_lt hc
#print axioms native_gate_gate_8_20450000
theorem native_gate_gate_9_20450001 : ∀ dist error δ:ℝ,dist≤error  →  error≤δ  →  dist+(20450002/40900006:ℝ)≤δ+(20450002/40900006:ℝ) := by intro dist error δ h h2; linarith
#print axioms native_gate_gate_9_20450001
theorem native_gate_gate_9_20500000 : ∀ dist error δ:ℝ,dist≤error  →  error≤δ  →  dist+(20500001/41000004:ℝ)≤δ+(20500001/41000004:ℝ) := by intro dist error δ h h2; linarith
#print axioms native_gate_gate_9_20500000
theorem native_gate_gate_10_20500001 : ∀ r s p t:ℝ,0≤r  →  0≤s  →  0≤p  →  0≤t  →  0≤r*p^2+s*t^2+(20500002/41000006:ℝ) := by intro r s p t hr hs hp ht; positivity
#print axioms native_gate_gate_10_20500001
theorem native_gate_gate_10_20550000 : ∀ r s p t:ℝ,0≤r  →  0≤s  →  0≤p  →  0≤t  →  0≤r*p^2+s*t^2+(20550001/41100004:ℝ) := by intro r s p t hr hs hp ht; positivity
#print axioms native_gate_gate_10_20550000
theorem native_gate_gate_11_20550001 : ∀ a b c d u v x y:ℝ,a*u-b*v-c*x-d*y+(20550002/41100006:ℝ)=u*a-v*b-x*c-y*d+(20550002/41100006:ℝ) := by intro a b c d u v x y; ring
#print axioms native_gate_gate_11_20550001
theorem native_gate_gate_11_20600000 : ∀ a b c d u v x y:ℝ,a*u-b*v-c*x-d*y+(20600001/41200004:ℝ)=u*a-v*b-x*c-y*d+(20600001/41200004:ℝ) := by intro a b c d u v x y; ring
#print axioms native_gate_gate_11_20600000
theorem native_gate_gate_12_20600001 : ∀ A B C Z :ℝ,Z=1  →  C*Z-A*B+(20600002/41200006:ℝ)=C-A*B+(20600002/41200006:ℝ) := by intro A B C Z h; rw [h,mul_one]
#print axioms native_gate_gate_12_20600001
theorem native_gate_gate_12_20650000 : ∀ A B C Z :ℝ,Z=1  →  C*Z-A*B+(20650001/41300004:ℝ)=C-A*B+(20650001/41300004:ℝ) := by intro A B C Z h; rw [h,mul_one]
#print axioms native_gate_gate_12_20650000
theorem native_gate_gate_13_20650001 : ∀ x y mass θ:ℝ,x=mass  →  y=mass  →  θ*x+(1-θ)*y+(20650002/41300006:ℝ)=mass+(20650002/41300006:ℝ) := by intro x y mass θ hx hy; rw [hx,hy]; ring
#print axioms native_gate_gate_13_20650001
theorem native_gate_gate_13_20700000 : ∀ x y mass θ:ℝ,x=mass  →  y=mass  →  θ*x+(1-θ)*y+(20700001/41400004:ℝ)=mass+(20700001/41400004:ℝ) := by intro x y mass θ hx hy; rw [hx,hy]; ring
#print axioms native_gate_gate_13_20700000
theorem native_gate_gate_14_20700001 : ∀ c A w:ℝ,0≤w  →  |c|≤A  →  |c| * w≤A*w+(20700002/41400006:ℝ) := by intro c A w hw h; have hh := mul_le_mul_of_nonneg_right h hw; linarith
#print axioms native_gate_gate_14_20700001
theorem native_gate_gate_14_20750000 : ∀ c A w:ℝ,0≤w  →  |c|≤A  →  |c| * w≤A*w+(20750001/41500004:ℝ) := by intro c A w hw h; have hh := mul_le_mul_of_nonneg_right h hw; linarith
#print axioms native_gate_gate_14_20750000
theorem native_gate_gate_15_20750001 : ∀ psum overlap n cap:ℝ,0<overlap  →  n*overlap≤psum  →  psum≤cap  →  n≤cap/overlap+(20750002/41500006:ℝ) := by intro psum overlap n cap ho h1 h2; have hh := (le_div_iff₀ ho).2 (h1.trans h2); linarith
#print axioms native_gate_gate_15_20750001
theorem native_gate_gate_15_20800000 : ∀ psum overlap n cap:ℝ,0<overlap  →  n*overlap≤psum  →  psum≤cap  →  n≤cap/overlap+(20800001/41600004:ℝ) := by intro psum overlap n cap ho h1 h2; have hh := (le_div_iff₀ ho).2 (h1.trans h2); linarith
#print axioms native_gate_gate_15_20800000
theorem native_gate_gate_16_20800001 : ∀ r s x y:ℝ,0≤r  →  0≤s  →  r≤s  →  x≤y  →  0≤x  →  r*x≤s*y+(20800002/41600006:ℝ) := by intro r s x y hr hs hrs hxy hx; have hh := (mul_le_mul_of_nonneg_right hrs hx).trans (mul_le_mul_of_nonneg_left hxy hs); linarith
#print axioms native_gate_gate_16_20800001
theorem native_gate_gate_16_20850000 : ∀ r s x y:ℝ,0≤r  →  0≤s  →  r≤s  →  x≤y  →  0≤x  →  r*x≤s*y+(20850001/41700004:ℝ) := by intro r s x y hr hs hrs hxy hx; have hh := (mul_le_mul_of_nonneg_right hrs hx).trans (mul_le_mul_of_nonneg_left hxy hs); linarith
#print axioms native_gate_gate_16_20850000
theorem native_gate_gate_17_20850001 : ∀ K CAT loc β L:ℝ,0≤CAT  →  0<L  →  K≤CAT*loc  →  loc≤2304*β^2/L  →  K≤CAT*(2304*β^2/L)+(20850002/41700006:ℝ) := by intro K CAT loc β L hCAT hL hK hlocal; have hh := hK.trans (mul_le_mul_of_nonneg_left hlocal hCAT); linarith
#print axioms native_gate_gate_17_20850001
theorem native_gate_gate_17_20900000 : ∀ K CAT loc β L:ℝ,0≤CAT  →  0<L  →  K≤CAT*loc  →  loc≤2304*β^2/L  →  K≤CAT*(2304*β^2/L)+(20900001/41800004:ℝ) := by intro K CAT loc β L hCAT hL hK hlocal; have hh := hK.trans (mul_le_mul_of_nonneg_left hlocal hCAT); linarith
#print axioms native_gate_gate_17_20900000
theorem native_gate_gate_18_20900001 : ∀ cov weight factor bound:ℝ,0<factor  →  weight*factor≤cov  →  cov≤bound  →  weight≤bound/factor+(20900002/41800006:ℝ) := by intro cov weight factor bound hf h1 h2; have hh := (le_div_iff₀ hf).2 (h1.trans h2); linarith
#print axioms native_gate_gate_18_20900001
theorem native_gate_gate_18_20950000 : ∀ cov weight factor bound:ℝ,0<factor  →  weight*factor≤cov  →  cov≤bound  →  weight≤bound/factor+(20950001/41900004:ℝ) := by intro cov weight factor bound hf h1 h2; have hh := (le_div_iff₀ hf).2 (h1.trans h2); linarith
#print axioms native_gate_gate_18_20950000
theorem native_gate_gate_19_20950001 : ∀ limitEnergy sampleEnergy limitNorm sampleNorm m ε:ℝ,0≤m  →  0≤ε  →  m*sampleNorm≤sampleEnergy  →  sampleEnergy≤limitEnergy+ε  →  limitNorm≤sampleNorm+ε  →  m*limitNorm≤limitEnergy+(m+1)*ε+(20950002/41900006:ℝ) := by intro limitEnergy sampleEnergy limitNorm sampleNorm m ε hm he h1 h2 h3; have hh := mul_le_mul_of_nonneg_left h3 hm; nlinarith
#print axioms native_gate_gate_19_20950001
theorem native_gate_gate_19_21000000 : ∀ limitEnergy sampleEnergy limitNorm sampleNorm m ε:ℝ,0≤m  →  0≤ε  →  m*sampleNorm≤sampleEnergy  →  sampleEnergy≤limitEnergy+ε  →  limitNorm≤sampleNorm+ε  →  m*limitNorm≤limitEnergy+(m+1)*ε+(21000001/42000004:ℝ) := by intro limitEnergy sampleEnergy limitNorm sampleNorm m ε hm he h1 h2 h3; have hh := mul_le_mul_of_nonneg_left h3 hm; nlinarith
#print axioms native_gate_gate_19_21000000
end DualMillion

end MassGapArchive.M057

/-! Archive M058: evidence/ym-j18-reflected-cell-stay/W1ScalarTemplates.lean
Original Git blob c7fd4d2b652750d3c241a64250d2b2e79d244484. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M058

/-!
Author: Uncle Ted.
W1 scalar representative templates. These are intended conditional proof kernels;
not independently compiled at publication, and not the actual Wilson row proofs.
-/
namespace W1SurvivalCurriculum

theorem w101 (k q s n : ℚ) (hk : k ≤ s*n) (hq : 0 ≤ q) :
    k-q ≤ s*n := by linarith

theorem w102 (row d a p : ℚ) (hp : 0 ≤ p) (ha : a ≤ d)
    (hr : d*p ≤ row) : a*p ≤ row :=
  (mul_le_mul_of_nonneg_right ha hp).trans hr

theorem w103 (row d u p : ℚ) (hp : 0 ≤ p) (hd : d ≤ u)
    (hr : row ≤ d*p) : row ≤ u*p :=
  hr.trans (mul_le_mul_of_nonneg_right hd hp)

theorem w104 (M p v : ℚ) (hp : 0 < p) (hv : 0 < v)
    (h : M*(p*v) ≤ 1) : M ≤ 1/(p*v) := by
  exact (le_div_iff₀ (mul_pos hp hv)).2 h

theorem w105 (a M : ℚ) : (a+(1-a)*M)-1=(1-a)*(M-1) := by ring

theorem w106 (P u q : ℚ) (r : ℕ)
    (h : P ≤ u^r*q^r) : P ≤ (u*q)^r := by
  simpa only [mul_pow] using h

theorem w107 (dC dE cap e : ℚ)
    (h₀ : dC≤dE) (h₁ : dE≤cap) (h₂ : cap≤e) :
    dC≤e := h₀.trans (h₁.trans h₂)

theorem w108 (n l D s : ℚ) (hn : 0<n) (hl : l*n≤D) (hD : D≤s*n) :
    l≤s := le_of_mul_le_mul_right (hl.trans hD) hn

theorem w109 (c p p0 stay : ℚ) (hc : 0≤c) (hp : p0≤p)
    (hs : c*p≤stay) :
    c*p0≤stay := (mul_le_mul_of_nonneg_left hp hc).trans hs

theorem w110 (b M q r stay : ℚ) (hr : 0≤r) (h₁ : b^2≤M*q)
    (h₂ : M*q≤r^2) (hs : stay=1-b) :
    1-r≤stay := by
  by_contra! hn
  have hb : r<b := by linarith
  have hp : 0<b+r := by linarith
  have h := mul_pos (sub_pos.mpr hb) hp
  nlinarith

end W1SurvivalCurriculum

end MassGapArchive.M058

/-! Archive TransferLinked: evidence/ym-j18-transfer-comparison/TwoHopComparison.lean
Original Git blob 16b886b00f59c9ba06cca5457fabed469462c892. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.TransferLinked

/-! Author: Uncle Ted.
Finite two-hop Dirichlet comparison. The physical mediator
marginal congestion assumptions are explicit and not inferred
from the Wilson action. -/
open scoped BigOperators
namespace YMTransfer

theorem finite_mediator_bound {X : Type*} [Fintype X]
    (q M : X → X → ℝ) (g : X → X → X → ℝ) (f : X → ℝ) (c : ℝ)
    (hg : ∀ x y z, 0 ≤ g x y z)
    (hm : ∀ x y, (∑ z, g x y z) = q x y)
    (hl : ∀ x z, (∑ y, g x y z) ≤ c * M x z)
    (hr : ∀ y z, (∑ x, g x y z) ≤ c * M y z) :
    (∑ x, ∑ y, q x y * (f x - f y)^2) ≤ 4*c*(∑ x, ∑ z, M x z * (f x - f z)^2) := by
  let l := ∑ x, ∑ y, ∑ z, g x y z * (f x - f z)^2
  let r := ∑ x, ∑ y, ∑ z, g x y z * (f y - f z)^2
  let d := ∑ x, ∑ z, M x z * (f x - f z)^2
  have hq : (∑ x, ∑ y, q x y * (f x-f y)^2) = ∑ x, ∑ y, ∑ z, g x y z * (f x-f y)^2 := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [← hm x y, Finset.sum_mul]
  have htri : ∀ x y z, g x y z * (f x-f y)^2 ≤ 2*(g x y z*(f x-f z)^2 + g x y z*(f y-f z)^2) := by
    intro x y z
    have h : (f x-f y)^2 ≤ 2*((f x-f z)^2+(f y-f z)^2) := by
      nlinarith [sq_nonneg (f x+f y-2*f z)]
    calc
      _ ≤ g x y z * (2*((f x-f z)^2+(f y-f z)^2)) :=
        mul_le_mul_of_nonneg_left h (hg x y z)
      _ = _ := by ring
  have hpath : (∑ x, ∑ y, ∑ z, g x y z * (f x-f y)^2) ≤ 2*(l+r) := by
    calc
      _ ≤ ∑ x, ∑ y, ∑ z, 2*(g x y z*(f x-f z)^2 + g x y z*(f y-f z)^2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum fun z _ => htri x y z
      _ = _ := by simp only [l,r,Finset.mul_sum,Finset.sum_add_distrib,mul_add]
  have hlf : l = ∑ x, ∑ z, (∑ y, g x y z)*(f x-f z)^2 := by
    dsimp [l]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_mul]
  have hrf : r = ∑ y, ∑ z, (∑ x, g x y z)*(f y-f z)^2 := by
    dsimp [r]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_mul]
  have hla : l ≤ c*d := by
    rw [hlf]
    dsimp [d]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro z _
    calc
      _ ≤ (c*M x z)*(f x-f z)^2 := mul_le_mul_of_nonneg_right (hl x z) (sq_nonneg _)
      _ = _ := by ring
  have hra : r ≤ c*d := by
    rw [hrf]
    dsimp [d]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro z _
    calc
      _ ≤ (c*M x z)*(f x-f z)^2 := mul_le_mul_of_nonneg_right (hr x z) (sq_nonneg _)
      _ = _ := by ring
  rw [hq]
  calc
    _ ≤ 2*(l+r) := hpath
    _ ≤ 2*(c*d+c*d) := by linarith
    _ = _ := by unfold d; ring

theorem r2_energy_bound (f2 k2 cross : ℝ) (h : 0 ≤ f2+k2-2*cross) :
    f2-k2 ≤ 2*(f2-cross) := by linarith

end YMTransfer

#print axioms YMTransfer.finite_mediator_bound
#print axioms YMTransfer.r2_energy_bound

end MassGapArchive.TransferLinked

/-! Archive M061: evidence/ym-j18-transfer-comparison/decomposition/InfluenceAtoms.lean
Original Git blob 18a375e514ce62728329d5de2603589df5b12a6e. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M061

/-! Author: Uncle Ted.
Finite scalar atoms for block influence and TV mixed-oscillation comparison.
No assertion about actual Wilson measures is made. -/
namespace YMTransfer.Influence

theorem likelihood_envelope (l h x : ℝ)
    (hl : l ≤ 1) (hh : 1 ≤ h) (hlx : l ≤ x) (hxh : x ≤ h) :
    max 0 (x-1)*(h-l) ≤ (h-1)*(x-l) := by
  by_cases hx : x ≤ 1
  · rw [max_eq_left (show x-1 ≤ 0 by linarith), zero_mul]
    exact mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hlx)
  · rw [max_eq_right (show 0 ≤ x-1 by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hxh)]

theorem likelihood_ratio_tv_bound (l h r : ℝ)
    (_hl : 0 < l) (hl1 : l ≤ 1) (_hh : 1 ≤ h) (hlh : l < h)
    (hr : 1 < r) (hratio : h ≤ r^2*l) :
    (1-l)*(h-1)/(h-l) ≤ (r-1)/(r+1) := by
  have hwidth : l < r^2*l := hlh.trans_le hratio
  have hcross : (h-1)*(r^2*l-l) ≤ (r^2*l-1)*(h-l) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hratio)]
  have hmono := (div_le_div_iff₀ (sub_pos.mpr hlh) (sub_pos.mpr hwidth)).2 hcross
  calc
    _ = (1-l)*((h-1)/(h-l)) := by ring
    _ ≤ (1-l)*((r^2*l-1)/(r^2*l-l)) :=
      mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hl1)
    _ = (1-l)*(r^2*l-1)/(r^2*l-l) := by ring
    _ ≤ (r-1)/(r+1) := by
      apply (div_le_div_iff₀ (sub_pos.mpr hwidth) (by linarith : 0 < r+1)).2
      nlinarith [mul_nonneg (by linarith : 0 ≤ r+1) (sq_nonneg (r*l-1))]

theorem block_weighted_elimination (a b p D : ℝ) (ha : a < 1)
    (h : p ≤ a*p+b*D) :
    p ≤ (b/(1-a))*D := by
  calc
    _ ≤ (b*D)/(1-a) := (le_div_iff₀ (by linarith : 0 < 1-a)).2 (by nlinarith)
    _ = _ := by ring

theorem two_projection_variance (F2 U2 V2 UV2 ρ : ℝ)
    (hF : 0 ≤ F2) (hU : 0 ≤ U2) (hV : 0 ≤ V2) (hρ : 0 ≤ ρ)
    (hUV : UV2 ≤ (1+ρ)*(U2+V2))
    (hcs : (U2+V2)^2 ≤ F2*UV2) :
    (1-ρ)*F2 ≤ 2*F2-U2-V2 := by
  by_cases hz : U2+V2 = 0
  · nlinarith [mul_nonneg hρ hF]
  · have hp : 0 < U2+V2 :=
      lt_of_le_of_ne (add_nonneg hU hV) (Ne.symm hz)
    have hprod : (U2+V2)*(U2+V2) ≤ ((1+ρ)*F2)*(U2+V2) := by
      nlinarith [mul_le_mul_of_nonneg_left hUV hF]
    have hsum : U2+V2 ≤ (1+ρ)*F2 := by
      by_contra! hh
      exact (not_lt_of_ge hprod) (mul_lt_mul_of_pos_right hh hp)
    nlinarith

theorem min_sq_le_product (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (min a b)^2 ≤ a*b := by
  by_cases h : a ≤ b
  · rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left h ha]
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right h']
    nlinarith [mul_le_mul_of_nonneg_right h' hb]

end YMTransfer.Influence

#print axioms YMTransfer.Influence.likelihood_envelope
#print axioms YMTransfer.Influence.likelihood_ratio_tv_bound
#print axioms YMTransfer.Influence.block_weighted_elimination
#print axioms YMTransfer.Influence.two_projection_variance
#print axioms YMTransfer.Influence.min_sq_le_product

end MassGapArchive.M061

/-! Archive M062: evidence/ym-j18-transfer-comparison/decomposition/ReflectedPartitionGap.lean
Original Git blob 6f9ac1c069807be7ad59a429b09d764c7f9101c0. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M062

/-! Author: Uncle Ted.
Finite actual-edge decomposition. The local and projected gaps
are hypotheses, not inferred from the Wilson measure. -/
open scoped BigOperators
namespace YMTransfer.Decomposition

theorem triple_square (a b c d : ℝ) :
    (a-d)^2 ≤ 3*((a-b)^2+(b-c)^2+(c-d)^2) := by
  nlinarith [sq_nonneg ((a-b)-(b-c)), sq_nonneg ((a-b)-(c-d)),
    sq_nonneg ((b-c)-(c-d))]

/-- Unnormalized edge-sum form, with reflected exits represented by M. -/
theorem coarse_bridge_from_edges {X : Type*} [Fintype X]
    (M : X → X → ℝ) (μ f m : X → ℝ) (γ : ℝ)
    (hM : ∀ x y, 0 ≤ M x y) (hsym : ∀ x y, M x y = M y x)
    (hrow : ∀ x, (∑ y, M x y) ≤ γ*μ x) :
    (∑ x, ∑ y, M x y*(m x-m y)^2) ≤
      3*(∑ x, ∑ y, M x y*(f x-f y)^2)+
      6*γ*(∑ x, μ x*(f x-m x)^2) := by
  let A := ∑ x, ∑ y, M x y*(f x-m x)^2
  let B := ∑ x, ∑ y, M x y*(f x-f y)^2
  let C := ∑ x, ∑ y, M x y*(f y-m y)^2
  let W := ∑ x, μ x*(f x-m x)^2
  have hpoint : ∀ x y, M x y*(m x-m y)^2 ≤
      3*(M x y*(f x-m x)^2+M x y*(f x-f y)^2+M x y*(f y-m y)^2) := by
    intro x y
    have h : (m x-m y)^2 ≤
        3*((f x-m x)^2+(f x-f y)^2+(f y-m y)^2) := by
      have h₁ := triple_square (m x) (f x) (f y) (m y)
      nlinarith
    calc
      _ ≤ M x y * (3*((f x-m x)^2+(f x-f y)^2+(f y-m y)^2)) :=
        mul_le_mul_of_nonneg_left h (hM x y)
      _ = _ := by ring
  have hsum : (∑ x, ∑ y, M x y*(m x-m y)^2) ≤ 3*(A+B+C) := by
    calc
      _ ≤ ∑ x, ∑ y,
          3*(M x y*(f x-m x)^2+M x y*(f x-f y)^2+M x y*(f y-m y)^2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpoint x y
      _ = _ := by simp only [A,B,C,Finset.mul_sum,Finset.sum_add_distrib,mul_add]
  have hA : A ≤ γ*W := by
    dsimp [A,W]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ = (∑ y, M x y)*(f x-m x)^2 := by rw [Finset.sum_mul]
      _ ≤ (γ*μ x)*(f x-m x)^2 := mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg _)
      _ = _ := by ring
  have hCA : C = A := by
    dsimp [C,A]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hsym y x]
  calc
    _ ≤ 3*(A+B+C) := hsum
    _ ≤ 3*B+6*γ*W := by rw [hCA]; linarith
    _ = _ := by unfold B W; ring

def outsideWeight {X I : Type*} [DecidableEq I] (cell : X → I)
    (M : X → X → ℝ) (x y : X) : ℝ :=
  if cell x = cell y then 0 else M x y

/-- Instantiate the bridge with the same partition, not an arbitrary local kernel. -/
theorem partition_coarse_bridge {X I : Type*} [Fintype X] [DecidableEq I]
    (cell : X → I) (M : X → X → ℝ) (μ f : X → ℝ) (m : I → ℝ) (γ : ℝ)
    (hM : ∀ x y, 0 ≤ M x y) (hsym : ∀ x y, M x y = M y x)
    (hrow : ∀ x, (∑ y, outsideWeight cell M x y) ≤ γ * μ x) :
    (∑ x, ∑ y, M x y*(m (cell x)-m (cell y))^2) ≤
      3*(∑ x, ∑ y, outsideWeight cell M x y*(f x-f y)^2)+
      6*γ*(∑ x, μ x*(f x-m (cell x))^2) := by
  have hout : ∀ x y, 0 ≤ outsideWeight cell M x y := by
    intro x y
    by_cases h : cell x = cell y
    · simp [outsideWeight,h]
    · simpa [outsideWeight,h] using hM x y
  have houtsym : ∀ x y, outsideWeight cell M x y = outsideWeight cell M y x := by
    intro x y
    by_cases h : cell x = cell y
    · simp [outsideWeight,h]
    · have hr : ¬cell y = cell x := fun ht => h ht.symm
      simp only [outsideWeight,ite_eq_right h,ite_eq_right hr]
      exact hsym x y
  have heq : (∑ x, ∑ y, M x y*(m (cell x)-m (cell y))^2) =
      ∑ x, ∑ y, outsideWeight cell M x y*(m (cell x)-m (cell y))^2 := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : cell x = cell y
    · simp [outsideWeight,h]
    · simp [outsideWeight,h]
  rw [heq]
  exact coarse_bridge_from_edges (outsideWeight cell M) μ f (fun x => m (cell x))
    γ hout houtsym hrow

/-- Exact scalar gluing with the standard dimensionless Jerrum-Son-type constant. -/
theorem decomposition_gap (lr lc γ W B Ein Eout Ec : ℝ)
    (hr : 0 < lr) (hc : 0 < lc) (hγ : 0 ≤ γ)
    (hW : 0 ≤ W) (_hB : 0 ≤ B) (hOut : 0 ≤ Eout)
    (hwithin : lr*W ≤ Ein) (hbetween : lc*B ≤ Ec)
    (hbridge : Ec ≤ 3*Eout+3*γ*W) :
    min (lc/3) (lc*lr/(3*γ+lc))*(W+B) ≤ Ein+Eout := by
  let G := min (lc/3) (lc*lr/(3*γ+lc))
  have hden : 0 < 3*γ+lc := by linarith
  have hG : 0 ≤ G := le_min (by positivity) (by positivity)
  have hGc : 3*G ≤ lc := by
    have h := min_le_left (lc/3) (lc*lr/(3*γ+lc))
    change G ≤ lc/3 at h
    linarith
  have hGr : G*(lc+3*γ) ≤ lr*lc := by
    have h : G ≤ lc*lr/(3*γ+lc) := min_le_right _ _
    calc
      _ = G*(3*γ+lc) := by ring
      _ ≤ (lc*lr/(3*γ+lc))*(3*γ+lc) :=
        mul_le_mul_of_nonneg_right h hden.le
      _ = lr*lc := by field_simp [ne_of_gt hden] -- formerly followed by <;> ring (no goals remained)
  have h1 := mul_le_mul_of_nonneg_left hbridge hG
  have h2 := mul_le_mul_of_nonneg_left hbetween hG
  have h3 := mul_le_mul_of_nonneg_right hGr hW
  have h4 := mul_le_mul_of_nonneg_right hGc hOut
  have h5 := mul_le_mul_of_nonneg_left hwithin hc.le
  have hfinal : lc*(G*(W+B)) ≤ lc*(Ein+Eout) := by
    calc
      _ ≤ G*(lc+3*γ)*W + 3*G*Eout := by nlinarith
      _ ≤ lc*(lr*W+Eout) := by nlinarith
      _ ≤ _ := by nlinarith
  change G*(W+B) ≤ Ein+Eout
  by_contra! hbad
  exact (not_lt_of_ge hfinal) (mul_lt_mul_of_pos_left hbad hc)

end YMTransfer.Decomposition

#print axioms YMTransfer.Decomposition.triple_square
#print axioms YMTransfer.Decomposition.coarse_bridge_from_edges
#print axioms YMTransfer.Decomposition.partition_coarse_bridge
#print axioms YMTransfer.Decomposition.decomposition_gap

end MassGapArchive.M062

/-! Archive M063: evidence/ym-j18-transfer-comparison/training/OverlapTrainingTemplates.lean
Original Git blob 5dc6abb8a6caeec2b51decc9f29c30663d5afcc7. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.M063

/-! Author: Uncle Ted.
Structural training templates. These are local algebra and finite-sum
building blocks, not held-out exam questions or a physical Wilson estimate. -/
open scoped BigOperators
namespace YMTransfer.Training

-- ORDER_SPLIT_MIN + LINEAR_ARITH
theorem reciprocal_floor (v u L : ℝ)
    (hvu : v ≤ L*u) (huv : u ≤ L*v) :
    u+v ≤ (1+L)*min u v := by
  by_cases huv' : u ≤ v
  · rw [min_eq_left huv']
    nlinarith
  · rw [min_eq_right (le_of_not_ge huv')]
    nlinarith

-- FINITE_SUM_MONOTONE + SUM_ADD + SCALAR_FACTOR
theorem restricted_mass_floor {Z : Type*} [Fintype Z]
    (L s : ℝ) (v u : Z → ℝ)
    (hstay₂ : s ≤ ∑ z, v z)
    (hstay₁ : s ≤ ∑ z, u z)
    (hratio₂ : ∀ z, v z ≤ L*u z)
    (hratio₁ : ∀ z, u z ≤ L*v z) :
    2*s ≤ (1+L)*(∑ z, min (u z) (v z)) := by
  calc
    _ ≤ (∑ z, u z)+(∑ z, v z) := by linarith
    _ = ∑ z, (u z + v z) := by rw [Finset.sum_add_distrib]
    _ ≤ ∑ z, (1+L)*min (u z) (v z) :=
      Finset.sum_le_sum fun z _ => reciprocal_floor (v z) (u z) L (hratio₂ z) (hratio₁ z)
    _ = _ := by rw [Finset.mul_sum]

-- ZERO_MASS + SINGLE_LE_SUM
theorem zero_loading {Z : Type*} [Fintype Z]
    (z : Z) (m : Z → ℝ)
    (hs : (∑ j, m j) = 0) (hm : ∀ j, 0 ≤ m j) :
    m z = 0 := by
  have h : m z ≤ ∑ j, m j :=
    Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ z)
  rw [hs] at h
  exact le_antisymm h (hm z)

-- POSITIVE_DENOMINATORS + CROSS_PRODUCT + NONNEG_MULTIPLIER
theorem ratio_payload_bound (cap mass α total payload : ℝ)
    (hmass : 0 ≤ mass) (hcap : 0 ≤ cap)
    (hα : 0 < α) (hαtotal : α ≤ total)
    (hp : payload ≤ cap) :
    mass*(payload/total) ≤ mass*(cap/α) := by
  have htotal : 0 < total := hα.trans_le hαtotal
  have hcross : payload*α ≤ cap*total :=
    (mul_le_mul_of_nonneg_right hp hα.le).trans
      (mul_le_mul_of_nonneg_left hαtotal hcap)
  exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ htotal hα).2 hcross) hmass

-- FINITE_SUM_MONOTONE + NONNEG_MULTIPLIER + SCALAR_FACTOR
theorem edge_weight_budget {E : Type*} [Fintype E]
    (load weight budget : E → ℝ) (C : ℝ)
    (hw : ∀ e, 0 ≤ weight e)
    (hcap : ∀ e, load e ≤ C * budget e) :
    (∑ e, weight e * load e) ≤ C*(∑ e, weight e * budget e) := by
  calc
    _ ≤ ∑ e, weight e*(C*budget e) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hcap e) (hw e)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring

-- FINITE_SUM_MONOTONE + SQUARE_NONNEG + LINEAR_ARITH
theorem weighted_midpoint_budget {Z : Type*} [Fintype Z]
    (right mid left weight : Z → ℝ)
    (hw : ∀ z, 0 ≤ weight z) :
    (∑ z, weight z*(left z-right z)^2) ≤
      2*(∑ z, weight z*((left z-mid z)^2+(mid z-right z)^2)) := by
  calc
    _ ≤ ∑ z, weight z*(2*((left z-mid z)^2+(mid z-right z)^2)) := by
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (hw z)
      nlinarith [sq_nonneg (left z+right z-2*mid z)]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

end YMTransfer.Training

#print axioms YMTransfer.Training.reciprocal_floor
#print axioms YMTransfer.Training.restricted_mass_floor
#print axioms YMTransfer.Training.zero_loading
#print axioms YMTransfer.Training.ratio_payload_bound
#print axioms YMTransfer.Training.edge_weight_budget
#print axioms YMTransfer.Training.weighted_midpoint_budget

end MassGapArchive.M063

/-! Archive TransferLinked: evidence/ym-j18-transfer-comparison/OverlapConstruction.lean
Original Git blob 696461d62db208b41276a64812e8df5a0a6e4485. Redundant imports lifted; source statements/proofs preserved.
Standalone source is mathematical research or curriculum, not a physical mass-gap certificate. -/
namespace MassGapArchive.TransferLinked

/-! Author: Uncle Ted.
Construct a finite mediator path measure directly from row overlap.
The uniform lower overlap bound remains a model-specific hypothesis. -/
open scoped BigOperators

namespace YMTransfer

theorem overlap_mediator_exists {X : Type*} [Fintype X]
    (q K : X → X → ℝ) (μ : X → ℝ) (α : ℝ)
    (hα : 0 < α)
    (hq : ∀ x y, 0 ≤ q x y)
    (hK : ∀ x z, 0 ≤ K x z)
    (hrow : ∀ x, (∑ y, q x y) = μ x)
    (hcol : ∀ y, (∑ x, q x y) = μ y)
    (hs : ∀ x y, 0 < q x y → α ≤ ∑ z, min (K x z) (K y z)) :
    ∃ g : X → X → X → ℝ,
      (∀ x y z, 0 ≤ g x y z) ∧
      (∀ x y, (∑ z, g x y z) = q x y) ∧
      (∀ x z, (∑ y, g x y z) ≤ (1/α)*(μ x*K x z)) ∧
      (∀ y z, (∑ x, g x y z) ≤ (1/α)*(μ y*K y z)) := by
  let m := fun x y z => min (K x z) (K y z)
  let s := fun x y => ∑ z, m x y z
  let g := fun x y z => q x y * (m x y z / s x y)
  have hm : ∀ x y z, 0 ≤ m x y z := by
    intro x y z
    exact le_min (hK x z) (hK y z)
  have hsn : ∀ x y, 0 ≤ s x y := fun x y =>
    Finset.sum_nonneg (fun z _ => hm x y z)
  have hg : ∀ x y z, 0 ≤ g x y z := fun x y z =>
    mul_nonneg (hq x y) (div_nonneg (hm x y z) (hsn x y))
  have hsp : ∀ x y, q x y ≠ 0 → 0 < s x y := by
    intro x y hn
    have hp : 0 < q x y := lt_of_le_of_ne (hq x y) (Ne.symm hn)
    exact hα.trans_le (hs x y hp)
  have hsum : ∀ x y, (∑ z, g x y z) = q x y := by
    intro x y
    by_cases hz : q x y = 0
    · simp [g, hz]
    · simp only [g]
      rw [← Finset.mul_sum, ← Finset.sum_div]
      change q x y * (s x y / s x y) = q x y
      rw [div_self (ne_of_gt (hsp x y hz)), mul_one]
  have hgl : ∀ x y z, g x y z ≤ q x y*(K x z/α) := by
    intro x y z
    by_cases hz : q x y = 0
    · simp [g,hz]
    · have hp : 0 < q x y := lt_of_le_of_ne (hq x y) (Ne.symm hz)
      have hle : m x y z * α ≤ K x z * s x y :=
        (mul_le_mul_of_nonneg_right (min_le_left (K x z) (K y z)) hα.le).trans
          (mul_le_mul_of_nonneg_left (hs x y hp) (hK x z))
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ (hsp x y hz) hα).2 hle) (hq x y)
  have hgr : ∀ x y z, g x y z ≤ q x y*(K y z/α) := by
    intro x y z
    by_cases hz : q x y = 0
    · simp [g,hz]
    · have hp : 0 < q x y := lt_of_le_of_ne (hq x y) (Ne.symm hz)
      have hle : m x y z * α ≤ K y z * s x y :=
        (mul_le_mul_of_nonneg_right (min_le_right (K x z) (K y z)) hα.le).trans
          (mul_le_mul_of_nonneg_left (hs x y hp) (hK y z))
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ (hsp x y hz) hα).2 hle) (hq x y)
  refine ⟨g, hg, hsum, ?_, ?_⟩
  · intro x z
    calc
      _ ≤ ∑ y, q x y * (K x z / α) :=
        Finset.sum_le_sum fun y _ => hgl x y z
      _ = (∑ y, q x y) * (K x z / α) := by rw [Finset.sum_mul]
      _ = _ := by rw [hrow x]; ring
  · intro y z
    calc
      _ ≤ ∑ x, q x y * (K y z / α) :=
        Finset.sum_le_sum fun x _ => hgr x y z
      _ = (∑ x, q x y) * (K y z / α) := by rw [Finset.sum_mul]
      _ = _ := by rw [hcol y]; ring

theorem finite_overlap_comparison {X : Type*} [Fintype X]
    (q K : X → X → ℝ) (μ f : X → ℝ) (α : ℝ)
    (hα : 0 < α)
    (hq : ∀ x y, 0 ≤ q x y)
    (hK : ∀ x z, 0 ≤ K x z)
    (hrow : ∀ x, (∑ y, q x y) = μ x)
    (hcol : ∀ y, (∑ x, q x y) = μ y)
    (hs : ∀ x y, 0 < q x y → α ≤ ∑ z, min (K x z) (K y z)) :
    (∑ x, ∑ y, q x y * (f x - f y)^2) ≤
      4*(1/α)*(∑ x, ∑ z, (μ x*K x z)*(f x-f z)^2) := by
  obtain ⟨g,hg,hm,hl,hr⟩ := overlap_mediator_exists q K μ α hα hq hK hrow hcol hs
  exact finite_mediator_bound q (fun x z => μ x * K x z) g f (1/α) hg hm hl hr

end YMTransfer

#print axioms YMTransfer.overlap_mediator_exists
#print axioms YMTransfer.finite_overlap_comparison

end MassGapArchive.TransferLinked

/-!
All 63 relevant original repo source sections are present; three identical
independent-replay files are duplicate Git blobs of the three recorded tasks.
Historical native-rejected and consolidation-incompatible declarations remain
visible as commented exact source and do not enter the proof environment.
No missing physical assumption is converted into an axiom. Exact source blob SHA
recorded above each section. Three external restored reference modules are NOT imported. Their dependent sections are inactive archive text in this portable edition.
-/

/-!
## Finite SU(2) candidate matrix bridge — native verified, not physical identification

Source: Lumenary Academy, Apache-2.0, MatrixGroups.lean at Git blob
bb9c95c01ddbebd0763e43440c274c9dfe493a2e.
https://github.com/lumenary-academy/lumenary-scientia/blob/main/formal/Lumenary/MatrixGroups.lean
License and prior named product receipts: experiments/yang-mills-su2-matrix-actions/.
The source norm and membership statements and bodies are retained; the namespace
is local to this archive. The four candidate quaternion relation proofs are the
native-accepted Neo-selected source tactic; only their unused simp argument and
unreachable fallback arms (reported by native lint) are removed. M05 is the
explicitly authorized instructor constructor example selected by the isolated
Neo source route; M06 and the finite range use selected existing Mathlib actions.
M06's noncomputable marker is the compiler-requested mechanical correction.
M00 actual physical representation/trace/Haar binding, inverse, subgroup match and
continuity remain OPEN. M07 stays blocked. No mass-gap conclusion is asserted.
-/
namespace MassGapArchive.SU2MatrixBridge
open Matrix

theorem su2_norm_source (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 := by
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, h, Complex.ofReal_one]
#print axioms su2_norm_source

theorem su2_mem (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    !![a, -(starRingEnd ℂ) b; b, (starRingEnd ℂ) a] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have h' : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, h, Complex.ofReal_one]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | ring1 | linear_combination h'
  · simp [Matrix.det_fin_two]
    linear_combination h'
#print axioms su2_mem


theorem held_i_sq : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem held_j_sq : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem held_ij : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = (!![0, -Complex.I; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem held_ji : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) = -(!![0, -Complex.I; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

def M05_basis : QuaternionAlgebra.Basis (R := ℝ)
    (Matrix (Fin 2) (Fin 2) ℂ) (-1) 0 (-1) where
  i := (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
  j := (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
  k := (!![0, -Complex.I; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ)
  i_mul_i := by simpa only [neg_one_smul, zero_smul, add_zero] using held_i_sq
  j_mul_j := by simpa only [neg_one_smul] using held_j_sq
  i_mul_j := held_ij
  j_mul_i := by simpa only [zero_smul, zero_sub] using held_ji
#print axioms M05_basis

noncomputable def M06_lift : QuaternionAlgebra ℝ (-1) 0 (-1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  QuaternionAlgebra.Basis.liftHom M05_basis
#print axioms M06_lift

theorem M00_candidate_range : M06_lift.range = Algebra.adjoin ℝ {M05_basis.i, M05_basis.j, M05_basis.k} :=
  QuaternionAlgebra.Basis.range_liftHom M05_basis
#print axioms M00_candidate_range

#print axioms held_i_sq
#print axioms held_j_sq
#print axioms held_ij
#print axioms held_ji
end MassGapArchive.SU2MatrixBridge

open Lean Elab Command in
elab "#massgapAuditAll" : command => do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (n,c) in env.constants.toList do
    if let .thmInfo _ := c then
      let s := n.toString
      if s.startsWith "MassGapArchive." || s.startsWith "MassGapFull." || s.startsWith "NeoYMSpectralCurriculum." || s.startsWith "AxiomWilsonStationaryCandidate." then
        checked := checked + 1
        let a ← Lean.collectAxioms n
        unless a.all (fun x => allowed.contains x) do
          throwError "Unapproved axiom in {n}: {a}"
  logInfo m!"ALL ARCHIVE THEOREMS AXIOM AUDITED: {checked}"
set_option maxHeartbeats 0 in
#massgapAuditAll

/-
External source audit — October 28 2026 Yang–Mills construction.
Primary review: Yang–Mills group, 2026-11-10 assessment; public source
yang-mills-group/YM pinned 319ecd5274241200b27bb5b143a59133fd670ea6,
submissions/openai-20261028. Apache-2.0 with NOTICE/third-party attribution;
Lean 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
This is a source audit, not local external kernel replay or import.

The group's independently checked stronger endpoint
YMReview.Acceptance.combined_acceptance retains one Wilson family,
refinement, mixed table and selected-phase reconstruction witness.
Reported public jointExistence/combined/OPE Comparator checks passed
at their stated scope. The public Wightman W0 forward-cone condition and
one invariant vacuum line within a selected phase do not imply a positive
mass gap. A5 TwoPointScale.MassLimit is a positive fixed separated
correlation-root quantity, explicitly not a spectral mass. The selected
scalar stress-trace OS bridge is not a full cutoff physical Hilbert comparison;
mixed-phase agreement and large-volume uniqueness remain unproved.

Source-supported bridge candidate: external YM/Fields/Lo.lean:76–95
Outfield.daylight obtains a vacuum-preserving isometric translation
intertwiner into selected OS chamber. Fields/Spectrum.lean:103–121
Action.Intervenes carries the compatibility, and Action.spectrum uses
an intermediate equality between diagonal momentum measures.
YM/Heat/Lift.lean:60–65,95–114 relates heat matrix elements to a damped
joint spectral measure. The public witness does not expose an onto map;
an exact same-witness isometric spectral comparison may suffice for
one-way OS-to-Wightman gap transfer if its hypotheses are verified.

Open Axiom interfaces, unchanged: H00 actual physical absorption binding
OR G14 actual paid-decrement identification; source-relative margin,
physical cutoff normalization/coverage, full centered core uniform gap
(C12,C13,C46), common core and physical time pairings/recovery
(C41–45), and exact selected chamber/Wightman identification (C49–51).
Axiom's stationary-time SU(2) raw law and the external finite isotropic
torus full-UV then mixed IR subsequence are not already the same limit.
Identify measure/action conventions, order of limits, selected phase,
vacuum projection, actual field/source, full dense core and physical
time before applying any external bridge or conditional FormComparison.
No existing theorem, hypothesis, proof-acceptance state or axis of
generality is promoted by this comment. No mass gap claimed.
-/


/-
Source-audit graph supplements (metadata only; no central physical status is changed):
* YangMillsExternalBridge20261028.json — 31 nodes, 67 dependency edges.
* YangMillsExternalAtomic20261028.json — 37 atomic children of ten open mappings, 72 child dependency edges.
The EXT20261028 namespace is separate from the original physical DAG. The cited external reported results
are not new local Lean declarations or proof receipts. No hypothesis is discharged by this section.
-/


/-!
## Constructed source-compatible original-time lattice geometry

This independent model uses dyadic spatial periods 2^(k_i+2), finite spatial
coordinates, three positive spatial directions and unbounded integer time.
It follows the positive-link/outgoing-origin convention in v59 and v60:
https://github.com/wwwourstudio/Axiom/blob/adea2d11ef20ab160061bda13f621225435e75de/evidence/ym-j18-transfer-comparison/TEACHER-MATCHED-PHYSICAL-SHELL-ALL-INCIDENCE-COVERAGE.md#L9-L13
https://github.com/wwwourstudio/Axiom/blob/829351b27b10492e34ee80297e0af8aa2fd132d7/evidence/ym-j18-transfer-comparison/TEACHER-SUMMED-MATCHED-CLASS-LOCAL-CONDITIONAL-EXTERIOR-LOSS.md#L17-L20
The signed plaquette ordering follows the finite analogue in PublicWilson.lean
https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/PublicWilson.lean#L20-L23
but temporal edges here increment Int rather than a periodic finite time coordinate.

This is a constructed candidate regulator, not identification with the actual
physical regulator, Haar measure, original stationary Wilson law, or canonical
source. No full lattice spectral gap or continuum statement is asserted.
-/
namespace MassGapArchive.ConstructedDomain
def period (k : Fin 3 → Nat) (i : Fin 3) : Nat := 2 ^ (k i + 2)
theorem period_ge_four (k : Fin 3 → Nat) (i : Fin 3) : 4 ≤ period k i :=
  Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_add_left 2 (k i))
theorem period_even (k : Fin 3 → Nat) (i : Fin 3) : ∃ m : Nat, period k i = 2 * m :=
  ⟨2 ^ (k i + 1), (Nat.pow_succ 2 (k i + 1)).trans (Nat.mul_comm _ _)⟩
abbrev SpatialSite (k : Fin 3 → Nat) := (i : Fin 3) → Fin (period k i)
abbrev Origin (k : Fin 3 → Nat) := Int × SpatialSite k
inductive Direction where
  | spatial (i : Fin 3)
  | temporal
  deriving DecidableEq
abbrev RawLink (k : Fin 3 → Nat) := Origin k × Direction
def spatialNext (k : Fin 3 → Nat) (x : SpatialSite k) (i : Fin 3) : SpatialSite k :=
  fun j => if j = i then
    ⟨(x j).val.succ % period k j, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) (period_ge_four k j))⟩
  else x j
def next (k : Fin 3 → Nat) (x : Origin k) : Direction → Origin k
  | .spatial i => (x.1, spatialNext k x.2 i)
  | .temporal => (x.1 + 1, x.2)
def plaquette (k : Fin 3 → Nat) (x : Origin k) (d e : Direction) (_ : d ≠ e) : List (RawLink k × Bool) :=
  [((x, d), true), ((next k x d, e), true),
   ((next k x e, d), false), ((x, e), false)]
theorem next_temporal_time (k : Fin 3 → Nat) (x : Origin k) :
    (next k x .temporal).1 = x.1 + 1 := rfl
theorem next_spatial_time (k : Fin 3 → Nat) (x : Origin k) (i : Fin 3) :
    (next k x (.spatial i)).1 = x.1 := rfl
#check RawLink
#check plaquette
#print axioms period_ge_four
#print axioms period_even
#print axioms next_temporal_time
#print axioms next_spatial_time
end MassGapArchive.ConstructedDomain

/-!
Constructed signed-cycle extension: independent native-verified source from
AxiomConstructedSignedCycle archive (SHA-256
99a611e0af806914029c997c418d5832a9a6fd425819a72992ec6f7a6d20be02).
The closure lemmas establish endpoint commutation and signed-edge chain closure
on the constructed domain only. They do not establish uniqueness of actual
physical plaquettes or identification with the stationary Wilson law.
-/
namespace MassGapArchive.ConstructedDomain
theorem spatialNext_other (k : Fin 3 → Nat) (x : SpatialSite k) (i j : Fin 3) (h : j ≠ i) :
    spatialNext k x i j = x j := by simp [spatialNext, h]
theorem spatialNext_at_value (k : Fin 3 → Nat) (x : SpatialSite k) (i : Fin 3) :
    (spatialNext k x i i).val = (x i).val.succ % period k i := by simp [spatialNext]
theorem spatialNext_commute (k : Fin 3 → Nat) (x : SpatialSite k) (i j : Fin 3) (h : i ≠ j) :
    spatialNext k (spatialNext k x i) j = spatialNext k (spatialNext k x j) i := by
  funext q
  by_cases hqi : q = i
  · subst q
    simp [spatialNext, h]
  · by_cases hqj : q = j
    · subst q
      simp [spatialNext, hqi]
    · simp [spatialNext, hqi, hqj]
theorem next_mixed_commute (k : Fin 3 → Nat) (x : Origin k) (i : Fin 3) :
    next k (next k x (.spatial i)) .temporal = next k (next k x .temporal) (.spatial i) := rfl
theorem next_distinct_commute (k : Fin 3 → Nat) (x : Origin k) (d e : Direction) (h : d ≠ e) :
    next k (next k x d) e = next k (next k x e) d := by
  cases d with
  | spatial i =>
    cases e with
    | spatial j =>
      have hij : i ≠ j := fun he => h (congrArg Direction.spatial he)
      simp only [next, spatialNext_commute k x.2 i j hij]
    | temporal => exact next_mixed_commute k x i
  | temporal =>
    cases e with
    | spatial j => exact (next_mixed_commute k x j).symm
    | temporal => exact False.elim (h rfl)
abbrev SignedEdge (k : Fin 3 → Nat) := RawLink k × Bool
def signedSource (k : Fin 3 → Nat) (l : SignedEdge k) : Origin k :=
  if l.2 then l.1.1 else next k l.1.1 l.1.2
def signedTarget (k : Fin 3 → Nat) (l : SignedEdge k) : Origin k :=
  if l.2 then next k l.1.1 l.1.2 else l.1.1
def edgeChain (k : Fin 3 → Nat) (a b : Origin k) : List (SignedEdge k) → Prop
  | [] => a = b
  | e :: es => a = signedSource k e ∧ edgeChain k (signedTarget k e) b es
theorem plaquette_closed (k : Fin 3 → Nat) (x : Origin k) (d e : Direction) (h : d ≠ e) :
    edgeChain k x x (plaquette k x d e h) := by
  simp [plaquette, edgeChain, signedSource, signedTarget, next_distinct_commute k x d e h]
#print axioms spatialNext_other
#print axioms spatialNext_at_value
#print axioms spatialNext_commute
#print axioms next_mixed_commute
#print axioms next_distinct_commute
#print axioms plaquette_closed
end MassGapArchive.ConstructedDomain

/-!
Constructed distinct-link incidence extension: independently native-verified
source CertifiedDistinctIncidence.lean (SHA-256
c9562b0a3131530765e2962797bd0d07d2dba75948dc8cf08467e5e178af7087).
The four positive links are distinct; canonical shared plaquette uniqueness
is proved for two distinct-direction links. Opposite-parallel incidence and
identification with the actual v59 physical geometry remain open.
-/

namespace MassGapArchive.ConstructedDomain
theorem outgoing_direction_distinct (k : Fin 3 → Nat) (x : Origin k)
    (d e : Direction) (h : d ≠ e) :
    ((x, d) : RawLink k) ≠ (x, e) := by
  intro hh
  exact h (congrArg Prod.snd hh)

def containsRaw (k : Fin 3 → Nat) (x : Origin k) (d e : Direction)
    (h : d ≠ e) (l : RawLink k) : Prop :=
  l ∈ (plaquette k x d e h).map Prod.fst

theorem contains_first_iff (k : Fin 3 → Nat) (x a : Origin k)
    (d e : Direction) (h : d ≠ e) :
    containsRaw k x d e h (a,d) ↔ a = x ∨ a = next k x e := by
  simp [containsRaw, plaquette, h]

theorem contains_second_iff (k : Fin 3 → Nat) (x b : Origin k)
    (d e : Direction) (h : d ≠ e) :
    containsRaw k x d e h (b,e) ↔ b = x ∨ b = next k x d := by
  simp [containsRaw, plaquette, Ne.symm h, or_comm]

theorem next_spatial_other_coordinate (k : Fin 3 → Nat) (x : Origin k)
    (d : Direction) (i : Fin 3) (h : d ≠ .spatial i) :
    (next k x d).2 i = x.2 i := by
  cases d with
  | temporal => rfl
  | spatial j =>
    have hij : i ≠ j := by
      intro hh
      apply h
      rw [hh]
    simp [next, spatialNext, hij]

theorem next_non_temporal_time (k : Fin 3 → Nat) (x : Origin k)
    (d : Direction) (h : d ≠ .temporal) :
    (next k x d).1 = x.1 := by
  cases d with
  | temporal => exact False.elim (h rfl)
  | spatial i => rfl
#print axioms outgoing_direction_distinct
#print axioms contains_first_iff
#print axioms contains_second_iff
#print axioms next_spatial_other_coordinate
#print axioms next_non_temporal_time
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain
theorem raw_four_distinct_given_steps (k : Fin 3 → Nat) (x : Origin k)
    (d e : Direction) (h : d ≠ e)
    (hd : next k x d ≠ x) (he : next k x e ≠ x) :
    ((plaquette k x d e h).map Prod.fst).Nodup := by
  simp [plaquette, h, Ne.symm h, hd, he, Ne.symm hd, Ne.symm he]

theorem contains_direction (k : Fin 3 → Nat) (x a : Origin k)
    (d e u : Direction) (h : d ≠ e)
    (ha : containsRaw k x d e h (a,u)) : u = d ∨ u = e := by
  simp [containsRaw, plaquette] at ha
  rcases ha with h1 | h2 | h3 | h4
  · exact Or.inl h1.2
  · exact Or.inr h2.2
  · exact Or.inl h3.2
  · exact Or.inr h4.2

theorem moved_same_time (k : Fin 3 → Nat) (x a : Origin k) (d : Direction)
    (ha : a = x ∨ a = next k x d) (ht : d ≠ .temporal) :
    a.1 = x.1 := by
  rcases ha with ha | ha
  · rw [ha]
  · rw [ha, next_non_temporal_time k x d ht]

theorem moved_same_coordinate (k : Fin 3 → Nat) (x a : Origin k) (d : Direction)
    (i : Fin 3) (ha : a = x ∨ a = next k x d) (ht : d ≠ .spatial i) :
    a.2 i = x.2 i := by
  rcases ha with ha | ha
  · rw [ha]
  · rw [ha, next_spatial_other_coordinate k x d i ht]

theorem anchor_unique_distinct_direction (k : Fin 3 → Nat)
    (x y a b : Origin k) (d e : Direction) (h : d ≠ e)
    (ax : containsRaw k x d e h (a,d)) (bx : containsRaw k x d e h (b,e))
    (ay : containsRaw k y d e h (a,d)) (byy : containsRaw k y d e h (b,e)) :
    x = y := by
  have sax := (contains_first_iff k x a d e h).mp ax
  have say := (contains_first_iff k y a d e h).mp ay
  have sbx := (contains_second_iff k x b d e h).mp bx
  have sby := (contains_second_iff k y b d e h).mp byy
  apply Prod.ext
  · by_cases ht : e = .temporal
    · have hd : d ≠ .temporal := by simpa [ht] using h
      exact (moved_same_time k x b d sbx hd).symm.trans (moved_same_time k y b d sby hd)
    · exact (moved_same_time k x a e sax ht).symm.trans (moved_same_time k y a e say ht)
  · funext i
    by_cases hi : e = .spatial i
    · have hd : d ≠ .spatial i := by simpa [hi] using h
      exact (moved_same_coordinate k x b d i sbx hd).symm.trans (moved_same_coordinate k y b d i sby hd)
    · exact (moved_same_coordinate k x a e i sax hi).symm.trans (moved_same_coordinate k y a e i say hi)

#print axioms raw_four_distinct_given_steps
#print axioms contains_direction
#print axioms moved_same_time
#print axioms moved_same_coordinate
#print axioms anchor_unique_distinct_direction
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain
def directionRank : Direction → Nat
  | .spatial i => i.val
  | .temporal => 3

theorem directionRank_injective (d e : Direction)
    (h : directionRank d = directionRank e) : d = e := by
  cases d with
  | temporal =>
    cases e with
    | temporal => rfl
    | spatial i =>
      have hi := i.isLt
      simp [directionRank] at h
      omega
  | spatial i =>
    cases e with
    | temporal =>
      have hi := i.isLt
      simp [directionRank] at h
      omega
    | spatial j =>
      have hij : i = j := Fin.ext h
      rw [hij]

theorem pair_match (k : Fin 3 → Nat) (x a b : Origin k)
    (d e u v : Direction) (h : d ≠ e) (huv : u ≠ v)
    (ha : containsRaw k x d e h (a,u))
    (hb : containsRaw k x d e h (b,v)) :
    (u = d ∧ v = e) ∨ (u = e ∧ v = d) := by
  rcases (contains_direction k x a d e u h ha) with hu | hu
  · rcases (contains_direction k x b d e v h hb) with hv | hv
    · exact False.elim (huv (hu.trans hv.symm))
    · exact Or.inl ⟨hu,hv⟩
  · rcases (contains_direction k x b d e v h hb) with hv | hv
    · exact Or.inr ⟨hu,hv⟩
    · exact False.elim (huv (hu.trans hv.symm))

theorem canonical_shared_distinct_direction_unique (k : Fin 3 → Nat)
    (x y a b : Origin k) (d e f g u v : Direction)
    (hde : d ≠ e) (hfg : f ≠ g) (huv : u ≠ v)
    (ord1 : directionRank d < directionRank e)
    (ord2 : directionRank f < directionRank g)
    (ax : containsRaw k x d e hde (a,u))
    (bx : containsRaw k x d e hde (b,v))
    (ay : containsRaw k y f g hfg (a,u))
    (byy : containsRaw k y f g hfg (b,v)) :
    x = y ∧ d = f ∧ e = g := by
  rcases pair_match k x a b d e u v hde huv ax bx with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · rcases pair_match k y a b f g u v hfg huv ay byy with ⟨hu2,hv2⟩ | ⟨hu2,hv2⟩
    · have hdf : d = f := hu.symm.trans hu2
      have heg : e = g := hv.symm.trans hv2
      subst f
      subst g
      subst u
      subst v
      exact ⟨anchor_unique_distinct_direction k x y a b d e hde ax bx ay byy,rfl,rfl⟩
    · have hdg : d = g := hu.symm.trans hu2
      have hef : e = f := hv.symm.trans hv2
      rw [← hef, ← hdg] at ord2
      omega
  · rcases pair_match k y a b f g u v hfg huv ay byy with ⟨hu2,hv2⟩ | ⟨hu2,hv2⟩
    · have hef : e = f := hu.symm.trans hu2
      have hdg : d = g := hv.symm.trans hv2
      rw [← hef, ← hdg] at ord2
      omega
    · have heg : e = g := hu.symm.trans hu2
      have hdf : d = f := hv.symm.trans hv2
      subst f
      subst g
      subst u
      subst v
      exact ⟨anchor_unique_distinct_direction k x y b a d e hde bx ax byy ay,rfl,rfl⟩

theorem contains_swap_iff (k : Fin 3 → Nat) (x a : Origin k)
    (d e u : Direction) (h : d ≠ e) :
    containsRaw k x d e h (a,u) ↔ containsRaw k x e d (Ne.symm h) (a,u) := by
  simp [containsRaw, plaquette, or_left_comm, or_comm]

#print axioms directionRank_injective
#print axioms pair_match
#print axioms canonical_shared_distinct_direction_unique
#print axioms contains_swap_iff
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain
theorem spatial_next_no_fixed (k : Fin 3 → Nat)
    (x : SpatialSite k) (i : Fin 3) : spatialNext k x i ≠ x := by
  intro heq
  have hv := congrArg (fun z : SpatialSite k => (z i).val) heq
  have hm : ((x i).val + 1) % period k i = (x i).val := by
    simpa [spatialNext, Nat.succ_eq_add_one] using hv
  have hx := (x i).isLt
  have hn := period_ge_four k i
  by_cases ht : (x i).val + 1 < period k i
  · rw [Nat.mod_eq_of_lt ht] at hm
    omega
  · have hh : (x i).val + 1 = period k i := by omega
    rw [hh, Nat.mod_self] at hm
    omega

theorem next_no_fixed (k : Fin 3 → Nat) (x : Origin k)
    (d : Direction) : next k x d ≠ x := by
  cases d with
  | spatial i =>
    intro hh
    exact spatial_next_no_fixed k x.2 i (congrArg Prod.snd hh)
  | temporal =>
    intro hh
    have ht := congrArg Prod.fst hh
    change x.1 + 1 = x.1 at ht
    omega

theorem raw_four_distinct (k : Fin 3 → Nat) (x : Origin k)
    (d e : Direction) (h : d ≠ e) :
    ((plaquette k x d e h).map Prod.fst).Nodup :=
  raw_four_distinct_given_steps k x d e h (next_no_fixed k x d) (next_no_fixed k x e)

theorem canonical_order_either (d e : Direction) (h : d ≠ e) :
    directionRank d < directionRank e ∨ directionRank e < directionRank d := by
  have hn : directionRank d ≠ directionRank e := fun he => h (directionRank_injective d e he)
  omega
#print axioms spatial_next_no_fixed
#print axioms next_no_fixed
#print axioms raw_four_distinct
#print axioms canonical_order_either
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain
theorem spatial_two_step_no_fixed (k : Fin 3 → Nat)
    (x : SpatialSite k) (i : Fin 3) :
    spatialNext k (spatialNext k x i) i ≠ x := by
  intro heq
  have hv := congrArg (fun z : SpatialSite k => (z i).val) heq
  have hm : (((x i).val + 1) % period k i + 1) % period k i = (x i).val := by
    simpa [spatialNext, Nat.succ_eq_add_one] using hv
  have hx := (x i).isLt
  have hn := period_ge_four k i
  by_cases h1 : (x i).val + 1 < period k i
  · rw [Nat.mod_eq_of_lt h1] at hm
    by_cases h2 : (x i).val + 1 + 1 < period k i
    · rw [Nat.mod_eq_of_lt h2] at hm
      omega
    · have hh : (x i).val + 1 + 1 = period k i := by omega
      rw [hh, Nat.mod_self] at hm
      omega
  · have hh : (x i).val + 1 = period k i := by omega
    rw [hh, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < period k i by omega)] at hm
    omega
#print axioms spatial_two_step_no_fixed
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain
theorem next_distinct_no_two_return (k : Fin 3 → Nat) (x : Origin k)
    (d e : Direction) (h : d ≠ e) : next k (next k x d) e ≠ x := by
  intro hret
  cases d with
  | temporal =>
    have he : e ≠ .temporal := fun he => h he.symm
    have ht := next_non_temporal_time k (next k x .temporal) e he
    have htime := congrArg Prod.fst hret
    change (next k (next k x .temporal) e).1 = x.1 at htime
    rw [ht] at htime
    change x.1 + 1 = x.1 at htime
    omega
  | spatial i =>
    have he : e ≠ .spatial i := fun he => h he.symm
    have hc := next_spatial_other_coordinate k (next k x (.spatial i)) e i he
    have hfin := congrArg (fun z : Origin k => z.2 i) hret
    change (next k (next k x (.spatial i)) e).2 i = x.2 i at hfin
    rw [hc] at hfin
    change spatialNext k x.2 i i = x.2 i at hfin
    apply spatial_next_no_fixed k x.2 i
    funext j
    by_cases hj : j = i
    · subst j
      exact hfin
    · exact spatialNext_other k x.2 i j hj
#print axioms next_distinct_no_two_return
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain
theorem next_temporal_twice_nonfixed (k : Fin 3 → Nat) (x : Origin k) : next k (next k x .temporal) .temporal ≠ x := by
  intro h
  have ht : x.1 + 1 + 1 = x.1 := congrArg Prod.fst h
  have hc : x.1 + ((1 : Int) + 1) = x.1 + 0 :=
    (Int.add_assoc x.1 1 1).symm.trans (ht.trans (Int.add_zero x.1).symm)
  exact (by decide : (1 : Int) + 1 ≠ 0) (Int.add_left_cancel hc)
#print axioms next_temporal_twice_nonfixed
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain
theorem next_two_step_no_return (k : Fin 3 → Nat) (x : Origin k) (d e : Direction) :
    next k (next k x d) e ≠ x := by
  by_cases h : d = e
  · subst e
    cases d with
    | temporal => exact next_temporal_twice_nonfixed k x
    | spatial i =>
      intro heq
      exact spatial_two_step_no_fixed k x.2 i (congrArg Prod.snd heq)
  · exact next_distinct_no_two_return k x d e h
#print axioms next_two_step_no_return
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain

theorem same_direction_distinct_anchor {α β : Type} (a b : α) (u : β)
    (h : (a,u) ≠ (b,u)) : a ≠ b := by
  intro hab
  exact h (congrArg (fun z => (z,u)) hab)

theorem two_choice_distinct_pair {α : Type} (x y a b : α)
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) (h : a ≠ b) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact False.elim (h (ha.trans hb.symm))
    · exact Or.inl ⟨ha,hb⟩
  · rcases hb with hb | hb
    · exact Or.inr ⟨ha,hb⟩
    · exact False.elim (h (ha.trans hb.symm))

#print axioms same_direction_distinct_anchor
#print axioms two_choice_distinct_pair
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain

theorem first_axis_opposite_anchors (k : Fin 3 → Nat) (x a b : Origin k)
    (d e : Direction) (h : d ≠ e)
    (hab : ((a,d) : RawLink k) ≠ (b,d))
    (ha : containsRaw k x d e h (a,d))
    (hb : containsRaw k x d e h (b,d)) :
    (a = x ∧ b = next k x e) ∨ (a = next k x e ∧ b = x) :=
  two_choice_distinct_pair x (next k x e) a b
    ((contains_first_iff k x a d e h).mp ha)
    ((contains_first_iff k x b d e h).mp hb)
    (same_direction_distinct_anchor a b d hab)

theorem second_axis_opposite_anchors (k : Fin 3 → Nat) (x a b : Origin k)
    (d e : Direction) (h : d ≠ e)
    (hab : ((a,e) : RawLink k) ≠ (b,e))
    (ha : containsRaw k x d e h (a,e))
    (hb : containsRaw k x d e h (b,e)) :
    (a = x ∧ b = next k x d) ∨ (a = next k x d ∧ b = x) :=
  two_choice_distinct_pair x (next k x d) a b
    ((contains_second_iff k x a d e h).mp ha)
    ((contains_second_iff k x b d e h).mp hb)
    (same_direction_distinct_anchor a b e hab)

theorem canonical_opposite_anchor_extraction (k : Fin 3 → Nat)
    (x a b : Origin k) (d e u : Direction) (h : d ≠ e)
    (hab : ((a,u) : RawLink k) ≠ (b,u))
    (ha : containsRaw k x d e h (a,u))
    (hb : containsRaw k x d e h (b,u)) :
    ∃ t : Direction, ((u = d ∧ t = e) ∨ (u = e ∧ t = d)) ∧ u ≠ t ∧
      ((a = x ∧ b = next k x t) ∨ (a = next k x t ∧ b = x)) := by
  rcases contains_direction k x a d e u h ha with hu | hu
  · subst u
    exact ⟨e, Or.inl ⟨rfl,rfl⟩, h, first_axis_opposite_anchors k x a b d e h hab ha hb⟩
  · subst u
    exact ⟨d, Or.inr ⟨rfl,rfl⟩, Ne.symm h, second_axis_opposite_anchors k x a b d e h hab ha hb⟩

#print axioms first_axis_opposite_anchors
#print axioms second_axis_opposite_anchors
#print axioms canonical_opposite_anchor_extraction
end MassGapArchive.ConstructedDomain
namespace MassGapArchive.ConstructedDomain
/- P13b.02/L1: changed coordinate, using only the verified nonfixed and unchanged-other lemmas. -/
theorem spatial_next_own_coordinate_nonfixed (k : Fin 3 → Nat) (x : SpatialSite k) (i : Fin 3) :
    spatialNext k x i i ≠ x i := by
  intro h
  apply spatial_next_no_fixed k x i
  funext j
  by_cases hj : j = i
  · subst j
    exact h
  · exact spatialNext_other k x i j hj
#print axioms spatial_next_own_coordinate_nonfixed
end MassGapArchive.ConstructedDomain
namespace MassGapArchive.ConstructedDomain
/- L2: mixed directions have unequal first components. -/
theorem next_temporal_ne_spatial (k : Fin 3 → Nat) (x : Origin k) (i : Fin 3) :
    next k x .temporal ≠ next k x (.spatial i) := by
  intro h
  have ht := congrArg Prod.fst h
  change x.1 + 1 = x.1 at ht
  omega
#print axioms next_temporal_ne_spatial
/- L3: distinct spatial directions differ at the first changed coordinate. -/
theorem next_spatial_ne_of_ne (k : Fin 3 → Nat) (x : Origin k) (i j : Fin 3) (hij : i ≠ j) :
    next k x (.spatial i) ≠ next k x (.spatial j) := by
  intro h
  have hc := congrArg (fun z : Origin k => z.2 i) h
  change spatialNext k x.2 i i = spatialNext k x.2 j i at hc
  rw [spatialNext_other k x.2 j i hij] at hc
  exact spatial_next_own_coordinate_nonfixed k x.2 i hc
#print axioms next_spatial_ne_of_ne
/- Join: fixed-origin positive-step targets determine the direction. -/
theorem next_direction_injective (k : Fin 3 → Nat) (x : Origin k) (d e : Direction)
    (h : next k x d = next k x e) : d = e := by
  cases d with
  | temporal =>
    cases e with
    | temporal => rfl
    | spatial i => exact False.elim (next_temporal_ne_spatial k x i h)
  | spatial i =>
    cases e with
    | temporal => exact False.elim (next_temporal_ne_spatial k x i h.symm)
    | spatial j =>
      by_cases hij : i = j
      · exact congrArg Direction.spatial hij
      · exact False.elim (next_spatial_ne_of_ne k x i j hij h)
#print axioms next_direction_injective
end MassGapArchive.ConstructedDomain
namespace MassGapArchive.ConstructedDomain
/- P13b.04/O1: two extracted anchor pairs with the same orientation. -/
theorem opposite_same_orientation_unique (k : Fin 3 → Nat)
    (x y a b : Origin k) (t s : Direction)
    (hx : a = x ∧ b = next k x t)
    (hy : a = y ∧ b = next k y s) :
    x = y ∧ t = s := by
  have hxy : x = y := hx.1.symm.trans hy.1
  subst y
  exact ⟨rfl, next_direction_injective k x t s (hx.2.symm.trans hy.2)⟩

/- P13b.04/O2: reversed extracted orientation forces a forbidden two-step return. -/
theorem opposite_reversed_orientation_impossible (k : Fin 3 → Nat)
    (x y a b : Origin k) (t s : Direction)
    (hx : a = x ∧ b = next k x t)
    (hy : a = next k y s ∧ b = y) : False := by
  have hyx : y = next k x t := hy.2.symm.trans hx.2
  have hxy : x = next k y s := hx.1.symm.trans hy.1
  apply next_two_step_no_return k x t s
  rw [← hyx]
  exact hxy.symm

#print axioms opposite_same_orientation_unique
#print axioms opposite_reversed_orientation_impossible
end MassGapArchive.ConstructedDomain
namespace MassGapArchive.ConstructedDomain
/- P13b.04 join: four possible extracted orientations. -/
theorem opposite_anchor_pair_unique (k : Fin 3 → Nat)
    (x y a b : Origin k) (t s : Direction)
    (hx : (a = x ∧ b = next k x t) ∨ (a = next k x t ∧ b = x))
    (hy : (a = y ∧ b = next k y s) ∨ (a = next k y s ∧ b = y)) :
    x = y ∧ t = s := by
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact opposite_same_orientation_unique k x y a b t s hx hy
    · exact False.elim (opposite_reversed_orientation_impossible k x y a b t s hx hy)
  · rcases hy with hy | hy
    · exact False.elim (opposite_reversed_orientation_impossible k y x a b s t hy hx)
    · exact opposite_same_orientation_unique k x y b a t s ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩
#print axioms opposite_anchor_pair_unique
end MassGapArchive.ConstructedDomain
namespace MassGapArchive.ConstructedDomain
/- P13b.05: complementary direction and anchor are unique; canonical rank fixes orientation. -/
theorem canonical_shared_same_direction_unique (k : Fin 3 → Nat)
    (x y a b : Origin k) (d e f g u : Direction)
    (hde : d ≠ e) (hfg : f ≠ g)
    (ord1 : directionRank d < directionRank e)
    (ord2 : directionRank f < directionRank g)
    (hab : ((a,u) : RawLink k) ≠ (b,u))
    (ax : containsRaw k x d e hde (a,u))
    (bx : containsRaw k x d e hde (b,u))
    (ay : containsRaw k y f g hfg (a,u))
    (byy : containsRaw k y f g hfg (b,u)) :
    x = y ∧ d = f ∧ e = g := by
  rcases canonical_opposite_anchor_extraction k x a b d e u hde hab ax bx with ⟨t, tx, _, hx⟩
  rcases canonical_opposite_anchor_extraction k y a b f g u hfg hab ay byy with ⟨s, sy, _, hy⟩
  obtain ⟨hxy, hts⟩ := opposite_anchor_pair_unique k x y a b t s hx hy
  subst s
  rcases tx with ⟨hud, hte⟩ | ⟨hue, htd⟩
  · rcases sy with ⟨huf, htg⟩ | ⟨hug, htf⟩
    · exact ⟨hxy, hud.symm.trans huf, hte.symm.trans htg⟩
    · have hdg : d = g := hud.symm.trans hug
      have hef : e = f := hte.symm.trans htf
      rw [← hef, ← hdg] at ord2
      omega
  · rcases sy with ⟨huf, htg⟩ | ⟨hug, htf⟩
    · have hef : e = f := hue.symm.trans huf
      have hdg : d = g := htd.symm.trans htg
      rw [← hef, ← hdg] at ord2
      omega
    · exact ⟨hxy, htd.symm.trans htf, hue.symm.trans hug⟩
#print axioms canonical_shared_same_direction_unique
end MassGapArchive.ConstructedDomain
namespace MassGapArchive.ConstructedDomain
/- P13b.06: every two distinct raw positive links determine at most one canonical square. -/
theorem canonical_shared_raw_link_unique (k : Fin 3 → Nat)
    (x y a b : Origin k) (d e f g u v : Direction)
    (hde : d ≠ e) (hfg : f ≠ g)
    (ord1 : directionRank d < directionRank e)
    (ord2 : directionRank f < directionRank g)
    (hab : ((a,u) : RawLink k) ≠ (b,v))
    (ax : containsRaw k x d e hde (a,u))
    (bx : containsRaw k x d e hde (b,v))
    (ay : containsRaw k y f g hfg (a,u))
    (byy : containsRaw k y f g hfg (b,v)) :
    x = y ∧ d = f ∧ e = g := by
  by_cases huv : u = v
  · subst v
    exact canonical_shared_same_direction_unique k x y a b d e f g u
      hde hfg ord1 ord2 hab ax bx ay byy
  · exact canonical_shared_distinct_direction_unique k x y a b d e f g u v
      hde hfg huv ord1 ord2 ax bx ay byy
#print axioms canonical_shared_raw_link_unique
end MassGapArchive.ConstructedDomain


/-! Verified bounded SU(2) group topology prerequisites. No physical Wilson measure or mass gap is concluded. -/
namespace AxiomWilsonStationaryCandidate
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
theorem det_one_preimage_closed :
    IsClosed ((Matrix.det : Mat2 → ℂ) ⁻¹' ({1} : Set ℂ)) :=
  (isClosed_singleton : IsClosed ({1} : Set ℂ)).preimage
    (continuous_id.matrix_det : Continuous (Matrix.det : Mat2 → ℂ))
theorem det_mker_eq_preimage :
    (MonoidHom.mker (Matrix.detMonoidHom : Mat2 →* ℂ) : Set Mat2) =
      (Matrix.det : Mat2 → ℂ) ⁻¹' ({1} : Set ℂ) :=
  MonoidHom.coe_mker (Matrix.detMonoidHom : Mat2 →* ℂ)
/-! Source reuse: specialized exact isClosed_unitary proof from
Mathlib.Topology.Algebra.Star.Unitary, pinned Mathlib
0c200c9b54fe785fbaeea52be8f47c60245788bc, source SHA256
2d45b67a293bea08f62423d9f5726fde2f18f3cbad6f95cb57adffb5f0e8c750.
Copyright (c) 2025 Jireh Loreaux; Apache-2.0, authors Jireh Loreaux,
Bhavik Mehta. The ordinary source was compiled in isolation; this
specialization avoids requiring its missing local compiled artifact.
-/
private theorem su2_ambient_unitary_closed : IsClosed (unitary Mat2 : Set Mat2) := by
  let f (u : Mat2) : Mat2 × Mat2 := (star u * u, u * star u)
  have hf : f ⁻¹' {(1, 1)} = unitary Mat2 := by ext u; simp [f, Unitary.mem_iff]
  rw [← hf]
  exact isClosed_singleton.preimage (by fun_prop)

theorem su2_set_closed : IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Mat2) :=
  su2_ambient_unitary_closed.inter (Eq.mpr (congrArg IsClosed det_mker_eq_preimage) det_one_preimage_closed)
abbrev SU2 := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
theorem su2_entry_norm_le_one (U : SU2) (i j : Fin 2) :
    ‖(U : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary (Matrix.specialUnitaryGroup_le_unitaryGroup U.property) i j
theorem su2_unit_box_compact : IsCompact ((Metric.closedBall (0 : ℂ) 1).matrix : Set Mat2) :=
  (isCompact_closedBall (0 : ℂ) 1).matrix
theorem su2_subset_unit_box :
    (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Mat2) ⊆
      ((Metric.closedBall (0 : ℂ) 1).matrix : Set Mat2) :=
  fun A hA => Set.mem_matrix.mpr (fun i j =>
    mem_closedBall_zero_iff.mpr (su2_entry_norm_le_one ⟨A, hA⟩ i j))
#print axioms su2_subset_unit_box
theorem su2_set_compact : IsCompact (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Mat2) :=
  su2_unit_box_compact.of_isClosed_subset su2_set_closed su2_subset_unit_box
#print axioms su2_set_compact
theorem su2_compactSpace : CompactSpace SU2 :=
  isCompact_iff_compactSpace.mp su2_set_compact
local instance : CompactSpace SU2 := su2_compactSpace

theorem su2_continuous_star : Continuous (star : SU2 → SU2) :=
  continuous_induced_rng.mpr continuous_subtypeVal.star
theorem su2_continuous_inv : Continuous (fun x : SU2 => x⁻¹) :=
  su2_continuous_star
local instance : ContinuousInv SU2 := ⟨su2_continuous_inv⟩
local instance : IsTopologicalGroup SU2 where
theorem su2_topological_group : IsTopologicalGroup SU2 := inferInstance

abbrev SpatialLink (k : Fin 3 → Nat) :=
  MassGapArchive.ConstructedDomain.SpatialSite k × Fin 3
abbrev Omega (k : Fin 3 → Nat) := SpatialLink k → SU2

#print axioms det_one_preimage_closed
#print axioms det_mker_eq_preimage
#print axioms su2_ambient_unitary_closed
#print axioms su2_set_closed
#print axioms su2_entry_norm_le_one
#print axioms su2_unit_box_compact
#print axioms su2_subset_unit_box
#print axioms su2_set_compact
#print axioms su2_compactSpace
#print axioms su2_continuous_star
#print axioms su2_continuous_inv
#print axioms su2_topological_group
#print axioms Omega
end AxiomWilsonStationaryCandidate

/-! Finite periodic Wilson probability model on constructed finite-time domain.
Separate from original alltime stationary Wilson law, gauge/reflection positivity, physical gap and continuum identification.
Exact standalone native certificate Lean 4.37.0-rc2, source SHA256 26632996d31d4ebe67773bf161b97737c94d093eb39f11a86ff60d056c156a81.
-/ 
namespace AxiomWilsonStationaryCandidate
theorem su2_trace_defect_bounded (U : SU2) :
    0 ≤ 1 - (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 ∧
      1 - (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 ≤ 2 := by
  have h0 := (Complex.abs_re_le_norm ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0)).trans
    (su2_entry_norm_le_one U 0 0)
  have h1 := (Complex.abs_re_le_norm ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).trans
    (su2_entry_norm_le_one U 1 1)
  grind [Matrix.trace_fin_two, Complex.add_re, abs_le]
#print axioms su2_trace_defect_bounded
end AxiomWilsonStationaryCandidate

namespace MassGapArchive.ConstructedDomain
def finiteTimePeriod (t : Nat) : Nat := 2 ^ (t + 2)
abbrev FiniteTime (t : Nat) := Fin (finiteTimePeriod t)
abbrev FiniteOrigin (k : Fin 3 → Nat) (t : Nat) := FiniteTime t × SpatialSite k
abbrev FiniteDirection := Sum (Fin 3) Unit
def finiteDirectionToRaw : FiniteDirection → Direction
  | .inl i => .spatial i
  | .inr _ => .temporal
abbrev FiniteRawLink (k : Fin 3 → Nat) (t : Nat) := FiniteOrigin k t × FiniteDirection

def finiteTimeNext (t : Nat) (x : FiniteTime t) : FiniteTime t :=
  ⟨x.val.succ % finiteTimePeriod t,
    Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) (period_ge_four (fun _ => t) 0))⟩
def finiteNext (k : Fin 3 → Nat) (t : Nat) (x : FiniteOrigin k t) : FiniteDirection → FiniteOrigin k t
  | .inl i => (x.1, spatialNext k x.2 i)
  | .inr _ => (finiteTimeNext t x.1, x.2)
def finitePlaquette (k : Fin 3 → Nat) (t : Nat) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (_ : d ≠ e) : List (FiniteRawLink k t × Bool) :=
  [((x, d), true), ((finiteNext k t x d, e), true),
   ((finiteNext k t x e, d), false), ((x, e), false)]
abbrev FiniteGaugeGroup := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
def finitePlaquetteHolonomy (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (h : d ≠ e) : FiniteGaugeGroup :=
  (finitePlaquette k t x d e h).foldl
    (fun a edge => a * (if edge.2 then u edge.1 else (u edge.1)⁻¹)) 1
-- v13 exact normalized SU2 plaquette defect, trace divided by rank 2.
def finiteDirectionRank : FiniteDirection → Nat
  | .inl i => i.val
  | .inr _ => 3
noncomputable def finitePlaquetteDefect (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (h : d ≠ e) : ℝ :=
  1 - (Matrix.trace (finitePlaquetteHolonomy k t u x d e h :
    Matrix (Fin 2) (Fin 2) ℂ)).re / 2
-- Sum each positive anchor and increasing direction pair once; coupling beta is separate.
noncomputable def finiteWilsonAction (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) : ℝ :=
  ∑ x : FiniteOrigin k t, ∑ d : FiniteDirection, ∑ e : FiniteDirection,
    if h : finiteDirectionRank d < finiteDirectionRank e then
      finitePlaquetteDefect k t u x d e
        (fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he))
    else 0
local instance : ContinuousInv FiniteGaugeGroup :=
  ⟨continuous_induced_rng.mpr continuous_subtypeVal.star⟩
local instance : IsTopologicalGroup FiniteGaugeGroup where
theorem finitePlaquetteHolonomy_continuous (k : Fin 3 → Nat) (t : Nat)
    (x : FiniteOrigin k t) (d e : FiniteDirection) (h : d ≠ e) :
    Continuous (fun u : FiniteRawLink k t → FiniteGaugeGroup =>
      finitePlaquetteHolonomy k t u x d e h) :=
  ((((continuous_const : Continuous (fun _ : FiniteRawLink k t → FiniteGaugeGroup =>
       (1 : FiniteGaugeGroup))).mul
       (continuous_apply (x, d))).mul
       (continuous_apply (finiteNext k t x d, e))).mul
       (continuous_apply (finiteNext k t x e, d)).inv).mul
       (continuous_apply (x, e)).inv
theorem finitePlaquetteDefect_continuous (k : Fin 3 → Nat) (t : Nat)
    (x : FiniteOrigin k t) (d e : FiniteDirection) (h : d ≠ e) :
    Continuous (fun u : FiniteRawLink k t → FiniteGaugeGroup =>
      finitePlaquetteDefect k t u x d e h) :=
  continuous_const.sub ((Complex.continuous_re.comp
    (finitePlaquetteHolonomy_continuous k t x d e h).subtypeVal.matrix_trace).div_const 2)
theorem finiteWilsonAction_continuous (k : Fin 3 → Nat) (t : Nat) :
    Continuous (finiteWilsonAction k t) := by
  unfold finiteWilsonAction
  refine continuous_finsetSum _ (fun x _ =>
    continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun e _ => ?_)))
  by_cases h : finiteDirectionRank d < finiteDirectionRank e
  · simpa only [dite_eq_left h] using
      finitePlaquetteDefect_continuous k t x d e
        (fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he))
  · simpa only [dite_eq_right h] using
      (continuous_const : Continuous (fun _ : FiniteRawLink k t → FiniteGaugeGroup => (0 : ℝ)))
open scoped ENNReal
open MeasureTheory TopologicalSpace
local instance : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology FiniteGaugeGroup :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace FiniteGaugeGroup := borel FiniteGaugeGroup
local instance : BorelSpace FiniteGaugeGroup := ⟨rfl⟩
noncomputable def finiteWilsonWeight (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (u : FiniteRawLink k t → FiniteGaugeGroup) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * finiteWilsonAction k t u))
theorem finiteWilsonWeight_continuous (k : Fin 3 → Nat) (t : Nat) (β : ℝ) :
    Continuous (finiteWilsonWeight k t β) :=
  ENNReal.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (finiteWilsonAction_continuous k t)))
theorem finiteWilsonWeight_measurable (k : Fin 3 → Nat) (t : Nat) (β : ℝ) :
    Measurable (finiteWilsonWeight k t β) :=
  (finiteWilsonWeight_continuous k t β).measurable
theorem finiteWilsonWeight_pos (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (u : FiniteRawLink k t → FiniteGaugeGroup) :
    0 < finiteWilsonWeight k t β u :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)
theorem finiteWilsonWeight_lt_top (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (u : FiniteRawLink k t → FiniteGaugeGroup) :
    finiteWilsonWeight k t β u < ⊤ :=
  ENNReal.ofReal_lt_top
theorem finitePlaquetteDefect_nonneg (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (h : d ≠ e) :
    0 ≤ finitePlaquetteDefect k t u x d e h :=
  (AxiomWilsonStationaryCandidate.su2_trace_defect_bounded
    (finitePlaquetteHolonomy k t u x d e h)).1
theorem finiteWilsonAction_nonneg (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) : 0 ≤ finiteWilsonAction k t u := by
  unfold finiteWilsonAction
  refine Finset.sum_nonneg (fun x _ =>
    Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun e _ => ?_)))
  by_cases h : finiteDirectionRank d < finiteDirectionRank e
  · simpa only [dite_eq_left h] using
      finitePlaquetteDefect_nonneg k t u x d e
        (fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he))
  · simp only [dite_eq_right h, le_refl]
theorem finiteWilsonWeight_le_one (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (hβ : 0 ≤ β) (u : FiniteRawLink k t → FiniteGaugeGroup) :
    finiteWilsonWeight k t β u ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (finiteWilsonAction_nonneg k t u)))
#print axioms finiteTimePeriod
#print axioms FiniteRawLink
#print axioms finiteDirectionToRaw
#print axioms finiteTimeNext
#print axioms finiteNext
#print axioms finitePlaquette
#print axioms finitePlaquetteHolonomy
#print axioms finiteDirectionRank
#print axioms finitePlaquetteDefect
#print axioms finiteWilsonAction
#print axioms finitePlaquetteHolonomy_continuous
#print axioms finitePlaquetteDefect_continuous
#print axioms finiteWilsonAction_continuous
#print axioms finiteWilsonWeight
#print axioms finiteWilsonWeight_continuous
#print axioms finiteWilsonWeight_measurable
#print axioms finiteWilsonWeight_pos
#print axioms finiteWilsonWeight_lt_top
#print axioms finitePlaquetteDefect_nonneg
#print axioms finiteWilsonAction_nonneg
#print axioms finiteWilsonWeight_le_one
end
end MassGapArchive.ConstructedDomain

namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace
open scoped ENNReal
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
noncomputable def su2NormalizedHaar : Measure SU2 :=
  Measure.haarMeasure (⊤ : PositiveCompacts SU2)
theorem su2NormalizedHaar_univ : su2NormalizedHaar Set.univ = 1 :=
  Measure.haarMeasure_self
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩
noncomputable def finiteProductHaar (k : Fin 3 → Nat) (t : Nat) :
    Measure (MassGapArchive.ConstructedDomain.FiniteRawLink k t → SU2) :=
  Measure.pi (fun _ : MassGapArchive.ConstructedDomain.FiniteRawLink k t => su2NormalizedHaar)
theorem finiteProductHaar_univ (k : Fin 3 → Nat) (t : Nat) :
    finiteProductHaar k t Set.univ = 1 :=
  show (Measure.pi (fun _ : MassGapArchive.ConstructedDomain.FiniteRawLink k t => su2NormalizedHaar)) Set.univ = 1 from measure_univ
local instance (k : Fin 3 → Nat) (t : Nat) : IsProbabilityMeasure (finiteProductHaar k t) :=
  ⟨finiteProductHaar_univ k t⟩

open MassGapArchive.ConstructedDomain
noncomputable def finiteWilsonZ (k : Fin 3 → Nat) (t : Nat) (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, finiteWilsonWeight k t β u ∂finiteProductHaar k t
theorem finiteWilsonZ_pos (k : Fin 3 → Nat) (t : Nat) (β : ℝ) :
    0 < finiteWilsonZ k t β := by
  unfold finiteWilsonZ
  apply (lintegral_pos_iff_support (finiteWilsonWeight_measurable k t β)).mpr
  rw [show Function.support (finiteWilsonWeight k t β) = Set.univ from
      Set.eq_univ_of_forall (fun u => ne_of_gt (finiteWilsonWeight_pos k t β u))]
  rw [finiteProductHaar_univ]
  exact zero_lt_one
#print axioms su2NormalizedHaar
#print axioms su2NormalizedHaar_univ
#print axioms finiteProductHaar
#print axioms finiteProductHaar_univ
#print axioms finiteWilsonZ
#print axioms finiteWilsonZ_pos
theorem finiteWilsonZ_le_one (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (hβ : 0 ≤ β) :
    finiteWilsonZ k t β ≤ 1 := by
  calc
    finiteWilsonZ k t β ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂finiteProductHaar k t :=
      lintegral_mono (finiteWilsonWeight_le_one k t β hβ)
    _ = 1 := by simp [lintegral_const]
#print axioms finiteWilsonZ_le_one
theorem finiteWilsonZ_lt_top (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (hβ : 0 ≤ β) :
    finiteWilsonZ k t β < ⊤ :=
  lt_of_le_of_lt (finiteWilsonZ_le_one k t β hβ) ENNReal.one_lt_top
#print axioms finiteWilsonZ_lt_top
noncomputable def finiteWilsonMeasure (k : Fin 3 → Nat) (t : Nat) (β : ℝ) :
    Measure (FiniteRawLink k t → SU2) :=
  (finiteWilsonZ k t β)⁻¹ • (finiteProductHaar k t).withDensity (finiteWilsonWeight k t β)
theorem finiteWilsonMeasure_univ (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (hβ : 0 ≤ β) :
    finiteWilsonMeasure k t β Set.univ = 1 := by
  rw [finiteWilsonMeasure, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  change (finiteWilsonZ k t β)⁻¹ * finiteWilsonZ k t β = 1
  exact ENNReal.inv_mul_cancel (ne_of_gt (finiteWilsonZ_pos k t β))
    (ne_of_lt (finiteWilsonZ_lt_top k t β hβ))
#print axioms finiteWilsonMeasure
#print axioms finiteWilsonMeasure_univ
theorem finiteWilsonMeasure_probability (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (hβ : 0 ≤ β) :
    IsProbabilityMeasure (finiteWilsonMeasure k t β) :=
  ⟨finiteWilsonMeasure_univ k t β hβ⟩
#print axioms finiteWilsonMeasure_probability
/-! Finite-regulator comparison only. This is not stationary-law
construction or a volume-uniform physical estimate. -/
theorem finiteWilsonAction_le_two_sum (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → SU2) :
    finiteWilsonAction k t u ≤ ∑ _x : FiniteOrigin k t, ∑ _d : FiniteDirection,
      ∑ _e : FiniteDirection, (2 : ℝ) := by
  unfold finiteWilsonAction
  refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun d _ =>
    Finset.sum_le_sum (fun e _ => ?_)))
  by_cases h : finiteDirectionRank d < finiteDirectionRank e
  · simpa only [dite_eq_left h, finitePlaquetteDefect] using
      (su2_trace_defect_bounded (finitePlaquetteHolonomy k t u x d e
        (fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he)))).2
  · simp only [dite_eq_right h]
    norm_num
noncomputable def finiteWilsonActionCap (k : Fin 3 → Nat) (t : Nat) : ℝ :=
  ∑ _x : FiniteOrigin k t, ∑ _d : FiniteDirection, ∑ _e : FiniteDirection, (2 : ℝ)
noncomputable def finiteWilsonWeightFloor (k : Fin 3 → Nat) (t : Nat) (β : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * finiteWilsonActionCap k t))
theorem finiteWilsonWeightFloor_pos (k : Fin 3 → Nat) (t : Nat) (β : ℝ) :
    0 < finiteWilsonWeightFloor k t β := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
theorem finiteWilsonWeight_ge_floor (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (hβ : 0 ≤ β) (u : FiniteRawLink k t → SU2) :
    finiteWilsonWeightFloor k t β ≤ finiteWilsonWeight k t β u := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hβ)
  exact finiteWilsonAction_le_two_sum k t u
theorem finiteWilsonZ_ge_floor (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (hβ : 0 ≤ β) :
    finiteWilsonWeightFloor k t β ≤ finiteWilsonZ k t β := by
  calc
    finiteWilsonWeightFloor k t β =
      ∫⁻ _, finiteWilsonWeightFloor k t β ∂finiteProductHaar k t := by simp [lintegral_const]
    _ ≤ finiteWilsonZ k t β := lintegral_mono (finiteWilsonWeight_ge_floor k t β hβ)
theorem finiteWilsonMeasure_lower (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (hβ : 0 ≤ β) (s : Set (FiniteRawLink k t → SU2)) (hs : MeasurableSet s) :
    finiteWilsonWeightFloor k t β * finiteProductHaar k t s ≤ finiteWilsonMeasure k t β s := by
  rw [finiteWilsonMeasure, smul_apply, withDensity_apply _ hs]
  have hZ : 1 ≤ (finiteWilsonZ k t β)⁻¹ := by
    simpa using (ENNReal.inv_le_inv.mpr (finiteWilsonZ_le_one k t β hβ))
  calc
    finiteWilsonWeightFloor k t β * finiteProductHaar k t s =
      ∫⁻ _, finiteWilsonWeightFloor k t β ∂(finiteProductHaar k t).restrict s := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    _ ≤ ∫⁻ u, finiteWilsonWeight k t β u ∂(finiteProductHaar k t).restrict s :=
      lintegral_mono (finiteWilsonWeight_ge_floor k t β hβ)
    _ ≤ (finiteWilsonZ k t β)⁻¹ *
      ∫⁻ u, finiteWilsonWeight k t β u ∂(finiteProductHaar k t).restrict s := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ
          (show 0 ≤ (∫⁻ u, finiteWilsonWeight k t β u ∂(finiteProductHaar k t).restrict s) from zero_le)
theorem finiteWilsonMeasure_upper (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (hβ : 0 ≤ β) (s : Set (FiniteRawLink k t → SU2)) (hs : MeasurableSet s) :
    finiteWilsonMeasure k t β s ≤
      (finiteWilsonZ k t β)⁻¹ * finiteProductHaar k t s := by
  rw [finiteWilsonMeasure, smul_apply, withDensity_apply _ hs]
  apply mul_le_mul_of_nonneg_left _ (zero_le)
  calc
    (∫⁻ u, finiteWilsonWeight k t β u ∂(finiteProductHaar k t).restrict s) ≤
      ∫⁻ _, (1 : ℝ≥0∞) ∂(finiteProductHaar k t).restrict s :=
        lintegral_mono (finiteWilsonWeight_le_one k t β hβ)
    _ = finiteProductHaar k t s := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]
#print axioms finiteWilsonAction_le_two_sum
#print axioms finiteWilsonWeightFloor_pos
#print axioms finiteWilsonWeight_ge_floor
#print axioms finiteWilsonZ_ge_floor
#print axioms finiteWilsonMeasure_lower
#print axioms finiteWilsonMeasure_upper

/-- Actual finite-period SU(2) specialization of continuum ledger C01,
not an arbitrary proposition supplied by a caller. -/
def finiteSU2C01 : Prop :=
  ∀ (k : Fin 3 → Nat) (t : Nat) (β : ℝ), 0 ≤ β →
    0 < finiteWilsonZ k t β ∧ finiteWilsonZ k t β < ⊤ ∧
      IsProbabilityMeasure (finiteWilsonMeasure k t β)
theorem finiteSU2C01_verified : finiteSU2C01 := by
  intro k t β hβ
  exact ⟨finiteWilsonZ_pos k t β, finiteWilsonZ_lt_top k t β hβ,
    finiteWilsonMeasure_probability k t β hβ⟩
#print axioms finiteSU2C01_verified
/-- Gauge transformation of the exact finite periodic raw configuration. -/
def finiteGaugeTransform (k : Fin 3 → Nat) (t : Nat)
    (G : FiniteOrigin k t → SU2) (u : FiniteRawLink k t → SU2) :
    FiniteRawLink k t → SU2 :=
  fun e => G e.1 * u e * (G (finiteNext k t e.1 e.2))⁻¹
theorem finiteNext_distinct_commute (k : Fin 3 → Nat) (t : Nat)
    (x : FiniteOrigin k t) (d e : FiniteDirection) (h : d ≠ e) :
    finiteNext k t (finiteNext k t x d) e = finiteNext k t (finiteNext k t x e) d := by
  cases d with
  | inl i =>
    cases e with
    | inl j =>
      have hij : i ≠ j := fun he => h (congrArg (Sum.inl : Fin 3 → FiniteDirection) he)
      simp only [finiteNext, spatialNext_commute k x.2 i j hij]
    | inr _ => rfl
  | inr z =>
    cases e with
    | inl _ => rfl
    | inr z' => exact False.elim (h (congrArg (Sum.inr : Unit → FiniteDirection) (Subsingleton.elim z z')))
theorem finitePlaquetteHolonomy_gauge (k : Fin 3 → Nat) (t : Nat)
    (G : FiniteOrigin k t → SU2) (u : FiniteRawLink k t → SU2)
    (x : FiniteOrigin k t) (d e : FiniteDirection) (h : d ≠ e) :
    finitePlaquetteHolonomy k t (finiteGaugeTransform k t G u) x d e h =
      G x * finitePlaquetteHolonomy k t u x d e h * (G x)⁻¹ := by
  simp [finitePlaquetteHolonomy, finitePlaquette, finiteGaugeTransform,
    finiteNext_distinct_commute k t x d e h, mul_assoc, mul_inv_rev]
theorem finitePlaquetteDefect_gauge (k : Fin 3 → Nat) (t : Nat)
    (G : FiniteOrigin k t → SU2) (u : FiniteRawLink k t → SU2)
    (x : FiniteOrigin k t) (d e : FiniteDirection) (h : d ≠ e) :
    finitePlaquetteDefect k t (finiteGaugeTransform k t G u) x d e h =
      finitePlaquetteDefect k t u x d e h := by
  unfold finitePlaquetteDefect
  rw [finitePlaquetteHolonomy_gauge]
  let H := finitePlaquetteHolonomy k t u x d e h
  have htrace : Matrix.trace ((G x * H * (G x)⁻¹ : SU2) : Mat2) =
      Matrix.trace (H : Mat2) := by
    calc
      Matrix.trace ((G x * H * (G x)⁻¹ : SU2) : Mat2) =
        Matrix.trace (((G x)⁻¹ * (G x * H) : SU2) : Mat2) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (H : Mat2) := by rw [inv_mul_cancel_left]
  rw [htrace]
theorem finiteWilsonAction_gauge (k : Fin 3 → Nat) (t : Nat)
    (G : FiniteOrigin k t → SU2) (u : FiniteRawLink k t → SU2) :
    finiteWilsonAction k t (finiteGaugeTransform k t G u) = finiteWilsonAction k t u := by
  unfold finiteWilsonAction
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ =>
    Finset.sum_congr rfl (fun e _ => ?_)))
  by_cases h : finiteDirectionRank d < finiteDirectionRank e
  · simp only [dite_eq_left h, finitePlaquetteDefect_gauge]
  · simp only [dite_eq_right h]
theorem finiteWilsonWeight_gauge (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (G : FiniteOrigin k t → SU2) (u : FiniteRawLink k t → SU2) :
    finiteWilsonWeight k t β (finiteGaugeTransform k t G u) = finiteWilsonWeight k t β u := by
  unfold finiteWilsonWeight
  rw [finiteWilsonAction_gauge]
#print axioms finiteNext_distinct_commute
#print axioms finitePlaquetteHolonomy_gauge
#print axioms finitePlaquetteDefect_gauge
#print axioms finiteWilsonAction_gauge
#print axioms finiteWilsonWeight_gauge

local instance : Measure.IsMulLeftInvariant su2NormalizedHaar := by
  unfold su2NormalizedHaar
  infer_instance
theorem su2NormalizedHaar_right_map_univ (g : SU2) :
    (Measure.map (fun u : SU2 => u * g) su2NormalizedHaar) Set.univ = 1 := by
  rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ]
  simp
theorem su2NormalizedHaar_right_invariant : Measure.IsMulRightInvariant su2NormalizedHaar := by
  constructor
  intro g
  let ν := Measure.map (fun u : SU2 => u * g) su2NormalizedHaar
  have hν : ν Set.univ = 1 := su2NormalizedHaar_right_map_univ g
  let _ : IsProbabilityMeasure ν := ⟨hν⟩
  let _ : Measure.IsMulLeftInvariant ν := by
    change Measure.IsMulLeftInvariant (Measure.map (fun u : SU2 => u * g) su2NormalizedHaar)
    infer_instance
  exact ((Measure.haarMeasure_eq_iff (⊤ : PositiveCompacts SU2) ν).2
    (by change ν Set.univ = 1; exact hν)).symm
local instance : Measure.IsMulRightInvariant su2NormalizedHaar := su2NormalizedHaar_right_invariant
local instance (k : Fin 3 → Nat) (t : Nat) : Measure.IsMulLeftInvariant (finiteProductHaar k t) := by
  unfold finiteProductHaar
  infer_instance
local instance (k : Fin 3 → Nat) (t : Nat) : Measure.IsMulRightInvariant (finiteProductHaar k t) := by
  unfold finiteProductHaar
  infer_instance
theorem finiteProductHaar_gauge_preserving (k : Fin 3 → Nat) (t : Nat)
    (G : FiniteOrigin k t → SU2) :
    MeasurePreserving (finiteGaugeTransform k t G) (finiteProductHaar k t) (finiteProductHaar k t) := by
  let L : FiniteRawLink k t → SU2 := fun e => G e.1
  let R : FiniteRawLink k t → SU2 := fun e => (G (finiteNext k t e.1 e.2))⁻¹
  exact (measurePreserving_mul_right (finiteProductHaar k t) R).comp
    (measurePreserving_mul_left (finiteProductHaar k t) L)
theorem finiteWilsonMeasure_gauge_preserving (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (G : FiniteOrigin k t → SU2) :
    MeasurePreserving (finiteGaugeTransform k t G) (finiteWilsonMeasure k t β) (finiteWilsonMeasure k t β) := by
  have hp := finiteProductHaar_gauge_preserving k t G
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs]
  simp only [finiteWilsonMeasure, smul_apply, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs]
  congr 1
  simpa only [finiteWilsonWeight_gauge] using
    hp.setLIntegral_comp_preimage hs (finiteWilsonWeight_measurable k t β)
/-- Actual finite-period SU(2) specialization of continuum ledger C02. -/
def finiteSU2C02 : Prop :=
  ∀ (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (G : FiniteOrigin k t → SU2),
    MeasurePreserving (finiteGaugeTransform k t G)
      (finiteWilsonMeasure k t β) (finiteWilsonMeasure k t β)
theorem finiteSU2C02_verified : finiteSU2C02 := finiteWilsonMeasure_gauge_preserving
#print axioms su2NormalizedHaar_right_map_univ
#print axioms su2NormalizedHaar_right_invariant
#print axioms finiteProductHaar_gauge_preserving
#print axioms finiteWilsonMeasure_gauge_preserving
#print axioms finiteSU2C02_verified
/-! Canonical verified finite SU(2) continuum prefix. These fields are
the actual fixed finite statements, not caller-chosen propositions.
C03–C52 are intentionally unbound here: they remain mathematical
obligations and do not become accepted by a legacy ledger witness. -/
structure FiniteSU2VerifiedContinuumPrefix : Prop where
  c01 : finiteSU2C01
  c02 : finiteSU2C02

theorem finiteSU2VerifiedContinuumPrefix_verified :
    FiniteSU2VerifiedContinuumPrefix :=
  ⟨finiteSU2C01_verified, finiteSU2C02_verified⟩

/-- Metadata only: all later continuum interface IDs are unbound. -/
def finiteSU2CanonicalUnboundIDs : List Nat :=
  (List.range 50).map (fun i => i + 3)

#print axioms finiteSU2VerifiedContinuumPrefix_verified
/-! Concrete finite SU(2) interpretation of C01/C02. The historic
LegacyConditionalContinuumStatements API remains available as a conditional ledger only.
The following constructor fixes its first two fields to proved actual
finite statements; every later field remains exactly as supplied, hence
this is not a proof of LegacyConditionalContinuumAcceptance or physical Yang–Mills. -/
def legacyConditionalBindFiniteSU2FirstTwo (p : MassGapFull.LegacyConditionalContinuumStatements) :
    MassGapFull.LegacyConditionalContinuumStatements :=
  { p with
    c01_finiteWilsonNormalization := finiteSU2C01
    c02_latticeGaugeInvariance := finiteSU2C02 }
theorem legacyConditionalBindFiniteSU2FirstTwo_c01 (p : MassGapFull.LegacyConditionalContinuumStatements) :
    (legacyConditionalBindFiniteSU2FirstTwo p).c01_finiteWilsonNormalization :=
  finiteSU2C01_verified
theorem legacyConditionalBindFiniteSU2FirstTwo_c02 (p : MassGapFull.LegacyConditionalContinuumStatements) :
    (legacyConditionalBindFiniteSU2FirstTwo p).c02_latticeGaugeInvariance :=
  finiteSU2C02_verified
#print axioms legacyConditionalBindFiniteSU2FirstTwo_c01
#print axioms legacyConditionalBindFiniteSU2FirstTwo_c02
end
end AxiomWilsonStationaryCandidate


/-! FIN-C03.RP01 Native finite temporal reflection geometry only.
This proves no measure invariance, half-support factorization or reflection positivity. -/
namespace MassGapArchive.ConstructedDomain
/-- Exact site-plane reflection j ↦ -j (mod the actual even temporal period). -/
def finiteTimeReflectSite (t : Nat) (x : FiniteTime t) : FiniteTime t :=
  ⟨if x.val = 0 then 0 else finiteTimePeriod t - x.val, by
    have hx := x.isLt
    by_cases h : x.val = 0
    · simp [h]; omega
    · simp [h]; omega⟩
theorem finiteTimeReflectSite_involutive (t : Nat) :
    Function.Involutive (finiteTimeReflectSite t) := by
  intro x
  apply Fin.ext
  have hx := x.isLt
  by_cases h : x.val = 0
  · simp [finiteTimeReflectSite, h]
  · have hp : 0 < finiteTimePeriod t - x.val := by omega
    simp [finiteTimeReflectSite, h, Nat.ne_of_gt hp]
    omega
/-- Actual finite step coordinate formula, separating its wrapping case. -/
theorem finiteTimeNext_val_cases (t : Nat) (x : FiniteTime t) :
    (finiteTimeNext t x).val =
      if x.val + 1 = finiteTimePeriod t then 0 else x.val + 1 := by
  change (x.val + 1) % finiteTimePeriod t = _
  have hx := x.isLt
  by_cases h : x.val + 1 = finiteTimePeriod t
  · simp [h]
  · have ht : x.val + 1 < finiteTimePeriod t := by omega
    simp [h, Nat.mod_eq_of_lt ht]
theorem finiteTimeReflectSite_val (t : Nat) (x : FiniteTime t) :
    (finiteTimeReflectSite t x).val =
      if x.val = 0 then 0 else finiteTimePeriod t - x.val := rfl
/-- Positive time step becomes a negative time step under actual site reflection. -/
theorem finiteTimeReflectSite_reverse_next (t : Nat) (x : FiniteTime t) :
    finiteTimeNext t (finiteTimeReflectSite t (finiteTimeNext t x)) =
      finiteTimeReflectSite t x := by
  apply Fin.ext
  have hx := x.isLt
  have hN := period_ge_four (fun _ => t) 0
  change 4 ≤ finiteTimePeriod t at hN
  simp only [finiteTimeNext_val_cases, finiteTimeReflectSite_val]
  split_ifs <;> first | contradiction | omega
/-- The adjacent link-plane reflection j ↦ 1−j modulo the same temporal period. -/
def finiteTimeReflectLink (t : Nat) (x : FiniteTime t) : FiniteTime t :=
  finiteTimeNext t (finiteTimeReflectSite t x)
theorem finiteTimeReflectLink_involutive (t : Nat) :
    Function.Involutive (finiteTimeReflectLink t) := by
  intro x
  exact (finiteTimeReflectSite_reverse_next t (finiteTimeReflectSite t x)).trans
    (finiteTimeReflectSite_involutive t x)
theorem finiteTimeReflectLink_reverse_next (t : Nat) (x : FiniteTime t) :
    finiteTimeNext t (finiteTimeReflectLink t (finiteTimeNext t x)) =
      finiteTimeReflectLink t x := by
  exact congrArg (finiteTimeNext t) (finiteTimeReflectSite_reverse_next t x)
#print axioms finiteTimeReflectLink_involutive
#print axioms finiteTimeReflectLink_reverse_next
#print axioms finiteTimeNext_val_cases
#print axioms finiteTimeReflectSite_val
#print axioms finiteTimeReflectSite_involutive
#print axioms finiteTimeReflectSite_reverse_next
end MassGapArchive.ConstructedDomain


/-! FIN-C03.RP02a Native raw oriented-link geometry only. No plaquette/action or measure reflection, and no positivity conclusion. -/
namespace MassGapArchive.ConstructedDomain
/-- Reflect time, preserving the spatial coordinate of a finite vertex. -/
def finiteReflectOrigin (k : Fin 3 → Nat) (t : Nat) (r : FiniteTime t → FiniteTime t)
    (x : FiniteOrigin k t) : FiniteOrigin k t := (r x.1, x.2)
/-- Raw positively oriented representative after reflection. A temporal edge
    has its reflected base at the original reflected endpoint, not its start. -/
def finiteReflectRawLink (k : Fin 3 → Nat) (t : Nat) (r : FiniteTime t → FiniteTime t)
    (l : FiniteRawLink k t) : FiniteRawLink k t :=
  match l.2 with
  | .inl i => (finiteReflectOrigin k t r l.1, .inl i)
  | .inr v => (finiteReflectOrigin k t r (finiteNext k t l.1 (.inr v)), .inr v)
theorem finiteReflectRawLink_involutive (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (hr : Function.Involutive r)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x) :
    Function.Involutive (finiteReflectRawLink k t r) := by
  intro l
  rcases l with ⟨⟨j, x⟩, d⟩
  cases d with
  | inl i => simp [finiteReflectRawLink, finiteReflectOrigin, hr j]
  | inr v => simp [finiteReflectRawLink, finiteReflectOrigin, finiteNext, hrev j, hr j]
abbrev FiniteSignedLink (k : Fin 3 → Nat) (t : Nat) := FiniteRawLink k t × Bool
def finiteSignedSource (k : Fin 3 → Nat) (t : Nat) (l : FiniteSignedLink k t) : FiniteOrigin k t :=
  if l.2 then l.1.1 else finiteNext k t l.1.1 l.1.2
def finiteSignedTarget (k : Fin 3 → Nat) (t : Nat) (l : FiniteSignedLink k t) : FiniteOrigin k t :=
  if l.2 then finiteNext k t l.1.1 l.1.2 else l.1.1
/-- Spatial orientation preserved, temporal orientation reversed. -/
def finiteReflectSignedLink (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (l : FiniteSignedLink k t) : FiniteSignedLink k t :=
  (finiteReflectRawLink k t r l.1, match l.1.2 with
    | .inl _ => l.2
    | .inr _ => !l.2)
theorem finiteReflectSignedLink_source (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x)
    (l : FiniteSignedLink k t) :
    finiteSignedSource k t (finiteReflectSignedLink k t r l) =
      finiteReflectOrigin k t r (finiteSignedSource k t l) := by
  rcases l with ⟨⟨⟨j, x⟩, d⟩, b⟩
  cases d <;> cases b <;>
    simp [finiteSignedSource, finiteReflectSignedLink, finiteReflectRawLink, finiteReflectOrigin, finiteNext, hrev]
theorem finiteReflectSignedLink_target (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x)
    (l : FiniteSignedLink k t) :
    finiteSignedTarget k t (finiteReflectSignedLink k t r l) =
      finiteReflectOrigin k t r (finiteSignedTarget k t l) := by
  rcases l with ⟨⟨⟨j, x⟩, d⟩, b⟩
  cases d <;> cases b <;>
    simp [finiteSignedTarget, finiteReflectSignedLink, finiteReflectRawLink, finiteReflectOrigin, finiteNext, hrev]
theorem finiteSiteRawReflection_involutive (k : Fin 3 → Nat) (t : Nat) :
    Function.Involutive (finiteReflectRawLink k t (finiteTimeReflectSite t)) :=
  finiteReflectRawLink_involutive k t _ (finiteTimeReflectSite_involutive t)
    (finiteTimeReflectSite_reverse_next t)
theorem finiteLinkRawReflection_involutive (k : Fin 3 → Nat) (t : Nat) :
    Function.Involutive (finiteReflectRawLink k t (finiteTimeReflectLink t)) :=
  finiteReflectRawLink_involutive k t _ (finiteTimeReflectLink_involutive t)
    (finiteTimeReflectLink_reverse_next t)
#print axioms finiteReflectRawLink_involutive
#print axioms finiteReflectSignedLink_source
#print axioms finiteReflectSignedLink_target
#print axioms finiteSiteRawReflection_involutive
#print axioms finiteLinkRawReflection_involutive
end MassGapArchive.ConstructedDomain


/-! FIN-C03.RP02b actual gauge-valued reflection and ordered signed path identity.
No reanchored plaquette trace, action/measure invariance or reflection positivity is asserted. -/
namespace MassGapArchive.ConstructedDomain
/-- Actual finite SU(2) link configuration reflection. Spatial representatives
    retain orientation, temporal representatives are inverted. -/
def finiteReflectConfiguration (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (u : FiniteRawLink k t → FiniteGaugeGroup) :
    FiniteRawLink k t → FiniteGaugeGroup :=
  fun l => match l.2 with
    | .inl _ => u (finiteReflectRawLink k t r l)
    | .inr _ => (u (finiteReflectRawLink k t r l))⁻¹
theorem finiteReflectConfiguration_involutive (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (hr : Function.Involutive r)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x) :
    Function.Involutive (finiteReflectConfiguration k t r) := by
  intro u
  funext l
  rcases l with ⟨⟨j, x⟩, d⟩
  cases d with
  | inl i => simp [finiteReflectConfiguration, finiteReflectRawLink, finiteReflectOrigin, hr j]
  | inr v => simp [finiteReflectConfiguration, finiteReflectRawLink, finiteReflectOrigin, finiteNext, hrev j, hr j]
/-- Signed evaluation uses the identical value/inverse convention of the root finite plaquette. -/
def finiteSignedValue (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) (l : FiniteSignedLink k t) : FiniteGaugeGroup :=
  if l.2 then u l.1 else (u l.1)⁻¹
theorem finiteReflectConfiguration_signedValue (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (u : FiniteRawLink k t → FiniteGaugeGroup)
    (l : FiniteSignedLink k t) :
    finiteSignedValue k t (finiteReflectConfiguration k t r u) l =
      finiteSignedValue k t u (finiteReflectSignedLink k t r l) := by
  rcases l with ⟨⟨⟨j,x⟩,d⟩,b⟩
  cases d <;> cases b <;>
    simp [finiteSignedValue, finiteReflectConfiguration, finiteReflectSignedLink]
/-- Ordered path holonomy, with group multiplication in the actual orientation order. -/
def finitePathHolonomy (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup)
    (path : List (FiniteSignedLink k t)) : FiniteGaugeGroup :=
  path.foldl (fun a l => a * finiteSignedValue k t u l) 1
theorem finitePathHolonomy_reflect (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (u : FiniteRawLink k t → FiniteGaugeGroup)
    (path : List (FiniteSignedLink k t)) :
    finitePathHolonomy k t (finiteReflectConfiguration k t r u) path =
      finitePathHolonomy k t u (path.map (finiteReflectSignedLink k t r)) := by
  simp only [finitePathHolonomy, List.foldl_map, finiteReflectConfiguration_signedValue]
theorem finitePlaquetteHolonomy_reflect_path (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (u : FiniteRawLink k t → FiniteGaugeGroup)
    (x : FiniteOrigin k t) (d e : FiniteDirection) (h : d ≠ e) :
    finitePlaquetteHolonomy k t (finiteReflectConfiguration k t r u) x d e h =
      finitePathHolonomy k t u ((finitePlaquette k t x d e h).map (finiteReflectSignedLink k t r)) :=
  finitePathHolonomy_reflect k t r u (finitePlaquette k t x d e h)
theorem finiteSiteConfigurationReflection_involutive (k : Fin 3 → Nat) (t : Nat) :
    Function.Involutive (finiteReflectConfiguration k t (finiteTimeReflectSite t)) :=
  finiteReflectConfiguration_involutive k t _ (finiteTimeReflectSite_involutive t)
    (finiteTimeReflectSite_reverse_next t)
theorem finiteLinkConfigurationReflection_involutive (k : Fin 3 → Nat) (t : Nat) :
    Function.Involutive (finiteReflectConfiguration k t (finiteTimeReflectLink t)) :=
  finiteReflectConfiguration_involutive k t _ (finiteTimeReflectLink_involutive t)
    (finiteTimeReflectLink_reverse_next t)
#print axioms finiteReflectConfiguration_involutive
#print axioms finiteReflectConfiguration_signedValue
#print axioms finitePathHolonomy_reflect
#print axioms finitePlaquetteHolonomy_reflect_path
#print axioms finiteSiteConfigurationReflection_involutive
#print axioms finiteLinkConfigurationReflection_involutive
end MassGapArchive.ConstructedDomain



/-! FIN-C03.RP02c.1: exact reflected holonomy reanchoring for the
canonical spatial-spatial and spatial-temporal plaquette orientations.
No trace/action invariance, half-support factorization or positivity yet. -/
namespace MassGapArchive.ConstructedDomain
theorem finitePlaquetteHolonomy_reflect_spatial (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (u : FiniteRawLink k t → FiniteGaugeGroup)
    (x : FiniteOrigin k t) (i j : Fin 3)
    (h : (Sum.inl i : FiniteDirection) ≠ Sum.inl j) :
    finitePlaquetteHolonomy k t (finiteReflectConfiguration k t r u) x (.inl i) (.inl j) h =
      finitePlaquetteHolonomy k t u (finiteReflectOrigin k t r x) (.inl i) (.inl j) h := by
  rcases x with ⟨time, space⟩
  rfl

/-- Mixed plaquettes are reanchored at the reflected original temporal endpoint.
Their ordered loop after reflection is the conjugate of the inverse canonical loop. -/
theorem finitePlaquetteHolonomy_reflect_mixed (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x)
    (u : FiniteRawLink k t → FiniteGaugeGroup)
    (x : FiniteOrigin k t) (i : Fin 3) (v : Unit)
    (h : (Sum.inl i : FiniteDirection) ≠ Sum.inr v) :
    let y := finiteReflectOrigin k t r (finiteNext k t x (.inr v))
    let D := u (y, .inr v)
    finitePlaquetteHolonomy k t (finiteReflectConfiguration k t r u) x (.inl i) (.inr v) h =
      D⁻¹ * (finitePlaquetteHolonomy k t u y (.inl i) (.inr v) h)⁻¹ * D := by
  rcases x with ⟨time, space⟩
  simp [finitePlaquetteHolonomy, finitePlaquette, finiteReflectConfiguration,
    finiteReflectRawLink, finiteReflectOrigin, finiteNext, hrev, mul_inv_rev, mul_assoc]
#print axioms finitePlaquetteHolonomy_reflect_spatial
#print axioms finitePlaquetteHolonomy_reflect_mixed
end MassGapArchive.ConstructedDomain

/-! FIN-C03.RP02c.2: normalized real trace/defect invariance under
the verified reanchoring, plus actual finite anchor involutions. -/
namespace MassGapArchive.ConstructedDomain
theorem finiteSU2_trace_re_inv (H : FiniteGaugeGroup) :
    (Matrix.trace ((H⁻¹ : FiniteGaugeGroup) : Matrix (Fin 2) (Fin 2) ℂ)).re =
      (Matrix.trace (H : Matrix (Fin 2) (Fin 2) ℂ)).re := by
  change (Matrix.trace (Matrix.conjTranspose (H : Matrix (Fin 2) (Fin 2) ℂ))).re = _
  rw [Matrix.trace_conjTranspose]
  rfl

theorem finiteSU2_trace_conj (G H : FiniteGaugeGroup) :
    Matrix.trace ((G * H * G⁻¹ : FiniteGaugeGroup) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (H : Matrix (Fin 2) (Fin 2) ℂ) := by
  calc
    Matrix.trace ((G * H * G⁻¹ : FiniteGaugeGroup) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.trace ((G⁻¹ * (G * H) : FiniteGaugeGroup) : Matrix (Fin 2) (Fin 2) ℂ) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (H : Matrix (Fin 2) (Fin 2) ℂ) := by rw [inv_mul_cancel_left]
theorem finiteReflectOrigin_involutive (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (hr : Function.Involutive r) :
    Function.Involutive (finiteReflectOrigin k t r) := by
  intro x
  rcases x with ⟨j,z⟩
  simp [finiteReflectOrigin, hr j]
theorem finiteReflectMixedAnchor_involutive (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (hr : Function.Involutive r)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x) (v : Unit) :
    Function.Involutive (fun x : FiniteOrigin k t =>
      finiteReflectOrigin k t r (finiteNext k t x (.inr v))) := by
  intro x
  rcases x with ⟨j,z⟩
  simp [finiteReflectOrigin, finiteNext, hrev j, hr j]

theorem finitePlaquetteDefect_reflect_mixed (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x)
    (u : FiniteRawLink k t → FiniteGaugeGroup)
    (x : FiniteOrigin k t) (i : Fin 3) (v : Unit)
    (h : (Sum.inl i : FiniteDirection) ≠ Sum.inr v) :
    finitePlaquetteDefect k t (finiteReflectConfiguration k t r u) x (.inl i) (.inr v) h =
      finitePlaquetteDefect k t u (finiteReflectOrigin k t r (finiteNext k t x (.inr v))) (.inl i) (.inr v) h := by
  unfold finitePlaquetteDefect
  rw [finitePlaquetteHolonomy_reflect_mixed k t r hrev]
  let D := u (finiteReflectOrigin k t r (finiteNext k t x (.inr v)), .inr v)
  let H := finitePlaquetteHolonomy k t u (finiteReflectOrigin k t r (finiteNext k t x (.inr v))) (.inl i) (.inr v) h
  have hc := finiteSU2_trace_conj D⁻¹ H⁻¹
  rw [inv_inv] at hc
  change 1 - (Matrix.trace ((D⁻¹ * H⁻¹ * D : FiniteGaugeGroup) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1 - (Matrix.trace (H : Matrix (Fin 2) (Fin 2) ℂ)).re / 2
  rw [hc, finiteSU2_trace_re_inv]
#print axioms finiteSU2_trace_re_inv
#print axioms finiteSU2_trace_conj
#print axioms finiteReflectOrigin_involutive
#print axioms finiteReflectMixedAnchor_involutive
#print axioms finitePlaquetteDefect_reflect_mixed
end MassGapArchive.ConstructedDomain

/-! FIN-C03.RP02c.3 exact sum over reflected anchors in the actual action. -/
namespace MassGapArchive.ConstructedDomain
theorem finitePlaquetteDefect_reflect_spatial (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (u : FiniteRawLink k t → FiniteGaugeGroup)
    (x : FiniteOrigin k t) (i j : Fin 3)
    (h : (Sum.inl i : FiniteDirection) ≠ Sum.inl j) :
    finitePlaquetteDefect k t (finiteReflectConfiguration k t r u) x (.inl i) (.inl j) h =
      finitePlaquetteDefect k t u (finiteReflectOrigin k t r x) (.inl i) (.inl j) h := by
  unfold finitePlaquetteDefect
  rw [finitePlaquetteHolonomy_reflect_spatial]
theorem finitePlaquetteDefect_reflect_pair_sum (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (hr : Function.Involutive r)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x)
    (u : FiniteRawLink k t → FiniteGaugeGroup)
    (d e : FiniteDirection) (h : finiteDirectionRank d < finiteDirectionRank e) :
    (∑ x : FiniteOrigin k t, finitePlaquetteDefect k t (finiteReflectConfiguration k t r u) x d e
      (fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he))) =
    ∑ x : FiniteOrigin k t, finitePlaquetteDefect k t u x d e
      (fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he)) := by
  cases d with
  | inl i =>
    cases e with
    | inl j =>
      apply Fintype.sum_bijective _ (finiteReflectOrigin_involutive k t r hr).bijective
      intro x
      exact finitePlaquetteDefect_reflect_spatial k t r u x i j _
    | inr v =>
      apply Fintype.sum_bijective _ (finiteReflectMixedAnchor_involutive k t r hr hrev v).bijective
      intro x
      exact finitePlaquetteDefect_reflect_mixed k t r hrev u x i v _
  | inr v =>
    cases e with
    | inl j =>
      have hj := j.isLt
      simp only [finiteDirectionRank] at h
      omega
    | inr w =>
      simp only [finiteDirectionRank] at h
      omega
theorem finiteWilsonAction_reflect (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (hr : Function.Involutive r)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x)
    (u : FiniteRawLink k t → FiniteGaugeGroup) :
    finiteWilsonAction k t (finiteReflectConfiguration k t r u) =
      finiteWilsonAction k t u := by
  unfold finiteWilsonAction
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  symm
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  symm
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  symm
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  symm
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : finiteDirectionRank d < finiteDirectionRank e
  · simp only [dite_eq_left h]
    exact finitePlaquetteDefect_reflect_pair_sum k t r hr hrev u d e h
  · simp only [dite_eq_right h]
theorem finiteSiteWilsonAction_reflect (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) :
    finiteWilsonAction k t (finiteReflectConfiguration k t (finiteTimeReflectSite t) u) =
      finiteWilsonAction k t u :=
  finiteWilsonAction_reflect k t _ (finiteTimeReflectSite_involutive t)
    (finiteTimeReflectSite_reverse_next t) u
#print axioms finitePlaquetteDefect_reflect_spatial
#print axioms finitePlaquetteDefect_reflect_pair_sum
#print axioms finiteWilsonAction_reflect
#print axioms finiteSiteWilsonAction_reflect
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain
theorem finiteWilsonWeight_reflect (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (r : FiniteTime t → FiniteTime t) (hr : Function.Involutive r)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x)
    (u : FiniteRawLink k t → FiniteGaugeGroup) :
    finiteWilsonWeight k t β (finiteReflectConfiguration k t r u) = finiteWilsonWeight k t β u := by
  unfold finiteWilsonWeight
  rw [finiteWilsonAction_reflect k t r hr hrev]
theorem finiteSiteWilsonWeight_reflect (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (u : FiniteRawLink k t → FiniteGaugeGroup) :
    finiteWilsonWeight k t β (finiteReflectConfiguration k t (finiteTimeReflectSite t) u) =
      finiteWilsonWeight k t β u :=
  finiteWilsonWeight_reflect k t β _ (finiteTimeReflectSite_involutive t)
    (finiteTimeReflectSite_reverse_next t) u
#print axioms finiteWilsonWeight_reflect
#print axioms finiteSiteWilsonWeight_reflect
end MassGapArchive.ConstructedDomain



/-! FIN-C03.RP03.site.links. Actual finite site-plane fixed/positive/negative
raw-link classification; temporal links are assigned by starting slice. -/
namespace MassGapArchive.ConstructedDomain
def finiteSiteHalfPeriod (t : Nat) : Nat := 2 ^ (t + 1)
theorem finiteTimePeriod_eq_two_half (t : Nat) :
    finiteTimePeriod t = 2 * finiteSiteHalfPeriod t := by
  unfold finiteTimePeriod finiteSiteHalfPeriod
  rw [Nat.pow_succ]
  exact Nat.mul_comm _ _
theorem finiteSiteHalfPeriod_pos (t : Nat) : 0 < finiteSiteHalfPeriod t := by
  exact Nat.pow_pos (by decide)
inductive FiniteSiteLinkSide where
  | fixed | positive | negative
  deriving DecidableEq
def FiniteSiteLinkSide.mirror : FiniteSiteLinkSide → FiniteSiteLinkSide
  | .fixed => .fixed
  | .positive => .negative
  | .negative => .positive
def finiteSiteLinkSide (k : Fin 3 → Nat) (t : Nat) (l : FiniteRawLink k t) :
    FiniteSiteLinkSide :=
  let j := l.1.1.val
  let m := finiteSiteHalfPeriod t
  match l.2 with
  | .inl _ => if j = 0 ∨ j = m then .fixed else if j < m then .positive else .negative
  | .inr _ => if j < m then .positive else .negative

/-- The fixed spatial slices are exactly the zero and midpoint time slices. -/
theorem finiteSiteLinkSide_fixed_iff (k : Fin 3 → Nat) (t : Nat) (l : FiniteRawLink k t) :
    finiteSiteLinkSide k t l = .fixed ↔
      (∃ i : Fin 3, l.2 = .inl i) ∧
      (l.1.1.val = 0 ∨ l.1.1.val = finiteSiteHalfPeriod t) := by
  rcases l with ⟨⟨time, space⟩, d⟩
  cases d with
  | inl i =>
      simp only [finiteSiteLinkSide, Sum.inl.injEq]
      split_ifs <;> simp_all
  | inr v =>
      simp only [finiteSiteLinkSide, Sum.inr_ne_inl, exists_false, false_and]
      split_ifs <;> simp
/-- Site reflection fixes each fixed raw edge and exchanges interior halves. -/
theorem finiteSiteLinkSide_reflect (k : Fin 3 → Nat) (t : Nat) (l : FiniteRawLink k t) :
    finiteSiteLinkSide k t (finiteReflectRawLink k t (finiteTimeReflectSite t) l) =
      (finiteSiteLinkSide k t l).mirror := by
  rcases l with ⟨⟨time, space⟩, d⟩
  have htime := time.isLt
  have hm := finiteSiteHalfPeriod_pos t
  have hN := finiteTimePeriod_eq_two_half t
  cases d with
  | inl i =>
      simp only [finiteSiteLinkSide, finiteReflectRawLink, finiteReflectOrigin,
        finiteTimeReflectSite_val]
      split_ifs <;> first | rfl | omega
  | inr v =>
      simp only [finiteSiteLinkSide, finiteReflectRawLink, finiteReflectOrigin,
        finiteNext, finiteTimeReflectSite_val, finiteTimeNext_val_cases]
      split_ifs <;> first | rfl | contradiction | omega
#print axioms finiteTimePeriod_eq_two_half
#print axioms finiteSiteHalfPeriod_pos
#print axioms finiteSiteLinkSide_fixed_iff
#print axioms finiteSiteLinkSide_reflect
end MassGapArchive.ConstructedDomain

/-! Site half plaquette geometry: canonical mixed plaquettes touch only
the half containing their temporal edges and optionally fixed endpoints. -/
namespace MassGapArchive.ConstructedDomain
def finiteSitePlaquetteSide (k : Fin 3 → Nat) (t : Nat)
    (x : FiniteOrigin k t) (e : FiniteDirection) : FiniteSiteLinkSide :=
  finiteSiteLinkSide k t (x,e)
def finiteSitePlaquetteAnchor (k : Fin 3 → Nat) (t : Nat)
    (x : FiniteOrigin k t) (e : FiniteDirection) : FiniteOrigin k t :=
  (finiteReflectRawLink k t (finiteTimeReflectSite t) (x,e)).1
theorem finiteSitePlaquetteAnchor_reflectSide (k : Fin 3 → Nat) (t : Nat)
    (x : FiniteOrigin k t) (e : FiniteDirection) :
    finiteSitePlaquetteSide k t (finiteSitePlaquetteAnchor k t x e) e =
      (finiteSitePlaquetteSide k t x e).mirror := by
  have hs := finiteSiteLinkSide_reflect k t (x,e)
  cases e <;> exact hs

theorem finiteTimeNext_site_pos_upper (t : Nat) (j : FiniteTime t)
    (h : j.val < finiteSiteHalfPeriod t) :
    (finiteTimeNext t j).val ≤ finiteSiteHalfPeriod t := by
  have hm := finiteSiteHalfPeriod_pos t
  have hN := finiteTimePeriod_eq_two_half t
  rw [finiteTimeNext_val_cases]
  split_ifs <;> omega
theorem finiteTimeNext_site_neg_endpoint (t : Nat) (j : FiniteTime t)
    (h : finiteSiteHalfPeriod t ≤ j.val) :
    (finiteTimeNext t j).val = 0 ∨ finiteSiteHalfPeriod t < (finiteTimeNext t j).val := by
  rw [finiteTimeNext_val_cases]
  split_ifs <;> omega

/-- Both spatial endpoints of a mixed temporal plaquette belong to its
temporal start half or the fixed spatial boundary. -/
theorem finiteSiteSpatialEndpoint_side (k : Fin 3 → Nat) (t : Nat)
    (x : FiniteOrigin k t) (i : Fin 3) (v : Unit) :
    (finiteSiteLinkSide k t (x,.inl i) = finiteSiteLinkSide k t (x,.inr v) ∨
       finiteSiteLinkSide k t (x,.inl i) = .fixed) ∧
    (finiteSiteLinkSide k t (finiteNext k t x (.inr v),.inl i) =
      finiteSiteLinkSide k t (x,.inr v) ∨
       finiteSiteLinkSide k t (finiteNext k t x (.inr v),.inl i) = .fixed) := by
  rcases x with ⟨j,z⟩
  by_cases hp : j.val < finiteSiteHalfPeriod t
  · have hn := finiteTimeNext_site_pos_upper t j hp
    constructor
    · by_cases hf : j.val = 0 ∨ j.val = finiteSiteHalfPeriod t
      · exact Or.inr (by simp [finiteSiteLinkSide, hf])
      · exact Or.inl (by simp [finiteSiteLinkSide, hf, hp])
    · by_cases hf : (finiteTimeNext t j).val = 0 ∨ (finiteTimeNext t j).val = finiteSiteHalfPeriod t
      · exact Or.inr (by simp [finiteSiteLinkSide, finiteNext, hf])
      · have hnlt : (finiteTimeNext t j).val < finiteSiteHalfPeriod t :=
          Nat.lt_of_le_of_ne hn (fun he => hf (Or.inr he))
        exact Or.inl (by simp [finiteSiteLinkSide, finiteNext, hf, hp, hnlt])
  · have hn := finiteTimeNext_site_neg_endpoint t j (Nat.le_of_not_gt hp)
    constructor
    · by_cases hf : j.val = 0 ∨ j.val = finiteSiteHalfPeriod t
      · exact Or.inr (by simp [finiteSiteLinkSide, hf])
      · exact Or.inl (by simp [finiteSiteLinkSide, hf, hp])
    · by_cases hf : (finiteTimeNext t j).val = 0 ∨ (finiteTimeNext t j).val = finiteSiteHalfPeriod t
      · exact Or.inr (by simp [finiteSiteLinkSide, finiteNext, hf])
      · have hnlt : ¬ (finiteTimeNext t j).val < finiteSiteHalfPeriod t := by
          rcases hn with hz | hn
          · exact False.elim (hf (Or.inl hz))
          · exact Nat.not_lt_of_ge (Nat.le_of_lt hn)
        exact Or.inl (by simp [finiteSiteLinkSide, finiteNext, hf, hp, hnlt])
#print axioms finiteSitePlaquetteAnchor_reflectSide
#print axioms finiteTimeNext_site_pos_upper
#print axioms finiteTimeNext_site_neg_endpoint
#print axioms finiteSiteSpatialEndpoint_side
end MassGapArchive.ConstructedDomain
namespace MassGapArchive.ConstructedDomain
theorem finiteSiteRawLink_fixed_of_side (k : Fin 3 → Nat) (t : Nat)
    (l : FiniteRawLink k t) (h : finiteSiteLinkSide k t l = .fixed) :
    finiteReflectRawLink k t (finiteTimeReflectSite t) l = l := by
  obtain ⟨⟨i, hi⟩, ht⟩ := (finiteSiteLinkSide_fixed_iff k t l).mp h
  rcases l with ⟨⟨j,z⟩,d⟩
  dsimp at hi ht
  subst d
  have hN := finiteTimePeriod_eq_two_half t
  have hj : finiteTimeReflectSite t j = j := by
    apply Fin.ext
    rw [finiteTimeReflectSite_val]
    split_ifs <;> omega
  simp [finiteReflectRawLink, finiteReflectOrigin, hj]
/-- For each canonical increasing-direction plaquette, every signed raw edge
belongs to its assigned side or to the shared fixed boundary. -/
theorem finiteSitePlaquette_supported (k : Fin 3 → Nat) (t : Nat)
    (x : FiniteOrigin k t) (d e : FiniteDirection)
    (h : finiteDirectionRank d < finiteDirectionRank e)
    (l : FiniteSignedLink k t)
    (hl : l ∈ finitePlaquette k t x d e (fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he))) :
    finiteSiteLinkSide k t l.1 = finiteSitePlaquetteSide k t x e ∨
      finiteSiteLinkSide k t l.1 = .fixed := by
  cases d with
  | inl i =>
    cases e with
    | inl j =>
      rcases x with ⟨time,space⟩
      simp [finitePlaquette] at hl
      rcases hl with h1|h2|h3|h4 <;> subst l <;> exact Or.inl rfl
    | inr v =>
      have hs := finiteSiteSpatialEndpoint_side k t x i v
      rcases x with ⟨time,space⟩
      simp [finitePlaquette] at hl
      rcases hl with h1|h2|h3|h4 <;> subst l
      · exact hs.1
      · exact Or.inl rfl
      · exact hs.2
      · exact Or.inl rfl
  | inr v =>
    cases e with
    | inl j =>
      have hj := j.isLt
      simp only [finiteDirectionRank] at h
      omega
    | inr w =>
      simp only [finiteDirectionRank] at h
      omega
#print axioms finiteSiteRawLink_fixed_of_side
#print axioms finiteSitePlaquette_supported
end MassGapArchive.ConstructedDomain

/-! FIN-C03.RP03.site.action: exact finite Wilson action split
by actual raw plaquette side. -/
namespace MassGapArchive.ConstructedDomain
theorem finiteSitePlaquetteAnchor_involutive (k : Fin 3 → Nat) (t : Nat)
    (e : FiniteDirection) : Function.Involutive (fun x => finiteSitePlaquetteAnchor k t x e) := by
  cases e with
  | inl i => exact finiteReflectOrigin_involutive k t _ (finiteTimeReflectSite_involutive t)
  | inr v =>
      exact finiteReflectMixedAnchor_involutive k t _ (finiteTimeReflectSite_involutive t) (finiteTimeReflectSite_reverse_next t) v
theorem finitePlaquetteDefect_site_reanchor (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (h : finiteDirectionRank d < finiteDirectionRank e) :
    finitePlaquetteDefect k t (finiteReflectConfiguration k t (finiteTimeReflectSite t) u) x d e
      (fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he)) =
    finitePlaquetteDefect k t u (finiteSitePlaquetteAnchor k t x e) d e
      (fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he)) := by
  cases d with
  | inl i =>
    cases e with
    | inl j => exact finitePlaquetteDefect_reflect_spatial k t _ u x i j _
    | inr v => exact finitePlaquetteDefect_reflect_mixed k t _ (finiteTimeReflectSite_reverse_next t) u x i v _
  | inr v =>
    cases e with
    | inl j =>
      have hj := j.isLt
      simp only [finiteDirectionRank] at h
      omega
    | inr w =>
      simp only [finiteDirectionRank] at h
      omega
noncomputable def finiteSiteActionPart (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) (s : FiniteSiteLinkSide) : ℝ :=
  ∑ x : FiniteOrigin k t, ∑ d : FiniteDirection, ∑ e : FiniteDirection,
    if h : finiteDirectionRank d < finiteDirectionRank e then
      if finiteSitePlaquetteSide k t x e = s then
        finitePlaquetteDefect k t u x d e
          (fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he))
      else 0
    else 0

theorem finiteWilsonAction_site_three_parts (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) :
    finiteWilsonAction k t u =
      finiteSiteActionPart k t u .fixed + finiteSiteActionPart k t u .positive +
        finiteSiteActionPart k t u .negative := by
  unfold finiteWilsonAction finiteSiteActionPart
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ =>
      Finset.sum_congr rfl (fun e _ => ?_)))
  by_cases h : finiteDirectionRank d < finiteDirectionRank e
  · simp only [dite_eq_left h]
    cases hs : finiteSitePlaquetteSide k t x e <;> simp
  · simp only [dite_eq_right h, add_zero]

theorem finiteSiteActionPart_reflect (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) (s : FiniteSiteLinkSide) :
    finiteSiteActionPart k t (finiteReflectConfiguration k t (finiteTimeReflectSite t) u) s =
      finiteSiteActionPart k t u s.mirror := by
  unfold finiteSiteActionPart
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  symm
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  symm
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  symm
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  symm
  apply Finset.sum_congr rfl
  intro e _
  apply Fintype.sum_bijective _ (finiteSitePlaquetteAnchor_involutive k t e).bijective
  intro x
  by_cases h : finiteDirectionRank d < finiteDirectionRank e
  · simp only [dite_eq_left h, finitePlaquetteDefect_site_reanchor k t u x d e h,
      finiteSitePlaquetteAnchor_reflectSide]
    cases s <;> cases hs : finiteSitePlaquetteSide k t x e <;> simp [FiniteSiteLinkSide.mirror]
  · simp only [dite_eq_right h]

theorem finiteWilsonAction_site_split (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → FiniteGaugeGroup) :
    finiteWilsonAction k t u =
      finiteSiteActionPart k t u .fixed + finiteSiteActionPart k t u .positive +
        finiteSiteActionPart k t (finiteReflectConfiguration k t (finiteTimeReflectSite t) u) .positive := by
  rw [finiteSiteActionPart_reflect]
  exact finiteWilsonAction_site_three_parts k t u
#print axioms finiteSitePlaquetteAnchor_involutive
#print axioms finitePlaquetteDefect_site_reanchor
#print axioms finiteWilsonAction_site_three_parts
#print axioms finiteSiteActionPart_reflect
#print axioms finiteWilsonAction_site_split
end MassGapArchive.ConstructedDomain

namespace MassGapArchive.ConstructedDomain
/-- A finite plaquette defect depends only on its four actual raw links. -/
theorem finitePlaquetteDefect_congr_raw (k : Fin 3 → Nat) (t : Nat)
    (u v : FiniteRawLink k t → FiniteGaugeGroup) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (h : d ≠ e)
    (huv : ∀ l : FiniteSignedLink k t, l ∈ finitePlaquette k t x d e h → u l.1 = v l.1) :
    finitePlaquetteDefect k t u x d e h = finitePlaquetteDefect k t v x d e h := by
  have h1 : u (x,d) = v (x,d) :=
    huv ((x,d),true) (by simp [finitePlaquette])
  have h2 : u (finiteNext k t x d,e) = v (finiteNext k t x d,e) :=
    huv ((finiteNext k t x d,e),true) (by simp [finitePlaquette])
  have h3 : u (finiteNext k t x e,d) = v (finiteNext k t x e,d) :=
    huv ((finiteNext k t x e,d),false) (by simp [finitePlaquette])
  have h4 : u (x,e) = v (x,e) :=
    huv ((x,e),false) (by simp [finitePlaquette])
  simp [finitePlaquetteDefect, finitePlaquetteHolonomy, finitePlaquette, h1, h2, h3, h4]

/-- Holding the fixed coordinates and the named interior half constant makes
its exact action component independent of every other raw link. -/
theorem finiteSiteActionPart_supported (k : Fin 3 → Nat) (t : Nat)
    (u v : FiniteRawLink k t → FiniteGaugeGroup) (s : FiniteSiteLinkSide)
    (huv : ∀ l, finiteSiteLinkSide k t l = s ∨ finiteSiteLinkSide k t l = .fixed → u l = v l) :
    finiteSiteActionPart k t u s = finiteSiteActionPart k t v s := by
  unfold finiteSiteActionPart
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ =>
      Finset.sum_congr rfl (fun e _ => ?_)))
  by_cases h : finiteDirectionRank d < finiteDirectionRank e
  · simp only [dite_eq_left h]
    by_cases hs : finiteSitePlaquetteSide k t x e = s
    · simp only [ite_eq_left hs]
      apply finitePlaquetteDefect_congr_raw
      intro l hl
      apply huv
      rw [← hs]
      exact finiteSitePlaquette_supported k t x d e h l hl
    · simp only [ite_eq_right hs]
  · simp only [dite_eq_right h]
#print axioms finitePlaquetteDefect_congr_raw
#print axioms finiteSiteActionPart_supported
end MassGapArchive.ConstructedDomain



/-! FIN-C03.RP02d.1 exact normalized compact SU(2) Haar inversion.
This uses two-sided Haar uniqueness, not commutativity. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace
open scoped ENNReal
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩
local instance : Measure.IsMulRightInvariant su2NormalizedHaar := su2NormalizedHaar_right_invariant
theorem su2NormalizedHaar_inv_univ :
    su2NormalizedHaar.inv Set.univ = 1 := by
  rw [Measure.inv_def, Measure.map_apply measurable_inv MeasurableSet.univ]
  simpa only [Set.preimage_univ] using su2NormalizedHaar_univ
theorem su2NormalizedHaar_inv_invariant : Measure.IsInvInvariant su2NormalizedHaar := by
  constructor
  let ν : Measure SU2 := su2NormalizedHaar.inv
  have hν : ν Set.univ = 1 := su2NormalizedHaar_inv_univ
  let _ : IsProbabilityMeasure ν := ⟨hν⟩
  let _ : Measure.IsMulLeftInvariant ν := by
    change Measure.IsMulLeftInvariant su2NormalizedHaar.inv
    infer_instance
  exact ((Measure.haarMeasure_eq_iff (⊤ : PositiveCompacts SU2) ν).2
    (by change ν Set.univ = 1; exact hν)).symm
theorem su2NormalizedHaar_inv_preserving :
    MeasurePreserving (fun u : SU2 => u⁻¹) su2NormalizedHaar su2NormalizedHaar := by
  let _ : Measure.IsInvInvariant su2NormalizedHaar := su2NormalizedHaar_inv_invariant
  exact Measure.measurePreserving_inv su2NormalizedHaar
#print axioms su2NormalizedHaar_inv_univ
#print axioms su2NormalizedHaar_inv_invariant
#print axioms su2NormalizedHaar_inv_preserving
end
end AxiomWilsonStationaryCandidate

/-! FIN-C03.RP02d.2 exact raw Haar reflection and weighted Wilson law. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open scoped ENNReal
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩

/-- The actual finite raw link permutation preserves the product of Haar factors. -/
theorem finiteSiteRawPermutation_haar_preserving (k : Fin 3 → Nat) (t : Nat) :
    MeasurePreserving
      (fun u : FiniteRawLink k t → SU2 => fun l => u (finiteReflectRawLink k t (finiteTimeReflectSite t) l))
      (finiteProductHaar k t) (finiteProductHaar k t) := by
  let e : FiniteRawLink k t ≃ FiniteRawLink k t :=
    Function.Involutive.toPerm (finiteReflectRawLink k t (finiteTimeReflectSite t)) (finiteSiteRawReflection_involutive k t)
  have hp := measurePreserving_piCongrLeft
    (α := fun _ : FiniteRawLink k t => SU2) (fun _ => su2NormalizedHaar) e
  have hps := MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ => SU2) e) hp
  exact hps

/-- Inverting only temporal coordinates preserves independent normalized Haar factors. -/
theorem finiteTemporalInversion_haar_preserving (k : Fin 3 → Nat) (t : Nat) :
    MeasurePreserving (fun u : FiniteRawLink k t → SU2 => fun l =>
      match l.2 with
      | .inl _ => u l
      | .inr _ => (u l)⁻¹) (finiteProductHaar k t) (finiteProductHaar k t) := by
  let f : (i : FiniteRawLink k t) → SU2 → SU2 := fun l u =>
    match l.2 with
    | .inl _ => u
    | .inr _ => u⁻¹
  have hf : ∀ l, MeasurePreserving (f l) su2NormalizedHaar su2NormalizedHaar := by
    intro l
    rcases l with ⟨x,d⟩
    cases d with
    | inl i => exact MeasurePreserving.id su2NormalizedHaar
    | inr v => exact su2NormalizedHaar_inv_preserving
  exact measurePreserving_pi (fun _ => su2NormalizedHaar) (fun _ => su2NormalizedHaar) hf

theorem finiteSiteReflection_haar_preserving (k : Fin 3 → Nat) (t : Nat) :
    MeasurePreserving (finiteReflectConfiguration k t (finiteTimeReflectSite t))
      (finiteProductHaar k t) (finiteProductHaar k t) :=
  (finiteTemporalInversion_haar_preserving k t).comp (finiteSiteRawPermutation_haar_preserving k t)

theorem finiteSiteWilsonMeasure_reflection_preserving (k : Fin 3 → Nat) (t : Nat) (β : ℝ) :
    MeasurePreserving (finiteReflectConfiguration k t (finiteTimeReflectSite t))
      (finiteWilsonMeasure k t β) (finiteWilsonMeasure k t β) := by
  have hp := finiteSiteReflection_haar_preserving k t
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs]
  simp only [finiteWilsonMeasure, smul_apply, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs]
  congr 1
  simpa only [finiteSiteWilsonWeight_reflect] using
    hp.setLIntegral_comp_preimage hs (finiteWilsonWeight_measurable k t β)
#print axioms finiteSiteRawPermutation_haar_preserving
#print axioms finiteTemporalInversion_haar_preserving
#print axioms finiteSiteReflection_haar_preserving
#print axioms finiteSiteWilsonMeasure_reflection_preserving
end
end AxiomWilsonStationaryCandidate

/-! Site raw coordinates split into fixed spatial boundary and disjoint
positive/negative interiors, with the actual normalized Haar reference. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open scoped ENNReal
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩
abbrev FiniteSiteFixedIndex (k : Fin 3 → Nat) (t : Nat) :=
  {l : FiniteRawLink k t // finiteSiteLinkSide k t l = .fixed}
abbrev FiniteSiteInteriorIndex (k : Fin 3 → Nat) (t : Nat) :=
  {l : FiniteRawLink k t // finiteSiteLinkSide k t l ≠ .fixed}
abbrev FiniteSitePositiveIndex (k : Fin 3 → Nat) (t : Nat) :=
  {l : FiniteSiteInteriorIndex k t // finiteSiteLinkSide k t l.1 = .positive}
abbrev FiniteSiteNegativeIndex (k : Fin 3 → Nat) (t : Nat) :=
  {l : FiniteSiteInteriorIndex k t // finiteSiteLinkSide k t l.1 ≠ .positive}
theorem finiteSiteNegativeIndex_side (k : Fin 3 → Nat) (t : Nat) (l : FiniteSiteNegativeIndex k t) :
    finiteSiteLinkSide k t l.1.1 = .negative := by
  have hn := l.2
  have hf := l.1.2
  cases h : finiteSiteLinkSide k t l.1.1 <;> simp_all

/-- Two actual dependent pi-subtype equivalences, no probabilistic assumption. -/
def finiteSiteCoordinates (k : Fin 3 → Nat) (t : Nat) :
    (FiniteRawLink k t → SU2) ≃ᵐ
      ((FiniteSiteFixedIndex k t → SU2) ×
        ((FiniteSitePositiveIndex k t → SU2) × (FiniteSiteNegativeIndex k t → SU2))) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FiniteRawLink k t => SU2)
    (fun l => finiteSiteLinkSide k t l = .fixed)).trans
      ((MeasurableEquiv.refl _).prodCongr
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FiniteSiteInteriorIndex k t => SU2)
          (fun l => finiteSiteLinkSide k t l.1 = .positive)))

theorem finiteSiteCoordinates_fixed_apply (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → SU2) (l : FiniteSiteFixedIndex k t) :
    (finiteSiteCoordinates k t u).1 l = u l.1 := rfl
theorem finiteSiteCoordinates_positive_apply (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → SU2) (l : FiniteSitePositiveIndex k t) :
    (finiteSiteCoordinates k t u).2.1 l = u l.1.1 := rfl
theorem finiteSiteCoordinates_negative_apply (k : Fin 3 → Nat) (t : Nat)
    (u : FiniteRawLink k t → SU2) (l : FiniteSiteNegativeIndex k t) :
    (finiteSiteCoordinates k t u).2.2 l = u l.1.1 := rfl

/-- Exact actual product Haar in fixed × (positive × negative) coordinates. -/
theorem finiteSiteCoordinates_haar_preserving (k : Fin 3 → Nat) (t : Nat) :
    MeasurePreserving (finiteSiteCoordinates k t) (finiteProductHaar k t)
      ((Measure.pi (fun _ : FiniteSiteFixedIndex k t => su2NormalizedHaar)).prod
        ((Measure.pi (fun _ : FiniteSitePositiveIndex k t => su2NormalizedHaar)).prod
          (Measure.pi (fun _ : FiniteSiteNegativeIndex k t => su2NormalizedHaar)))) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd (α := fun _ : FiniteRawLink k t => SU2)
    (fun _ => su2NormalizedHaar) (fun l => finiteSiteLinkSide k t l = .fixed)
  have h2 := measurePreserving_piEquivPiSubtypeProd (α := fun _ : FiniteSiteInteriorIndex k t => SU2)
    (fun _ => su2NormalizedHaar) (fun l => finiteSiteLinkSide k t l.1 = .positive)
  exact ((MeasurePreserving.id (Measure.pi (fun _ : FiniteSiteFixedIndex k t => su2NormalizedHaar))).prod h2).comp h1
#print axioms finiteSiteNegativeIndex_side
#print axioms finiteSiteCoordinates_fixed_apply
#print axioms finiteSiteCoordinates_positive_apply
#print axioms finiteSiteCoordinates_negative_apply
#print axioms finiteSiteCoordinates_haar_preserving
end
end AxiomWilsonStationaryCandidate


namespace AxiomWilsonStationaryCandidate
open MassGapArchive.ConstructedDomain
set_option maxHeartbeats 100000 in
set_option profiler true in
theorem finiteSitePositiveIndex_side (k : Fin 3 → Nat) (t : Nat) (l : FiniteSitePositiveIndex k t) : finiteSiteLinkSide k t l.1.1 = .positive := by
  grind
#print axioms finiteSitePositiveIndex_side
end AxiomWilsonStationaryCandidate


namespace AxiomWilsonStationaryCandidate
open MassGapArchive.ConstructedDomain
set_option maxHeartbeats 100000 in
set_option profiler true in
theorem finiteSiteMirror_of_positive (k : Fin 3 → Nat) (t : Nat) (l : FiniteRawLink k t) (h : finiteSiteLinkSide k t l = .positive) : finiteSiteLinkSide k t (finiteReflectRawLink k t (finiteTimeReflectSite t) l) = .negative := by
  grind [finiteSiteLinkSide_reflect, FiniteSiteLinkSide.mirror]
#print axioms finiteSiteMirror_of_positive
end AxiomWilsonStationaryCandidate

namespace AxiomWilsonStationaryCandidate
open MassGapArchive.ConstructedDomain
set_option maxHeartbeats 100000 in
set_option profiler true in
theorem finiteSiteMirror_of_negative (k : Fin 3 → Nat) (t : Nat) (l : FiniteRawLink k t) (h : finiteSiteLinkSide k t l = .negative) : finiteSiteLinkSide k t (finiteReflectRawLink k t (finiteTimeReflectSite t) l) = .positive := by
  grind [finiteSiteLinkSide_reflect, FiniteSiteLinkSide.mirror]
#print axioms finiteSiteMirror_of_negative
end AxiomWilsonStationaryCandidate


namespace AxiomWilsonStationaryCandidate
open MassGapArchive.ConstructedDomain
set_option maxHeartbeats 100000 in
set_option profiler true in
theorem finiteSiteMirrorPositive_side (k : Fin 3 → Nat) (t : Nat) (l : FiniteSitePositiveIndex k t) : finiteSiteLinkSide k t (finiteReflectRawLink k t (finiteTimeReflectSite t) l.1.1) = .negative := by
  grind [finiteSitePositiveIndex_side, finiteSiteMirror_of_positive]
#print axioms finiteSiteMirrorPositive_side
end AxiomWilsonStationaryCandidate

namespace AxiomWilsonStationaryCandidate
open MassGapArchive.ConstructedDomain
set_option maxHeartbeats 100000 in
set_option profiler true in
theorem finiteSiteMirrorNegative_side (k : Fin 3 → Nat) (t : Nat) (l : FiniteSiteNegativeIndex k t) : finiteSiteLinkSide k t (finiteReflectRawLink k t (finiteTimeReflectSite t) l.1.1) = .positive := by
  grind [finiteSiteNegativeIndex_side, finiteSiteMirror_of_negative]
#print axioms finiteSiteMirrorNegative_side
end AxiomWilsonStationaryCandidate

/-! FIN-C03 Site-reflection positivity of the actual finite periodic SU(2) Wilson measure.
Finite lattice only: no infinite volume, transfer operator, spectral gap or continuum statement. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open scoped ENNReal ComplexConjugate
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩

/-- Site reflection of the actual finite field. -/
abbrev siteTheta (k : Fin 3 → Nat) (t : Nat) : (FiniteRawLink k t → SU2) → (FiniteRawLink k t → SU2) :=
  finiteReflectConfiguration k t (finiteTimeReflectSite t)

/-- An observable of the closed positive half: it reads only positive-side and fixed-slice links. -/
def SitePositiveObservable (k : Fin 3 → Nat) (t : Nat) (F : (FiniteRawLink k t → SU2) → ℂ) : Prop :=
  ∀ u v : FiniteRawLink k t → SU2,
    (∀ l, finiteSiteLinkSide k t l = .positive ∨ finiteSiteLinkSide k t l = .fixed → u l = v l) →
      F u = F v

theorem siteTheta_fixed (k : Fin 3 → Nat) (t : Nat) (u : FiniteRawLink k t → SU2)
    (l : FiniteRawLink k t) (h : finiteSiteLinkSide k t l = .fixed) : siteTheta k t u l = u l := by
  have hl := finiteSiteRawLink_fixed_of_side k t l h
  obtain ⟨⟨i, hi⟩, -⟩ := (finiteSiteLinkSide_fixed_iff k t l).mp h
  rcases l with ⟨x, d⟩
  dsimp at hi
  subst hi
  change u (finiteReflectRawLink k t (finiteTimeReflectSite t) (x, .inl i)) = _
  rw [hl]

/-- Reflected values depend only on the values at the reflected raw link. -/
theorem siteTheta_congr (k : Fin 3 → Nat) (t : Nat) (u v : FiniteRawLink k t → SU2)
    (l : FiniteRawLink k t)
    (h : u (finiteReflectRawLink k t (finiteTimeReflectSite t) l) =
      v (finiteReflectRawLink k t (finiteTimeReflectSite t) l)) :
    siteTheta k t u l = siteTheta k t v l := by
  rcases l with ⟨x, i | w⟩
  · exact h
  · exact congrArg (fun a : SU2 => a⁻¹) h

/-- The map from negative-half coordinates to positive-half coordinates induced by reflection. -/
def siteFold (k : Fin 3 → Nat) (t : Nat) (n : FiniteSiteNegativeIndex k t → SU2) :
    FiniteSitePositiveIndex k t → SU2 :=
  (finiteSiteCoordinates k t (siteTheta k t ((finiteSiteCoordinates k t).symm (1, (1, n))))).2.1

theorem siteFold_apply (k : Fin 3 → Nat) (t : Nat) (u : FiniteRawLink k t → SU2) :
    siteFold k t (finiteSiteCoordinates k t u).2.2 =
      (finiteSiteCoordinates k t (siteTheta k t u)).2.1 := by
  funext l
  change siteTheta k t _ l.1.1 = siteTheta k t u l.1.1
  apply siteTheta_congr
  have hs := finiteSiteMirrorPositive_side k t l
  let m : FiniteSiteNegativeIndex k t :=
    ⟨⟨finiteReflectRawLink k t (finiteTimeReflectSite t) l.1.1, by rw [hs]; decide⟩,
      by rw [hs]; decide⟩
  have h := congrArg (fun c => c.2.2 m) ((finiteSiteCoordinates k t).apply_symm_apply
    (1, (1, (finiteSiteCoordinates k t u).2.2)))
  exact h

abbrev siteFixedHaar (k : Fin 3 → Nat) (t : Nat) : Measure (FiniteSiteFixedIndex k t → SU2) :=
  Measure.pi (fun _ => su2NormalizedHaar)
abbrev sitePositiveHaar (k : Fin 3 → Nat) (t : Nat) : Measure (FiniteSitePositiveIndex k t → SU2) :=
  Measure.pi (fun _ => su2NormalizedHaar)
abbrev siteNegativeHaar (k : Fin 3 → Nat) (t : Nat) : Measure (FiniteSiteNegativeIndex k t → SU2) :=
  Measure.pi (fun _ => su2NormalizedHaar)

theorem siteFold_measurable (k : Fin 3 → Nat) (t : Nat) : Measurable (siteFold k t) := by
  have h1 : Measurable (fun n : FiniteSiteNegativeIndex k t → SU2 =>
      ((1 : FiniteSiteFixedIndex k t → SU2), ((1 : FiniteSitePositiveIndex k t → SU2), n))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  exact (measurable_fst.comp measurable_snd).comp ((finiteSiteCoordinates k t).measurable.comp
    ((finiteSiteReflection_haar_preserving k t).measurable.comp
      ((finiteSiteCoordinates k t).symm.measurable.comp h1)))

/-- The fold carries negative-half Haar measure to positive-half Haar measure. -/
theorem siteFold_haar_preserving (k : Fin 3 → Nat) (t : Nat) :
    MeasurePreserving (siteFold k t) (siteNegativeHaar k t) (sitePositiveHaar k t) := by
  have hc := finiteSiteCoordinates_haar_preserving k t
  have hs : MeasurePreserving (Prod.snd : (FiniteSiteFixedIndex k t → SU2) × _ → _)
      ((siteFixedHaar k t).prod ((sitePositiveHaar k t).prod (siteNegativeHaar k t)))
      ((sitePositiveHaar k t).prod (siteNegativeHaar k t)) := measurePreserving_snd
  have hn : MeasurePreserving (fun u => (finiteSiteCoordinates k t u).2.2)
      (finiteProductHaar k t) (siteNegativeHaar k t) :=
    (measurePreserving_snd (μ := sitePositiveHaar k t) (ν := siteNegativeHaar k t)).comp (hs.comp hc)
  have hp : MeasurePreserving (fun u => (finiteSiteCoordinates k t u).2.1)
      (finiteProductHaar k t) (sitePositiveHaar k t) :=
    (measurePreserving_fst (μ := sitePositiveHaar k t) (ν := siteNegativeHaar k t)).comp (hs.comp hc)
  have h := hp.comp (finiteSiteReflection_haar_preserving k t)
  refine ⟨siteFold_measurable k t, ?_⟩
  rw [← hn.map_eq, Measure.map_map (siteFold_measurable k t) hn.measurable]
  have he : siteFold k t ∘ (fun u => (finiteSiteCoordinates k t u).2.2) =
      (fun u => (finiteSiteCoordinates k t u).2.1) ∘ siteTheta k t :=
    funext (fun u => siteFold_apply k t u)
  rw [he]
  exact h.map_eq

/-- Reflection positivity of the product Haar measure, with the integral as an explicit square. -/
theorem haar_site_reflection_square (k : Fin 3 → Nat) (t : Nat)
    (H : (FiniteRawLink k t → SU2) → ℂ) (hm : Measurable H) (C : ℝ) (hC : ∀ u, ‖H u‖ ≤ C)
    (hH : SitePositiveObservable k t H) :
    ∫ u, conj (H (siteTheta k t u)) * H u ∂finiteProductHaar k t =
      ((∫ a, ‖∫ p, H ((finiteSiteCoordinates k t).symm (a, (p, 1))) ∂sitePositiveHaar k t‖ ^ 2
        ∂siteFixedHaar k t : ℝ) : ℂ) := by
  let h : (FiniteSiteFixedIndex k t → SU2) → (FiniteSitePositiveIndex k t → SU2) → ℂ :=
    fun a p => H ((finiteSiteCoordinates k t).symm (a, (p, 1)))
  have read : ∀ (u : FiniteRawLink k t → SU2) a p,
      (∀ l : FiniteSiteFixedIndex k t, u l.1 = a l) →
      (∀ l : FiniteSitePositiveIndex k t, u l.1.1 = p l) → H u = h a p := by
    intro u a p ha hp
    apply hH
    have hv := (finiteSiteCoordinates k t).apply_symm_apply (a, (p, 1))
    rintro l (hl | hl)
    · let m : FiniteSitePositiveIndex k t := ⟨⟨l, by rw [hl]; decide⟩, hl⟩
      exact (hp m).trans (congrArg (fun c => c.2.1 m) hv).symm
    · let m : FiniteSiteFixedIndex k t := ⟨l, hl⟩
      exact (ha m).trans (congrArg (fun c => c.1 m) hv).symm
  have hhm : Measurable (Function.uncurry h) :=
    hm.comp ((finiteSiteCoordinates k t).symm.measurable.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  let Q : ((FiniteSiteFixedIndex k t → SU2) ×
      ((FiniteSitePositiveIndex k t → SU2) × (FiniteSiteNegativeIndex k t → SU2))) → ℂ :=
    fun c => h c.1 c.2.1 * conj (h c.1 (siteFold k t c.2.2))
  have hpt : ∀ u, conj (H (siteTheta k t u)) * H u = Q (finiteSiteCoordinates k t u) := by
    intro u
    have h1 : H u = h (finiteSiteCoordinates k t u).1 (finiteSiteCoordinates k t u).2.1 :=
      read u _ _ (fun _ => rfl) (fun _ => rfl)
    have h2 : H (siteTheta k t u) = h (finiteSiteCoordinates k t u).1
        (siteFold k t (finiteSiteCoordinates k t u).2.2) := by
      apply read
      · exact fun l => siteTheta_fixed k t u l.1 l.2
      · intro l
        rw [siteFold_apply]
        rfl
    change _ = h _ _ * conj (h _ _)
    rw [← h1, ← h2, mul_comm]
  have hQm : Measurable Q :=
    (hhm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (Complex.continuous_conj.measurable.comp (hhm.comp (measurable_fst.prodMk
        ((siteFold_measurable k t).comp (measurable_snd.comp measurable_snd)))))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hQi : Integrable Q
      ((siteFixedHaar k t).prod ((sitePositiveHaar k t).prod (siteNegativeHaar k t))) := by
    refine Integrable.of_bound hQm.aestronglyMeasurable (C * C) (Filter.Eventually.of_forall ?_)
    intro c
    change ‖h _ _ * conj (h _ _)‖ ≤ _
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hC0
  simp only [hpt]
  rw [(finiteSiteCoordinates_haar_preserving k t).integral_comp' Q, integral_prod Q hQi]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  have hma : Measurable (h a) := hhm.comp (measurable_const.prodMk measurable_id)
  have hfold : ∫ n, h a (siteFold k t n) ∂siteNegativeHaar k t =
      ∫ p, h a p ∂sitePositiveHaar k t := by
    rw [← (siteFold_haar_preserving k t).map_eq]
    exact (integral_map (siteFold_measurable k t).aemeasurable hma.aestronglyMeasurable).symm
  change ∫ y : _ × _, h a y.1 * conj (h a (siteFold k t y.2))
      ∂((sitePositiveHaar k t).prod (siteNegativeHaar k t)) = _
  rw [integral_prod_mul (fun p => h a p) (fun n => conj (h a (siteFold k t n))), integral_conj, hfold,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem finiteSiteActionPart_continuous (k : Fin 3 → Nat) (t : Nat) (s : FiniteSiteLinkSide) :
    Continuous (fun u : FiniteRawLink k t → SU2 => finiteSiteActionPart k t u s) := by
  unfold finiteSiteActionPart
  refine continuous_finsetSum _ (fun x _ =>
    continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun e _ => ?_)))
  by_cases h : finiteDirectionRank d < finiteDirectionRank e
  · simp only [dite_eq_left h]
    by_cases hs : finiteSitePlaquetteSide k t x e = s
    · simp only [ite_eq_left hs]
      exact finitePlaquetteDefect_continuous k t x d e _
    · simp only [ite_eq_right hs]
      exact continuous_const
  · simp only [dite_eq_right h]
    exact continuous_const

/-- Half of the Boltzmann weight: the positive part and half of the fixed-slice part. -/
def siteHalfWeight (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (u : FiniteRawLink k t → SU2) : ℝ :=
  Real.exp (-β * (finiteSiteActionPart k t u .fixed / 2 + finiteSiteActionPart k t u .positive))

theorem siteHalfWeight_continuous (k : Fin 3 → Nat) (t : Nat) (β : ℝ) :
    Continuous (siteHalfWeight k t β) :=
  Real.continuous_exp.comp (continuous_const.mul
    (((finiteSiteActionPart_continuous k t .fixed).div_const 2).add
      (finiteSiteActionPart_continuous k t .positive)))

/-- The Wilson weight factors as a half weight times its reflection. -/
theorem siteHalfWeight_factor (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (u : FiniteRawLink k t → SU2) :
    Real.exp (-β * finiteWilsonAction k t u) =
      siteHalfWeight k t β (siteTheta k t u) * siteHalfWeight k t β u := by
  have h0 : finiteSiteActionPart k t (siteTheta k t u) .fixed = finiteSiteActionPart k t u .fixed :=
    finiteSiteActionPart_reflect k t u .fixed
  unfold siteHalfWeight
  rw [← Real.exp_add, finiteWilsonAction_site_split, h0]
  congr 1
  ring

/-- **Site-reflection positivity** of the finite periodic SU(2) Wilson measure, for bounded
measurable observables of the closed positive half and every real coupling. -/
theorem finiteWilsonMeasure_site_reflection_positive (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (F : (FiniteRawLink k t → SU2) → ℂ) (hm : Measurable F) (C : ℝ) (hC : ∀ u, ‖F u‖ ≤ C)
    (hF : SitePositiveObservable k t F) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∫ u, conj (F (siteTheta k t u)) * F u ∂finiteWilsonMeasure k t β = (r : ℂ) := by
  let H : (FiniteRawLink k t → SU2) → ℂ := fun u => F u * (siteHalfWeight k t β u : ℂ)
  obtain ⟨B, hB⟩ := (isCompact_range (siteHalfWeight_continuous k t β)).isBounded.exists_norm_le
  have hB' : ∀ u, ‖siteHalfWeight k t β u‖ ≤ B := fun u => hB _ ⟨u, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hHm : Measurable H :=
    hm.mul (Complex.measurable_ofReal.comp (siteHalfWeight_continuous k t β).measurable)
  have hHb : ∀ u, ‖H u‖ ≤ C * B := by
    intro u
    change ‖F u * (siteHalfWeight k t β u : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hC u) (hB' u) (norm_nonneg _) hC0
  have hHs : SitePositiveObservable k t H := by
    intro u v huv
    have h1 := finiteSiteActionPart_supported k t u v .positive huv
    have h2 := finiteSiteActionPart_supported k t u v .fixed
      (fun l hl => huv l (Or.inr (hl.elim id id)))
    change F u * (siteHalfWeight k t β u : ℂ) = F v * (siteHalfWeight k t β v : ℂ)
    rw [hF u v huv]
    unfold siteHalfWeight
    rw [h1, h2]
  have hsq := haar_site_reflection_square k t H hHm (C * B) hHb hHs
  have hint : ∫ u, conj (F (siteTheta k t u)) * F u ∂finiteWilsonMeasure k t β =
      ((finiteWilsonZ k t β)⁻¹.toReal : ℂ) *
        ∫ u, conj (H (siteTheta k t u)) * H u ∂finiteProductHaar k t := by
    unfold finiteWilsonMeasure
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
      (finiteWilsonWeight_measurable k t β)
      (Filter.Eventually.of_forall (finiteWilsonWeight_lt_top k t β)), Complex.real_smul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    change (finiteWilsonWeight k t β u).toReal • (conj (F (siteTheta k t u)) * F u) =
      conj (F (siteTheta k t u) * (siteHalfWeight k t β (siteTheta k t u) : ℂ)) *
        (F u * (siteHalfWeight k t β u : ℂ))
    unfold finiteWilsonWeight
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, siteHalfWeight_factor, Complex.real_smul,
      map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hint, hsq]
  exact ⟨_, mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun a => sq_nonneg _)),
    (Complex.ofReal_mul _ _).symm⟩

/-- Actual finite-period SU(2) site-reflection specialization of continuum ledger C03. -/
def finiteSU2C03Site : Prop :=
  ∀ (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (F : (FiniteRawLink k t → SU2) → ℂ), Measurable F →
    (∃ C : ℝ, ∀ u, ‖F u‖ ≤ C) → SitePositiveObservable k t F →
      ∃ r : ℝ, 0 ≤ r ∧
        ∫ u, conj (F (siteTheta k t u)) * F u ∂finiteWilsonMeasure k t β = (r : ℂ)
theorem finiteSU2C03Site_verified : finiteSU2C03Site :=
  fun k t β F hm ⟨C, hC⟩ hF => finiteWilsonMeasure_site_reflection_positive k t β F hm C hC hF
#print axioms siteFold_haar_preserving
#print axioms haar_site_reflection_square
#print axioms siteHalfWeight_factor
#print axioms finiteWilsonMeasure_site_reflection_positive
#print axioms finiteSU2C03Site_verified
end
end AxiomWilsonStationaryCandidate

/-! FIN-C03.link.invariance: Wilson-measure invariance for every orientation-reversing time
involution, including the link reflection. Invariance only, not link-reflection positivity. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open scoped ENNReal ComplexConjugate
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩
local instance : Measure.IsMulLeftInvariant su2NormalizedHaar := by
  unfold su2NormalizedHaar
  infer_instance
local instance : Measure.IsMulRightInvariant su2NormalizedHaar := su2NormalizedHaar_right_invariant

theorem finiteReflection_haar_preserving (k : Fin 3 → Nat) (t : Nat)
    (r : FiniteTime t → FiniteTime t) (hr : Function.Involutive r)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x) :
    MeasurePreserving (finiteReflectConfiguration k t r)
      (finiteProductHaar k t) (finiteProductHaar k t) := by
  let e : FiniteRawLink k t ≃ FiniteRawLink k t :=
    Function.Involutive.toPerm _ (finiteReflectRawLink_involutive k t r hr hrev)
  have hp := MeasurePreserving.symm _ (measurePreserving_piCongrLeft
    (α := fun _ : FiniteRawLink k t => SU2) (fun _ => su2NormalizedHaar) e)
  exact (finiteTemporalInversion_haar_preserving k t).comp hp

theorem finiteWilsonMeasure_reflection_preserving (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (r : FiniteTime t → FiniteTime t) (hr : Function.Involutive r)
    (hrev : ∀ x, finiteTimeNext t (r (finiteTimeNext t x)) = r x) :
    MeasurePreserving (finiteReflectConfiguration k t r)
      (finiteWilsonMeasure k t β) (finiteWilsonMeasure k t β) := by
  have hp := finiteReflection_haar_preserving k t r hr hrev
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs]
  simp only [finiteWilsonMeasure, smul_apply, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs]
  congr 1
  simpa only [finiteWilsonWeight_reflect k t β r hr hrev] using
    hp.setLIntegral_comp_preimage hs (finiteWilsonWeight_measurable k t β)

theorem finiteLinkWilsonMeasure_reflection_preserving (k : Fin 3 → Nat) (t : Nat) (β : ℝ) :
    MeasurePreserving (finiteReflectConfiguration k t (finiteTimeReflectLink t))
      (finiteWilsonMeasure k t β) (finiteWilsonMeasure k t β) :=
  finiteWilsonMeasure_reflection_preserving k t β _ (finiteTimeReflectLink_involutive t)
    (finiteTimeReflectLink_reverse_next t)

/-! FIN-C04.TM01 One-step transfer kernel on a single time slice, tied to the actual action. -/

/-- Temporal links leaving one time slice. -/
abbrev TemporalSlice (k : Fin 3 → Nat) := SpatialSite k → SU2

/-- Normalized plaquette defect of a group element. -/
def su2Defect (U : SU2) : ℝ := 1 - (Matrix.trace (U : Mat2)).re / 2

theorem su2Defect_continuous : Continuous su2Defect :=
  continuous_const.sub ((Complex.continuous_re.comp continuous_subtypeVal.matrix_trace).div_const 2)
theorem su2Defect_inv (U : SU2) : su2Defect U⁻¹ = su2Defect U := by
  unfold su2Defect
  rw [finiteSU2_trace_re_inv]
theorem su2Defect_conj (G U : SU2) : su2Defect (G * U * G⁻¹) = su2Defect U := by
  unfold su2Defect
  rw [finiteSU2_trace_conj]

theorem su2Defect_word_continuous {X : Type*} [TopologicalSpace X] {f g h l : X → SU2}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hl : Continuous l) :
    Continuous (fun x => su2Defect (f x * g x * (h x)⁻¹ * (l x)⁻¹)) :=
  su2Defect_continuous.comp (((hf.mul hg).mul hh.inv).mul hl.inv)
/-- Reversing a temporal plaquette exchanges its two spatial links. -/
theorem su2Defect_step_symm (x y v w : SU2) :
    su2Defect (x * w⁻¹ * y⁻¹ * (v⁻¹)⁻¹) = su2Defect (y * w * x⁻¹ * v⁻¹) := by
  have h : v * (x * w⁻¹ * y⁻¹ * (v⁻¹)⁻¹)⁻¹ * v⁻¹ = y * w * x⁻¹ * v⁻¹ := by group
  rw [← h, su2Defect_conj, su2Defect_inv]
theorem su2Defect_word_gauge (g p q r a b c d : SU2) :
    su2Defect (g * a * p⁻¹ * (p * b * r⁻¹) * (q * c * r⁻¹)⁻¹ * (g * d * q⁻¹)⁻¹) =
      su2Defect (a * b * c⁻¹ * d⁻¹) := by
  have h : g * a * p⁻¹ * (p * b * r⁻¹) * (q * c * r⁻¹)⁻¹ * (g * d * q⁻¹)⁻¹ =
      g * (a * b * c⁻¹ * d⁻¹) * g⁻¹ := by group
  rw [h, su2Defect_conj]

/-- Spatial plaquette action inside one slice. -/
def sliceAction (k : Fin 3 → Nat) (a : Omega k) : ℝ :=
  ∑ z : SpatialSite k, ∑ i : Fin 3, ∑ j : Fin 3,
    if i.val < j.val then
      su2Defect (a (z, i) * a (spatialNext k z i, j) * (a (spatialNext k z j, i))⁻¹ * (a (z, j))⁻¹)
    else 0

/-- Temporal plaquette action between consecutive slices `a`, `b` joined by temporal links `V`. -/
def stepAction (k : Fin 3 → Nat) (a : Omega k) (V : TemporalSlice k) (b : Omega k) : ℝ :=
  ∑ z : SpatialSite k, ∑ i : Fin 3,
    su2Defect (a (z, i) * V (spatialNext k z i) * (b (z, i))⁻¹ * (V z)⁻¹)

def sliceAt (k : Fin 3 → Nat) (t : Nat) (u : FiniteRawLink k t → SU2) (j : FiniteTime t) : Omega k :=
  fun l => u ((j, l.1), .inl l.2)
def temporalAt (k : Fin 3 → Nat) (t : Nat) (u : FiniteRawLink k t → SU2) (j : FiniteTime t) :
    TemporalSlice k := fun z => u ((j, z), .inr ())

theorem finitePlaquetteDefect_word (k : Fin 3 → Nat) (t : Nat) (u : FiniteRawLink k t → SU2)
    (x : FiniteOrigin k t) (d e : FiniteDirection) (h : d ≠ e) :
    finitePlaquetteDefect k t u x d e h = su2Defect (u (x, d) * u (finiteNext k t x d, e) *
      (u (finiteNext k t x e, d))⁻¹ * (u (x, e))⁻¹) := by
  have hh : finitePlaquetteHolonomy k t u x d e h = u (x, d) * u (finiteNext k t x d, e) *
      (u (finiteNext k t x e, d))⁻¹ * (u (x, e))⁻¹ := by
    simp only [finitePlaquetteHolonomy, finitePlaquette, List.foldl,
      one_mul, ite_true, Bool.false_eq_true, ite_false]
  unfold finitePlaquetteDefect su2Defect
  rw [hh]

/-- Sum over increasing direction pairs: spatial pairs, then each spatial direction with time. -/
theorem direction_pair_sum (D : FiniteDirection → FiniteDirection → ℝ) :
    (∑ d : FiniteDirection, ∑ e : FiniteDirection,
      if finiteDirectionRank d < finiteDirectionRank e then D d e else 0) =
    (∑ i : Fin 3, ∑ j : Fin 3, if i.val < j.val then D (.inl i) (.inl j) else 0) +
      ∑ i : Fin 3, D (.inl i) (.inr ()) := by
  have h1 : ∀ i j : Fin 3, (finiteDirectionRank (.inl i) < finiteDirectionRank (.inl j)) =
      (i.val < j.val) := fun _ _ => rfl
  have h2 : ∀ i : Fin 3, finiteDirectionRank (.inl i) < finiteDirectionRank (.inr ()) :=
    fun i => i.isLt
  have h3 : ∀ i : Fin 3, ¬ finiteDirectionRank (.inr ()) < finiteDirectionRank (.inl i) :=
    fun i => Nat.not_lt.mpr (Nat.le_of_lt i.isLt)
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, h1, h2, h3, ite_true, ite_false, lt_irrefl, Finset.sum_const_zero,
    add_zero, Finset.sum_add_distrib]

/-- Defect word of the plaquette at `x` in directions `d`, `e`. -/
def plaquetteWordDefect (k : Fin 3 → Nat) (t : Nat) (u : FiniteRawLink k t → SU2)
    (x : FiniteOrigin k t) (d e : FiniteDirection) : ℝ :=
  su2Defect (u (x, d) * u (finiteNext k t x d, e) * (u (finiteNext k t x e, d))⁻¹ * (u (x, e))⁻¹)

theorem finiteWilsonAction_word (k : Fin 3 → Nat) (t : Nat) (u : FiniteRawLink k t → SU2) :
    finiteWilsonAction k t u = ∑ x : FiniteOrigin k t, ∑ d : FiniteDirection, ∑ e : FiniteDirection,
      if finiteDirectionRank d < finiteDirectionRank e then plaquetteWordDefect k t u x d e else 0 := by
  unfold finiteWilsonAction
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ =>
    Finset.sum_congr rfl (fun e _ => ?_)))
  by_cases h : finiteDirectionRank d < finiteDirectionRank e
  · rw [dite_eq_left h, ite_eq_left h]
    exact finitePlaquetteDefect_word k t u x d e _
  · rw [dite_eq_right h, ite_eq_right h]

/-- The actual finite Wilson action is the sum over time steps of slice and step actions. -/
theorem finiteWilsonAction_time_slices (k : Fin 3 → Nat) (t : Nat) (u : FiniteRawLink k t → SU2) :
    finiteWilsonAction k t u = ∑ j : FiniteTime t, (sliceAction k (sliceAt k t u j) +
      stepAction k (sliceAt k t u j) (temporalAt k t u j) (sliceAt k t u (finiteTimeNext t j))) := by
  rw [finiteWilsonAction_word, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hx : ∀ z : SpatialSite k, (∑ d : FiniteDirection, ∑ e : FiniteDirection,
      if finiteDirectionRank d < finiteDirectionRank e then
        plaquetteWordDefect k t u (j, z) d e else 0) = _ :=
    fun z => direction_pair_sum (plaquetteWordDefect k t u (j, z))
  simp only [hx, Finset.sum_add_distrib]
  rfl

theorem sliceAction_continuous (k : Fin 3 → Nat) : Continuous (sliceAction k) := by
  unfold sliceAction
  refine continuous_finsetSum _ (fun z _ => continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => ?_)))
  by_cases h : i.val < j.val
  · simp only [ite_eq_left h]
    exact su2Defect_word_continuous (continuous_apply (z, i)) (continuous_apply (spatialNext k z i, j))
      (continuous_apply (spatialNext k z j, i)) (continuous_apply (z, j))
  · simp only [ite_eq_right h]
    exact continuous_const
theorem stepAction_continuous (k : Fin 3 → Nat) :
    Continuous (fun q : (Omega k × Omega k) × TemporalSlice k => stepAction k q.1.1 q.2 q.1.2) := by
  unfold stepAction
  refine continuous_finsetSum _ (fun z _ => continuous_finsetSum _ (fun i _ => ?_))
  exact su2Defect_word_continuous
    ((continuous_apply (z, i)).comp (continuous_fst.comp continuous_fst))
    ((continuous_apply (spatialNext k z i)).comp continuous_snd)
    ((continuous_apply (z, i)).comp (continuous_snd.comp continuous_fst))
    ((continuous_apply z).comp continuous_snd)

theorem sliceAction_bounds (k : Fin 3 → Nat) (a : Omega k) :
    0 ≤ sliceAction k a ∧ sliceAction k a ≤
      ∑ _z : SpatialSite k, ∑ _i : Fin 3, ∑ _j : Fin 3, (2 : ℝ) := by
  unfold sliceAction
  constructor
  · refine Finset.sum_nonneg (fun z _ => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_)))
    split_ifs
    · exact (su2_trace_defect_bounded _).1
    · exact le_rfl
  · refine Finset.sum_le_sum (fun z _ => Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_)))
    split_ifs
    · exact (su2_trace_defect_bounded _).2
    · norm_num
theorem stepAction_bounds (k : Fin 3 → Nat) (a : Omega k) (V : TemporalSlice k) (b : Omega k) :
    0 ≤ stepAction k a V b ∧ stepAction k a V b ≤ ∑ _z : SpatialSite k, ∑ _i : Fin 3, (2 : ℝ) := by
  unfold stepAction
  exact ⟨Finset.sum_nonneg (fun z _ => Finset.sum_nonneg (fun i _ => (su2_trace_defect_bounded _).1)),
    Finset.sum_le_sum (fun z _ => Finset.sum_le_sum (fun i _ => (su2_trace_defect_bounded _).2))⟩

abbrev sliceHaar (k : Fin 3 → Nat) : Measure (Omega k) := Measure.pi (fun _ => su2NormalizedHaar)
abbrev temporalHaar (k : Fin 3 → Nat) : Measure (TemporalSlice k) :=
  Measure.pi (fun _ => su2NormalizedHaar)

/-- One-step Boltzmann weight, splitting each slice action symmetrically between its two steps. -/
def stepWeight (k : Fin 3 → Nat) (β : ℝ) (a : Omega k) (V : TemporalSlice k) (b : Omega k) : ℝ :=
  Real.exp (-β * (sliceAction k a / 2 + stepAction k a V b + sliceAction k b / 2))

/-- The one-step transfer kernel: temporal links integrated against normalized Haar measure. -/
def transferKernel (k : Fin 3 → Nat) (β : ℝ) (a b : Omega k) : ℝ :=
  ∫ V, stepWeight k β a V b ∂temporalHaar k

theorem stepWeight_continuous (k : Fin 3 → Nat) (β : ℝ) :
    Continuous (fun q : (Omega k × Omega k) × TemporalSlice k => stepWeight k β q.1.1 q.2 q.1.2) :=
  Real.continuous_exp.comp (continuous_const.mul
    ((((sliceAction_continuous k).comp (continuous_fst.comp continuous_fst)).div_const 2 |>.add
      (stepAction_continuous k)).add
      (((sliceAction_continuous k).comp (continuous_snd.comp continuous_fst)).div_const 2)))
theorem stepWeight_section_continuous (k : Fin 3 → Nat) (β : ℝ) (a b : Omega k) :
    Continuous (fun V => stepWeight k β a V b) :=
  (stepWeight_continuous k β).comp (f := fun V : TemporalSlice k => ((a, b), V))
    ((continuous_const (y := (a, b))).prodMk continuous_id)

/-- Strictly positive lower bound for the one-step weight. It decays with the spatial volume. -/
def transferFloor (k : Fin 3 → Nat) (β : ℝ) : ℝ :=
  Real.exp (-β * ((∑ _z : SpatialSite k, ∑ _i : Fin 3, ∑ _j : Fin 3, (2 : ℝ)) +
    ∑ _z : SpatialSite k, ∑ _i : Fin 3, (2 : ℝ)))
theorem transferFloor_pos (k : Fin 3 → Nat) (β : ℝ) : 0 < transferFloor k β := Real.exp_pos _

theorem stepWeight_bounds (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (a : Omega k)
    (V : TemporalSlice k) (b : Omega k) :
    transferFloor k β ≤ stepWeight k β a V b ∧ stepWeight k β a V b ≤ 1 := by
  have ha := sliceAction_bounds k a
  have hb := sliceAction_bounds k b
  have hs := stepAction_bounds k a V b
  constructor
  · unfold transferFloor stepWeight
    generalize (∑ _z : SpatialSite k, ∑ _i : Fin 3, ∑ _j : Fin 3, (2 : ℝ)) = P at *
    generalize (∑ _z : SpatialSite k, ∑ _i : Fin 3, (2 : ℝ)) = T at *
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hβ)
    linarith [ha.2, hb.2, hs.2]
  · apply Real.exp_le_one_iff.mpr
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ)
    linarith [ha.1, hb.1, hs.1]

theorem stepWeight_integrable (k : Fin 3 → Nat) (β : ℝ) (a b : Omega k) :
    Integrable (fun V => stepWeight k β a V b) (temporalHaar k) := by
  obtain ⟨B, hB⟩ := (isCompact_range (stepWeight_section_continuous k β a b)).isBounded.exists_norm_le
  exact Integrable.of_bound (stepWeight_section_continuous k β a b).measurable.aestronglyMeasurable B
    (Filter.Eventually.of_forall (fun V => hB _ ⟨V, rfl⟩))

/-- Uniform two-sided bounds at fixed spatial volume. -/
theorem transferKernel_bounds (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (a b : Omega k) :
    transferFloor k β ≤ transferKernel k β a b ∧ transferKernel k β a b ≤ 1 := by
  constructor
  · calc transferFloor k β = ∫ _V, transferFloor k β ∂temporalHaar k := by simp
      _ ≤ _ := integral_mono (integrable_const _) (stepWeight_integrable k β a b)
        (fun V => (stepWeight_bounds k β hβ a V b).1)
  · calc transferKernel k β a b ≤ ∫ _V, (1 : ℝ) ∂temporalHaar k :=
        integral_mono (stepWeight_integrable k β a b) (integrable_const _)
          (fun V => (stepWeight_bounds k β hβ a V b).2)
      _ = 1 := by simp

theorem stepAction_symm (k : Fin 3 → Nat) (a : Omega k) (V : TemporalSlice k) (b : Omega k) :
    stepAction k a V⁻¹ b = stepAction k b V a := by
  unfold stepAction
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
  exact su2Defect_step_symm (a (z, i)) (b (z, i)) (V z) (V (spatialNext k z i))

/-- The one-step kernel is symmetric. -/
theorem transferKernel_symm (k : Fin 3 → Nat) (β : ℝ) (a b : Omega k) :
    transferKernel k β a b = transferKernel k β b a := by
  have hp : MeasurePreserving (fun V : TemporalSlice k => V⁻¹) (temporalHaar k) (temporalHaar k) :=
    measurePreserving_pi (fun _ => su2NormalizedHaar) (fun _ => su2NormalizedHaar)
      (fun _ => su2NormalizedHaar_inv_preserving)
  unfold transferKernel
  nth_rewrite 1 [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable
    (stepWeight_section_continuous k β a b).measurable.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun V => ?_))
  change stepWeight k β a V⁻¹ b = stepWeight k β b V a
  unfold stepWeight
  rw [stepAction_symm]
  generalize sliceAction k a = x
  generalize sliceAction k b = y
  generalize stepAction k b V a = z
  exact congrArg Real.exp (by ring)

/-- Gauge transformation of one time slice. -/
def sliceGauge (k : Fin 3 → Nat) (g : TemporalSlice k) (a : Omega k) : Omega k :=
  fun l => g l.1 * a l * (g (spatialNext k l.1 l.2))⁻¹

theorem sliceAction_gauge (k : Fin 3 → Nat) (g : TemporalSlice k) (a : Omega k) :
    sliceAction k (sliceGauge k g a) = sliceAction k a := by
  unfold sliceAction
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => ?_)))
  by_cases h : i.val < j.val
  · have hij : i ≠ j := fun he => (Nat.ne_of_lt h) (congrArg Fin.val he)
    simp only [ite_eq_left h]
    simp only [sliceGauge, spatialNext_commute k z i j hij]
    exact su2Defect_word_gauge (g z) (g (spatialNext k z i)) (g (spatialNext k z j))
      (g (spatialNext k (spatialNext k z j) i)) _ _ _ _
  · simp only [ite_eq_right h]

/-- The kernel is separately gauge invariant in each slice, so it acts through gauge-invariant
states. -/
theorem transferKernel_gauge (k : Fin 3 → Nat) (β : ℝ) (g h : TemporalSlice k) (a b : Omega k) :
    transferKernel k β (sliceGauge k g a) (sliceGauge k h b) = transferKernel k β a b := by
  have hp : MeasurePreserving (fun V : TemporalSlice k => fun z => g z * V z * (h z)⁻¹)
      (temporalHaar k) (temporalHaar k) :=
    measurePreserving_pi (fun _ => su2NormalizedHaar) (fun _ => su2NormalizedHaar)
      (f := fun z v => g z * v * (h z)⁻¹)
      (fun z => (measurePreserving_mul_right su2NormalizedHaar (h z)⁻¹).comp
        (measurePreserving_mul_left su2NormalizedHaar (g z)))
  unfold transferKernel
  nth_rewrite 1 [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable
    (stepWeight_section_continuous k β _ _).measurable.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun V => ?_))
  have hs : stepAction k (sliceGauge k g a) (fun z => g z * V z * (h z)⁻¹) (sliceGauge k h b) =
      stepAction k a V b := by
    unfold stepAction
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
    exact su2Defect_word_gauge (g z) (g (spatialNext k z i)) (h z)
      (h (spatialNext k z i)) (a (z, i)) (V (spatialNext k z i)) (b (z, i)) (V z)
  change stepWeight k β _ _ _ = stepWeight k β a V b
  unfold stepWeight
  rw [hs, sliceAction_gauge, sliceAction_gauge]

theorem transferKernel_measurable (k : Fin 3 → Nat) (β : ℝ) :
    Measurable (fun q : Omega k × Omega k => transferKernel k β q.1 q.2) :=
  (StronglyMeasurable.integral_prod_right' (ν := temporalHaar k)
    (stepWeight_continuous k β).measurable.stronglyMeasurable).measurable

/-! FIN-C04.TM02 The finite partition function is the cyclic trace of the kernel. -/
def assembleField (k : Fin 3 → Nat) (t : Nat)
    (q : (FiniteTime t → Omega k) × (FiniteTime t → TemporalSlice k)) : FiniteRawLink k t → SU2 :=
  fun l => match l.2 with
    | .inl i => q.1 l.1.1 (l.1.2, i)
    | .inr _ => q.2 l.1.1 l.1.2

theorem assembleField_measurable (k : Fin 3 → Nat) (t : Nat) : Measurable (assembleField k t) := by
  refine Measurable.of_eval (fun l => ?_)
  rcases l with ⟨⟨j, z⟩, i | v⟩
  · exact (measurable_pi_apply (z, i)).comp ((measurable_pi_apply j).comp measurable_fst)
  · exact (measurable_pi_apply z).comp ((measurable_pi_apply j).comp measurable_snd)

theorem assembleField_haar_preserving (k : Fin 3 → Nat) (t : Nat) :
    MeasurePreserving (assembleField k t)
      ((Measure.pi (fun _ : FiniteTime t => sliceHaar k)).prod
        (Measure.pi (fun _ : FiniteTime t => temporalHaar k))) (finiteProductHaar k t) := by
  refine ⟨assembleField_measurable k t, ?_⟩
  unfold finiteProductHaar
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (assembleField_measurable k t) (MeasurableSet.univ_pi hs)]
  have hp : assembleField k t ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun j => Set.univ.pi (fun l : SpatialLink k => s ((j, l.1), .inl l.2)))) ×ˢ
      (Set.univ.pi (fun j => Set.univ.pi (fun z : SpatialSite k => s ((j, z), .inr ())))) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · exact fun h => ⟨fun j l => h ((j, l.1), .inl l.2), fun j z => h ((j, z), .inr ())⟩
    · rintro ⟨h1, h2⟩ ⟨⟨j, z⟩, i | v⟩
      · exact h1 j (z, i)
      · exact h2 j z
  rw [hp, Measure.prod_prod]
  simp only [Measure.pi_pi]
  rw [← Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun z _ => ?_)
  rw [Fintype.prod_sum_type, Fintype.prod_unique (fun v : Unit => _)]

theorem finiteTimeNext_bijective (t : Nat) : Function.Bijective (finiteTimeNext t) := by
  refine Finite.injective_iff_bijective.mp (fun x y h => ?_)
  apply (finiteTimeReflectSite_involutive t).injective
  rw [← finiteTimeReflectSite_reverse_next t x, ← finiteTimeReflectSite_reverse_next t y, h]

theorem wilsonWeight_step_product (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (q : (FiniteTime t → Omega k) × (FiniteTime t → TemporalSlice k)) :
    Real.exp (-β * finiteWilsonAction k t (assembleField k t q)) =
      ∏ j, stepWeight k β (q.1 j) (q.2 j) (q.1 (finiteTimeNext t j)) := by
  have hn : ∑ j, sliceAction k (q.1 (finiteTimeNext t j)) = ∑ j, sliceAction k (q.1 j) :=
    (finiteTimeNext_bijective t).sum_comp (fun j => sliceAction k (q.1 j))
  unfold stepWeight
  rw [← Real.exp_sum, ← Finset.mul_sum, finiteWilsonAction_time_slices]
  congr 2
  change ∑ j, (sliceAction k (q.1 j) + stepAction k (q.1 j) (q.2 j) (q.1 (finiteTimeNext t j))) = _
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, hn]
  ring

/-- **Transfer-matrix formula**: the actual partition function is the cyclic product integral of
the one-step kernel over one configuration per time slice. -/
theorem finiteWilsonZ_eq_transfer_trace (k : Fin 3 → Nat) (t : Nat) (β : ℝ) :
    (finiteWilsonZ k t β).toReal =
      ∫ A : FiniteTime t → Omega k, ∏ j, transferKernel k β (A j) (A (finiteTimeNext t j))
        ∂Measure.pi (fun _ : FiniteTime t => sliceHaar k) := by
  have hc : Continuous (fun u : FiniteRawLink k t → SU2 => Real.exp (-β * finiteWilsonAction k t u)) :=
    Real.continuous_exp.comp (continuous_const.mul (finiteWilsonAction_continuous k t))
  have h1 : (finiteWilsonZ k t β).toReal =
      ∫ u, Real.exp (-β * finiteWilsonAction k t u) ∂finiteProductHaar k t := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun u => (Real.exp_pos _).le))
      hc.measurable.aestronglyMeasurable]
    rfl
  have hp := assembleField_haar_preserving k t
  obtain ⟨B, hB⟩ := (isCompact_range hc).isBounded.exists_norm_le
  rw [h1, ← hp.map_eq, integral_map hp.measurable.aemeasurable hc.measurable.aestronglyMeasurable,
    integral_prod (fun q => Real.exp (-β * finiteWilsonAction k t (assembleField k t q)))
      (Integrable.of_bound (hc.measurable.comp hp.measurable).aestronglyMeasurable B
        (Filter.Eventually.of_forall (fun q => hB _ ⟨_, rfl⟩)))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun A => ?_))
  change ∫ W, Real.exp (-β * finiteWilsonAction k t (assembleField k t (A, W))) ∂_ = _
  simp only [wilsonWeight_step_product]
  exact integral_fintype_prod_eq_prod
    (fun j (V : TemporalSlice k) => stepWeight k β (A j) V (A (finiteTimeNext t j)))
end
end AxiomWilsonStationaryCandidate

/-! Generic bounded symmetric integral operators on complex L² of a probability space. -/
namespace AxiomWilsonStationaryCandidate.SymmetricKernelOperator
open MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem integral_norm_le_norm (f : Lp ℂ 2 μ) : ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ := by
  have h := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (f := fun x => f x) (μ := μ) (by norm_num)
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) h

theorem kernel_joint_integrable (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hb : ∀ x y, |K x y| ≤ 1) (g f : Lp ℂ 2 μ) :
    Integrable (fun q : X × X => (K q.1 q.2 : ℂ) * (conj (g q.1) * f q.2)) (μ.prod μ) := by
  have hg : Integrable (fun x => conj (g x)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp ((Lp.memLp g).integrable (by norm_num))
  have hf : Integrable (fun x => f x) μ := (Lp.memLp f).integrable (by norm_num)
  refine (hg.mul_prod hf).bdd_mul (c := 1) (Complex.measurable_ofReal.comp hK).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun q => ?_))
  change ‖(K q.1 q.2 : ℂ)‖ ≤ 1
  rw [Complex.norm_real]
  exact hb _ _

theorem kernel_section_integrable (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hb : ∀ x y, |K x y| ≤ 1) (f : Lp ℂ 2 μ) (x : X) :
    Integrable (fun y => (K x y : ℂ) * f y) μ := by
  refine ((Lp.memLp f).integrable (by norm_num)).bdd_mul (c := 1)
    (Complex.measurable_ofReal.comp (hK.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => ?_))
  change ‖(K x y : ℂ)‖ ≤ 1
  rw [Complex.norm_real]
  exact hb _ _

def apply (K : X → X → ℝ) (f : Lp ℂ 2 μ) (x : X) : ℂ := ∫ y, (K x y : ℂ) * f y ∂μ

theorem norm_apply_le (K : X → X → ℝ) (hb : ∀ x y, |K x y| ≤ 1) (f : Lp ℂ 2 μ) (x : X) :
    ‖apply μ K f x‖ ≤ ‖f‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (integral_norm_le_norm μ f))
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun y => norm_nonneg _))
    ((Lp.memLp f).integrable (by norm_num)).norm (Filter.Eventually.of_forall (fun y => ?_))
  change ‖(K x y : ℂ) * f y‖ ≤ ‖f y‖
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x y)

theorem apply_memLp (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hb : ∀ x y, |K x y| ≤ 1) (f : Lp ℂ 2 μ) : MemLp (apply μ K f) 2 μ := by
  refine MemLp.of_bound ?_ ‖f‖ (Filter.Eventually.of_forall (norm_apply_le μ K hb f))
  exact AEStronglyMeasurable.integral_prod_right' (f := fun q : X × X => (K q.1 q.2 : ℂ) * f q.2)
    ((Complex.measurable_ofReal.comp hK).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd)

/-- The bounded operator with kernel `K` on `L²(μ; ℂ)`. -/
def operator (K : X → X → ℝ) (hK : Measurable (Function.uncurry K)) (hb : ∀ x y, |K x y| ≤ 1) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (apply_memLp μ K hK hb f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun x => ?_))
        change apply μ K (f + g) x = apply μ K f x + apply μ K g x
        unfold apply
        rw [← integral_add (kernel_section_integrable μ K hK hb f x)
          (kernel_section_integrable μ K hK hb g x)]
        refine integral_congr_ae ((Lp.coeFn_add f g).mono (fun y hy => ?_))
        simp only [hy, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun x => ?_))
        change apply μ K (c • f) x = c * apply μ K f x
        unfold apply
        rw [← integral_const_mul]
        refine integral_congr_ae ((Lp.coeFn_smul c f).mono (fun y hy => ?_))
        simp only [hy, Pi.smul_apply, smul_eq_mul]
        ring }
    1 (fun f => by
      change ‖(apply_memLp μ K hK hb f).toLp _‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg f) ?_
      refine (eLpNorm_le_of_ae_bound (apply_memLp μ K hK hb f).aestronglyMeasurable
        (Filter.Eventually.of_forall (norm_apply_le μ K hb f))).trans ?_
      simp)

theorem operator_coe (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hb : ∀ x y, |K x y| ≤ 1) (f : Lp ℂ 2 μ) :
    operator μ K hK hb f =ᵐ[μ] fun x => ∫ y, (K x y : ℂ) * f y ∂μ :=
  (apply_memLp μ K hK hb f).coeFn_toLp

theorem operator_norm_le (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hb : ∀ x y, |K x y| ≤ 1) : ‖operator μ K hK hb‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The quadratic form is the double kernel integral. -/
theorem inner_operator (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hb : ∀ x y, |K x y| ≤ 1) (g f : Lp ℂ 2 μ) :
    ⟪g, operator μ K hK hb f⟫_ℂ = ∫ x, ∫ y, (K x y : ℂ) * (conj (g x) * f y) ∂μ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ((operator_coe μ K hK hb f).mono (fun x hx => ?_))
  simp only [hx, RCLike.inner_apply]
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  simp only
  ring

theorem operator_selfAdjoint (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hb : ∀ x y, |K x y| ≤ 1) (hs : ∀ x y, K x y = K y x) :
    IsSelfAdjoint (operator μ K hK hb) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪operator μ K hK hb f, g⟫_ℂ = ⟪f, operator μ K hK hb g⟫_ℂ
  rw [← inner_conj_symm, inner_operator, inner_operator, ← integral_conj]
  rw [integral_integral_swap (kernel_joint_integrable μ K hK hb f g)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, hs x y]
  ring
end
end AxiomWilsonStationaryCandidate.SymmetricKernelOperator

/-! FIN-C04.TM03 The actual one-step transfer operator on one time slice. Self-adjointness and
norm bound only: positivity, a ground state and a spectral gap are not asserted. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open scoped ENNReal ComplexConjugate InnerProductSpace
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩

theorem transferKernel_abs_le_one (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (a b : Omega k) :
    |transferKernel k β a b| ≤ 1 := by
  have h := transferKernel_bounds k β hβ a b
  rw [abs_of_nonneg ((transferFloor_pos k β).le.trans h.1)]
  exact h.2

/-- The one-step transfer operator of the finite SU(2) Wilson theory on `L²` of a time slice. -/
def transferOperator (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    Lp ℂ 2 (sliceHaar k) →L[ℂ] Lp ℂ 2 (sliceHaar k) :=
  SymmetricKernelOperator.operator (sliceHaar k) (transferKernel k β)
    (transferKernel_measurable k β) (transferKernel_abs_le_one k β hβ)
theorem transferOperator_selfAdjoint (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    IsSelfAdjoint (transferOperator k β hβ) :=
  SymmetricKernelOperator.operator_selfAdjoint _ _ _ _ (transferKernel_symm k β)
theorem transferOperator_norm_le_one (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    ‖transferOperator k β hβ‖ ≤ 1 :=
  SymmetricKernelOperator.operator_norm_le _ _ _ _
theorem transferOperator_apply (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (f : Lp ℂ 2 (sliceHaar k)) :
    transferOperator k β hβ f =ᵐ[sliceHaar k]
      fun a => ∫ b, (transferKernel k β a b : ℂ) * f b ∂sliceHaar k :=
  SymmetricKernelOperator.operator_coe _ _ _ _ f
#print axioms finiteLinkWilsonMeasure_reflection_preserving
#print axioms finiteWilsonAction_time_slices
#print axioms transferKernel_symm
#print axioms transferKernel_bounds
#print axioms transferKernel_gauge
#print axioms finiteWilsonZ_eq_transfer_trace
#print axioms transferOperator_selfAdjoint
#print axioms transferOperator_norm_le_one
end
end AxiomWilsonStationaryCandidate

namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open scoped ENNReal ComplexConjugate
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩
local instance : Measure.IsMulLeftInvariant su2NormalizedHaar := by
  unfold su2NormalizedHaar
  infer_instance
local instance : Measure.IsMulRightInvariant su2NormalizedHaar := su2NormalizedHaar_right_invariant

theorem transferStep_aestronglyMeasurable (k : Fin 3 → Nat) (β : ℝ) : ∀ (x : Omega k × Omega k), AEStronglyMeasurable (fun a => stepWeight k β x.1 a x.2) (temporalHaar k) := by
  simp [stepWeight_integrable, Integrable.aestronglyMeasurable]
#print axioms transferStep_aestronglyMeasurable

theorem transferStep_bound_integrable (k : Fin 3 → Nat) : Integrable (fun _ : TemporalSlice k => (1 : ℝ)) (temporalHaar k) := by
  simp
#print axioms transferStep_bound_integrable

end
end AxiomWilsonStationaryCandidate

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
open scoped ENNReal
noncomputable section
open scoped Classical
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
abbrev Config (k : Fin 3 → Nat) (t : Nat) := FiniteRawLink k t → SU2

/-- Actual finite normalized Wilson measure, not an all-time stationary measure. -/
def mu (k : Fin 3 → Nat) (t : Nat) (β : ℝ) : Measure (Config k t) :=
  finiteWilsonMeasure k t β

/-- The actual σ field generated by selected raw coordinates. -/
@[instance_reducible] def rawSigma (k : Fin 3 → Nat) (t : Nat) (E : Finset (FiniteRawLink k t)) :
    MeasurableSpace (Config k t) :=
  MeasurableSpace.comap (fun u : Config k t => fun l : {l // l ∈ E} => u l.1) inferInstance

/-- Actual selected raw coordinate measurability. Native retained-premise retrieval. -/
theorem rawRestrict_coordinate_measurable : ∀ (k : Fin 3 → Nat) (t : Nat) (E : Finset (FiniteRawLink k t)) (l : {l // l ∈ E}), Measurable (fun u : Config k t => u l.1) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (E : Finset (MassGapArchive.ConstructedDomain.FiniteRawLink k t)) (l : ↥E) =>
  measurable_pi_apply (↑l : MassGapArchive.ConstructedDomain.FiniteRawLink k t)
#print axioms rawRestrict_coordinate_measurable

/-- Actual selected raw restriction map. Native Iff-direction retained-premise retrieval. -/
theorem rawRestrict_measurable : ∀ (k : Fin 3 → Nat) (t : Nat) (E : Finset (FiniteRawLink k t)), Measurable (fun u : Config k t => fun l : {l // l ∈ E} => u l.1) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (E : Finset (MassGapArchive.ConstructedDomain.FiniteRawLink k t)) =>
  measurable_pi_iff.mpr fun (a : ↥E) => AxiomFiniteNeutralSourceTyping.rawRestrict_coordinate_measurable k t E a
#print axioms rawRestrict_measurable

set_option maxHeartbeats 100000 in
set_option profiler true in
theorem rawSigma_le_of_rawRestrict_measurable (k : Fin 3 → Nat) (t : Nat) (E : Finset (FiniteRawLink k t)) (hm : Measurable (fun u : Config k t => fun l : {l // l ∈ E} => u l.1)) : rawSigma k t E ≤ (inferInstance : MeasurableSpace (Config k t)) := by
  grind [measurable_iff_comap_le, rawSigma]
#print axioms rawSigma_le_of_rawRestrict_measurable

/-- Actual selected raw-coordinate sigma algebra lies below the full finite model sigma algebra.
    No assertion of conditional-expectation integrability, finite-trim validity, or physical rate. -/
theorem rawSigma_le : ∀ (k : Fin 3 → Nat) (t : Nat) (E : Finset (FiniteRawLink k t)), rawSigma k t E ≤ (inferInstance : MeasurableSpace (Config k t)) :=
fun k t E => rawSigma_le_of_rawRestrict_measurable k t E (rawRestrict_measurable k t E)
#print axioms rawSigma_le
end
end AxiomFiniteNeutralSourceTyping

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩

/- The actual finite Wilson measure is a probability when β is nonnegative. -/
set_option maxHeartbeats 100000 in
theorem finiteMu_probability (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (hβ : 0 ≤ β) : IsProbabilityMeasure (mu k t β) := by
  grind [finiteWilsonMeasure_probability, mu]
#print axioms finiteMu_probability

/-- Actual finite trim of the selected raw σ field is σ-finite under the proved normalization. -/
theorem rawSigmaTrim_sigmaFinite : ∀ (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (_hβ : 0 ≤ β) (E : Finset (FiniteRawLink k t)), @SigmaFinite (Config k t) (rawSigma k t E) (@Measure.trim (Config k t) (rawSigma k t E) (inferInstance : MeasurableSpace (Config k t)) (mu k t β) (rawSigma_le k t E)) :=
fun k t β hβ E =>
  @MeasureTheory.IsFiniteMeasure.toSigmaFinite (AxiomFiniteNeutralSourceTyping.Config k t)
    (AxiomFiniteNeutralSourceTyping.rawSigma k t E)
    (@MeasureTheory.Measure.trim (AxiomFiniteNeutralSourceTyping.Config k t)
      (AxiomFiniteNeutralSourceTyping.rawSigma k t E)
      (@inferInstance (MeasurableSpace (AxiomFiniteNeutralSourceTyping.Config k t))
        (@MeasurableSpace.pi (MassGapArchive.ConstructedDomain.FiniteRawLink k t)
          (fun _ => AxiomWilsonStationaryCandidate.SU2) fun _ =>
          (borel AxiomWilsonStationaryCandidate.SU2)))
      (AxiomFiniteNeutralSourceTyping.mu k t β) (AxiomFiniteNeutralSourceTyping.rawSigma_le k t E))
    (@MeasureTheory.isFiniteMeasure_trim (AxiomFiniteNeutralSourceTyping.Config k t)
      (AxiomFiniteNeutralSourceTyping.rawSigma k t E)
      (@inferInstance (MeasurableSpace (AxiomFiniteNeutralSourceTyping.Config k t))
        (@MeasurableSpace.pi (MassGapArchive.ConstructedDomain.FiniteRawLink k t)
          (fun _ => AxiomWilsonStationaryCandidate.SU2) fun _ =>
          (borel AxiomWilsonStationaryCandidate.SU2)))
      (AxiomFiniteNeutralSourceTyping.mu k t β) (AxiomFiniteNeutralSourceTyping.rawSigma_le k t E)
      (@MeasureTheory.IsZeroOrProbabilityMeasure.toIsFiniteMeasure (AxiomFiniteNeutralSourceTyping.Config k t)
        (@inferInstance (MeasurableSpace (AxiomFiniteNeutralSourceTyping.Config k t))
          (@MeasurableSpace.pi (MassGapArchive.ConstructedDomain.FiniteRawLink k t)
            (fun _ => AxiomWilsonStationaryCandidate.SU2) fun _ =>
            (borel AxiomWilsonStationaryCandidate.SU2)))
        (AxiomFiniteNeutralSourceTyping.mu k t β)
        (@MeasureTheory.instIsZeroOrProbabilityMeasureOfIsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.Config k t)
          (@inferInstance (MeasurableSpace (AxiomFiniteNeutralSourceTyping.Config k t))
            (@MeasurableSpace.pi (MassGapArchive.ConstructedDomain.FiniteRawLink k t)
              (fun _ => AxiomWilsonStationaryCandidate.SU2) fun _ =>
              (borel AxiomWilsonStationaryCandidate.SU2)))
          (AxiomFiniteNeutralSourceTyping.mu k t β) (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ))))
#print axioms rawSigmaTrim_sigmaFinite

/-- Exact finite non-fallback sigma condition from the prior V4. -/
def finiteSigmaValid (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (s : MeasurableSpace (Config k t)) : Prop :=
  let m0 : MeasurableSpace (Config k t) :=
    @MeasurableSpace.pi (FiniteRawLink k t) (fun _ => SU2) (fun _ => borel SU2)
  ∃ hs : s ≤ m0,
    @SigmaFinite (Config k t) s (@Measure.trim (Config k t) s m0 (mu k t β) hs)

/-- The exact selected raw sigma condition, not source integrability or physical C12. -/
theorem finiteSigmaValid_rawSigma : ∀ (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (_hβ : 0 ≤ β) (E : Finset (FiniteRawLink k t)), finiteSigmaValid k t β (rawSigma k t E) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β : ℝ) (hβ : 0 ≤ β) (E : Finset (FiniteRawLink k t)) =>
  Exists.intro (rawSigma_le k t E) (rawSigmaTrim_sigmaFinite k t β hβ E)
#print axioms finiteSigmaValid_rawSigma
end
end AxiomFiniteNeutralSourceTyping

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
open scoped ENNReal
noncomputable section
open scoped Classical
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Preferred positive plaquette at source link (x,d), transverse direction e.
    This is its actual oriented trace, i.e. quaternion q_i · a_0. -/
def preferredTrace (k : Fin 3 → Nat) (t : Nat) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (hde : d ≠ e) (u : Config k t) : ℝ :=
  1 - finitePlaquetteDefect k t u x d e hde

/-- Complement of the actual source link. -/
def sourceComplement (k : Fin 3 → Nat) (t : Nat) (x : FiniteOrigin k t)
    (d : FiniteDirection) : Finset (FiniteRawLink k t) :=
  Finset.univ.erase (x,d)

theorem preferredTrace_continuous : ∀ (k : Fin 3 → ℕ) (t : ℕ) (x : FiniteOrigin k t)
  (d e : FiniteDirection) (hde : d ≠ e), Continuous (preferredTrace k t x d e hde) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) =>
  Continuous.sub continuous_const (finitePlaquetteDefect_continuous k t x d e hde)
#print axioms preferredTrace_continuous

theorem preferredTrace_measurable (k : Fin 3 → Nat) (t : Nat) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) : Measurable (preferredTrace k t x d e hde) := by
  grind [Continuous.measurable, preferredTrace_continuous]
#print axioms preferredTrace_measurable

theorem preferredTraceScaled_continuous : ∀ (k : Fin 3 → ℕ) (t : ℕ)
  (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (h : ℝ),
  Continuous fun (u : Config k t) => h * preferredTrace k t x d e hde u :=
fun (k : Fin 3 → ℕ) (t : ℕ) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (_h : ℝ) =>
  Continuous.mul continuous_const (preferredTrace_continuous k t x d e hde)
#print axioms preferredTraceScaled_continuous

theorem preferredTraceExp_continuous : ∀ (k : Fin 3 → ℕ) (t : ℕ) (x : FiniteOrigin k t)
  (d e : FiniteDirection) (hde : d ≠ e) (h : ℝ),
  Continuous fun (u : Config k t) => Real.exp (h * preferredTrace k t x d e hde u) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (h : ℝ) =>
  Continuous.comp' Real.continuous_exp (preferredTraceScaled_continuous k t x d e hde h)
#print axioms preferredTraceExp_continuous

theorem preferredTraceExp_integrable (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) : Integrable (fun u : Config k t => Real.exp (h * preferredTrace k t x d e hde u)) (mu k t β) :=
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
      MeasureTheory.Integrable
        (fun (u : AxiomFiniteNeutralSourceTyping.Config k t) =>
          Real.exp (h * AxiomFiniteNeutralSourceTyping.preferredTrace k t x d e hde u))
        (AxiomFiniteNeutralSourceTyping.mu k t β) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      Continuous.integrable_of_hasCompactSupport
        (AxiomFiniteNeutralSourceTyping.preferredTraceExp_continuous k t x d e hde h)
        (HasCompactSupport.of_compactSpace fun (u : AxiomFiniteNeutralSourceTyping.Config k t) =>
          Real.exp (h * AxiomFiniteNeutralSourceTyping.preferredTrace k t x d e hde u))
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms preferredTraceExp_integrable

theorem finiteSigmaValid_sourceComplement : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d : FiniteDirection), finiteSigmaValid k t β (rawSigma k t (sourceComplement k t x d)) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d : FiniteDirection) =>
  finiteSigmaValid_rawSigma k t β hβ (sourceComplement k t x d)
#print axioms finiteSigmaValid_sourceComplement

theorem preferredTrace_defect_bounds : ∀ (k : Fin 3 → ℕ) (t : ℕ)
  (x : MassGapArchive.ConstructedDomain.FiniteOrigin k t) (d e : MassGapArchive.ConstructedDomain.FiniteDirection)
  (hde : d ≠ e) (u : AxiomFiniteNeutralSourceTyping.Config k t),
  0 ≤ MassGapArchive.ConstructedDomain.finitePlaquetteDefect k t u x d e hde ∧
    MassGapArchive.ConstructedDomain.finitePlaquetteDefect k t u x d e hde ≤ 2 :=
fun (k : Fin 3 → ℕ) (t : ℕ) (x : MassGapArchive.ConstructedDomain.FiniteOrigin k t)
    (d e : MassGapArchive.ConstructedDomain.FiniteDirection) (hde : d ≠ e)
    (u : AxiomFiniteNeutralSourceTyping.Config k t) =>
  AxiomWilsonStationaryCandidate.su2_trace_defect_bounded
    (MassGapArchive.ConstructedDomain.finitePlaquetteHolonomy k t u x d e hde)
#print axioms preferredTrace_defect_bounds

theorem preferredTrace_abs_bounds_of_defect_bounds (k : Fin 3 → Nat) (t : Nat) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (u : Config k t) (hb : 0 ≤ finitePlaquetteDefect k t u x d e hde ∧ finitePlaquetteDefect k t u x d e hde ≤ 2) : -1 ≤ preferredTrace k t x d e hde u ∧ preferredTrace k t x d e hde u ≤ 1 := by
  grind [preferredTrace]
#print axioms preferredTrace_abs_bounds_of_defect_bounds

theorem preferredTrace_abs_bounds : ∀ (k : Fin 3 → ℕ) (t : ℕ)
  (x : MassGapArchive.ConstructedDomain.FiniteOrigin k t) (d e : MassGapArchive.ConstructedDomain.FiniteDirection)
  (hde : d ≠ e) (u : AxiomFiniteNeutralSourceTyping.Config k t),
  -1 ≤ AxiomFiniteNeutralSourceTyping.preferredTrace k t x d e hde u ∧
    AxiomFiniteNeutralSourceTyping.preferredTrace k t x d e hde u ≤ 1 :=
fun (k : Fin 3 → ℕ) (t : ℕ) (x : MassGapArchive.ConstructedDomain.FiniteOrigin k t)
    (d e : MassGapArchive.ConstructedDomain.FiniteDirection) (hde : d ≠ e)
    (u : AxiomFiniteNeutralSourceTyping.Config k t) =>
  AxiomFiniteNeutralSourceTyping.preferredTrace_abs_bounds_of_defect_bounds k t x d e hde u
    (AxiomFiniteNeutralSourceTyping.preferredTrace_defect_bounds k t x d e hde u)
#print axioms preferredTrace_abs_bounds

theorem preferredTrace_abs_le_one : ∀ (k : Fin 3 → ℕ) (t : ℕ)
  (x : MassGapArchive.ConstructedDomain.FiniteOrigin k t) (d e : MassGapArchive.ConstructedDomain.FiniteDirection)
  (hde : d ≠ e) (u : AxiomFiniteNeutralSourceTyping.Config k t),
  |AxiomFiniteNeutralSourceTyping.preferredTrace k t x d e hde u| ≤ 1 :=
fun (k : Fin 3 → ℕ) (t : ℕ) (x : MassGapArchive.ConstructedDomain.FiniteOrigin k t)
    (d e : MassGapArchive.ConstructedDomain.FiniteDirection) (hde : d ≠ e)
    (u : AxiomFiniteNeutralSourceTyping.Config k t) =>
  abs_le.mpr (AxiomFiniteNeutralSourceTyping.preferredTrace_abs_bounds k t x d e hde u)
#print axioms preferredTrace_abs_le_one

end
end AxiomFiniteNeutralSourceTyping

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
open scoped ENNReal
noncomputable section
open scoped Classical
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Literal finite retained-pair hypotheses; no assertion of physical shell geometry. -/
structure Masks (k : Fin 3 → Nat) (t : Nat) where
  E : Finset (FiniteRawLink k t)
  B : Finset (FiniteRawLink k t)
  Q : Finset (FiniteRawLink k t)
  B_sub_E : B ⊆ E
  Q_sub_E : Q ⊆ E
  Q_nonempty : Q.Nonempty

/-- Sum actual retained plaquette traces whose raw support is contained in E and meets Q.
    Each actual canonical increasing-direction plaquette counted once. -/
def componentEnergy (k : Fin 3 → Nat) (t : Nat) (m : Masks k t) (u : Config k t) : ℝ :=
  ∑ x : FiniteOrigin k t, ∑ d : FiniteDirection, ∑ e : FiniteDirection,
    if h : finiteDirectionRank d < finiteDirectionRank e then
      let hde : d ≠ e := fun he => (Nat.ne_of_lt h) (congrArg finiteDirectionRank he)
      if (∀ l ∈ finitePlaquette k t x d e hde, l.1 ∈ m.E) ∧
          (∃ l ∈ finitePlaquette k t x d e hde, l.1 ∈ m.Q) then
        1 - finitePlaquetteDefect k t u x d e hde
      else 0
    else 0

/-- Actual fiber information: other old coordinates together with component energy. -/
@[instance_reducible] def energyFiberSigma (k : Fin 3 → Nat) (t : Nat) (m : Masks k t) :
    MeasurableSpace (Config k t) :=
  rawSigma k t (m.E \ m.Q) ⊔ MeasurableSpace.comap (componentEnergy k t m) inferInstance

theorem energyFiberSigma_le_of_measurable (k : Fin 3 → Nat) (t : Nat) (m : Masks k t) (hm : Measurable (componentEnergy k t m)) : energyFiberSigma k t m ≤ (inferInstance : MeasurableSpace (Config k t)) := by
  grind [energyFiberSigma, rawSigma_le, measurable_iff_comap_le, sup_le_iff]
#print axioms energyFiberSigma_le_of_measurable

theorem componentEnergy_continuous : ∀ (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t),
  Continuous (componentEnergy k t m) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t) =>
  continuous_finsetSum Finset.univ fun (i : FiniteOrigin k t) (_a : i ∈ Finset.univ) =>
    continuous_finsetSum Finset.univ fun (i_1 : FiniteDirection) (_a : i_1 ∈ Finset.univ) =>
      continuous_finsetSum Finset.univ fun (i_2 : FiniteDirection) (_a : i_2 ∈ Finset.univ) =>
        if h : finiteDirectionRank i_1 < finiteDirectionRank i_2 then
          Eq.mpr (id (congrArg Continuous (funext fun (_a : Config k t) => dite_eq_left h)))
            (id
              (if h_1 :
                  (∀ l ∈ finitePlaquette k t i i_1 i_2 ((fun (he : i_1 = i_2) => Nat.ne_of_lt h (congrArg finiteDirectionRank he))), l.1 ∈ m.E) ∧
                    ∃ l ∈ finitePlaquette k t i i_1 i_2 ((fun (he : i_1 = i_2) => Nat.ne_of_lt h (congrArg finiteDirectionRank he))), l.1 ∈ m.Q then
                Eq.mpr (id (congrArg Continuous (funext fun (_a : Config k t) => ite_eq_left h_1)))
                  (preferredTrace_continuous k t i i_1 i_2 ((fun (he : i_1 = i_2) => Nat.ne_of_lt h (congrArg finiteDirectionRank he))))
              else
                Eq.mpr (id (congrArg Continuous (funext fun (_a : Config k t) => ite_eq_right h_1))) continuous_const))
        else Eq.mpr (id (congrArg Continuous (funext fun (_a : Config k t) => dite_eq_right h))) continuous_const
#print axioms componentEnergy_continuous

theorem componentEnergy_measurable : ∀ (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t),
  Measurable (componentEnergy k t m) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t) => Continuous.measurable (componentEnergy_continuous k t m)
#print axioms componentEnergy_measurable

theorem energyFiberSigma_le : ∀ (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t),
  energyFiberSigma k t m ≤ (inferInstance : MeasurableSpace (Config k t)) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t) =>
  energyFiberSigma_le_of_measurable k t m (componentEnergy_measurable k t m)
#print axioms energyFiberSigma_le

theorem energyFiberSigmaTrim_sigmaFinite : ∀ (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (_hβ : 0 ≤ β) (m : Masks k t), @SigmaFinite (Config k t) (energyFiberSigma k t m) (@Measure.trim (Config k t) (energyFiberSigma k t m) (inferInstance : MeasurableSpace (Config k t)) (mu k t β) (energyFiberSigma_le k t m)) :=
fun k t β hβ m =>
  @IsFiniteMeasure.toSigmaFinite (Config k t) (energyFiberSigma k t m)
    (@Measure.trim (Config k t) (energyFiberSigma k t m)
      (@inferInstance (MeasurableSpace (Config k t))
        (@MeasurableSpace.pi (FiniteRawLink k t) (fun _ => SU2) fun _ =>
          (borel SU2)))
      (mu k t β) (energyFiberSigma_le k t m))
    (@isFiniteMeasure_trim (Config k t) (energyFiberSigma k t m)
      (@inferInstance (MeasurableSpace (Config k t))
        (@MeasurableSpace.pi (FiniteRawLink k t) (fun _ => SU2) fun _ =>
          (borel SU2)))
      (mu k t β) (energyFiberSigma_le k t m)
      (@IsZeroOrProbabilityMeasure.toIsFiniteMeasure (Config k t)
        (@inferInstance (MeasurableSpace (Config k t))
          (@MeasurableSpace.pi (FiniteRawLink k t) (fun _ => SU2) fun _ =>
            (borel SU2)))
        (mu k t β)
        (@instIsZeroOrProbabilityMeasureOfIsProbabilityMeasure (Config k t)
          (@inferInstance (MeasurableSpace (Config k t))
            (@MeasurableSpace.pi (FiniteRawLink k t) (fun _ => SU2) fun _ =>
              (borel SU2)))
          (mu k t β) (finiteMu_probability k t β hβ))))
#print axioms energyFiberSigmaTrim_sigmaFinite

theorem finiteSigmaValid_energyFiberSigma : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β : ℝ),
  0 ≤ β → ∀ (m : Masks k t), finiteSigmaValid k t β (energyFiberSigma k t m) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β : ℝ) (hβ : 0 ≤ β) (m : Masks k t) =>
  Exists.intro (energyFiberSigma_le k t m) (energyFiberSigmaTrim_sigmaFinite k t β hβ m)
#print axioms finiteSigmaValid_energyFiberSigma

end
end AxiomFiniteNeutralSourceTyping

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
open scoped ENNReal
noncomputable section
open scoped Classical
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Raw finite coordinate conditional expectation, no independence assumption. -/
def project (k : Fin 3 → Nat) (t : Nat) (β : ℝ)
    (E : Finset (FiniteRawLink k t)) (F : Config k t → ℝ) : Config k t → ℝ :=
  MeasureTheory.condExp (rawSigma k t E) (mu k t β) F

/-- Genuine finite-regulator neutral mark E_i exp(h A) E_i exp(-h A). -/
def neutralMark (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (hde : d ≠ e) (u : Config k t) : ℝ :=
  project k t β (sourceComplement k t x d) (fun v => Real.exp (h * preferredTrace k t x d e hde v)) u *
  project k t β (sourceComplement k t x d) (fun v => Real.exp (-h * preferredTrace k t x d e hde v)) u

def neutralSource (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (hde : d ≠ e) (u : Config k t) : ℝ :=
  neutralMark k t β h x d e hde u -
    ∫ v, neutralMark k t β h x d e hde v ∂mu k t β

/- The first three L-infinity statements remain valid as Mathlib properties even
   if condExp falls back to zero. The actual finite non-fallback interpretation
   is only for β ≥ 0, with the separately proved finiteSigmaValid_sourceComplement
   (inclusion and sigma-finite trim) and preferredTraceExp_integrable for both ±h.
   The last three use the actual proved finite Wilson probability witness.
   No source independence, physical-scale or continuum estimate is asserted. -/

theorem preferredTraceExp_memLp_top : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ)
  (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e),
  MemLp (fun (u : Config k t) => Real.exp (h * preferredTrace k t x d e hde u)) ∞ (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) =>
  Continuous.memLp_top_of_hasCompactSupport (preferredTraceExp_continuous k t x d e hde h)
    (HasCompactSupport.of_compactSpace fun (u : Config k t) => Real.exp (h * preferredTrace k t x d e hde u)) (mu k t β)
#print axioms preferredTraceExp_memLp_top

theorem sourceExpProjection_memLp_top : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ)
  (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e),
  MemLp (project k t β (sourceComplement k t x d) fun (u : Config k t) => Real.exp (h * preferredTrace k t x d e hde u))
    ∞ (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) =>
  MemLp.condExp le_top (preferredTraceExp_memLp_top k t β h x d e hde)
#print axioms sourceExpProjection_memLp_top

theorem neutralMark_memLp_top : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ)
  (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e), MemLp (neutralMark k t β h x d e hde) ∞ (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) =>
  MemLp.mul (sourceExpProjection_memLp_top k t β h x d e hde) (sourceExpProjection_memLp_top k t β (-h) x d e hde)
#print axioms neutralMark_memLp_top

theorem neutralMark_integrable : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e),
      Integrable (neutralMark k t β h x d e hde) (mu k t β) :=
fun k t β h hβ x d e hde =>
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
      MeasureTheory.Integrable (AxiomFiniteNeutralSourceTyping.neutralMark k t β h x d e hde)
        (AxiomFiniteNeutralSourceTyping.mu k t β) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.integrable le_top (AxiomFiniteNeutralSourceTyping.neutralMark_memLp_top k t β h x d e hde)
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms neutralMark_integrable

theorem neutralSource_memLp_top : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e),
      MemLp (neutralSource k t β h x d e hde) ∞ (mu k t β) :=
fun k t β h hβ x d e hde =>
  let f : ∀
      [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
      MeasureTheory.MemLp (AxiomFiniteNeutralSourceTyping.neutralSource k t β h x d e hde) ⊤
        (AxiomFiniteNeutralSourceTyping.mu k t
          β) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.sub (AxiomFiniteNeutralSourceTyping.neutralMark_memLp_top k t β h x d e hde)
        (MeasureTheory.memLp_const (∫ (v : AxiomFiniteNeutralSourceTyping.Config k t),
      AxiomFiniteNeutralSourceTyping.neutralMark k t β h x d e hde
        v ∂AxiomFiniteNeutralSourceTyping.mu k t β))
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms neutralSource_memLp_top

theorem neutralSource_integrable : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e),
      Integrable (neutralSource k t β h x d e hde) (mu k t β) :=
fun k t β h hβ x d e hde =>
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
      MeasureTheory.Integrable (AxiomFiniteNeutralSourceTyping.neutralSource k t β h x d e hde)
        (AxiomFiniteNeutralSourceTyping.mu k t β) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.integrable le_top (AxiomFiniteNeutralSourceTyping.neutralSource_memLp_top k t β h hβ x d e hde)
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms neutralSource_integrable

end
end AxiomFiniteNeutralSourceTyping

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
open scoped ENNReal
noncomputable section
open scoped Classical
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

def oldSource (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : Config k t → ℝ :=
  project k t β m.E (neutralSource k t β h x d e hde)

def newSource (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : Config k t → ℝ :=
  project k t β m.B (neutralSource k t β h x d e hde)

def survivingJ (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : ℝ :=
  ∫ u, (newSource k t β h x d e hde m u)^2 ∂mu k t β

def shellDifference (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : ℝ :=
  ∫ u, (oldSource k t β h x d e hde m u - newSource k t β h x d e hde m u)^2 ∂mu k t β

def energyFiberProjection (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : Config k t → ℝ :=
  MeasureTheory.condExp (energyFiberSigma k t m) (mu k t β) (oldSource k t β h x d e hde m)

def energyFiberResidual (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : ℝ :=
  ∫ u, (oldSource k t β h x d e hde m u - energyFiberProjection k t β h x d e hde m u)^2 ∂mu k t β

/-- Unproved finite-regulator relative residual target, not a physical uniform theorem. -/
def finiteRelativeFiberTarget (k : Fin 3 → Nat) (t : Nat) (β h η : ℝ)
    (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : Prop :=
  energyFiberResidual k t β h x d e hde m ≤ η * survivingJ k t β h x d e hde m

/-- Actual retained-link adjacency, through a canonical plaquette entirely retained in E. -/
def retainedAdjacent (k : Fin 3 → Nat) (t : Nat) (m : Masks k t)
    (a b : FiniteRawLink k t) : Prop :=
  a ≠ b ∧ a ∈ m.E ∧ b ∈ m.E ∧
    ∃ (y : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e),
      finiteDirectionRank d < finiteDirectionRank e ∧
      (∀ l ∈ finitePlaquette k t y d e hde, l.1 ∈ m.E) ∧
      (∃ s, (a,s) ∈ finitePlaquette k t y d e hde) ∧
      (∃ s, (b,s) ∈ finitePlaquette k t y d e hde)

/-- Concrete finite geometry obligations: free source, entire incident plaquette stencil
    disjoint selected component, and induced selected-component connectedness.
    This is not the all-original-time v78 matched shell geometry. -/
def finiteComponentGeometry (k : Fin 3 → Nat) (t : Nat)
    (x : FiniteOrigin k t) (d : FiniteDirection) (m : Masks k t) : Prop :=
  (x,d) ∉ m.E ∧
  (∀ (y : FiniteOrigin k t) (a b : FiniteDirection) (hab : a ≠ b),
    finiteDirectionRank a < finiteDirectionRank b →
    (∃ s, ((x,d),s) ∈ finitePlaquette k t y a b hab) →
    ∀ l ∈ finitePlaquette k t y a b hab, l.1 ∉ m.Q) ∧
  (∀ a ∈ m.Q, ∀ b ∈ m.Q,
    Relation.ReflTransGen (fun a b => a ∈ m.Q ∧ b ∈ m.Q ∧ retainedAdjacent k t m a b) a b)

/-- Explicit validation gates; none is introduced as an assumption or claimed proved here. -/
def finiteSourceValidity (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (x : FiniteOrigin k t)
    (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : Prop :=
  0 ≤ β ∧ IsProbabilityMeasure (mu k t β) ∧
  finiteComponentGeometry k t x d m ∧
  finiteSigmaValid k t β (rawSigma k t (sourceComplement k t x d)) ∧
  finiteSigmaValid k t β (rawSigma k t m.E) ∧
  finiteSigmaValid k t β (rawSigma k t m.B) ∧
  finiteSigmaValid k t β (energyFiberSigma k t m) ∧
  Measurable (preferredTrace k t x d e hde) ∧
  Measurable (componentEnergy k t m) ∧
  rawSigma k t (sourceComplement k t x d) ≤ (inferInstance : MeasurableSpace (Config k t)) ∧
  rawSigma k t m.E ≤ (inferInstance : MeasurableSpace (Config k t)) ∧
  rawSigma k t m.B ≤ (inferInstance : MeasurableSpace (Config k t)) ∧
  energyFiberSigma k t m ≤ (inferInstance : MeasurableSpace (Config k t)) ∧
  Integrable (fun u => Real.exp (h * preferredTrace k t x d e hde u)) (mu k t β) ∧
  Integrable (fun u => Real.exp (-h * preferredTrace k t x d e hde u)) (mu k t β) ∧
  Integrable (neutralMark k t β h x d e hde) (mu k t β) ∧
  Integrable (neutralSource k t β h x d e hde) (mu k t β) ∧
  Integrable (oldSource k t β h x d e hde m) (mu k t β) ∧
  Integrable (fun u => (newSource k t β h x d e hde m u)^2) (mu k t β) ∧
  Integrable (fun u => (oldSource k t β h x d e hde m u - energyFiberProjection k t β h x d e hde m u)^2) (mu k t β)

/- All predictor/moment statements below have explicit β ≥ 0 and use the
   already verified finite raw/fiber sigma validity and genuine source
   integrability. The actual squared integrands are finite, so the definitions
   are not interpreted through an integrability fallback. The final validation
   theorem assumes the exact finiteComponentGeometry explicitly; it does not
   prove existence of such a mask, the original-time physical geometry,
   finiteRelativeFiberTarget, a cutoff-uniform estimate, or the continuum gap. -/

theorem oldSource_memLp_top : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      MemLp (oldSource k t β h x d e hde m) ∞ (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e)
    (_m : Masks k t) =>
  MemLp.condExp le_top (neutralSource_memLp_top k t β h hβ x d e hde)
#print axioms oldSource_memLp_top

theorem newSource_memLp_top : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      MemLp (newSource k t β h x d e hde m) ∞ (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e)
    (_m : Masks k t) =>
  MemLp.condExp le_top (neutralSource_memLp_top k t β h hβ x d e hde)
#print axioms newSource_memLp_top

theorem energyFiberProjection_memLp_top : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      MemLp (energyFiberProjection k t β h x d e hde m) ∞ (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e)
    (m : Masks k t) =>
  MemLp.condExp le_top (oldSource_memLp_top k t β h hβ x d e hde m)
#print axioms energyFiberProjection_memLp_top

theorem oldSource_integrable : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      Integrable (oldSource k t β h x d e hde m) (mu k t β) :=
fun k t β h hβ x d e hde m =>
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
      MeasureTheory.Integrable (AxiomFiniteNeutralSourceTyping.oldSource k t β h x d e hde m)
        (AxiomFiniteNeutralSourceTyping.mu k t β) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.integrable le_top (AxiomFiniteNeutralSourceTyping.oldSource_memLp_top k t β h hβ x d e hde m)
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms oldSource_integrable

theorem newSource_memLp_two : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      MemLp (newSource k t β h x d e hde m) 2 (mu k t β) :=
fun k t β h hβ x d e hde m =>
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
      MeasureTheory.MemLp (AxiomFiniteNeutralSourceTyping.newSource k t β h x d e hde m) 2
        (AxiomFiniteNeutralSourceTyping.mu k t β) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.mono_exponent (AxiomFiniteNeutralSourceTyping.newSource_memLp_top k t β h hβ x d e hde m) le_top
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms newSource_memLp_two

theorem newSource_squared_integrable : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      Integrable (fun (u : Config k t) => newSource k t β h x d e hde m u ^ 2) (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e)
    (m : Masks k t) =>
  MemLp.integrable_sq (newSource_memLp_two k t β h hβ x d e hde m)
#print axioms newSource_squared_integrable

theorem energyFiberDiff_memLp_top : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      MemLp (fun (u : Config k t) => oldSource k t β h x d e hde m u - energyFiberProjection k t β h x d e hde m u) ∞
        (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e)
    (m : Masks k t) =>
  MemLp.sub (oldSource_memLp_top k t β h hβ x d e hde m) (energyFiberProjection_memLp_top k t β h hβ x d e hde m)
#print axioms energyFiberDiff_memLp_top

theorem energyFiberDiff_memLp_two : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      MemLp (fun (u : Config k t) => oldSource k t β h x d e hde m u - energyFiberProjection k t β h x d e hde m u) 2
        (mu k t β) :=
fun k t β h hβ x d e hde m =>
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
      MeasureTheory.MemLp
        (fun (u : AxiomFiniteNeutralSourceTyping.Config k t) =>
          AxiomFiniteNeutralSourceTyping.oldSource k t β h x d e hde m u -
            AxiomFiniteNeutralSourceTyping.energyFiberProjection k t β h x d e hde m u)
        2 (AxiomFiniteNeutralSourceTyping.mu k t β) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.mono_exponent (AxiomFiniteNeutralSourceTyping.energyFiberDiff_memLp_top k t β h hβ x d e hde m)
        le_top
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms energyFiberDiff_memLp_two

theorem energyFiberDiff_squared_integrable : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      Integrable
        (fun (u : Config k t) => (oldSource k t β h x d e hde m u - energyFiberProjection k t β h x d e hde m u) ^ 2)
        (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e)
    (m : Masks k t) =>
  MemLp.integrable_sq (energyFiberDiff_memLp_two k t β h hβ x d e hde m)
#print axioms energyFiberDiff_squared_integrable

theorem shellDiff_memLp_top : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      MemLp (fun (u : Config k t) => oldSource k t β h x d e hde m u - newSource k t β h x d e hde m u) ∞ (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e)
    (m : Masks k t) =>
  MemLp.sub (oldSource_memLp_top k t β h hβ x d e hde m) (newSource_memLp_top k t β h hβ x d e hde m)
#print axioms shellDiff_memLp_top

theorem shellDiff_memLp_two : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      MemLp (fun (u : Config k t) => oldSource k t β h x d e hde m u - newSource k t β h x d e hde m u) 2 (mu k t β) :=
fun k t β h hβ x d e hde m =>
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
      MeasureTheory.MemLp
        (fun (u : AxiomFiniteNeutralSourceTyping.Config k t) =>
          AxiomFiniteNeutralSourceTyping.oldSource k t β h x d e hde m u -
            AxiomFiniteNeutralSourceTyping.newSource k t β h x d e hde m u)
        2 (AxiomFiniteNeutralSourceTyping.mu k t β) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.mono_exponent (AxiomFiniteNeutralSourceTyping.shellDiff_memLp_top k t β h hβ x d e hde m) le_top
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms shellDiff_memLp_two

theorem shellDiff_squared_integrable : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      Integrable (fun (u : Config k t) => (oldSource k t β h x d e hde m u - newSource k t β h x d e hde m u) ^ 2)
        (mu k t β) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e)
    (m : Masks k t) =>
  MemLp.integrable_sq (shellDiff_memLp_two k t β h hβ x d e hde m)
#print axioms shellDiff_squared_integrable

theorem finiteSourceValidity_of_geometry : ∀ (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ),
  0 ≤ β →
    ∀ (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t),
      finiteComponentGeometry k t x d m → finiteSourceValidity k t β h x d e hde m :=
fun (k : Fin 3 → ℕ) (t : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e)
    (m : Masks k t) (hgeom : finiteComponentGeometry k t x d m) =>
  ⟨hβ,
    ⟨finiteMu_probability k t β hβ,
      ⟨hgeom,
        ⟨finiteSigmaValid_sourceComplement k t β hβ x d,
          ⟨finiteSigmaValid_rawSigma k t β hβ m.E,
            ⟨finiteSigmaValid_rawSigma k t β hβ m.B,
              ⟨finiteSigmaValid_energyFiberSigma k t β hβ m,
                ⟨preferredTrace_measurable k t x d e hde,
                  ⟨componentEnergy_measurable k t m,
                    ⟨rawSigma_le k t (sourceComplement k t x d),
                      ⟨rawSigma_le k t m.E,
                        ⟨rawSigma_le k t m.B,
                          ⟨energyFiberSigma_le k t m,
                            ⟨preferredTraceExp_integrable k t β h hβ x d e hde,
                              ⟨preferredTraceExp_integrable k t β (-h) hβ x d e hde,
                                ⟨neutralMark_integrable k t β h hβ x d e hde,
                                  ⟨neutralSource_integrable k t β h hβ x d e hde,
                                    ⟨oldSource_integrable k t β h hβ x d e hde m,
                                      ⟨newSource_squared_integrable k t β h hβ x d e hde m,
                                        energyFiberDiff_squared_integrable k t β h hβ x d e hde m⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
#print axioms finiteSourceValidity_of_geometry

end
end AxiomFiniteNeutralSourceTyping

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
open scoped ENNReal
noncomputable section
open scoped Classical
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/- Actual nested finite-coordinate sigma fields; both B and the energy fiber
   are sub-sigma fields of E. No B ⊆ E \ Q or B ≤ energyFiberSigma premise
   is supplied by Masks, hence no such relation is asserted. The deterministic
   identity completion is only an exact measurable factorization section.
   Both tower identities are almost everywhere for the actual finite Wilson μ,
   β ≥ 0; separately proved sigma inclusion/trim and source integrability
   justify the non-fallback interpretation. No independence or physical estimate. -/

theorem rawRestrict_factorization (k : Fin 3 → Nat) (t : Nat) (E F : Finset (FiniteRawLink k t)) (hFE : F ⊆ E) : (F.restrict (π := fun _ : FiniteRawLink k t => SU2)) = (Finset.restrict₂ (π := fun _ : FiniteRawLink k t => SU2) hFE) ∘ E.restrict := by
  grind [Finset.restrict₂_comp_restrict]
#print axioms rawRestrict_factorization

theorem rawSigma_mono : ∀ (k : Fin 3 → ℕ) (t : ℕ) (E F : Finset (FiniteRawLink k t)),
  F ⊆ E → rawSigma k t F ≤ rawSigma k t E :=
fun (k : Fin 3 → ℕ) (t : ℕ) (E F : Finset (FiniteRawLink k t)) (hFE : F ⊆ E) =>
  MeasurableSpace.comap_le_comap_of_eq_comp (Finset.restrict₂ (π := fun _ : FiniteRawLink k t => SU2) hFE) (Finset.measurable_restrict₂ (X := fun _ : FiniteRawLink k t => SU2) hFE)
    (rawRestrict_factorization k t E F hFE)
#print axioms rawSigma_mono

theorem rawSigma_mask_B_le (k : Fin 3 → Nat) (t : Nat) (m : Masks k t) : rawSigma k t m.B ≤ rawSigma k t m.E := by
  grind [rawSigma_mono, Masks.B_sub_E]
#print axioms rawSigma_mask_B_le

theorem rawSigma_mask_erased_le (k : Fin 3 → Nat) (t : Nat) (m : Masks k t) : rawSigma k t (m.E \ m.Q) ≤ rawSigma k t m.E := by
  grind [rawSigma_mono, Finset.sdiff_subset]
#print axioms rawSigma_mask_erased_le

/-- Deterministic completion using the actual finite product-equivalence, with
    identity outside the retained coordinates. This is a factorization section
    only, not a random field or conditional-independence assertion. -/
def retainedExtension (k : Fin 3 → Nat) (t : Nat) (E : Finset (FiniteRawLink k t))
    (w : {l // l ∈ E} → SU2) : Config k t :=
  (Equiv.piEquivPiSubtypeProd (fun l : FiniteRawLink k t => l ∈ E)
    (fun _ : FiniteRawLink k t => SU2)).symm (w, fun _ => 1)

theorem retainedPlaquetteTrace_congr (k : Fin 3 → Nat) (t : Nat) (m : Masks k t) (u v : Config k t) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (huv : ∀ l ∈ m.E, u l = v l) (hkeep : (∀ l ∈ finitePlaquette k t x d e hde, l.1 ∈ m.E) ∧ (∃ l ∈ finitePlaquette k t x d e hde, l.1 ∈ m.Q)) : preferredTrace k t x d e hde u = preferredTrace k t x d e hde v := by
  grind [preferredTrace, finitePlaquetteDefect_congr_raw]
#print axioms retainedPlaquetteTrace_congr

theorem retainedExtension_agrees_coordinate (k : Fin 3 → Nat) (t : Nat) (E : Finset (FiniteRawLink k t)) (u : Config k t) (l : FiniteRawLink k t) (hl : l ∈ E) : u l = retainedExtension k t E (E.restrict u) l := by
  simp [retainedExtension, Equiv.piEquivPiSubtypeProd_symm_apply, Finset.restrict, hl]
#print axioms retainedExtension_agrees_coordinate

theorem retainedExtension_agrees : ∀ (k : Fin 3 → ℕ) (t : ℕ)
  (E : Finset (FiniteRawLink k t)) (u : Config k t), ∀ l ∈ E, u l = retainedExtension k t E (E.restrict u) l :=
fun (k : Fin 3 → ℕ) (t : ℕ) (E : Finset (FiniteRawLink k t)) (u : Config k t) (l : FiniteRawLink k t) (a : l ∈ E) =>
  retainedExtension_agrees_coordinate k t E u l a
#print axioms retainedExtension_agrees

theorem retainedExtension_measurable : ∀ (k : Fin 3 → ℕ) (t : ℕ)
  (E : Finset (FiniteRawLink k t)), Measurable (retainedExtension k t E) :=
fun (k : Fin 3 → ℕ) (t : ℕ) (E : Finset (FiniteRawLink k t)) =>
  Measurable.comp (measurable_piEquivPiSubtypeProd_symm (fun (_i : FiniteRawLink k t) => SU2) (Membership.mem E))
    measurable_prodMk_right
#print axioms retainedExtension_measurable

theorem componentEnergy_congr_retained : ∀ (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t)
  (u v : Config k t), (∀ l ∈ m.E, u l = v l) → componentEnergy k t m u = componentEnergy k t m v :=
fun (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t) (u v : Config k t) (huv : ∀ l ∈ m.E, u l = v l) =>
  id
    (Finset.sum_congr (Eq.refl Finset.univ) fun (x : FiniteOrigin k t) (_a : x ∈ Finset.univ) =>
      Finset.sum_congr (Eq.refl Finset.univ) fun (x_1 : FiniteDirection) (_a : x_1 ∈ Finset.univ) =>
        Finset.sum_congr (Eq.refl Finset.univ) fun (x_2 : FiniteDirection) (_a : x_2 ∈ Finset.univ) =>
          if h : finiteDirectionRank x_1 < finiteDirectionRank x_2 then
            Eq.mpr (id (congr (congrArg Eq (dite_eq_left h)) (dite_eq_left h)))
              (id
                (if h_1 :
                    (∀ l ∈ finitePlaquette k t x x_1 x_2 ((fun (he : x_1 = x_2) => Nat.ne_of_lt h (congrArg finiteDirectionRank he))), l.1 ∈ m.E) ∧
                      ∃ l ∈ finitePlaquette k t x x_1 x_2 ((fun (he : x_1 = x_2) => Nat.ne_of_lt h (congrArg finiteDirectionRank he))), l.1 ∈ m.Q then
                  Eq.mpr (id (congr (congrArg Eq (ite_eq_left h_1)) (ite_eq_left h_1)))
                    (retainedPlaquetteTrace_congr k t m u v x x_1 x_2 ((fun (he : x_1 = x_2) => Nat.ne_of_lt h (congrArg finiteDirectionRank he))) huv h_1)
                else Eq.mpr (id (congr (congrArg Eq (ite_eq_right h_1)) (ite_eq_right h_1))) (Eq.refl 0)))
          else Eq.mpr (id (congr (congrArg Eq (dite_eq_right h)) (dite_eq_right h))) (Eq.refl 0))
#print axioms componentEnergy_congr_retained

theorem componentEnergy_factorization : ∀ (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t),
  componentEnergy k t m = (componentEnergy k t m ∘ retainedExtension k t m.E) ∘ m.E.restrict :=
fun (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t) =>
  funext fun (x : Config k t) =>
    componentEnergy_congr_retained k t m x (retainedExtension k t m.E (m.E.restrict x))
      (retainedExtension_agrees k t m.E x)
#print axioms componentEnergy_factorization

theorem restrictedComponentEnergy_measurable (k : Fin 3 → Nat) (t : Nat) (m : Masks k t) : Measurable (componentEnergy k t m ∘ retainedExtension k t m.E) := by
  grind [Measurable.comp, componentEnergy_measurable, retainedExtension_measurable]
#print axioms restrictedComponentEnergy_measurable

theorem componentEnergy_comap_le_rawSigma : ∀ (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t),
  MeasurableSpace.comap (componentEnergy k t m) (inferInstance : MeasurableSpace ℝ) ≤ rawSigma k t m.E :=
fun (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t) =>
  MeasurableSpace.comap_le_comap_of_eq_comp (componentEnergy k t m ∘ retainedExtension k t m.E)
    (restrictedComponentEnergy_measurable k t m) (componentEnergy_factorization k t m)
#print axioms componentEnergy_comap_le_rawSigma

theorem energyFiberSigma_le_rawSigma : ∀ (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t),
  energyFiberSigma k t m ≤ rawSigma k t m.E :=
fun (k : Fin 3 → ℕ) (t : ℕ) (m : Masks k t) =>
  sup_le (rawSigma_mask_erased_le k t m) (componentEnergy_comap_le_rawSigma k t m)
#print axioms energyFiberSigma_le_rawSigma

theorem oldSource_project_B_ae_eq_new (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : project k t β m.B (oldSource k t β h x d e hde m) =ᵐ[mu k t β] newSource k t β h x d e hde m :=
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
      AxiomFiniteNeutralSourceTyping.project k t β m.B
          (AxiomFiniteNeutralSourceTyping.oldSource k t β h x d e hde m) =ᵐ[AxiomFiniteNeutralSourceTyping.mu k t β]
        AxiomFiniteNeutralSourceTyping.newSource k t β h x d e hde m :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.condExp_condExp_of_le (AxiomFiniteNeutralSourceTyping.rawSigma_mask_B_le k t m)
        (AxiomFiniteNeutralSourceTyping.rawSigma_le k t m.E)
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms oldSource_project_B_ae_eq_new

theorem energyFiberProjection_ae_eq_direct (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : energyFiberProjection k t β h x d e hde m =ᵐ[mu k t β] MeasureTheory.condExp (energyFiberSigma k t m) (mu k t β) (neutralSource k t β h x d e hde) :=
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
      AxiomFiniteNeutralSourceTyping.energyFiberProjection k t β h x d e hde m =ᵐ[AxiomFiniteNeutralSourceTyping.mu k t β]
        (AxiomFiniteNeutralSourceTyping.mu k t β)[AxiomFiniteNeutralSourceTyping.neutralSource k t β h x d e hde |
          AxiomFiniteNeutralSourceTyping.energyFiberSigma k t m] :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.condExp_condExp_of_le (AxiomFiniteNeutralSourceTyping.energyFiberSigma_le_rawSigma k t m)
        (AxiomFiniteNeutralSourceTyping.rawSigma_le k t m.E)
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms energyFiberProjection_ae_eq_direct

end
end AxiomFiniteNeutralSourceTyping

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
open scoped ENNReal
noncomputable section
open scoped Classical
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/- Actual finite Wilson L² projection representatives under β ≥ 0. Both
   projectors are identified a.e. with the already-defined canonical sources;
   no relation B ≤ fiber, uniform rate, or physical decrement is asserted. -/

theorem oldSource_memLp_two (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : MemLp (oldSource k t β h x d e hde m) 2 (mu k t β) :=
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
    MemLp (oldSource k t β h x d e hde m) 2 (mu k t β) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.mono_exponent (AxiomFiniteNeutralSourceTyping.oldSource_memLp_top k t β h hβ x d e hde m) le_top
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms oldSource_memLp_two

theorem energyFiberProjection_memLp_two (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : MemLp (energyFiberProjection k t β h x d e hde m) 2 (mu k t β) :=
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
    MemLp (energyFiberProjection k t β h x d e hde m) 2 (mu k t β) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.mono_exponent
        (AxiomFiniteNeutralSourceTyping.energyFiberProjection_memLp_top k t β h hβ x d e hde m) le_top
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms energyFiberProjection_memLp_two

theorem oldSource_B_condExpL2_ae_eq_project (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : ((MeasureTheory.condExpL2 ℝ ℝ (rawSigma_le k t m.B) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) : MeasureTheory.Lp ℝ 2 (mu k t β)) : Config k t → ℝ) =ᵐ[mu k t β] project k t β m.B (oldSource k t β h x d e hde m) :=
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
    ((MeasureTheory.condExpL2 ℝ ℝ (rawSigma_le k t m.B) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) : MeasureTheory.Lp ℝ 2 (mu k t β)) : Config k t → ℝ) =ᵐ[mu k t β] project k t β m.B (oldSource k t β h x d e hde m) :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.condExpL2_ae_eq_condExp (AxiomFiniteNeutralSourceTyping.rawSigma_le k t m.B)
        (AxiomFiniteNeutralSourceTyping.oldSource_memLp_two k t β h hβ x d e hde m)
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms oldSource_B_condExpL2_ae_eq_project

theorem oldSource_fiber_condExpL2_ae_eq_projection (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : ((MeasureTheory.condExpL2 ℝ ℝ (energyFiberSigma_le k t m) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) : MeasureTheory.Lp ℝ 2 (mu k t β)) : Config k t → ℝ) =ᵐ[mu k t β] energyFiberProjection k t β h x d e hde m :=
  let f : ∀ [_retainedInstance : MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)],
    ((MeasureTheory.condExpL2 ℝ ℝ (energyFiberSigma_le k t m) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) : MeasureTheory.Lp ℝ 2 (mu k t β)) : Config k t → ℝ) =ᵐ[mu k t β] energyFiberProjection k t β h x d e hde m :=
    fun [MeasureTheory.IsProbabilityMeasure (AxiomFiniteNeutralSourceTyping.mu k t β)] =>
      MeasureTheory.MemLp.condExpL2_ae_eq_condExp (AxiomFiniteNeutralSourceTyping.energyFiberSigma_le k t m)
        (AxiomFiniteNeutralSourceTyping.oldSource_memLp_two k t β h hβ x d e hde m)
  @f (AxiomFiniteNeutralSourceTyping.finiteMu_probability k t β hβ)
#print axioms oldSource_fiber_condExpL2_ae_eq_projection

theorem oldSource_B_condExpL2_ae_eq_new (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : ((MeasureTheory.condExpL2 ℝ ℝ (rawSigma_le k t m.B) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) : MeasureTheory.Lp ℝ 2 (mu k t β)) : Config k t → ℝ) =ᵐ[mu k t β] newSource k t β h x d e hde m :=
  Filter.EventuallyEq.trans (oldSource_B_condExpL2_ae_eq_project k t β h hβ x d e hde m)
    (oldSource_project_B_ae_eq_new k t β h hβ x d e hde m)
#print axioms oldSource_B_condExpL2_ae_eq_new

end
end AxiomFiniteNeutralSourceTyping

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
open scoped ENNReal
noncomputable section
open scoped Classical
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/- Exact Lp representative equality, finite Wilson β ≥ 0 only. No relative estimate. -/

theorem newSource_ae_eq_toLp (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : newSource k t β h x d e hde m =ᵐ[mu k t β] (((newSource_memLp_two k t β h hβ x d e hde m).toLp (newSource k t β h x d e hde m)) : Config k t → ℝ) := by
  grind [Filter.EventuallyEq.symm, MeasureTheory.MemLp.coeFn_toLp, newSource_memLp_two]
#print axioms newSource_ae_eq_toLp

theorem oldSource_B_condExpL2_ae_eq_toLp (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : ((MeasureTheory.condExpL2 ℝ ℝ (rawSigma_le k t m.B) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) : MeasureTheory.Lp ℝ 2 (mu k t β)) : Config k t → ℝ) =ᵐ[mu k t β] (((newSource_memLp_two k t β h hβ x d e hde m).toLp (newSource k t β h x d e hde m)) : Config k t → ℝ) := by
  grind [Filter.EventuallyEq.trans, oldSource_B_condExpL2_ae_eq_new, newSource_ae_eq_toLp]
#print axioms oldSource_B_condExpL2_ae_eq_toLp

theorem oldSource_B_condExpL2_eq_toLp (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : (MeasureTheory.condExpL2 ℝ ℝ (rawSigma_le k t m.B) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) : MeasureTheory.Lp ℝ 2 (mu k t β)) = ((newSource_memLp_two k t β h hβ x d e hde m).toLp (newSource k t β h x d e hde m)) := by
  grind [MeasureTheory.Lp.ext, oldSource_B_condExpL2_ae_eq_toLp]
#print axioms oldSource_B_condExpL2_eq_toLp

theorem energyFiberProjection_ae_eq_toLp (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : energyFiberProjection k t β h x d e hde m =ᵐ[mu k t β] (((energyFiberProjection_memLp_two k t β h hβ x d e hde m).toLp (energyFiberProjection k t β h x d e hde m)) : Config k t → ℝ) := by
  grind [Filter.EventuallyEq.symm, MeasureTheory.MemLp.coeFn_toLp, energyFiberProjection_memLp_two]
#print axioms energyFiberProjection_ae_eq_toLp

theorem oldSource_fiber_condExpL2_ae_eq_toLp (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : ((MeasureTheory.condExpL2 ℝ ℝ (energyFiberSigma_le k t m) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) : MeasureTheory.Lp ℝ 2 (mu k t β)) : Config k t → ℝ) =ᵐ[mu k t β] (((energyFiberProjection_memLp_two k t β h hβ x d e hde m).toLp (energyFiberProjection k t β h x d e hde m)) : Config k t → ℝ) := by
  grind [Filter.EventuallyEq.trans, oldSource_fiber_condExpL2_ae_eq_projection, energyFiberProjection_ae_eq_toLp]
#print axioms oldSource_fiber_condExpL2_ae_eq_toLp

theorem oldSource_fiber_condExpL2_eq_toLp (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : (MeasureTheory.condExpL2 ℝ ℝ (energyFiberSigma_le k t m) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) : MeasureTheory.Lp ℝ 2 (mu k t β)) = ((energyFiberProjection_memLp_two k t β h hβ x d e hde m).toLp (energyFiberProjection k t β h x d e hde m)) := by
  grind [MeasureTheory.Lp.ext, oldSource_fiber_condExpL2_ae_eq_toLp]
#print axioms oldSource_fiber_condExpL2_eq_toLp

end
end AxiomFiniteNeutralSourceTyping

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
open scoped ENNReal
noncomputable section
open scoped Classical
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/- Actual finite Wilson L² orthogonal-projection Pythagorean identities.
   The ambient measurable space is explicitly the product space. Both
   actual old-source projections are represented by their own L² terms;
   no B ≤ fiber or relative physical estimate. -/

theorem finiteWilson_condExpL2_pythagorean (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (s : MeasurableSpace (Config k t)) (hs : s ≤ (MeasurableSpace.pi : MeasurableSpace (Config k t))) (f : MeasureTheory.Lp ℝ (m := MeasurableSpace.pi) 2 (mu k t β)) : ‖f‖ ^ 2 = ‖((MeasureTheory.condExpL2 (m := s) (m0 := MeasurableSpace.pi) (μ := mu k t β) ℝ ℝ hs f).1 : MeasureTheory.Lp ℝ (m := MeasurableSpace.pi) 2 (mu k t β))‖ ^ 2 + ‖f - ((MeasureTheory.condExpL2 (m := s) (m0 := MeasurableSpace.pi) (μ := mu k t β) ℝ ℝ hs f).1 : MeasureTheory.Lp ℝ (m := MeasurableSpace.pi) 2 (mu k t β))‖ ^ 2 := by
  let : MeasurableSpace (Config k t) := MeasurableSpace.pi
  let : Fact (s ≤ (MeasurableSpace.pi : MeasurableSpace (Config k t))) := ⟨hs⟩
  have retained := Submodule.norm_sq_eq_add_norm_sq_starProjection f (MeasureTheory.lpMeas ℝ ℝ s 2 (mu k t β))
  simp only [Submodule.starProjection_orthogonal_val] at retained
  simpa only [Submodule.starProjection_apply, MeasureTheory.condExpL2] using retained
#print axioms finiteWilson_condExpL2_pythagorean

theorem oldSource_B_l2_pythagorean (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : ‖((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m))‖ ^ 2 = ‖((newSource_memLp_two k t β h hβ x d e hde m).toLp (newSource k t β h x d e hde m))‖ ^ 2 + ‖((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) - ((newSource_memLp_two k t β h hβ x d e hde m).toLp (newSource k t β h x d e hde m))‖ ^ 2 := by
  simpa only [oldSource_B_condExpL2_eq_toLp k t β h hβ x d e hde m] using (finiteWilson_condExpL2_pythagorean k t β (rawSigma k t m.B) (rawSigma_le k t m.B) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)))
#print axioms oldSource_B_l2_pythagorean

theorem oldSource_fiber_l2_pythagorean (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : ‖((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m))‖ ^ 2 = ‖((energyFiberProjection_memLp_two k t β h hβ x d e hde m).toLp (energyFiberProjection k t β h x d e hde m))‖ ^ 2 + ‖((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)) - ((energyFiberProjection_memLp_two k t β h hβ x d e hde m).toLp (energyFiberProjection k t β h x d e hde m))‖ ^ 2 := by
  simpa only [oldSource_fiber_condExpL2_eq_toLp k t β h hβ x d e hde m] using (finiteWilson_condExpL2_pythagorean k t β (energyFiberSigma k t m) (energyFiberSigma_le k t m) ((oldSource_memLp_two k t β h hβ x d e hde m).toLp (oldSource k t β h x d e hde m)))
#print axioms oldSource_fiber_l2_pythagorean

end
end AxiomFiniteNeutralSourceTyping

namespace AxiomFiniteNeutralSourceTyping
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open AxiomWilsonStationaryCandidate
open scoped ENNReal
noncomputable section
open scoped Classical
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/- Real L² norm and actual Wilson squared integral agree. Both exact
   finite source Pythagorean identities hold separately for B and the energy
   fiber under β ≥ 0. This is not a relative η J estimate; no B ≤ fiber,
   all-time stationary law, physical geometry or cutoff uniformity. -/

theorem finiteWilson_l2_norm_sq_integral (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (f : MeasureTheory.Lp ℝ 2 (mu k t β)) : ‖f‖ ^ 2 = ∫ u : Config k t, (f u)^2 ∂mu k t β := by
  simpa only [MeasureTheory.L2.inner_def, Real.inner_apply, pow_two] using (real_inner_self_eq_norm_sq f).symm
#print axioms finiteWilson_l2_norm_sq_integral

theorem finiteWilson_toLp_square_ae (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (f : Config k t → ℝ) (hf : MemLp f 2 (mu k t β)) : (fun u : Config k t => ((hf.toLp f : Config k t → ℝ) u)^2) =ᵐ[mu k t β] (fun u => (f u)^2) := by
  exact Filter.EventuallyEq.pow_const (MeasureTheory.MemLp.coeFn_toLp hf) (2 : Nat)
#print axioms finiteWilson_toLp_square_ae

theorem finiteWilson_toLp_norm_sq_integral (k : Fin 3 → Nat) (t : Nat) (β : ℝ) (f : Config k t → ℝ) (hf : MemLp f 2 (mu k t β)) : ‖hf.toLp f‖ ^ 2 = ∫ u : Config k t, (f u)^2 ∂mu k t β := by
  exact Eq.trans (finiteWilson_l2_norm_sq_integral k t β (hf.toLp f)) (MeasureTheory.integral_congr_ae (finiteWilson_toLp_square_ae k t β f hf))
#print axioms finiteWilson_toLp_norm_sq_integral

theorem oldSource_B_raw_pythagorean (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : (∫ u : Config k t, (oldSource k t β h x d e hde m u)^2 ∂mu k t β) = survivingJ k t β h x d e hde m + shellDifference k t β h x d e hde m := by
  have retained := oldSource_B_l2_pythagorean k t β h hβ x d e hde m
  simp only [← MeasureTheory.MemLp.toLp_sub (oldSource_memLp_two k t β h hβ x d e hde m) (newSource_memLp_two k t β h hβ x d e hde m)] at retained
  simpa only [finiteWilson_toLp_norm_sq_integral, survivingJ, shellDifference, Pi.sub_apply] using retained
#print axioms oldSource_B_raw_pythagorean

theorem oldSource_fiber_raw_pythagorean (k : Fin 3 → Nat) (t : Nat) (β h : ℝ) (hβ : 0 ≤ β) (x : FiniteOrigin k t) (d e : FiniteDirection) (hde : d ≠ e) (m : Masks k t) : (∫ u : Config k t, (oldSource k t β h x d e hde m u)^2 ∂mu k t β) = (∫ u : Config k t, (energyFiberProjection k t β h x d e hde m u)^2 ∂mu k t β) + energyFiberResidual k t β h x d e hde m := by
  have retained := oldSource_fiber_l2_pythagorean k t β h hβ x d e hde m
  simp only [← MeasureTheory.MemLp.toLp_sub (oldSource_memLp_two k t β h hβ x d e hde m) (energyFiberProjection_memLp_two k t β h hβ x d e hde m)] at retained
  simpa only [finiteWilson_toLp_norm_sq_integral, energyFiberResidual, Pi.sub_apply] using retained
#print axioms oldSource_fiber_raw_pythagorean

end
end AxiomFiniteNeutralSourceTyping

namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open scoped ENNReal ComplexConjugate
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩
local instance : Measure.IsMulLeftInvariant su2NormalizedHaar := by
  unfold su2NormalizedHaar
  infer_instance
local instance : Measure.IsMulRightInvariant su2NormalizedHaar := su2NormalizedHaar_right_invariant

set_option maxHeartbeats 100000 in
theorem transferStep_parameterInsert_continuous (k : Fin 3 → Nat) (V : TemporalSlice k) :
    Continuous (fun q : Omega k × Omega k => ((q, V) : (Omega k × Omega k) × TemporalSlice k)) :=
  (continuous_id : Continuous (fun q : Omega k × Omega k => q)).prodMk
    (continuous_const : Continuous (fun _ : Omega k × Omega k => V))
#print axioms transferStep_parameterInsert_continuous

set_option maxHeartbeats 100000 in
theorem transferStep_pairSection_continuous (k : Fin 3 → Nat) (β : ℝ) (V : TemporalSlice k) :
    Continuous (fun q : Omega k × Omega k => stepWeight k β q.1 V q.2) := by
  have hF : Continuous (fun q : (Omega k × Omega k) × TemporalSlice k =>
      stepWeight k β q.1.1 q.2 q.1.2) := stepWeight_continuous k β
  have hG : Continuous (fun q : Omega k × Omega k =>
      ((q, V) : (Omega k × Omega k) × TemporalSlice k)) :=
    (continuous_id : Continuous (fun q : Omega k × Omega k => q)).prodMk
      (continuous_const : Continuous (fun _ : Omega k × Omega k => V))
  exact Continuous.comp' (f := fun q : Omega k × Omega k => (q, V))
    (g := fun q : (Omega k × Omega k) × TemporalSlice k => stepWeight k β q.1.1 q.2 q.1.2)
    hF hG
#print axioms transferStep_pairSection_continuous

set_option maxHeartbeats 100000 in
theorem transferKernel_joint_continuous (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    Continuous (fun x : Omega k × Omega k => transferKernel k β x.1 x.2) := by
  have hMeas : ∀ x : Omega k × Omega k,
      AEStronglyMeasurable (fun V : TemporalSlice k => stepWeight k β x.1 V x.2)
        (temporalHaar k) := transferStep_aestronglyMeasurable k β
  have hBound : ∀ x : Omega k × Omega k, ∀ᵐ V ∂(temporalHaar k),
      ‖stepWeight k β x.1 V x.2‖ ≤ (1 : ℝ) := by
    intro x
    exact Filter.Eventually.of_forall fun V => by
      rw [Real.norm_eq_abs,
        abs_of_nonneg ((transferFloor_pos k β).le.trans (stepWeight_bounds k β hβ x.1 V x.2).1)]
      exact (stepWeight_bounds k β hβ x.1 V x.2).2
  have hSection : ∀ᵐ V ∂(temporalHaar k),
      Continuous (fun q : Omega k × Omega k => stepWeight k β q.1 V q.2) :=
    Filter.Eventually.of_forall fun V => by
      have hF : Continuous (fun q : (Omega k × Omega k) × TemporalSlice k =>
          stepWeight k β q.1.1 q.2 q.1.2) := stepWeight_continuous k β
      have hG : Continuous (fun q : Omega k × Omega k =>
          ((q, V) : (Omega k × Omega k) × TemporalSlice k)) :=
        (continuous_id : Continuous (fun q : Omega k × Omega k => q)).prodMk
          (continuous_const : Continuous (fun _ : Omega k × Omega k => V))
      exact Continuous.comp' (f := fun q : Omega k × Omega k => (q, V))
        (g := fun q : (Omega k × Omega k) × TemporalSlice k => stepWeight k β q.1.1 q.2 q.1.2)
        hF hG
  have hIntegral : Continuous (fun q : Omega k × Omega k =>
      ∫ V : TemporalSlice k, stepWeight k β q.1 V q.2 ∂temporalHaar k) :=
    MeasureTheory.continuous_of_dominated
      (F := fun q : Omega k × Omega k => fun V : TemporalSlice k => stepWeight k β q.1 V q.2)
      (μ := temporalHaar k) (bound := fun _ : TemporalSlice k => (1 : ℝ))
      hMeas hBound (transferStep_bound_integrable k) hSection
  exact hIntegral
#print axioms transferKernel_joint_continuous
end
end AxiomWilsonStationaryCandidate

namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open scoped ENNReal ComplexConjugate InnerProductSpace Uniformity
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩
local instance : Measure.IsMulLeftInvariant su2NormalizedHaar := by
  unfold su2NormalizedHaar
  infer_instance
local instance : Measure.IsMulRightInvariant su2NormalizedHaar := su2NormalizedHaar_right_invariant

set_option maxHeartbeats 100000 in
theorem transferKernel_complex_continuous_of_joint (k : Fin 3 → Nat) (β : ℝ)
    (hJoint : Continuous (fun q : Omega k × Omega k => transferKernel k β q.1 q.2)) :
    Continuous (fun q : Omega k × Omega k => (transferKernel k β q.1 q.2 : ℂ)) :=
  Continuous.comp' (f := fun q : Omega k × Omega k => transferKernel k β q.1 q.2)
    (g := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal hJoint
#print axioms transferKernel_complex_continuous_of_joint

set_option maxHeartbeats 100000 in
def transferKernel_complex_curry (k : Fin 3 → Nat) (β : ℝ)
    (hJoint : Continuous (fun q : Omega k × Omega k => (transferKernel k β q.1 q.2 : ℂ))) :
    C(Omega k, C(Omega k, ℂ)) :=
  (⟨fun q : Omega k × Omega k => (transferKernel k β q.1 q.2 : ℂ), hJoint⟩ :
    C(Omega k × Omega k, ℂ)).curry

theorem transferKernel_complex_curry_apply (k : Fin 3 → Nat) (β : ℝ)
    (hJoint : Continuous (fun q : Omega k × Omega k => (transferKernel k β q.1 q.2 : ℂ)))
    (u v : Omega k) :
    transferKernel_complex_curry k β hJoint u v = (transferKernel k β u v : ℂ) :=
  rfl
#print axioms transferKernel_complex_curry
#print axioms transferKernel_complex_curry_apply

set_option maxHeartbeats 100000 in
theorem transferKernel_L2row_continuous (k : Fin 3 → Nat)
    (K : C(Omega k, C(Omega k, ℂ))) :
    Continuous (fun u : Omega k =>
      ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) := by
  have hK : Continuous (fun u : Omega k => star (K u)) := K.continuous.star
  exact Continuous.comp' (f := fun u : Omega k => star (K u))
    (g := ContinuousMap.toLp 2 (sliceHaar k) ℂ)
    (ContinuousMap.toLp 2 (sliceHaar k) ℂ).continuous hK
#print axioms transferKernel_L2row_continuous

set_option maxHeartbeats 100000 in
theorem transferKernel_integralRep_continuous (k : Fin 3 → Nat)
    (K : C(Omega k, C(Omega k, ℂ)))
    (hRow : Continuous (fun u : Omega k =>
      ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))))
    (f : Lp ℂ 2 (sliceHaar k)) :
    Continuous (fun u : Omega k =>
      inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) f) :=
  hRow.inner continuous_const
#print axioms transferKernel_integralRep_continuous

set_option maxHeartbeats 100000 in
theorem transferKernel_integralRep_unit_norm_bound (k : Fin 3 → Nat)
    (K : C(Omega k, C(Omega k, ℂ))) (u : Omega k)
    (f : Lp ℂ 2 (sliceHaar k)) (hf : ‖f‖ ≤ 1) :
    ‖inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) f‖ ≤
      ‖ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))‖ := by
  calc
    _ ≤ ‖ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))‖ * ‖f‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))‖ * 1 :=
      mul_le_mul_of_nonneg_left hf (norm_nonneg _)
    _ = _ := mul_one _
#print axioms transferKernel_integralRep_unit_norm_bound

set_option maxHeartbeats 100000 in
theorem transferKernel_L2row_uniform_bound (k : Fin 3 → Nat)
    (K : C(Omega k, C(Omega k, ℂ)))
    (hRow : Continuous (fun u : Omega k =>
      ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u)))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Omega k,
      ‖ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))‖ ≤ M := by
  have hc := isCompact_range hRow.norm
  obtain ⟨M, hM⟩ := hc.bddAbove
  refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
  exact (hM ⟨u, rfl⟩).trans (le_max_left _ _)
#print axioms transferKernel_L2row_uniform_bound

set_option maxHeartbeats 100000 in
theorem transferKernel_integralRep_unit_difference_bound (k : Fin 3 → Nat)
    (K : C(Omega k, C(Omega k, ℂ))) (u v : Omega k)
    (f : Lp ℂ 2 (sliceHaar k)) (hf : ‖f‖ ≤ 1) :
    ‖inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) f -
      inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K v))) f‖ ≤
      ‖ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u)) -
        ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K v))‖ := by
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans_eq (mul_one _))
#print axioms transferKernel_integralRep_unit_difference_bound

set_option maxHeartbeats 100000 in
theorem transferKernel_integralRep_uniformEquicontinuous (k : Fin 3 → Nat)
    (K : C(Omega k, C(Omega k, ℂ)))
    (hRow : Continuous (fun u : Omega k =>
      ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))))
    (hDiff : ∀ (u v : Omega k) (f : Lp ℂ 2 (sliceHaar k)), ‖f‖ ≤ 1 →
      ‖inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) f -
      inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K v))) f‖ ≤
      ‖ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u)) -
        ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K v))‖) :
    UniformEquicontinuous (fun (f : {f : Lp ℂ 2 (sliceHaar k) // ‖f‖ ≤ 1})
      (u : Omega k) => inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) f.1) := by
  have hU := CompactSpace.uniformContinuous_of_continuous hRow
  rw [Metric.uniformEquicontinuous_iff_right]
  intro ε hε
  have h := uniformContinuous_iff_eventually.mp hU _ (Metric.dist_mem_uniformity hε)
  filter_upwards [h] with uv huv f
  change dist (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K uv.1)))
    (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K uv.2))) < ε at huv
  rw [dist_eq_norm] at huv ⊢
  exact (hDiff uv.1 uv.2 f.1 f.2).trans_lt huv
#print axioms transferKernel_integralRep_uniformEquicontinuous

set_option maxHeartbeats 180000 in
theorem transferOperator_compact_of_integral_formula (k : Fin 3 → Nat) (β : ℝ)
    (K : C(Omega k, C(Omega k, ℂ)))
    (hK : ∀ u v : Omega k, K u v = (transferKernel k β u v : ℂ))
    (hRep : ∀ f : Lp ℂ 2 (sliceHaar k), Continuous (fun u : Omega k =>
      inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) f))
    (hEq : UniformEquicontinuous (fun
      (f : {f : Lp ℂ 2 (sliceHaar k) // ‖f‖ ≤ 1}) (u : Omega k) =>
      inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) f.1))
    (M : ℝ) (hBound : ∀ (u : Omega k) (f : Lp ℂ 2 (sliceHaar k)), ‖f‖ ≤ 1 →
      ‖inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) f‖ ≤ M)
    (T : Lp ℂ 2 (sliceHaar k) →L[ℂ] Lp ℂ 2 (sliceHaar k))
    (hT : ∀ f : Lp ℂ 2 (sliceHaar k), T f =ᵐ[sliceHaar k]
      fun u => ∫ v, (transferKernel k β u v : ℂ) * f v ∂sliceHaar k) :
    IsCompactOperator T := by
  let B : {f : Lp ℂ 2 (sliceHaar k) // ‖f‖ ≤ 1} → BoundedContinuousFunction (Omega k) ℂ :=
    fun f => ContinuousMap.linearIsometryBoundedOfCompact (Omega k) ℂ ℂ
      (⟨fun u => inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) f.1,
        hRep f.1⟩ : C(Omega k, ℂ))
  have hB : ∀ f u, B f u =
      inner ℂ (ContinuousMap.toLp 2 (sliceHaar k) ℂ (star (K u))) f.1 := fun _ _ => rfl
  have hEqB : Equicontinuous ((↑) : Set.range B → Omega k → ℂ) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff_right] at hEq ⊢
    intro ε hε
    filter_upwards [hEq ε hε] with uv huv g
    obtain ⟨f, hf⟩ := g.2
    rw [← hf, hB, hB]
    exact huv f
  have hDisk : ∀ (g : BoundedContinuousFunction (Omega k) ℂ) (u : Omega k),
      g ∈ Set.range B → g u ∈ Metric.closedBall (0 : ℂ) M := by
    rintro g u ⟨f, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hB]
    exact hBound u f.1 f.2
  have hC : IsCompact (closure (Set.range B)) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) _ hDisk hEqB
  let L : BoundedContinuousFunction (Omega k) ℂ →L[ℂ] Lp ℂ 2 (sliceHaar k) :=
    BoundedContinuousFunction.toLp 2 (sliceHaar k) ℂ
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    T.toLinearMap (r := 1) zero_lt_one).mpr
    ⟨L '' closure (Set.range B), hC.image L.continuous, ?_⟩
  rintro z ⟨f, hf, rfl⟩
  have hf' : ‖f‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hf
  let g := B ⟨f, hf'⟩
  refine ⟨g, subset_closure ⟨⟨f, hf'⟩, rfl⟩, ?_⟩
  apply Lp.ext
  refine (BoundedContinuousFunction.coeFn_toLp 2 (sliceHaar k) ℂ g).trans ?_
  have hIntegral : ∀ u : Omega k, g u = ∫ v,
      (transferKernel k β u v : ℂ) * f v ∂sliceHaar k := by
    intro u
    rw [hB, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sliceHaar k) (star (K u))] with v hv
    rw [hv]
    change f v * star (star (K u v)) = _
    rw [star_star, hK, mul_comm]
  have hAE : (fun u => g u) =ᵐ[sliceHaar k] fun u =>
      ∫ v, (transferKernel k β u v : ℂ) * f v ∂sliceHaar k :=
    Filter.Eventually.of_forall hIntegral
  exact hAE.trans (hT f).symm
#print axioms transferOperator_compact_of_integral_formula

/- The actual finite Wilson one-step transfer operator is compact at fixed regulator
and nonnegative coupling. This does not establish positivity, a spectral gap,
or a continuum limit. -/
set_option maxHeartbeats 180000 in
theorem transferOperator_compact (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    IsCompactOperator (transferOperator k β hβ) := by
  let hJoint := transferKernel_complex_continuous_of_joint k β
    (transferKernel_joint_continuous k β hβ)
  let K := transferKernel_complex_curry k β hJoint
  have hK := transferKernel_complex_curry_apply k β hJoint
  have hRow := transferKernel_L2row_continuous k K
  have hRep := transferKernel_integralRep_continuous k K hRow
  have hEq := transferKernel_integralRep_uniformEquicontinuous k K hRow
    (transferKernel_integralRep_unit_difference_bound k K)
  obtain ⟨M, _hM0, hM⟩ := transferKernel_L2row_uniform_bound k K hRow
  exact transferOperator_compact_of_integral_formula k β K hK hRep hEq M
    (fun u f hf => (transferKernel_integralRep_unit_norm_bound k K u f hf).trans (hM u))
    (transferOperator k β hβ) (transferOperator_apply k β hβ)
#print axioms transferOperator_compact
end
end AxiomWilsonStationaryCandidate

/-! FIN-C04.TM04 Positivity of bounded kernels that are gauge averages of exponentials of
finite-rank features. -/
namespace AxiomWilsonStationaryCandidate.SymmetricKernelOperator
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem form_integrable (K : X → X → ℝ) (hK : Measurable (Function.uncurry K)) (C : ℝ)
    (hb : ∀ x y, |K x y| ≤ C) (f : Lp ℂ 2 μ) :
    Integrable (fun q : X × X => (K q.1 q.2 : ℂ) * (conj (f q.1) * f q.2)) (μ.prod μ) := by
  have hg : Integrable (fun x => conj (f x)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp ((Lp.memLp f).integrable (by norm_num))
  have hf : Integrable (fun x => f x) μ := (Lp.memLp f).integrable (by norm_num)
  refine (hg.mul_prod hf).bdd_mul (c := C) (Complex.measurable_ofReal.comp hK).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun q => ?_))
  change ‖(K q.1 q.2 : ℂ)‖ ≤ C
  rw [Complex.norm_real]
  exact hb _ _

/-- Real part of the double-integral quadratic form of a kernel. -/
def formRe (K : X → X → ℝ) (f : Lp ℂ 2 μ) : ℝ :=
  (∫ q : X × X, (K q.1 q.2 : ℂ) * (conj (f q.1) * f q.2) ∂(μ.prod μ)).re

theorem formRe_rank_one (ψ : X → ℝ) (f : Lp ℂ 2 μ) :
    0 ≤ formRe μ (fun x y => ψ x * ψ y) f := by
  have h : (fun q : X × X => ((ψ q.1 * ψ q.2 : ℝ) : ℂ) * (conj (f q.1) * f q.2)) =
      fun q => conj ((ψ q.1 : ℂ) * f q.1) * ((ψ q.2 : ℂ) * f q.2) := by
    funext q
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  unfold formRe
  rw [h, integral_prod_mul (fun x => conj ((ψ x : ℂ) * f x)) (fun x => (ψ x : ℂ) * f x),
    integral_conj, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem formRe_sum_nonneg {ι : Type*} (S : Finset ι) (c : ι → ℝ) (hc : ∀ s ∈ S, 0 ≤ c s)
    (ψ : ι → X → ℝ) (hψ : ∀ s, Measurable (ψ s)) (B : ι → ℝ) (hB : ∀ s x, |ψ s x| ≤ B s)
    (f : Lp ℂ 2 μ) : 0 ≤ formRe μ (fun x y => ∑ s ∈ S, c s * (ψ s x * ψ s y)) f := by
  have hi : ∀ s ∈ S, Integrable (fun q : X × X =>
      (c s : ℂ) * (((ψ s q.1 * ψ s q.2 : ℝ) : ℂ) * (conj (f q.1) * f q.2))) (μ.prod μ) := by
    intro s _
    refine (form_integrable μ (fun x y => ψ s x * ψ s y)
      (((hψ s).comp measurable_fst).mul ((hψ s).comp measurable_snd)) (B s * B s)
      (fun x y => ?_) f).const_mul _
    rw [abs_mul]
    exact mul_le_mul (hB s x) (hB s y) (abs_nonneg _) ((abs_nonneg _).trans (hB s x))
  have he : (fun q : X × X => ((∑ s ∈ S, c s * (ψ s q.1 * ψ s q.2) : ℝ) : ℂ) *
      (conj (f q.1) * f q.2)) = fun q => ∑ s ∈ S,
      (c s : ℂ) * (((ψ s q.1 * ψ s q.2 : ℝ) : ℂ) * (conj (f q.1) * f q.2)) := by
    funext q
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Complex.ofReal_mul, mul_assoc]
  unfold formRe
  rw [he, integral_finsetSum _ hi, Complex.re_sum]
  refine Finset.sum_nonneg (fun s hs => ?_)
  rw [integral_const_mul, Complex.re_ofReal_mul]
  exact mul_nonneg (hc s hs) (formRe_rank_one μ (ψ s) f)

theorem formRe_nonneg_of_tendsto (K : X → X → ℝ) (KN : ℕ → X → X → ℝ) (C : ℝ)
    (hm : ∀ N, Measurable (Function.uncurry (KN N))) (hb : ∀ N x y, |KN N x y| ≤ C)
    (hl : ∀ x y, Tendsto (fun N => KN N x y) atTop (𝓝 (K x y)))
    (f : Lp ℂ 2 μ) (hp : ∀ N, 0 ≤ formRe μ (KN N) f) : 0 ≤ formRe μ K f := by
  have hF : Integrable (fun q : X × X => conj (f q.1) * f q.2) (μ.prod μ) := by
    simpa using form_integrable μ (fun _ _ => (1 : ℝ)) measurable_const 1 (by simp) f
  have h := tendsto_integral_of_dominated_convergence (μ := μ.prod μ)
    (F := fun N (q : X × X) => (KN N q.1 q.2 : ℂ) * (conj (f q.1) * f q.2))
    (f := fun q : X × X => (K q.1 q.2 : ℂ) * (conj (f q.1) * f q.2))
    (fun q => C * ‖conj (f q.1) * f q.2‖)
    (fun N => (form_integrable μ (KN N) (hm N) C (hb N) f).aestronglyMeasurable)
    (hF.norm.const_mul C)
    (fun N => Filter.Eventually.of_forall (fun q => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hb N _ _) (norm_nonneg _)))
    (Filter.Eventually.of_forall (fun q =>
      ((Complex.continuous_ofReal.tendsto _).comp (hl q.1 q.2)).mul_const _))
  exact ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp h) hp

set_option maxHeartbeats 1000000 in
/-- Gauge-averaged exponential feature kernels have nonnegative quadratic form. -/
theorem formRe_averaged_exp_nonneg {G I : Type*} [MeasurableSpace G] [Fintype I]
    (ν : Measure G) [IsProbabilityMeasure ν]
    (φ : I → G → X → ℝ) (hφ : ∀ i, Measurable (Function.uncurry (φ i)))
    (B : ℝ) (hB : ∀ i g x, |φ i g x| ≤ B)
    (w : X → ℝ) (hw : Measurable w) (W : ℝ) (hW : ∀ x, |w x| ≤ W) (f : Lp ℂ 2 μ) :
    0 ≤ formRe μ (fun x y => w x * w y *
      ∫ p : G × G, Real.exp (∑ i, φ i p.1 x * φ i p.2 y) ∂(ν.prod ν)) f := by
  classical
  let S : X → X → G × G → ℝ := fun x y p => ∑ i, φ i p.1 x * φ i p.2 y
  let m : (n : ℕ) → (Fin n → I) → X → ℝ := fun n s x => ∫ g, ∏ j, φ (s j) g x ∂ν
  let M : ℝ := ∑ _i : I, B * B
  have hs1 : ∀ i x, Measurable (fun g => φ i g x) := fun i x =>
    (hφ i).comp (measurable_id.prodMk measurable_const)
  have hSm : ∀ x y, Measurable (S x y) := fun x y => Finset.measurable_fun_sum _ (fun i _ =>
    ((hs1 i x).comp measurable_fst).mul ((hs1 i y).comp measurable_snd))
  have hSb : ∀ x y p, |S x y p| ≤ M := by
    intro x y p
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [abs_mul]
    exact mul_le_mul (hB _ _ _) (hB _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hB i p.1 x))
  have hm : ∀ n s, Measurable (m n s) := by
    intro n s
    refine StronglyMeasurable.measurable ?_
    exact StronglyMeasurable.integral_prod_left' (μ := ν)
      (f := fun q : G × X => ∏ j, φ (s j) q.1 q.2)
      (Finset.measurable_fun_prod _ (fun j _ => hφ (s j))).stronglyMeasurable
  have hpb : ∀ n (s : Fin n → I) g x, |∏ j, φ (s j) g x| ≤ B ^ n := by
    intro n s g x
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hB (s j) g x)).trans ?_
    simp
  have hmb : ∀ n s x, |m n s x| ≤ B ^ n := by
    intro n s x
    have h := norm_integral_le_of_norm_le_const (μ := ν) (C := B ^ n)
      (f := fun g => ∏ j, φ (s j) g x) (Filter.Eventually.of_forall (fun g => hpb n s g x))
    simpa using h
  have hpow : ∀ n x y, ∫ p, S x y p ^ n ∂(ν.prod ν) = ∑ s : Fin n → I, m n s x * m n s y := by
    intro n x y
    have he : (fun p => S x y p ^ n) = fun p : G × G =>
        ∑ s : Fin n → I, (∏ j, φ (s j) p.1 x) * (∏ j, φ (s j) p.2 y) := by
      funext p
      simp only [S, Fintype.sum_pow, Finset.prod_mul_distrib]
    have hint : ∀ (s : Fin n → I) z, Integrable (fun g => ∏ j, φ (s j) g z) ν := fun s z =>
      Integrable.of_bound (Finset.measurable_fun_prod _ (fun j _ => hs1 (s j) z)).aestronglyMeasurable
        (B ^ n) (Filter.Eventually.of_forall (fun g => hpb n s g z))
    rw [he, integral_finsetSum _ (fun s _ => (hint s x).mul_prod (hint s y))]
    exact Finset.sum_congr rfl (fun s _ => integral_prod_mul (μ := ν) (ν := ν)
      (fun g => ∏ j, φ (s j) g x) (fun g => ∏ j, φ (s j) g y))
  have hpi : ∀ x y n, Integrable (fun p => S x y p ^ n / (n.factorial : ℝ)) (ν.prod ν) := by
    intro x y n
    refine (Integrable.of_bound ((hSm x y).pow_const n).aestronglyMeasurable (M ^ n)
      (Filter.Eventually.of_forall (fun p => ?_))).div_const _
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hSb x y p) n
  have htb : ∀ x y N p, |∑ n ∈ Finset.range N, S x y p ^ n / (n.factorial : ℝ)| ≤ Real.exp M := by
    intro x y N p
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun n _ => ?_)))
      ((Real.sum_le_exp_of_nonneg (abs_nonneg (S x y p)) N).trans
        (Real.exp_le_exp.mpr (hSb x y p)))
    rw [abs_div, abs_pow, Nat.abs_cast]
  let KN : ℕ → X → X → ℝ := fun N x y => w x * w y *
    ∫ p, ∑ n ∈ Finset.range N, S x y p ^ n / (n.factorial : ℝ) ∂(ν.prod ν)
  have hKN : ∀ N, KN N = fun x y => ∑ s ∈ (Finset.range N).sigma (fun n => (Finset.univ : Finset (Fin n → I))),
      ((s.1.factorial : ℝ)⁻¹) * ((w x * m s.1 s.2 x) * (w y * m s.1 s.2 y)) := by
    intro N
    funext x y
    simp only [KN]
    rw [integral_finsetSum _ (fun n _ => hpi x y n), Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [integral_div, hpow, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  have hW0 : ∀ x : X, 0 ≤ W := fun x => (abs_nonneg _).trans (hW x)
  refine formRe_nonneg_of_tendsto μ _ KN (W * W * Real.exp M) ?_ ?_ ?_ f ?_
  · intro N
    rw [hKN]
    refine Finset.measurable_fun_sum _ (fun s _ => measurable_const.mul ?_)
    exact ((hw.mul (hm _ _)).comp measurable_fst).mul ((hw.mul (hm _ _)).comp measurable_snd)
  · intro N x y
    simp only [KN]
    rw [abs_mul, abs_mul]
    refine mul_le_mul (mul_le_mul (hW x) (hW y) (abs_nonneg _) (hW0 x)) ?_ (abs_nonneg _)
      (mul_nonneg (hW0 x) (hW0 x))
    have h := norm_integral_le_of_norm_le_const (μ := ν.prod ν) (C := Real.exp M)
      (f := fun p => ∑ n ∈ Finset.range N, S x y p ^ n / (n.factorial : ℝ))
      (Filter.Eventually.of_forall (htb x y N))
    simpa using h
  · intro x y
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp M)
      (fun N => (integrable_finsetSum _ (fun n _ => hpi x y n)).aestronglyMeasurable)
      (integrable_const _) (fun N => Filter.Eventually.of_forall (htb x y N))
      (Filter.Eventually.of_forall (fun p => ?_))
    have h := (NormedSpace.expSeries_div_hasSum_exp (S x y p)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h
  · intro N
    rw [hKN]
    refine formRe_sum_nonneg (ι := Σ n : ℕ, Fin n → I) μ _
      (fun s => ((s.1.factorial : ℝ)⁻¹)) (fun s _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      (fun s x => w x * m s.1 s.2 x)
      (fun s => hw.mul (hm s.1 s.2)) (fun s => W * |B| ^ s.1) (fun s x => ?_) f
    rw [abs_mul]
    refine mul_le_mul (hW x) ((hmb _ _ x).trans ?_) (abs_nonneg _) (hW0 x)
    exact (le_abs_self _).trans (abs_pow B _).le

theorem inner_operator_re_eq_formRe (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
    (hb : ∀ x y, |K x y| ≤ 1) (f : Lp ℂ 2 μ) :
    (⟪f, operator μ K hK hb f⟫_ℂ).re = formRe μ K f := by
  rw [inner_operator, formRe, integral_prod _ (kernel_joint_integrable μ K hK hb f f)]
end
end AxiomWilsonStationaryCandidate.SymmetricKernelOperator

/-! FIN-C04.TM05 The actual one-step SU(2) transfer operator is positive semidefinite. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open scoped ENNReal ComplexConjugate InnerProductSpace
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩

/-- Real coordinates of a group element. -/
def su2Coord (c : Fin 2 × Fin 2 × Bool) (U : SU2) : ℝ :=
  if c.2.2 then ((U : Mat2) c.1 c.2.1).re else ((U : Mat2) c.1 c.2.1).im

theorem su2Coord_continuous (c : Fin 2 × Fin 2 × Bool) : Continuous (su2Coord c) := by
  have h : Continuous (fun U : SU2 => (U : Mat2) c.1 c.2.1) :=
    continuous_subtypeVal.matrix_elem c.1 c.2.1
  unfold su2Coord
  split_ifs
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

theorem su2Coord_abs_le_one (c : Fin 2 × Fin 2 × Bool) (U : SU2) : |su2Coord c U| ≤ 1 := by
  unfold su2Coord
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (su2_entry_norm_le_one U _ _)
  · exact (Complex.abs_im_le_norm _).trans (su2_entry_norm_le_one U _ _)

/-- The real trace of `U V⁻¹` is a real inner product of coordinates. -/
theorem su2_trace_mul_inv_re (U V : SU2) :
    (Matrix.trace ((U * V⁻¹ : SU2) : Mat2)).re = ∑ c, su2Coord c U * su2Coord c V := by
  have h : ((U * V⁻¹ : SU2) : Mat2) = (U : Mat2) * star (V : Mat2) := rfl
  rw [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fintype.sum_bool, su2Coord, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, ite_true, Bool.false_eq_true, ite_false]
  ring

abbrev FeatureIndex (k : Fin 3 → Nat) := (SpatialSite k × Fin 3) × (Fin 2 × Fin 2 × Bool)

def stepFeature (k : Fin 3 → Nat) (β : ℝ) (c : FeatureIndex k) (g : TemporalSlice k)
    (a : Omega k) : ℝ := Real.sqrt (β / 2) * su2Coord c.2 (sliceGauge k g a c.1)

/-- Number of spatial links, as a real number. -/
def linkCount (k : Fin 3 → Nat) : ℝ := ∑ _z : SpatialSite k, ∑ _i : Fin 3, (1 : ℝ)
theorem linkCount_nonneg (k : Fin 3 → Nat) : 0 ≤ linkCount k :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zero_le_one))

def stepHalfWeight (k : Fin 3 → Nat) (β : ℝ) (a : Omega k) : ℝ :=
  Real.exp (-β * (sliceAction k a / 2 + linkCount k / 2))

theorem sliceGauge_joint_continuous (k : Fin 3 → Nat) (l : SpatialSite k × Fin 3) :
    Continuous (fun q : TemporalSlice k × Omega k => sliceGauge k q.1 q.2 l) := by
  unfold sliceGauge
  exact ((((continuous_apply l.1).comp continuous_fst).mul
    ((continuous_apply l).comp continuous_snd)).mul
    ((continuous_apply (spatialNext k l.1 l.2)).comp continuous_fst).inv)

theorem stepAction_feature (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (g V : TemporalSlice k)
    (a b : Omega k) :
    -β * stepAction k (sliceGauge k g a) V b =
      -β * linkCount k +
      ∑ c, stepFeature k β c g a * stepFeature k β c V b := by
  have hq : Real.sqrt (β / 2) * Real.sqrt (β / 2) = β / 2 := Real.mul_self_sqrt (by positivity)
  have hf : ∑ c, stepFeature k β c g a * stepFeature k β c V b =
      ∑ z : SpatialSite k, ∑ i : Fin 3,
        β / 2 * (Matrix.trace ((sliceGauge k g a (z, i) * (sliceGauge k V b (z, i))⁻¹ : SU2) : Mat2)).re := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [su2_trace_mul_inv_re, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    unfold stepFeature
    generalize Real.sqrt (β / 2) = r at hq
    rw [← hq]
    ring
  rw [hf]
  unfold stepAction linkCount
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
  have hw : sliceGauge k g a (z, i) * V (spatialNext k z i) * (b (z, i))⁻¹ * (V z)⁻¹ =
      sliceGauge k g a (z, i) * (sliceGauge k V b (z, i))⁻¹ := by
    simp only [sliceGauge]
    group
  rw [hw]
  unfold su2Defect
  ring

theorem stepWeight_feature (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (g V : TemporalSlice k)
    (a b : Omega k) :
    stepWeight k β (sliceGauge k g a) V b = stepHalfWeight k β a * stepHalfWeight k β b *
      Real.exp (∑ c, stepFeature k β c g a * stepFeature k β c V b) := by
  have h := stepAction_feature k β hβ g V a b
  unfold stepWeight stepHalfWeight
  rw [sliceAction_gauge, ← Real.exp_add, ← Real.exp_add]
  congr 1
  linear_combination h

theorem sliceGauge_continuous (k : Fin 3 → Nat) (a : Omega k) :
    Continuous (fun g : TemporalSlice k => sliceGauge k g a) := by
  unfold sliceGauge
  exact continuous_pi (fun l => ((continuous_apply l.1).mul continuous_const).mul
    (continuous_apply (spatialNext k l.1 l.2)).inv)

theorem stepWeight_gauge_continuous (k : Fin 3 → Nat) (β : ℝ) (a b : Omega k) :
    Continuous (fun p : TemporalSlice k × TemporalSlice k =>
      stepWeight k β (sliceGauge k p.1 a) p.2 b) := by
  have h1 : Continuous (fun p : TemporalSlice k × TemporalSlice k => sliceGauge k p.1 a) :=
    (sliceGauge_continuous k a).comp continuous_fst
  generalize sliceGauge k = G at h1 ⊢
  have h2 : Continuous (fun p : TemporalSlice k × TemporalSlice k => (G p.1 a, b)) :=
    Continuous.prodMk h1 continuous_const
  have h3 : Continuous (fun p : TemporalSlice k × TemporalSlice k => ((G p.1 a, b), p.2)) :=
    Continuous.prodMk h2 continuous_snd
  exact Continuous.comp
    (g := fun q : (Omega k × Omega k) × TemporalSlice k => stepWeight k β q.1.1 q.2 q.1.2)
    (f := fun p : TemporalSlice k × TemporalSlice k => ((G p.1 a, b), p.2))
    (stepWeight_continuous k β) h3

theorem stepWeight_gauge_integrable (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (a b : Omega k) :
    Integrable (fun p : TemporalSlice k × TemporalSlice k =>
      stepWeight k β (sliceGauge k p.1 a) p.2 b) ((temporalHaar k).prod (temporalHaar k)) := by
  have hm : Measurable (fun p : TemporalSlice k × TemporalSlice k =>
      stepWeight k β (sliceGauge k p.1 a) p.2 b) := (stepWeight_gauge_continuous k β a b).measurable
  have hb : ∀ p : TemporalSlice k × TemporalSlice k,
      ‖stepWeight k β (sliceGauge k p.1 a) p.2 b‖ ≤ 1 := by
    intro p
    have h := stepWeight_bounds k β hβ (sliceGauge k p.1 a) p.2 b
    rw [Real.norm_eq_abs, abs_of_nonneg ((transferFloor_pos k β).le.trans h.1)]
    exact h.2
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)

set_option maxHeartbeats 1000000 in
/-- The transfer kernel is a gauge average of an exponential of finitely many real features. -/
theorem transferKernel_feature (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (a b : Omega k) :
    transferKernel k β a b = stepHalfWeight k β a * stepHalfWeight k β b *
      ∫ p : TemporalSlice k × TemporalSlice k,
        Real.exp (∑ c, stepFeature k β c p.1 a * stepFeature k β c p.2 b)
        ∂((temporalHaar k).prod (temporalHaar k)) := by
  have hgid : sliceGauge k 1 b = b := by
    funext l
    simp [sliceGauge]
  have hi := stepWeight_gauge_integrable k β hβ a b
  calc transferKernel k β a b
      = ∫ g, transferKernel k β (sliceGauge k g a) b ∂temporalHaar k := by
        have h : ∀ g, transferKernel k β (sliceGauge k g a) b = transferKernel k β a b := by
          intro g
          have := transferKernel_gauge k β g 1 a b
          rwa [hgid] at this
        rw [integral_congr_ae (Filter.Eventually.of_forall h), integral_const, probReal_univ, one_smul]
    _ = ∫ p : TemporalSlice k × TemporalSlice k, stepWeight k β (sliceGauge k p.1 a) p.2 b
          ∂((temporalHaar k).prod (temporalHaar k)) := (integral_prod _ hi).symm
    _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall (fun p =>
          stepWeight_feature k β hβ p.1 p.2 a b))

set_option maxHeartbeats 1000000 in
theorem transferOperator_form_nonneg (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β)
    (f : Lp ℂ 2 (sliceHaar k)) : 0 ≤ (⟪f, transferOperator k β hβ f⟫_ℂ).re := by
  refine le_of_le_of_eq ?_ (SymmetricKernelOperator.inner_operator_re_eq_formRe (sliceHaar k)
    (transferKernel k β) (transferKernel_measurable k β) (transferKernel_abs_le_one k β hβ) f).symm
  have hK : transferKernel k β = fun a b => stepHalfWeight k β a * stepHalfWeight k β b *
      ∫ p : TemporalSlice k × TemporalSlice k,
        Real.exp (∑ c, stepFeature k β c p.1 a * stepFeature k β c p.2 b)
        ∂((temporalHaar k).prod (temporalHaar k)) := by
    funext a b
    exact transferKernel_feature k β hβ a b
  rw [hK]
  refine SymmetricKernelOperator.formRe_averaged_exp_nonneg (sliceHaar k) (temporalHaar k)
    (stepFeature k β) (fun c => ?_) (Real.sqrt (β / 2)) (fun c g a => ?_)
    (stepHalfWeight k β) ?_ 1 (fun a => ?_) f
  · exact (continuous_const.mul ((su2Coord_continuous c.2).comp
      (sliceGauge_joint_continuous k c.1))).measurable
  · unfold stepFeature
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (su2Coord_abs_le_one _ _)
  · unfold stepHalfWeight
    exact (Real.continuous_exp.comp (continuous_const.mul
      (((sliceAction_continuous k).div_const 2).add continuous_const))).measurable
  · unfold stepHalfWeight
    rw [Real.abs_exp]
    refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) ?_)
    have h1 := (sliceAction_bounds k a).1
    have h2 := linkCount_nonneg k
    exact add_nonneg (div_nonneg h1 zero_le_two) (div_nonneg h2 zero_le_two)

/-- **C04 positivity.** At fixed finite spatial volume and `β ≥ 0`, the actual one-step SU(2)
Wilson transfer operator is positive semidefinite. This is not a spectral gap. -/
theorem transferOperator_isPositive (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    (transferOperator k β hβ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨transferOperator_selfAdjoint k β hβ, fun f => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
  exact transferOperator_form_nonneg k β hβ f
#print axioms transferOperator_isPositive
end
end AxiomWilsonStationaryCandidate

/-! FIN-C04.TM06 Ground state and gap of a compact integral operator whose symmetric kernel
lies between a positive constant and one. -/
namespace AxiomWilsonStationaryCandidate.SymmetricKernelOperator
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
noncomputable section

/-- A nonzero compact self-adjoint operator has an eigenvector whose eigenvalue has modulus the
operator norm. -/
theorem exists_top_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hs : IsSelfAdjoint T) (hc : IsCompactOperator T)
    (h0 : T ≠ 0) : ∃ (z : ℂ) (u : E), u ≠ 0 ∧ T u = z • u ∧ ‖z‖ = ‖T‖ := by
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact h0 (ContinuousLinearMap.ext (fun x => Subsingleton.elim _ _))
  obtain ⟨z, hz, hzr⟩ := spectrum.exists_eNorm_eq_spectralRadius T
  rw [ContinuousLinearMap.spectralRadius_eq_eNorm T hs] at hzr
  have hn : ‖z‖ = ‖T‖ := by
    have := congrArg ENNReal.toReal hzr
    simpa using this
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact h0 (norm_eq_zero.mp hn.symm)
  obtain ⟨u, hu⟩ := ((IsCompactOperator.hasEigenvalue_iff_mem_spectrum hc hz0).mpr hz).exists_hasEigenvector
  exact ⟨z, u, hu.2, hu.apply_eq_smul, hn⟩

/-- A vector attaining the operator norm in the quadratic form is an eigenvector. -/
theorem eigenvector_of_form_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (p : E) (h : ‖T‖ * ‖p‖ ^ 2 ≤ (⟪p, T p⟫_ℂ).re) :
    T p = ((‖T‖ : ℝ) : ℂ) • p := by
  have h1 := norm_sub_sq (𝕜 := ℂ) (T p) (((‖T‖ : ℝ) : ℂ) • p)
  have h2 : RCLike.re ⟪T p, ((‖T‖ : ℝ) : ℂ) • p⟫_ℂ = ‖T‖ * (⟪p, T p⟫_ℂ).re := by
    have hr : (⟪T p, p⟫_ℂ).re = (⟪p, T p⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    rw [inner_smul_right, ← hr]
    simp
  have h3 : ‖((‖T‖ : ℝ) : ℂ) • p‖ = ‖T‖ * ‖p‖ := by
    rw [norm_smul, Complex.norm_real, norm_norm]
  have h4 := T.le_opNorm p
  have h5 : ‖T p‖ ^ 2 ≤ (‖T‖ * ‖p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  rw [h2, h3] at h1
  have h6 := mul_le_mul_of_nonneg_left h (norm_nonneg T)
  have h7 : ‖T p - ((‖T‖ : ℝ) : ℂ) • p‖ ^ 2 ≤ 0 := by nlinarith
  have h8 : ‖T p - ((‖T‖ : ℝ) : ℂ) • p‖ = 0 := by
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h7 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp h8)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem norm_sq_eq_integral (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [L2.inner_def] at h
  have h1 : (∫ x, ⟪f x, f x⟫_ℂ ∂μ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [inner_self_eq_norm_sq_to_K]
    simp
  rw [h1] at h
  have h2 : ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by rw [h]; simp
  exact (Complex.ofReal_injective h2).symm

omit [IsProbabilityMeasure μ] in
theorem sq_norm_integrable (f : Lp ℂ 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

/-- The data of a pointwise positive ground state of the kernel `K` with eigenvalue `lam`. -/
structure IsKernelGroundState (K : X → X → ℝ) (lam : ℝ) (w : X → ℝ) : Prop where
  measurable : Measurable w
  pos : ∀ x, 0 < w x
  le : ∀ x, w x ≤ lam⁻¹
  eigen : ∀ x, ∫ y, K x y * w y ∂μ = lam * w x
  normalized : ∫ x, w x ^ 2 ∂μ = 1

section Existence
variable (K : X → X → ℝ) (hK : Measurable (Function.uncurry K)) (hb : ∀ x y, |K x y| ≤ 1)
  (c : ℝ) (hc : 0 < c) (hcK : ∀ x y, c ≤ K x y)
include hc hcK

theorem operator_norm_ge : c ≤ ‖operator μ K hK hb‖ := by
  let e : Lp ℂ 2 μ := (memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))
  have he : e =ᵐ[μ] fun _ => (1 : ℂ) := MemLp.coeFn_toLp _
  have hen : ‖e‖ ^ 2 = 1 := by
    rw [norm_sq_eq_integral]
    rw [integral_congr_ae (he.mono (fun x hx => by simp only [hx, norm_one, one_pow]) :
      (fun x => ‖e x‖ ^ 2) =ᵐ[μ] fun _ => (1 : ℝ))]
    simp
  have hen1 : ‖e‖ = 1 := by nlinarith [norm_nonneg e]
  have h1 : ∀ x, c ≤ ∫ y, K x y ∂μ := by
    intro x
    have hi : Integrable (fun y => K x y) μ := Integrable.of_bound
      (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (hb x))
    calc c = ∫ _y, c ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) hi (hcK x)
  have hT := operator_coe μ K hK hb e
  have h2 : ∀ᵐ x ∂μ, c ^ 2 ≤ ‖operator μ K hK hb e x‖ ^ 2 := by
    filter_upwards [hT] with x hx
    have hh : ∫ y, (K x y : ℂ) * e y ∂μ = ((∫ y, K x y ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (he.mono (fun y hy => by simp only [hy, mul_one]))
    rw [hx, hh, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ hc.le ((h1 x).trans (le_abs_self _)) 2
  have h3 : c ^ 2 ≤ ‖operator μ K hK hb e‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    calc c ^ 2 = ∫ _x, c ^ 2 ∂μ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) (sq_norm_integrable μ _) h2
  have h4 := (operator μ K hK hb).le_opNorm e
  rw [hen1, mul_one] at h4
  exact (abs_le_of_sq_le_sq' h3 (norm_nonneg _)).2.trans h4

theorem exists_kernelGroundState (hs : ∀ x y, K x y = K y x)
    (hcomp : IsCompactOperator (operator μ K hK hb)) :
    ∃ w, IsKernelGroundState μ K ‖operator μ K hK hb‖ w := by
  set T := operator μ K hK hb with hTdef
  have hL : 0 < ‖T‖ := hc.trans_le (operator_norm_ge μ K hK hb c hc hcK)
  obtain ⟨z, u, hu0, hu, hz⟩ := exists_top_eigenvector T
    (operator_selfAdjoint μ K hK hb hs) hcomp (norm_pos_iff.mp hL)
  let p : Lp ℂ 2 μ := ((Lp.memLp u).norm.ofReal (K := ℂ)).toLp _
  have hp : p =ᵐ[μ] fun x => ((‖u x‖ : ℝ) : ℂ) := MemLp.coeFn_toLp _
  have hpn : ‖p‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_integral, norm_sq_eq_integral]
    refine integral_congr_ae (hp.mono (fun x hx => ?_))
    simp only [hx, Complex.norm_real, norm_norm]
  have hform : (⟪p, T p⟫_ℂ).re = ∫ q : X × X, K q.1 q.2 * (‖u q.1‖ * ‖u q.2‖) ∂(μ.prod μ) := by
    have h1 : ∀ᵐ q ∂(μ.prod μ), p q.1 = ((‖u q.1‖ : ℝ) : ℂ) :=
      Measure.quasiMeasurePreserving_fst.ae hp
    have h2 : ∀ᵐ q ∂(μ.prod μ), p q.2 = ((‖u q.2‖ : ℝ) : ℂ) :=
      Measure.quasiMeasurePreserving_snd.ae hp
    rw [hTdef, inner_operator_re_eq_formRe, formRe, ← RCLike.re_eq_complex_re,
      ← integral_re (form_integrable μ K hK 1 hb p)]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with q hq1 hq2
    rw [hq1, hq2]
    simp
  have hupper : ‖T‖ * ‖p‖ ^ 2 ≤ (⟪p, T p⟫_ℂ).re := by
    have h1 : ‖⟪u, T u⟫_ℂ‖ = ‖T‖ * ‖p‖ ^ 2 := by
      rw [hu, inner_smul_right, norm_mul, hz, hpn, inner_self_eq_norm_sq_to_K]
      simp
    rw [← h1, hform, hTdef, inner_operator,
      ← integral_prod _ (kernel_joint_integrable μ K hK hb u u)]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall (fun q => ?_))
    simp only [norm_mul, Complex.norm_real, RCLike.norm_conj, Real.norm_eq_abs]
    rw [abs_of_pos (hc.trans_le (hcK _ _))]
  have hTp := eigenvector_of_form_ge T p hupper
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  -- the everywhere-defined representative
  let v : X → ℝ := fun x => ‖u x‖ / ‖u‖
  have hvi : Integrable v μ := ((Lp.memLp u).integrable (by norm_num)).norm.div_const _
  have hv2 : ∫ x, v x ^ 2 ∂μ = 1 := by
    simp only [v, div_pow]
    rw [integral_div, ← norm_sq_eq_integral, div_self (by positivity)]
  have hKi : ∀ x, Integrable (fun y => K x y * v y) μ := fun x =>
    hvi.bdd_mul (c := 1) (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hb x))
  let w : X → ℝ := fun x => ‖T‖⁻¹ * ∫ y, K x y * v y ∂μ
  have hwv : w =ᵐ[μ] v := by
    have h1 := operator_coe μ K hK hb p
    have h2 := Lp.coeFn_smul ((‖T‖ : ℝ) : ℂ) p
    rw [← hTp] at h2
    filter_upwards [h1, h2, hp] with x hx1 hx2 hx3
    have h3 : ((∫ y, K x y * ‖u y‖ ∂μ : ℝ) : ℂ) = ((‖T‖ * ‖u x‖ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      have h4 : ∫ y, ((K x y * ‖u y‖ : ℝ) : ℂ) ∂μ = ∫ y, (K x y : ℂ) * p y ∂μ :=
        integral_congr_ae (hp.mono (fun y hy => by simp only [hy, Complex.ofReal_mul]))
      rw [h4, ← hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul, Complex.ofReal_mul]
    have h5 := Complex.ofReal_injective h3
    have h6 : ∫ y, K x y * v y ∂μ = ‖T‖ * ‖u x‖ / ‖u‖ := by
      rw [← h5, ← integral_div]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun y => by simp only [v]; ring))
    simp only [w, h6, v]
    field_simp
  have hv0 : ∀ x, 0 ≤ v x := fun x => by positivity
  have hvs : Integrable (fun x => v x ^ 2) μ := by
    simp only [v, div_pow]
    exact (sq_norm_integrable μ u).div_const _
  have hvpos : 0 < ∫ y, v y ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg hv0) (fun h => ?_)
    have h1 := (integral_eq_zero_iff_of_nonneg hv0 hvi).mp h.symm
    have h2 : ∫ x, v x ^ 2 ∂μ = 0 := by
      rw [integral_congr_ae (h1.mono (fun x hx => by simp only [hx, Pi.zero_apply]; norm_num) :
        (fun x => v x ^ 2) =ᵐ[μ] fun _ => (0 : ℝ))]
      simp
    rw [hv2] at h2
    exact one_ne_zero h2
  have hv1 : ∫ y, v y ∂μ ≤ 1 := by
    have h1 : ∫ y, v y ∂μ ≤ ∫ y, (v y ^ 2 + 1) / 2 ∂μ :=
      integral_mono hvi ((hvs.add (integrable_const 1)).div_const 2)
        (fun y => by nlinarith [sq_nonneg (v y - 1)])
    have h2 : ∫ y, (v y ^ 2 + 1) / 2 ∂μ = 1 := by
      rw [integral_div, integral_add hvs (integrable_const 1), hv2, integral_const, probReal_univ]
      norm_num
    exact h1.trans h2.le
  refine ⟨w, ?_, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · refine Measurable.const_mul (f := fun x => ∫ y, K x y * v y ∂μ) ?_ _
    have hAE : (fun x => ∫ y, K x y * v y ∂μ) = fun x => ∫ y, K x y *
        ((Lp.aestronglyMeasurable u).norm.mk _ y / ‖u‖) ∂μ := by
      funext x
      refine integral_congr_ae ((Lp.aestronglyMeasurable u).norm.ae_eq_mk.mono (fun y hy => ?_))
      simp only [v]
      rw [← hy]
    rw [hAE]
    exact (StronglyMeasurable.integral_prod_right' (ν := μ)
      (f := fun q : X × X => K q.1 q.2 * ((Lp.aestronglyMeasurable u).norm.mk _ q.2 / ‖u‖))
      (hK.mul (((Lp.aestronglyMeasurable u).norm.stronglyMeasurable_mk.measurable.comp
        measurable_snd).div_const _)).stronglyMeasurable).measurable
  · refine mul_pos (inv_pos.mpr hL) ((mul_pos hc hvpos).trans_le ?_)
    rw [← integral_const_mul]
    exact integral_mono (hvi.const_mul c) (hKi x)
      (fun y => mul_le_mul_of_nonneg_right (hcK x y) (hv0 y))
  · refine mul_le_of_le_one_right (inv_nonneg.mpr hL.le) (le_trans ?_ hv1)
    exact integral_mono (hKi x) hvi (fun y =>
      mul_le_of_le_one_left (hv0 y) ((le_abs_self _).trans (hb x y)))
  · rw [integral_congr_ae (hwv.mono (fun y hy => by simp only [hy]) :
      (fun y => K x y * w y) =ᵐ[μ] fun y => K x y * v y)]
    simp only [w]
    field_simp
  · rw [integral_congr_ae (hwv.mono (fun y hy => by simp only [hy]) :
      (fun y => w y ^ 2) =ᵐ[μ] fun y => v y ^ 2), hv2]
end Existence

section Gap
variable {K : X → X → ℝ} (hK : Measurable (Function.uncurry K)) (hb : ∀ x y, |K x y| ≤ 1)
  {c lam : ℝ} (hc : 0 < c) (hcK : ∀ x y, c ≤ K x y) (hs : ∀ x y, K x y = K y x) (hl : 0 < lam)
  {w : X → ℝ} (hw : IsKernelGroundState μ K lam w)

/-- The kernel with a multiple of the ground-state projection removed. -/
def reducedKernel (K : X → X → ℝ) (c lam : ℝ) (w : X → ℝ) (x y : X) : ℝ :=
  K x y - c * lam ^ 2 * (w x * w y)

include hw in
theorem groundState_integrable : Integrable w μ :=
  Integrable.of_bound hw.measurable.aestronglyMeasurable lam⁻¹ (Filter.Eventually.of_forall
    (fun x => by rw [Real.norm_eq_abs, abs_of_pos (hw.pos x)]; exact hw.le x))

include hK hb hc hcK hl hw in
theorem groundState_lower : ∃ d, 0 < d ∧ ∀ x, d ≤ w x := by
  have hi := groundState_integrable μ hw
  have h0 : 0 < ∫ y, w y ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hw.pos x).le) hi]
    have h : Function.support w = Set.univ := by
      ext x
      simp [(hw.pos x).ne']
    rw [h, measure_univ]
    exact one_pos
  refine ⟨lam⁻¹ * (c * ∫ y, w y ∂μ), mul_pos (inv_pos.mpr hl) (mul_pos hc h0), fun x => ?_⟩
  have h1 : c * ∫ y, w y ∂μ ≤ lam * w x := by
    rw [← hw.eigen x, ← integral_const_mul]
    exact integral_mono (hi.const_mul c)
      (hi.bdd_mul (c := 1) (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall (hb x)))
      (fun y => mul_le_mul_of_nonneg_right (hcK x y) (hw.pos y).le)
  rw [inv_mul_le_iff₀ hl]
  exact h1

omit [IsProbabilityMeasure μ] in
include hc hcK hl hw in
theorem reducedKernel_nonneg (x y : X) : 0 ≤ reducedKernel K c lam w x y := by
  have h1 : w x * w y ≤ lam⁻¹ * lam⁻¹ :=
    mul_le_mul (hw.le x) (hw.le y) (hw.pos y).le (inv_nonneg.mpr hl.le)
  have h2 : c * lam ^ 2 * (w x * w y) ≤ c * lam ^ 2 * (lam⁻¹ * lam⁻¹) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : c * lam ^ 2 * (lam⁻¹ * lam⁻¹) = c := by field_simp
  unfold reducedKernel
  linarith [hcK x y]

omit [IsProbabilityMeasure μ] in
include hb hc hcK hl hw in
theorem reducedKernel_abs_le_one (x y : X) : |reducedKernel K c lam w x y| ≤ 1 := by
  rw [abs_of_nonneg (reducedKernel_nonneg μ hc hcK hl hw x y)]
  have h : 0 ≤ c * lam ^ 2 * (w x * w y) :=
    mul_nonneg (by positivity) (mul_nonneg (hw.pos x).le (hw.pos y).le)
  unfold reducedKernel
  linarith [(le_abs_self _).trans (hb x y)]

omit [IsProbabilityMeasure μ] in
include hK hw in
theorem reducedKernel_measurable : Measurable (Function.uncurry (reducedKernel K c lam w)) :=
  hK.sub (measurable_const.mul ((hw.measurable.comp measurable_fst).mul
    (hw.measurable.comp measurable_snd)))

include hK hb hw in
theorem reducedKernel_eigen (x : X) :
    ∫ y, reducedKernel K c lam w x y * w y ∂μ = (lam - c * lam ^ 2) * w x := by
  have hi := groundState_integrable μ hw
  have h1 : Integrable (fun y => K x y * w y) μ :=
    hi.bdd_mul (c := 1) (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hb x))
  have h2 : Integrable (fun y => w y ^ 2) μ := by
    by_contra h
    have := hw.normalized
    rw [integral_undef h] at this
    exact zero_ne_one this
  have h3 : (fun y => reducedKernel K c lam w x y * w y) =
      fun y => K x y * w y - c * lam ^ 2 * w x * w y ^ 2 := by
    funext y
    unfold reducedKernel
    ring
  rw [h3, integral_sub h1 (h2.const_mul _), integral_const_mul, hw.eigen, hw.normalized]
  ring

include hK hb hc hcK hl hw in
theorem reducedKernel_half (g : Lp ℂ 2 μ) :
    Integrable (fun q : X × X => reducedKernel K c lam w q.1 q.2 * w q.2 / w q.1 * ‖g q.1‖ ^ 2)
      (μ.prod μ) ∧
    ∫ q : X × X, reducedKernel K c lam w q.1 q.2 * w q.2 / w q.1 * ‖g q.1‖ ^ 2 ∂(μ.prod μ) =
      (lam - c * lam ^ 2) * ‖g‖ ^ 2 := by
  obtain ⟨d, hd, hdw⟩ := groundState_lower μ hK hb hc hcK hl hw
  have hm := reducedKernel_measurable μ (c := c) hK hw
  have hi : Integrable (fun q : X × X =>
      reducedKernel K c lam w q.1 q.2 * w q.2 / w q.1 * ‖g q.1‖ ^ 2) (μ.prod μ) := by
    refine ((sq_norm_integrable μ g).comp_fst μ).bdd_mul (c := lam⁻¹ / d)
      ((hm.mul (hw.measurable.comp measurable_snd)).div
        (hw.measurable.comp measurable_fst)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun q => ?_))
    change |reducedKernel K c lam w q.1 q.2 * w q.2 / w q.1| ≤ _
    rw [abs_div, abs_mul, abs_of_pos (hw.pos q.1), abs_of_pos (hw.pos q.2)]
    refine div_le_div₀ (inv_nonneg.mpr hl.le) ?_ hd (hdw q.1)
    exact (mul_le_of_le_one_left (hw.pos _).le
      (reducedKernel_abs_le_one μ hb hc hcK hl hw _ _)).trans (hw.le _)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, norm_sq_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have h : (fun y => reducedKernel K c lam w x y * w y / w x * ‖g x‖ ^ 2) =
      fun y => (‖g x‖ ^ 2 / w x) * (reducedKernel K c lam w x y * w y) := by
    funext y
    ring
  simp only
  rw [h, integral_const_mul, reducedKernel_eigen μ hK hb hw]
  have := (hw.pos x).ne'
  field_simp

include hK hb hc hcK hs hl hw in
theorem reduced_bilinear_bound (g f : Lp ℂ 2 μ) (hf : ∫ y, (w y : ℂ) * f y ∂μ = 0)
    (t : ℝ) (ht : 0 < t) :
    2 * ‖⟪g, operator μ K hK hb f⟫_ℂ‖ ≤
      t * ((lam - c * lam ^ 2) * ‖g‖ ^ 2) + t⁻¹ * ((lam - c * lam ^ 2) * ‖f‖ ^ 2) := by
  have hm := reducedKernel_measurable μ (c := c) hK hw
  have hRb := reducedKernel_abs_le_one μ hb hc hcK hl hw
  have hRi := kernel_joint_integrable μ (reducedKernel K c lam w) hm hRb g f
  have hgw : Integrable (fun x => (w x : ℂ) * conj (g x)) μ := by
    refine (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      ((Lp.memLp g).integrable (by norm_num))).bdd_mul (c := lam⁻¹)
      (Complex.measurable_ofReal.comp hw.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => ?_))
    change ‖(w x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw.pos x)]
    exact hw.le x
  have hfw : Integrable (fun x => (w x : ℂ) * f x) μ := by
    refine ((Lp.memLp f).integrable (by norm_num)).bdd_mul (c := lam⁻¹)
      (Complex.measurable_ofReal.comp hw.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => ?_))
    change ‖(w x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw.pos x)]
    exact hw.le x
  have hform : ⟪g, operator μ K hK hb f⟫_ℂ = ∫ q : X × X,
      (reducedKernel K c lam w q.1 q.2 : ℂ) * (conj (g q.1) * f q.2) ∂(μ.prod μ) := by
    rw [inner_operator, ← integral_prod _ (kernel_joint_integrable μ K hK hb g f)]
    have h : (fun q : X × X => (K q.1 q.2 : ℂ) * (conj (g q.1) * f q.2)) = fun q =>
        (reducedKernel K c lam w q.1 q.2 : ℂ) * (conj (g q.1) * f q.2) +
        ((c * lam ^ 2 : ℝ) : ℂ) * (((w q.1 : ℂ) * conj (g q.1)) * ((w q.2 : ℂ) * f q.2)) := by
      funext q
      unfold reducedKernel
      push_cast
      ring
    rw [h, integral_add hRi ((hgw.mul_prod hfw).const_mul _), integral_const_mul,
      integral_prod_mul (fun x => (w x : ℂ) * conj (g x)) (fun x => (w x : ℂ) * f x), hf]
    simp
  obtain ⟨hgi, hgv⟩ := reducedKernel_half μ hK hb hc hcK hl hw g
  obtain ⟨hfi, hfv⟩ := reducedKernel_half μ hK hb hc hcK hl hw f
  have hfi' : Integrable (fun q : X × X => reducedKernel K c lam w q.swap.1 q.swap.2 *
      w q.swap.2 / w q.swap.1 * ‖f q.swap.1‖ ^ 2) (μ.prod μ) := hfi.swap
  have hfv' := (integral_prod_swap (μ := μ) (ν := μ) (fun q : X × X =>
    reducedKernel K c lam w q.1 q.2 * w q.2 / w q.1 * ‖f q.1‖ ^ 2)).trans hfv
  rw [← hgv, ← hfv', ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hgi.const_mul t) (hfi'.const_mul t⁻¹), hform]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) zero_le_two).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hRi.norm.const_mul 2) ((hgi.const_mul t).add (hfi'.const_mul t⁻¹))
    (fun q => ?_)
  have hR := reducedKernel_nonneg μ hc hcK hl hw q.1 q.2
  have hsy : reducedKernel K c lam w q.2 q.1 = reducedKernel K c lam w q.1 q.2 := by
    unfold reducedKernel
    rw [hs q.2 q.1]
    ring
  have h1 := hw.pos q.1
  have h2 := hw.pos q.2
  simp only [Prod.fst_swap, Prod.snd_swap, norm_mul,
    Complex.norm_real, RCLike.norm_conj, Real.norm_eq_abs]
  rw [hsy, abs_of_nonneg hR]
  generalize reducedKernel K c lam w q.1 q.2 = R at hR
  generalize ‖g q.1‖ = G
  generalize ‖f q.2‖ = F
  generalize w q.1 = a at h1
  generalize w q.2 = b at h2
  have key : t * (R * b / a * G ^ 2) + t⁻¹ * (R * a / b * F ^ 2) - 2 * (R * (G * F)) =
      R * (t * b * G - a * F) ^ 2 / (t * a * b) := by
    field_simp
    ring
  have : 0 ≤ R * (t * b * G - a * F) ^ 2 / (t * a * b) := by positivity
  linarith

include hc hcK hs hl hw in
/-- **Fixed-kernel gap.** On the complement of the ground state the operator norm drops from
`lam` to at most `lam - c * lam ^ 2`. -/
theorem operator_gap (f : Lp ℂ 2 μ) (hf : ∫ y, (w y : ℂ) * f y ∂μ = 0) :
    ‖operator μ K hK hb f‖ ≤ (lam - c * lam ^ 2) * ‖f‖ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x⟩ := hX
  have hr : 0 ≤ lam - c * lam ^ 2 := by
    have h1 := reducedKernel_eigen μ (c := c) hK hb hw x
    have h2 : 0 ≤ ∫ y, reducedKernel K c lam w x y * w y ∂μ := integral_nonneg
      (fun y => mul_nonneg (reducedKernel_nonneg μ hc hcK hl hw x y) (hw.pos y).le)
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 (hw.pos x)
  have hB := reduced_bilinear_bound μ hK hb hc hcK hs hl hw (operator μ K hK hb f) f hf
  rw [inner_self_eq_norm_sq_to_K] at hB
  have hn : ‖((‖operator μ K hK hb f‖ : ℝ) : ℂ) ^ 2‖ = ‖operator μ K hK hb f‖ ^ 2 := by
    rw [norm_pow, Complex.norm_real, norm_norm]
  generalize lam - c * lam ^ 2 = r at hr hB ⊢
  generalize ‖operator μ K hK hb f‖ = N at hB hn ⊢
  have hB' : ∀ t : ℝ, 0 < t → 2 * N ^ 2 ≤ t * (r * N ^ 2) + t⁻¹ * (r * ‖f‖ ^ 2) := by
    intro t ht
    have := hB t ht
    rwa [show ‖(RCLike.ofReal N : ℂ) ^ 2‖ = N ^ 2 from hn] at this
  rcases hr.eq_or_lt with h0 | h0
  · have := hB' 1 one_pos
    rw [← h0] at this ⊢
    nlinarith
  · have h1 := hB' r⁻¹ (inv_pos.mpr h0)
    rw [inv_inv, inv_mul_cancel_left₀ h0.ne'] at h1
    have h2 : N ^ 2 ≤ (r * ‖f‖) ^ 2 := by nlinarith
    exact le_of_sq_le_sq h2 (by positivity)
end Gap
end
end AxiomWilsonStationaryCandidate.SymmetricKernelOperator

/-! FIN-C04.TM07 Vacuum and fixed-volume gap of the actual one-step SU(2) transfer operator.
The gap constant contains `transferFloor k β`, which tends to zero with the spatial volume and
with `β`. Nothing here is uniform in the regulator: C12 and C13 remain open. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain
open scoped ENNReal ComplexConjugate InnerProductSpace
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩

/-- `w` is a pointwise positive, gauge-invariant function and `v` its normalized `L²` class, an
eigenvector of the transfer operator for the eigenvalue `‖T‖`. -/
structure IsTransferVacuum (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (w : Omega k → ℝ)
    (v : Lp ℂ 2 (sliceHaar k)) : Prop where
  kernel : SymmetricKernelOperator.IsKernelGroundState (sliceHaar k) (transferKernel k β)
    ‖transferOperator k β hβ‖ w
  coe : v =ᵐ[sliceHaar k] fun a => (w a : ℂ)
  norm : ‖v‖ = 1
  eigen : transferOperator k β hβ v = ((‖transferOperator k β hβ‖ : ℝ) : ℂ) • v
  gauge : ∀ g a, w (sliceGauge k g a) = w a

theorem transferFloor_le_norm (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    transferFloor k β ≤ ‖transferOperator k β hβ‖ :=
  SymmetricKernelOperator.operator_norm_ge (sliceHaar k) (transferKernel k β)
    (transferKernel_measurable k β) (transferKernel_abs_le_one k β hβ) (transferFloor k β)
    (transferFloor_pos k β) (fun a b => (transferKernel_bounds k β hβ a b).1)

theorem transferOperator_norm_pos (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    0 < ‖transferOperator k β hβ‖ := (transferFloor_pos k β).trans_le (transferFloor_le_norm k β hβ)

/-- A normalized, strictly positive, gauge-invariant vacuum exists at every finite regulator. -/
theorem transferOperator_exists_vacuum (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ w v, IsTransferVacuum k β hβ w v := by
  have hL := transferOperator_norm_pos k β hβ
  obtain ⟨w, hw0⟩ := SymmetricKernelOperator.exists_kernelGroundState (sliceHaar k)
    (transferKernel k β) (transferKernel_measurable k β) (transferKernel_abs_le_one k β hβ)
    (transferFloor k β) (transferFloor_pos k β) (fun a b => (transferKernel_bounds k β hβ a b).1)
    (transferKernel_symm k β) (transferOperator_compact k β hβ)
  have hw : SymmetricKernelOperator.IsKernelGroundState (sliceHaar k) (transferKernel k β)
    ‖transferOperator k β hβ‖ w := hw0
  have hm : MemLp (fun a => (w a : ℂ)) 2 (sliceHaar k) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hw.measurable).aestronglyMeasurable
      (‖transferOperator k β hβ‖⁻¹) (Filter.Eventually.of_forall (fun a => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw.pos a)]
        exact hw.le a))
  have hv : hm.toLp _ =ᵐ[sliceHaar k] fun a => (w a : ℂ) := hm.coeFn_toLp
  refine ⟨w, hm.toLp _, hw, hv, ?_, ?_, ?_⟩
  · have h : ‖hm.toLp _‖ ^ 2 = 1 := by
      rw [SymmetricKernelOperator.norm_sq_eq_integral, ← hw.normalized]
      refine integral_congr_ae (hv.mono (fun a ha => ?_))
      simp only [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (hm.toLp _)]
  · apply Lp.ext
    filter_upwards [transferOperator_apply k β hβ (hm.toLp _),
      Lp.coeFn_smul ((‖transferOperator k β hβ‖ : ℝ) : ℂ) (hm.toLp _), hv] with a h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← Complex.ofReal_mul, ← hw.eigen a,
      ← integral_complex_ofReal]
    exact integral_congr_ae (hv.mono (fun b hb => by simp only [hb, Complex.ofReal_mul]))
  · intro g a
    have hgid : ∀ b : Omega k, sliceGauge k 1 b = b := by
      intro b
      funext l
      simp [sliceGauge]
    have hK : ∀ b, transferKernel k β (sliceGauge k g a) b = transferKernel k β a b := by
      intro b
      have h := transferKernel_gauge k β g 1 a b
      rwa [hgid] at h
    have h1 := hw.eigen (sliceGauge k g a)
    simp only [hK] at h1
    exact (mul_left_cancel₀ hL.ne' ((hw.eigen a).symm.trans h1)).symm

/-- Fixed-regulator gap: orthogonally to the vacuum, one step contracts by at most
`‖T‖ * (1 - transferFloor * ‖T‖)`. -/
theorem IsTransferVacuum.gap {k : Fin 3 → Nat} {β : ℝ} {hβ : 0 ≤ β} {w : Omega k → ℝ}
    {v : Lp ℂ 2 (sliceHaar k)} (h : IsTransferVacuum k β hβ w v) (f : Lp ℂ 2 (sliceHaar k))
    (hf : ⟪v, f⟫_ℂ = 0) :
    ‖transferOperator k β hβ f‖ ≤
      ‖transferOperator k β hβ‖ * (1 - transferFloor k β * ‖transferOperator k β hβ‖) * ‖f‖ := by
  have hf' : ∫ b, (w b : ℂ) * f b ∂sliceHaar k = 0 := by
    rw [L2.inner_def] at hf
    rw [← hf]
    refine integral_congr_ae (h.coe.mono (fun b hb => ?_))
    simp only [hb, RCLike.inner_apply, Complex.conj_ofReal]
    ring
  have hg := SymmetricKernelOperator.operator_gap (sliceHaar k) (K := transferKernel k β)
    (transferKernel_measurable k β)
    (transferKernel_abs_le_one k β hβ) (transferFloor_pos k β)
    (fun a b => (transferKernel_bounds k β hβ a b).1) (transferKernel_symm k β)
    (transferOperator_norm_pos k β hβ) h.kernel f hf'
  refine le_of_le_of_eq hg ?_
  ring

/-- The contraction factor is genuinely smaller than the top eigenvalue. -/
theorem transferGap_factor_lt (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    ‖transferOperator k β hβ‖ * (1 - transferFloor k β * ‖transferOperator k β hβ‖) <
      ‖transferOperator k β hβ‖ := by
  have h1 := transferOperator_norm_pos k β hβ
  have h2 := mul_pos h1 (mul_pos (transferFloor_pos k β) h1)
  linarith

theorem transferGap_factor_nonneg (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ ‖transferOperator k β hβ‖ * (1 - transferFloor k β * ‖transferOperator k β hβ‖) := by
  have h1 := transferOperator_norm_le_one k β hβ
  have h2 := (transferFloor_le_norm k β hβ).trans h1
  refine mul_nonneg (norm_nonneg _) (sub_nonneg.mpr ?_)
  exact (mul_le_mul h2 h1 (norm_nonneg _) zero_le_one).trans (one_mul 1).le

/-- The vacuum is unique: the top eigenspace is one-dimensional. -/
theorem IsTransferVacuum.unique {k : Fin 3 → Nat} {β : ℝ} {hβ : 0 ≤ β} {w : Omega k → ℝ}
    {v : Lp ℂ 2 (sliceHaar k)} (h : IsTransferVacuum k β hβ w v) (f : Lp ℂ 2 (sliceHaar k))
    (hf : transferOperator k β hβ f = ((‖transferOperator k β hβ‖ : ℝ) : ℂ) • f) :
    f = ⟪v, f⟫_ℂ • v := by
  have ho : ⟪v, f - ⟪v, f⟫_ℂ • v⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm]
    simp
  have hg := h.gap _ ho
  have he : transferOperator k β hβ (f - ⟪v, f⟫_ℂ • v) =
      ((‖transferOperator k β hβ‖ : ℝ) : ℂ) • (f - ⟪v, f⟫_ℂ • v) := by
    rw [map_sub, map_smul, hf, h.eigen, smul_sub, smul_comm]
  rw [he, norm_smul, Complex.norm_real, norm_norm] at hg
  have hz : ‖f - ⟪v, f⟫_ℂ • v‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖f - ⟪v, f⟫_ℂ • v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact absurd hg (not_le.mpr (mul_lt_mul_of_pos_right (transferGap_factor_lt k β hβ) hp))
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Exponential decay in the number of time steps, at a rate that is not regulator-uniform. -/
theorem IsTransferVacuum.decay {k : Fin 3 → Nat} {β : ℝ} {hβ : 0 ≤ β} {w : Omega k → ℝ}
    {v : Lp ℂ 2 (sliceHaar k)} (h : IsTransferVacuum k β hβ w v) (f : Lp ℂ 2 (sliceHaar k))
    (hf : ⟪v, f⟫_ℂ = 0) (n : ℕ) :
    ⟪v, (transferOperator k β hβ)^[n] f⟫_ℂ = 0 ∧ ‖(transferOperator k β hβ)^[n] f‖ ≤
      (‖transferOperator k β hβ‖ * (1 - transferFloor k β * ‖transferOperator k β hβ‖)) ^ n *
        ‖f‖ := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · have hs := (transferOperator_selfAdjoint k β hβ).isSymmetric v
        ((transferOperator k β hβ)^[n] f)
      have hs' : ⟪transferOperator k β hβ v, (transferOperator k β hβ)^[n] f⟫_ℂ =
        ⟪v, transferOperator k β hβ ((transferOperator k β hβ)^[n] f)⟫_ℂ := hs
      rw [← hs', h.eigen, inner_smul_left, ih.1, mul_zero]
    · refine (h.gap _ ih.1).trans ?_
      rw [pow_succ', mul_assoc _ _ ‖f‖]
      exact mul_le_mul_of_nonneg_left ih.2 (transferGap_factor_nonneg k β hβ)

/-- **Finite-regulator C04 package** for the periodic SU(2) lattice family: positive,
self-adjoint, compact one-step operator with a unique gauge-invariant vacuum and a strict gap at
each fixed `k`, `β`. It does not assert any bound uniform in `k` or `β`. -/
def finiteSU2C04 : Prop :=
  ∀ (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β),
    (transferOperator k β hβ).IsPositive ∧ IsCompactOperator (transferOperator k β hβ) ∧
    ∃ w v, IsTransferVacuum k β hβ w v ∧
      (∀ f, transferOperator k β hβ f = ((‖transferOperator k β hβ‖ : ℝ) : ℂ) • f →
        f = ⟪v, f⟫_ℂ • v) ∧
      ∃ r, 0 ≤ r ∧ r < ‖transferOperator k β hβ‖ ∧
        ∀ f, ⟪v, f⟫_ℂ = 0 → ‖transferOperator k β hβ f‖ ≤ r * ‖f‖

theorem finiteSU2C04_verified : finiteSU2C04 := by
  intro k β hβ
  obtain ⟨w, v, h⟩ := transferOperator_exists_vacuum k β hβ
  exact ⟨transferOperator_isPositive k β hβ, transferOperator_compact k β hβ, w, v, h, h.unique,
    _, transferGap_factor_nonneg k β hβ, transferGap_factor_lt k β hβ, h.gap⟩
#print axioms transferOperator_exists_vacuum
#print axioms IsTransferVacuum.gap
#print axioms IsTransferVacuum.unique
#print axioms IsTransferVacuum.decay
#print axioms finiteSU2C04_verified
end
end AxiomWilsonStationaryCandidate

/-! FIN-C12.TARGET An exact, non-placeholder statement of the uniform gap for the SU(2) lattice
family, together with proofs that two weaker formulations are not adequate targets.
`SU2UniformPhysicalGap` is a definition. It is NOT proved here. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section

/-- One transfer step contracts the vacuum complement by `exp (-g)` relative to the top
eigenvalue: the gap in lattice units is at least `g`. -/
def HasLatticeGap (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (g : ℝ) : Prop :=
  ∀ w v, IsTransferVacuum k β hβ w v → ∀ f, ⟪v, f⟫_ℂ = 0 →
    ‖transferOperator k β hβ f‖ ≤ Real.exp (-g) * ‖transferOperator k β hβ‖ * ‖f‖

theorem HasLatticeGap.mono {k : Fin 3 → Nat} {β : ℝ} {hβ : 0 ≤ β} {g g' : ℝ}
    (h : HasLatticeGap k β hβ g) (hg : g' ≤ g) : HasLatticeGap k β hβ g' := by
  intro w v hv f hf
  refine (h w v hv f hf).trans ?_
  have he : Real.exp (-g) ≤ Real.exp (-g') := Real.exp_le_exp.mpr (neg_le_neg hg)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _)

/-- At zero coupling the one-step operator kills the whole vacuum complement. -/
theorem hasLatticeGap_zero (k : Fin 3 → Nat) (g : ℝ) : HasLatticeGap k 0 le_rfl g := by
  intro w v hv f hf
  have h1 : transferFloor k 0 = 1 := by
    unfold transferFloor
    rw [neg_zero, zero_mul, Real.exp_zero]
  have h2 : ‖transferOperator k 0 le_rfl‖ = 1 :=
    le_antisymm (transferOperator_norm_le_one k 0 le_rfl)
      (h1.symm.le.trans (transferFloor_le_norm k 0 le_rfl))
  have h3 := hv.gap f hf
  rw [h1, h2, one_mul, one_mul, sub_self, zero_mul] at h3
  exact h3.trans (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (norm_nonneg _))

/-- Naive target: a volume-uniform gap `m * a n` along some couplings with spacing `a n → 0`. -/
def NaiveUniformGap : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∃ β a : ℕ → ℝ, ∃ hβ : ∀ n, 0 ≤ β n, (∀ n, 0 < a n) ∧
    Tendsto a atTop (𝓝 0) ∧ ∀ n k, HasLatticeGap k (β n) (hβ n) (m * a n)

/-- **Loophole 1.** The naive target is already true, at coupling zero, with no physics in it. -/
theorem naiveUniformGap_trivial : NaiveUniformGap :=
  ⟨1, one_pos, fun _ => 0, fun n => 1 / ((n : ℝ) + 1), fun _ => le_rfl,
    fun n => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
    fun n k => hasLatticeGap_zero k _⟩

/-- Second attempt: also force the coupling to infinity, but leave the spacing free. -/
def FreeSpacingUniformGap : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∃ β a : ℕ → ℝ, ∃ hβ : ∀ n, 0 ≤ β n, Tendsto β atTop atTop ∧
    (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n k, HasLatticeGap k (β n) (hβ n) (m * a n)

/-- **Loophole 2.** With a free spacing, any volume-uniform lattice gap suffices, however fast it
closes in `β`. The scaling law, which is the continuum content, is never tested. -/
theorem freeSpacingUniformGap_of_lattice_gap
    (h : ∀ (β : ℝ) (hβ : 0 ≤ β), ∃ g, 0 < g ∧ ∀ k, HasLatticeGap k β hβ g) :
    FreeSpacingUniformGap := by
  choose g hg hG using fun n : ℕ => h (n : ℝ) (Nat.cast_nonneg n)
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨1, one_pos, fun n => (n : ℝ), fun n => min (g n) (1 / ((n : ℝ) + 1)),
    fun n => Nat.cast_nonneg n, tendsto_natCast_atTop_atTop,
    fun n => lt_min (hg n) (by positivity), ?_, fun n k => ?_⟩
  · exact squeeze_zero (fun n => (lt_min (hg n) (by positivity)).le) (fun n => min_le_right _ _) h0
  · exact (hG n k).mono (by rw [one_mul]; exact min_le_left _ _)

/-- Two-loop asymptotic-freedom spacing for SU(2), `β = 4 / g²`, in units of the lattice Λ. -/
def su2AsymptoticSpacing (β : ℝ) : ℝ :=
  (6 * Real.pi ^ 2 * β / 11) ^ (51 / 121 : ℝ) * Real.exp (-(3 * Real.pi ^ 2 / 11) * β)

theorem su2AsymptoticSpacing_pos {β : ℝ} (hβ : 0 < β) : 0 < su2AsymptoticSpacing β :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- **C12 target (OPEN, not proved).** For all large `β` and all large volumes, the lattice gap
lies between `m` and `M` times the prescribed asymptotic-freedom spacing. -/
def SU2UniformPhysicalGap : Prop :=
  ∃ m M : ℝ, 0 < m ∧ ∃ B : ℝ, ∀ (β : ℝ) (hβ : 0 < β), B ≤ β →
    ∃ k₀ : Fin 3 → Nat, ∀ k, k₀ ≤ k →
      HasLatticeGap k β hβ.le (m * su2AsymptoticSpacing β) ∧
      ¬ HasLatticeGap k β hβ.le (M * su2AsymptoticSpacing β)

/-- Consistency check: the upper constant in the target exceeds the lower one. -/
theorem SU2UniformPhysicalGap.window (h : SU2UniformPhysicalGap) :
    ∃ m M : ℝ, 0 < m ∧ m < M := by
  obtain ⟨m, M, hm, B, hB⟩ := h
  have hp : 0 < max B 1 := lt_max_of_lt_right one_pos
  obtain ⟨k, hk⟩ := hB (max B 1) hp (le_max_left _ _)
  refine ⟨m, M, hm, ?_⟩
  by_contra hle
  exact (hk k le_rfl).2 ((hk k le_rfl).1.mono
    (mul_le_mul_of_nonneg_right (not_lt.mp hle) (su2AsymptoticSpacing_pos hp).le))
#print axioms naiveUniformGap_trivial
#print axioms freeSpacingUniformGap_of_lattice_gap
#print axioms SU2UniformPhysicalGap.window
end
end AxiomWilsonStationaryCandidate

/-! P2.INF One-site influence estimate for Gibbs averages: the input to Dobrushin's condition. -/
namespace AxiomWilsonStationaryCandidate.OneSiteGibbs
open MeasureTheory
noncomputable section
variable {G : Type*} [MeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

def partition (H : G → ℝ) : ℝ := ∫ g, Real.exp (-H g) ∂ν
def average (H f : G → ℝ) : ℝ := (∫ g, f g * Real.exp (-H g) ∂ν) / partition ν H

theorem weight_integrable {H : G → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ g, |H g| ≤ C) :
    Integrable (fun g => Real.exp (-H g)) ν :=
  Integrable.of_bound (Real.measurable_exp.comp hH.neg).aestronglyMeasurable (Real.exp C)
    (Filter.Eventually.of_forall (fun g => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hC g))))

theorem partition_pos {H : G → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ g, |H g| ≤ C) :
    0 < partition ν H := by
  have h : Real.exp (-C) ≤ partition ν H := by
    calc Real.exp (-C) = ∫ _g, Real.exp (-C) ∂ν := by simp
      _ ≤ _ := integral_mono (integrable_const _) (weight_integrable ν hH hC)
        (fun g => Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans (hC g))))
  exact (Real.exp_pos _).trans_le h

/-- If two bounded energies differ by a function of oscillation at most `d`, their Gibbs averages
of `f` differ by at most `s * (exp d - 1)`, where `s` bounds `|f - c|`. No volume enters. -/
theorem average_influence {H₁ H₂ f : G → ℝ} (h₁ : Measurable H₁) (h₂ : Measurable H₂)
    (hf : Measurable f) {C : ℝ} (hC₁ : ∀ g, |H₁ g| ≤ C) (hC₂ : ∀ g, |H₂ g| ≤ C)
    {d : ℝ} (hd : ∀ g g', (H₁ g - H₂ g) - (H₁ g' - H₂ g') ≤ d)
    {c s : ℝ} (hs : ∀ g, |f g - c| ≤ s) :
    |average ν H₁ f - average ν H₂ f| ≤ s * (Real.exp d - 1) := by
  have hG : Nonempty G := nonempty_of_isProbabilityMeasure ν
  have hd0 : 0 ≤ d := by
    obtain ⟨g⟩ := hG
    simpa using hd g g
  have hs0 : 0 ≤ s := by
    obtain ⟨g⟩ := hG
    exact (abs_nonneg _).trans (hs g)
  have i₁ := weight_integrable ν h₁ hC₁
  have i₂ := weight_integrable ν h₂ hC₂
  have p₁ := partition_pos ν h₁ hC₁
  have p₂ := partition_pos ν h₂ hC₂
  -- cross ratios of the two normalized densities
  have cross : ∀ g, Real.exp (-H₁ g) * partition ν H₂ ≤
      Real.exp d * (Real.exp (-H₂ g) * partition ν H₁) := by
    intro g
    unfold partition
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono (i₂.const_mul _) ((i₁.const_mul _).const_mul _) (fun g' => ?_)
    simp only [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hd g' g])
  have cross' : ∀ g, Real.exp (-H₂ g) * partition ν H₁ ≤
      Real.exp d * (Real.exp (-H₁ g) * partition ν H₂) := by
    intro g
    unfold partition
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono (i₁.const_mul _) ((i₂.const_mul _).const_mul _) (fun g' => ?_)
    simp only [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hd g g'])
  have dens : ∀ g, |Real.exp (-H₁ g) / partition ν H₁ - Real.exp (-H₂ g) / partition ν H₂| ≤
      (Real.exp d - 1) * (Real.exp (-H₂ g) / partition ν H₂) := by
    intro g
    have a₂ : 0 < Real.exp (-H₂ g) / partition ν H₂ := div_pos (Real.exp_pos _) p₂
    have u : Real.exp (-H₁ g) / partition ν H₁ ≤
        Real.exp d * (Real.exp (-H₂ g) / partition ν H₂) := by
      rw [← mul_div_assoc, div_le_div_iff₀ p₁ p₂, mul_assoc]
      exact cross g
    have l : Real.exp (-H₂ g) / partition ν H₂ ≤
        Real.exp d * (Real.exp (-H₁ g) / partition ν H₁) := by
      rw [← mul_div_assoc, div_le_div_iff₀ p₂ p₁, mul_assoc]
      exact cross' g
    generalize Real.exp (-H₁ g) / partition ν H₁ = x at u l ⊢
    generalize Real.exp (-H₂ g) / partition ν H₂ = y at u l a₂ ⊢
    have he : 1 ≤ Real.exp d := Real.one_le_exp hd0
    rw [abs_le]
    constructor
    · by_cases hxy : y ≤ x
      · nlinarith [mul_nonneg (sub_nonneg.mpr he) a₂.le]
      · nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (not_le.mp hxy).le)]
    · linarith
  have mass : ∀ {H : G → ℝ}, 0 < partition ν H →
      ∫ g, Real.exp (-H g) / partition ν H ∂ν = 1 := by
    intro H hp
    rw [integral_div]
    exact div_self hp.ne'
  have fb : ∀ {H : G → ℝ}, Integrable (fun g => Real.exp (-H g)) ν →
      Integrable (fun g => (f g - c) * (Real.exp (-H g) / partition ν H)) ν := by
    intro H hi
    exact (hi.div_const _).bdd_mul (c := s) (hf.sub_const c).aestronglyMeasurable
      (Filter.Eventually.of_forall hs)
  have shift : ∀ {H : G → ℝ}, Integrable (fun g => Real.exp (-H g)) ν → 0 < partition ν H →
      average ν H f = (∫ g, (f g - c) * (Real.exp (-H g) / partition ν H) ∂ν) + c := by
    intro H hi hp
    have e : (fun g => f g * Real.exp (-H g) / partition ν H) = fun g =>
        (f g - c) * (Real.exp (-H g) / partition ν H) +
          c * (Real.exp (-H g) / partition ν H) := by
      funext g
      ring
    unfold average
    rw [← integral_div, e, integral_add (fb hi) ((hi.div_const _).const_mul c),
      integral_const_mul, mass hp, mul_one]
  rw [shift i₁ p₁, shift i₂ p₂, add_sub_add_right_eq_sub, ← integral_sub (fb i₁) (fb i₂)]
  have bound : ∀ g, ‖(f g - c) * (Real.exp (-H₁ g) / partition ν H₁) -
      (f g - c) * (Real.exp (-H₂ g) / partition ν H₂)‖ ≤
      s * (Real.exp d - 1) * (Real.exp (-H₂ g) / partition ν H₂) := by
    intro g
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hs g) (dens g) (abs_nonneg _) hs0
  have := norm_integral_le_of_norm_le ((i₂.div_const (partition ν H₂)).const_mul
    (s * (Real.exp d - 1))) (Filter.Eventually.of_forall bound)
  rwa [integral_const_mul, mass p₂, mul_one, Real.norm_eq_abs] at this
#print axioms average_influence
end
end AxiomWilsonStationaryCandidate.OneSiteGibbs
/-! P2.DOB Dobrushin contraction for finite Gibbs systems with a boundary parameter, with
spatially weighted oscillations. All constants are independent of the number of sites. -/
namespace AxiomWilsonStationaryCandidate.OneSiteGibbs
open MeasureTheory Filter Topology
noncomputable section
section Incidence
variable {I P : Type*}
open Classical in
/-- Incidence indicator. -/
def inc (pos : P → Fin 4 → Option I) (p : P) (i : I) : ℝ := if ∃ m, pos p m = some i then 1 else 0

theorem inc_nonneg {pos : P → Fin 4 → Option I} (p : P) (i : I) : 0 ≤ inc pos p i := by
  unfold inc
  split_ifs <;> norm_num

theorem inc_le_one {pos : P → Fin 4 → Option I} (p : P) (i : I) : inc pos p i ≤ 1 := by
  unfold inc
  split_ifs <;> norm_num

theorem sum_inc_le [Fintype I] [DecidableEq I] {pos : P → Fin 4 → Option I} (p : P) : ∑ i, inc pos p i ≤ 4 := by
  have h : ∀ i, inc pos p i ≤ ∑ m : Fin 4, if pos p m = some i then (1 : ℝ) else 0 := by
    intro i
    unfold inc
    split_ifs with h
    · obtain ⟨m, hm⟩ := h
      refine le_trans (by rw [ite_eq_left hm]) (Finset.single_le_sum
        (f := fun m : Fin 4 => if pos p m = some i then (1 : ℝ) else 0)
        (fun m _ => by split_ifs <;> norm_num) (Finset.mem_univ m))
    · exact Finset.sum_nonneg (fun m _ => by split_ifs <;> norm_num)
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_comm]
  have h1 : ∀ m : Fin 4, ∑ i, (if pos p m = some i then (1 : ℝ) else 0) ≤ 1 := by
    intro m
    cases hm : pos p m with
    | none => simp
    | some j => simp
  refine (Finset.sum_le_sum (fun m _ => h1 m)).trans ?_
  simp

end Incidence

variable {G : Type*} [MeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

theorem mul_weight_integrable {H f : G → ℝ} (hH : Measurable H) (hf : Measurable f) {C M : ℝ}
    (hC : ∀ g, |H g| ≤ C) (hM : ∀ g, |f g| ≤ M) :
    Integrable (fun g => f g * Real.exp (-H g)) ν :=
  (weight_integrable ν hH hC).bdd_mul (c := M) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hM)

/-- Averages are monotone in sup norm. -/
theorem average_sub_le {H f₁ f₂ : G → ℝ} (hH : Measurable H) {C M : ℝ} (hC : ∀ g, |H g| ≤ C)
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (hM₁ : ∀ g, |f₁ g| ≤ M) (hM₂ : ∀ g, |f₂ g| ≤ M)
    {e : ℝ} (he : ∀ g, |f₁ g - f₂ g| ≤ e) : |average ν H f₁ - average ν H f₂| ≤ e := by
  have hp := partition_pos ν hH hC
  have hw := weight_integrable ν hH hC
  unfold average
  rw [← sub_div, ← integral_sub (mul_weight_integrable ν hH h₁ hC hM₁)
    (mul_weight_integrable ν hH h₂ hC hM₂), abs_div, abs_of_pos hp, div_le_iff₀ hp]
  unfold partition
  rw [← integral_const_mul]
  have hb : ∀ g, ‖f₁ g * Real.exp (-H g) - f₂ g * Real.exp (-H g)‖ ≤ e * Real.exp (-H g) := by
    intro g
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (he g) (Real.exp_pos _).le
  exact norm_integral_le_of_norm_le (hw.const_mul e) (Filter.Eventually.of_forall hb)

theorem average_const {H : G → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ g, |H g| ≤ C) (c : ℝ) :
    average ν H (fun _ => c) = c := by
  unfold average
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c (partition_pos ν hH hC).ne'

theorem average_near {H f : G → ℝ} (hH : Measurable H) {C M : ℝ} (hC : ∀ g, |H g| ≤ C)
    (hf : Measurable f) (hM : ∀ g, |f g| ≤ M) {c e : ℝ} (hc : |c| ≤ M)
    (he : ∀ g, |f g - c| ≤ e) : |average ν H f - c| ≤ e := by
  have h := average_sub_le ν hH hC hf measurable_const hM (fun _ => hc) he
  rwa [average_const ν hH hC] at h

theorem average_abs_le {H f : G → ℝ} (hH : Measurable H) {C M : ℝ} (hC : ∀ g, |H g| ≤ C)
    (hf : Measurable f) (hM : ∀ g, |f g| ≤ M) : |average ν H f| ≤ M := by
  have hG : Nonempty G := nonempty_of_isProbabilityMeasure ν
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM hG.some)
  have h := average_near ν hH hC hf hM (c := 0) (by simpa using hM0) (by simpa using hM)
  simpa using h

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem update_measurable (i : I) :
    Measurable (fun q : (I → G) × G => Function.update q.1 i q.2) := by
  refine Measurable.of_eval (fun j => ?_)
  by_cases h : j = i
  · subst h
    simpa using measurable_snd
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Resampling one coordinate preserves the product measure. -/
theorem update_preserving (i : I) :
    MeasurePreserving (fun q : (I → G) × G => Function.update q.1 i q.2)
      ((Measure.pi (fun _ : I => ν)).prod ν) (Measure.pi (fun _ : I => ν)) := by
  refine ⟨update_measurable i, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [Measure.map_apply (update_measurable i) (MeasurableSet.univ_pi hs)]
  have hp : (fun q : (I → G) × G => Function.update q.1 i q.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj
        simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj
        simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hp, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ν (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Heat-bath resampling of site `i`. -/
def resample (H f : (I → G) → ℝ) (i : I) (u : I → G) : ℝ :=
  average ν (fun g => H (Function.update u i g)) (fun g => f (Function.update u i g))

omit [Fintype I] in
theorem section_measurable {f : (I → G) → ℝ} (hf : Measurable f) (i : I) (u : I → G) :
    Measurable (fun g => f (Function.update u i g)) :=
  hf.comp ((update_measurable i).comp (measurable_const.prodMk measurable_id))

omit [Fintype I] in
theorem resample_measurable {H f : (I → G) → ℝ} (hH : Measurable H) (hf : Measurable f) (i : I) :
    Measurable (resample ν H f i) := by
  have e : Measurable (fun q : (I → G) × G => Real.exp (-H (Function.update q.1 i q.2))) :=
    Real.measurable_exp.comp (hH.comp (update_measurable i)).neg
  have h1 := (StronglyMeasurable.integral_prod_right' (ν := ν)
    ((hf.comp (update_measurable i)).mul e).stronglyMeasurable).measurable
  have h2 := (StronglyMeasurable.integral_prod_right' (ν := ν) e.stronglyMeasurable).measurable
  exact h1.div h2

/-- The Gibbs average is invariant under heat-bath resampling. -/
theorem average_resample {H f : (I → G) → ℝ} (hH : Measurable H) (hf : Measurable f) {C M : ℝ}
    (hC : ∀ u, |H u| ≤ C) (hM : ∀ u, |f u| ≤ M) (i : I) :
    average (Measure.pi (fun _ : I => ν)) H (resample ν H f i) =
      average (Measure.pi (fun _ : I => ν)) H f := by
  have key : ∀ F : (I → G) → ℝ, Measurable F → (∀ u, |F u| ≤ M) →
      ∫ u, F u * Real.exp (-H u) ∂Measure.pi (fun _ : I => ν) =
      ∫ u, ∫ g, F (Function.update u i g) * Real.exp (-H (Function.update u i g)) ∂ν
        ∂Measure.pi (fun _ : I => ν) := by
    intro F hF hFM
    have hi := mul_weight_integrable (Measure.pi (fun _ : I => ν)) hH hF hC hFM
    have hp := update_preserving ν i
    have h1 := hp.integrable_comp_of_integrable hi
    conv_lhs => rw [← hp.map_eq]
    rw [integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)]
    exact integral_prod _ h1
  have hRM : ∀ u, |resample ν H f i u| ≤ M := fun u =>
    average_abs_le ν (section_measurable hH i u) (fun g => hC _) (section_measurable hf i u)
      (fun g => hM _)
  unfold average
  rw [key _ (resample_measurable ν hH hf i) hRM, key _ hf hM]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  have hid : ∀ g, resample ν H f i (Function.update u i g) = resample ν H f i u := by
    intro g
    unfold resample
    simp only [Function.update_idem]
  simp only [hid]
  rw [integral_const_mul]
  have hp := partition_pos ν (section_measurable hH i u) (fun g => hC _)
  exact div_mul_cancel₀ _ hp.ne'

omit [MeasurableSpace G] in
/-- Site-wise oscillation bounds control the total oscillation. -/
theorem total_oscillation {f : (I → G) → ℝ} {D : I → ℝ}
    (hD : ∀ u i g, |f (Function.update u i g) - f u| ≤ D i) (u v : I → G) :
    |f v - f u| ≤ ∑ i, D i := by
  classical
  have h : ∀ s : Finset I, |f (s.piecewise v u) - f u| ≤ ∑ i ∈ s, D i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert hi]
      have h1 := hD (s.piecewise v u) i (v i)
      have h2 := abs_sub_le (f (Function.update (s.piecewise v u) i (v i)))
        (f (s.piecewise v u)) (f u)
      linarith
  simpa using h Finset.univ

variable {A : Type*}

/-- Oscillation profile of a family of functions of a boundary parameter and a configuration. -/
structure Osc (F : A → (I → G) → ℝ) (D₀ : ℝ) (D : I → ℝ) : Prop where
  site : ∀ a u i g, |F a (Function.update u i g) - F a u| ≤ D i
  bdry : ∀ a a' u, |F a u - F a' u| ≤ D₀

section Contraction
variable {H : A → (I → G) → ℝ} (hH : ∀ a, Measurable (H a)) {C : ℝ} (hC : ∀ a u, |H a u| ≤ C)
  {d : I → I → ℝ} {d₀ : I → ℝ}
  (hd : ∀ a u i j, j ≠ i → ∀ h g g',
    (H a (Function.update (Function.update u j h) i g) - H a (Function.update u i g)) -
    (H a (Function.update (Function.update u j h) i g') - H a (Function.update u i g')) ≤ d i j)
  (hd₀ : ∀ a a' u i g g', (H a (Function.update u i g) - H a' (Function.update u i g)) -
    (H a (Function.update u i g') - H a' (Function.update u i g')) ≤ d₀ i)

omit [Fintype I] in
include hH hC hd hd₀ in
/-- Resampling site `i` erases its oscillation and spreads it with the influence constants. -/
theorem resample_osc {F : A → (I → G) → ℝ} (hF : ∀ a, Measurable (F a)) {M : ℝ}
    (hM : ∀ a u, |F a u| ≤ M) {D₀ : ℝ} {D : I → ℝ} (hO : Osc F D₀ D) (i : I) :
    Osc (fun a => resample ν (H a) (F a) i) (D₀ + (Real.exp (d₀ i) - 1) * D i)
      (fun j => if j = i then 0 else D j + (Real.exp (d i j) - 1) * D i) := by
  constructor
  · intro a u j h
    by_cases hj : j = i
    · subst hj
      simp only [ite_true]
      unfold resample
      simp only [Function.update_idem, sub_self, abs_zero, le_refl]
    · simp only [hj, ite_false]
      have h1 := average_sub_le ν
        (section_measurable (hH a) i (Function.update u j h)) (fun g => hC a _)
        (section_measurable (hF a) i (Function.update u j h))
        (section_measurable (hF a) i u) (fun g => hM a _) (fun g => hM a _) (e := D j)
        (fun g => by
          rw [Function.update_comm hj]
          exact hO.site a _ j h)
      have h2 := average_influence ν
        (section_measurable (hH a) i (Function.update u j h)) (section_measurable (hH a) i u)
        (section_measurable (hF a) i u) (fun g => hC a _) (fun g => hC a _)
        (hd a u i j hj h) (c := F a u) (s := D i) (fun g => hO.site a u i g)
      have h3 := abs_sub_le (resample ν (H a) (F a) i (Function.update u j h))
        (average ν (fun g => H a (Function.update (Function.update u j h) i g))
          (fun g => F a (Function.update u i g))) (resample ν (H a) (F a) i u)
      refine h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      ring
  · intro a a' u
    have h1 := average_sub_le ν
      (section_measurable (hH a) i u) (fun g => hC a _)
      (section_measurable (hF a) i u)
      (section_measurable (hF a') i u) (fun g => hM a _) (fun g => hM a' _) (e := D₀)
      (fun g => hO.bdry a a' _)
    have h2 := average_influence ν
      (section_measurable (hH a) i u) (section_measurable (hH a') i u)
      (section_measurable (hF a') i u) (fun g => hC a _) (fun g => hC a' _)
      (hd₀ a a' u i) (c := F a' u) (s := D i) (fun g => hO.site a' u i g)
    have h3 := abs_sub_le (resample ν (H a) (F a) i u)
      (average ν (fun g => H a (Function.update u i g))
        (fun g => F a' (Function.update u i g))) (resample ν (H a') (F a') i u)
    refine h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring

/-- Uniformly random site resampling. -/
def sweep (H F : (I → G) → ℝ) (u : I → G) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i, resample ν H F i u

variable [Nonempty I] {w : I → ℝ} {w₀ α : ℝ} (hw : ∀ i, 0 < w i) (hw₀ : 0 < w₀)
  (hα : α < 1) (hα₀ : 0 ≤ α) (hdn : ∀ i j, 0 ≤ d i j) (hdn₀ : ∀ i, 0 ≤ d₀ i)
  (hdob : ∀ i, w₀ * (Real.exp (d₀ i) - 1) + ∑ j, w j * (Real.exp (d i j) - 1) ≤ α * w i)

include hH hC hd hd₀ hw hw₀ hdn hdn₀ hdob in
theorem sweep_step {F : A → (I → G) → ℝ} (hF : ∀ a, Measurable (F a)) {M : ℝ}
    (hM : ∀ a u, |F a u| ≤ M) {D₀ : ℝ} {D : I → ℝ} (h₀ : 0 ≤ D₀) (hD : ∀ i, 0 ≤ D i)
    (hO : Osc F D₀ D) :
    ∃ (F' : A → (I → G) → ℝ) (D₀' : ℝ) (D' : I → ℝ), (∀ a, Measurable (F' a)) ∧
      (∀ a u, |F' a u| ≤ M) ∧ 0 ≤ D₀' ∧ (∀ i, 0 ≤ D' i) ∧ Osc F' D₀' D' ∧
      (∀ a, average (Measure.pi (fun _ : I => ν)) (H a) (F' a) =
        average (Measure.pi (fun _ : I => ν)) (H a) (F a)) ∧
      w₀ * D₀' + ∑ j, w j * D' j ≤ w₀ * D₀ + ∑ j, w j * D j -
        (1 - α) / Fintype.card I * ∑ j, w j * D j ∧
      ∑ j, w j * D' j ≤ (1 - (1 - α) / Fintype.card I) * ∑ j, w j * D j := by
  have hN : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hE : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ Real.exp x - 1 := fun hx => sub_nonneg.mpr (Real.one_le_exp hx)
  have hOi := fun i => resample_osc ν hH hC hd hd₀ hF hM hO i
  have hRm : ∀ a i, Measurable (resample ν (H a) (F a) i) := fun a i =>
    resample_measurable ν (hH a) (hF a) i
  have hRM : ∀ a i u, |resample ν (H a) (F a) i u| ≤ M := fun a i u =>
    average_abs_le ν (section_measurable (hH a) i u) (fun g => hC a _)
      (section_measurable (hF a) i u) (fun g => hM a _)
  -- averaging a uniform family of bounds
  have hav : ∀ (x b : I → ℝ), (∀ i, |x i| ≤ b i) →
      |(Fintype.card I : ℝ)⁻¹ * ∑ i, x i| ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, b i := by
    intro x b h
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => h i))) (inv_pos.mpr hN).le
  have hconst : ∀ x : ℝ, (Fintype.card I : ℝ)⁻¹ * ∑ _i : I, x = x := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  let D₀' : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i, (D₀ + (Real.exp (d₀ i) - 1) * D i)
  let D' : I → ℝ := fun j => (Fintype.card I : ℝ)⁻¹ *
    ∑ i, (if j = i then 0 else D j + (Real.exp (d i j) - 1) * D i)
  have hsumD : ∑ j, w j * D' j ≤ (Fintype.card I : ℝ)⁻¹ *
      ((Fintype.card I - 1) * ∑ j, w j * D j + ∑ i, D i * ∑ j, w j * (Real.exp (d i j) - 1)) := by
    have h1 : ∑ j, w j * D' j = (Fintype.card I : ℝ)⁻¹ *
        ∑ j, ∑ i, w j * (if j = i then 0 else D j + (Real.exp (d i j) - 1) * D i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [D', ← Finset.mul_sum]
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hN).le
    have h2 : ∀ j i, w j * (if j = i then 0 else D j + (Real.exp (d i j) - 1) * D i) ≤
        (w j * D j - if j = i then w j * D j else 0) + D i * (w j * (Real.exp (d i j) - 1)) := by
      intro j i
      by_cases h : j = i
      · simp only [h, ite_true, mul_zero, sub_self, zero_add]
        exact mul_nonneg (hD i) (mul_nonneg (hw i).le (hE (hdn i i)))
      · simp only [h, ite_false, sub_zero]
        exact le_of_eq (by ring)
    refine (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => h2 j i))).trans
      (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_comm (f := fun j i => D i * (w j * (Real.exp (d i j) - 1))), ← Finset.mul_sum]
    simp only [← Finset.mul_sum]
    ring
  have hinf : ∑ i, D i * ∑ j, w j * (Real.exp (d i j) - 1) +
      ∑ i, w₀ * ((Real.exp (d₀ i) - 1) * D i) ≤ α * ∑ j, w j * D j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := mul_le_mul_of_nonneg_left (hdob i) (hD i)
    linarith
  have hinf₀ : 0 ≤ ∑ i, w₀ * ((Real.exp (d₀ i) - 1) * D i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg hw₀.le (mul_nonneg (hE (hdn₀ i)) (hD i)))
  have hw0D : w₀ * D₀' = w₀ * D₀ +
      (Fintype.card I : ℝ)⁻¹ * ∑ i, w₀ * ((Real.exp (d₀ i) - 1) * D i) := by
    have : D₀' = D₀ + (Fintype.card I : ℝ)⁻¹ * ∑ i, (Real.exp (d₀ i) - 1) * D i := by
      simp only [D₀', Finset.sum_add_distrib, mul_add, hconst]
    rw [this, ← Finset.mul_sum]
    ring
  refine ⟨fun a => sweep ν (H a) (F a), D₀', D', fun a => ?_, fun a u => ?_, ?_, fun j => ?_,
    ⟨fun a u j h => ?_, fun a a' u => ?_⟩, fun a => ?_, ?_, ?_⟩
  · exact (Finset.measurable_fun_sum _ (fun i _ => hRm a i)).const_mul _
  · exact (hav _ (fun _ => M) (fun i => hRM a i u)).trans (hconst M).le
  · exact mul_nonneg (inv_pos.mpr hN).le (Finset.sum_nonneg (fun i _ =>
      add_nonneg h₀ (mul_nonneg (hE (hdn₀ i)) (hD i))))
  · refine mul_nonneg (inv_pos.mpr hN).le (Finset.sum_nonneg (fun i _ => ?_))
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hD j) (mul_nonneg (hE (hdn i j)) (hD i))
  · unfold sweep
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact hav _ _ (fun i => (hOi i).site a u j h)
  · unfold sweep
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact hav _ _ (fun i => (hOi i).bdry a a' u)
  · have hi : ∀ i, Integrable (fun u => resample ν (H a) (F a) i u * Real.exp (-H a u))
        (Measure.pi (fun _ : I => ν)) := fun i =>
      mul_weight_integrable _ (hH a) (hRm a i) (hC a) (hRM a i)
    have h1 : average (Measure.pi (fun _ : I => ν)) (H a) (sweep ν (H a) (F a)) =
        (Fintype.card I : ℝ)⁻¹ * ∑ i, average (Measure.pi (fun _ : I => ν)) (H a)
          (resample ν (H a) (F a) i) := by
      unfold average
      rw [← Finset.sum_div, ← integral_finsetSum _ (fun i _ => hi i), ← mul_div_assoc,
        ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
      simp only [sweep, Finset.sum_mul, mul_assoc]
    rw [h1]
    simp only [average_resample ν (hH a) (hF a) (hC a) (hM a), hconst]
  · rw [hw0D]
    have h1 := mul_le_mul_of_nonneg_left hinf (inv_pos.mpr hN).le
    have h2 : (Fintype.card I : ℝ)⁻¹ * ((Fintype.card I - 1) * ∑ j, w j * D j) +
        (Fintype.card I : ℝ)⁻¹ * (α * ∑ j, w j * D j) =
        ∑ j, w j * D j - (1 - α) / Fintype.card I * ∑ j, w j * D j := by
      field_simp
      ring
    rw [mul_add] at h1 hsumD
    linarith
  · have h1 : ∑ i, D i * ∑ j, w j * (Real.exp (d i j) - 1) ≤ α * ∑ j, w j * D j := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hN).le
    have h3 : (Fintype.card I : ℝ)⁻¹ * ((Fintype.card I - 1) * ∑ j, w j * D j) +
        (Fintype.card I : ℝ)⁻¹ * (α * ∑ j, w j * D j) =
        (1 - (1 - α) / Fintype.card I) * ∑ j, w j * D j := by
      field_simp
      ring
    rw [mul_add] at hsumD
    linarith

include hH hC hd hd₀ hw hw₀ hα hα₀ hdn hdn₀ hdob in
/-- **Dobrushin boundary decay.** The dependence of a Gibbs average on the boundary parameter is
bounded by the weighted oscillation of the observable. No constant depends on the system size. -/
theorem boundary_decay {f : (I → G) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ u, |f u| ≤ M)
    {D : I → ℝ} (hD : ∀ i, 0 ≤ D i) (hO : ∀ u i g, |f (Function.update u i g) - f u| ≤ D i)
    (a a' : A) :
    w₀ * |average (Measure.pi (fun _ : I => ν)) (H a) f -
      average (Measure.pi (fun _ : I => ν)) (H a') f| ≤ ∑ j, w j * D j := by
  have hN : (1 : ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos
  set L := ∑ j, w j * D j with hL
  set ρ := 1 - (1 - α) / Fintype.card I with hρ
  have hL0 : 0 ≤ L := Finset.sum_nonneg (fun j _ => mul_nonneg (hw j).le (hD j))
  have hq : 0 < (1 - α) / Fintype.card I := div_pos (by linarith) (by linarith)
  have hq1 : (1 - α) / Fintype.card I ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have iter : ∀ m : ℕ, ∃ (F : A → (I → G) → ℝ) (E₀ : ℝ) (E : I → ℝ), (∀ a, Measurable (F a)) ∧
      (∀ a u, |F a u| ≤ M) ∧ 0 ≤ E₀ ∧ (∀ i, 0 ≤ E i) ∧ Osc F E₀ E ∧
      (∀ a, average (Measure.pi (fun _ : I => ν)) (H a) (F a) =
        average (Measure.pi (fun _ : I => ν)) (H a) f) ∧
      w₀ * E₀ + ∑ j, w j * E j ≤ L ∧ ∑ j, w j * E j ≤ ρ ^ m * L := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun _ => f, 0, D, fun _ => hf, fun _ => hM, le_rfl, hD,
        ⟨fun _ => hO, fun _ _ _ => by simp⟩, fun _ => rfl, by simp [hL], by simp [hL]⟩
    | succ m ih =>
      obtain ⟨F, E₀, E, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
      obtain ⟨F', E₀', E', k1, k2, k3, k4, k5, k6, k7, k8⟩ :=
        sweep_step ν hH hC hd hd₀ hw hw₀ hdn hdn₀ hdob h1 h2 h3 h4 h5
      have hE0 : 0 ≤ ∑ j, w j * E j := Finset.sum_nonneg (fun j _ => mul_nonneg (hw j).le (h4 j))
      refine ⟨F', E₀', E', k1, k2, k3, k4, k5, fun a => (k6 a).trans (h6 a), ?_, ?_⟩
      · have := mul_nonneg hq.le hE0
        linarith
      · refine k8.trans ((mul_le_mul_of_nonneg_left h8 hρ0).trans (le_of_eq ?_))
        rw [pow_succ]
        ring
  have hG : Nonempty G := nonempty_of_isProbabilityMeasure ν
  let u : I → G := fun _ => hG.some
  let κ : ℝ := ∑ i, (w i)⁻¹
  have hκ : 0 ≤ κ := Finset.sum_nonneg (fun i _ => (inv_pos.mpr (hw i)).le)
  have hm : ∀ m : ℕ, w₀ * |average (Measure.pi (fun _ : I => ν)) (H a) f -
      average (Measure.pi (fun _ : I => ν)) (H a') f| ≤ L + 2 * w₀ * κ * (ρ ^ m * L) := by
    intro m
    obtain ⟨F, E₀, E, h1, h2, h3, h4, h5, h6, h7, h8⟩ := iter m
    have hE : ∑ i, E i ≤ κ * (ρ ^ m * L) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 hκ)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h9 : w i * E i ≤ ∑ j, w j * E j := Finset.single_le_sum
        (f := fun j => w j * E j) (fun j _ => mul_nonneg (hw j).le (h4 j)) (Finset.mem_univ i)
      rw [inv_mul_eq_div, le_div_iff₀ (hw i)]
      linarith
    have near : ∀ b, |average (Measure.pi (fun _ : I => ν)) (H b) (F b) - F b u| ≤ ∑ i, E i :=
      fun b => average_near _ (hH b) (hC b) (h1 b) (h2 b) (h2 b u)
        (fun v => total_oscillation (h5.site b) u v)
    rw [← h6 a, ← h6 a']
    have t1 := near a
    have t2 := near a'
    have t3 := h5.bdry a a' u
    have t4 : |average (Measure.pi (fun _ : I => ν)) (H a) (F a) -
        average (Measure.pi (fun _ : I => ν)) (H a') (F a')| ≤ E₀ + 2 * ∑ i, E i := by
      rw [abs_le] at *
      constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
    have hE0 : 0 ≤ ∑ j, w j * E j := Finset.sum_nonneg (fun j _ => mul_nonneg (hw j).le (h4 j))
    have t5 := mul_le_mul_of_nonneg_left t4 hw₀.le
    have t6 := mul_le_mul_of_nonneg_left hE hw₀.le
    linarith
  have hlim : Tendsto (fun m : ℕ => L + 2 * w₀ * κ * (ρ ^ m * L)) atTop (𝓝 L) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const L).const_mul (2 * w₀ * κ)
    simpa using this.const_add L
  exact ge_of_tendsto' hlim hm
end Contraction
#print axioms boundary_decay

/-! Specialization to sums of bounded terms, each touching at most four sites. -/
section Plaquettes
variable [Nonempty I] {P : Type*} [Fintype P] {φ : P → A → (I → G) → ℝ}
  (hφ : ∀ p a, Measurable (φ p a)) (hφ₀ : ∀ p a u, 0 ≤ φ p a u) (hφ₂ : ∀ p a u, φ p a u ≤ 2)
  {pos : P → Fin 4 → Option I} {bd : P → Prop}
  (hloc : ∀ p a u i g, (∀ m, pos p m ≠ some i) → φ p a (Function.update u i g) = φ p a u)
  (hbd : ∀ p a a' u, ¬ bd p → φ p a u = φ p a' u)

variable {q β r : ℝ} (hq : ∀ i, ∑ p, inc pos p i ≤ q) (hβ : 0 ≤ β) (hr : 0 < r) (hr1 : r ≤ 1)
  (hsmall : 80 * q * β ≤ r) {w : I → ℝ} {w₀ : ℝ} (hw : ∀ i, 0 < w i) (hw₀ : 0 < w₀)
  (hww : ∀ p m m' i j, pos p m = some i → pos p m' = some j → r * w j ≤ w i)
  (hww₀ : ∀ p m i, bd p → pos p m = some i → r * w₀ ≤ w i)

include hφ hφ₀ hφ₂ hloc hbd hq hβ hr hr1 hsmall hw hw₀ hww hww₀ in
/-- **Volume-free decay for weak plaquette interactions.** If every site lies in at most `q`
terms and `80 q β ≤ r`, boundary influence decays with the weights. -/
theorem plaquette_boundary_decay {f : (I → G) → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ u, |f u| ≤ M) {D : I → ℝ} (hD : ∀ i, 0 ≤ D i)
    (hO : ∀ u i g, |f (Function.update u i g) - f u| ≤ D i) (a a' : A) :
    w₀ * |average (Measure.pi (fun _ : I => ν)) (fun u => β * ∑ p, φ p a u) f -
      average (Measure.pi (fun _ : I => ν)) (fun u => β * ∑ p, φ p a' u) f| ≤
      ∑ j, w j * D j := by
  classical
  let b : P → ℝ := fun p => if bd p then 1 else 0
  have hb0 : ∀ p, 0 ≤ b p := fun p => by simp only [b]; split_ifs <;> norm_num
  have hb1 : ∀ p, b p ≤ 1 := fun p => by simp only [b]; split_ifs <;> norm_num
  let d : I → I → ℝ := fun i j => β * ∑ p, 4 * (inc pos p i * inc pos p j)
  let d₀ : I → ℝ := fun i => β * ∑ p, 4 * (inc pos p i * b p)
  have hi0 : ∀ p i, 0 ≤ inc pos p i := inc_nonneg
  have hi1 : ∀ p i, inc pos p i ≤ 1 := inc_le_one
  have hinc : ∀ {p i}, (¬ ∃ m, pos p m = some i) → inc pos p i = 0 := fun h => by
    unfold inc; rw [ite_eq_right h]
  have hinc1 : ∀ {p i}, (∃ m, pos p m = some i) → inc pos p i = 1 := fun h => by
    unfold inc; rw [ite_eq_left h]
  have hloc' : ∀ {p i}, (¬ ∃ m, pos p m = some i) → ∀ a u g,
      φ p a (Function.update u i g) = φ p a u := fun h a u g =>
    hloc _ a u _ g (fun m hm => h ⟨m, hm⟩)
  have hdn : ∀ i j, 0 ≤ d i j := fun i j => mul_nonneg hβ (Finset.sum_nonneg (fun p _ =>
    mul_nonneg (by norm_num) (mul_nonneg (hi0 p i) (hi0 p j))))
  have hdn₀ : ∀ i, 0 ≤ d₀ i := fun i => mul_nonneg hβ (Finset.sum_nonneg (fun p _ =>
    mul_nonneg (by norm_num) (mul_nonneg (hi0 p i) (hb0 p))))
  have hbound : ∀ i (c : P → ℝ), (∀ p, 0 ≤ c p) → (∀ p, c p ≤ 1) →
      β * ∑ p, 4 * (inc pos p i * c p) ≤ 1 := by
    intro i c hc0 hc1
    have h1 : ∑ p, 4 * (inc pos p i * c p) ≤ 4 * q := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hq i)) (by norm_num)
      exact Finset.sum_le_sum (fun p _ => mul_le_of_le_one_right (hi0 p i) (hc1 p))
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    nlinarith
  have hexp : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp x - 1 ≤ 2 * x := by
    intro x h0 h1
    have h := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg h0])
    rw [abs_of_nonneg h0] at h
    exact (le_abs_self _).trans h
  have hdob : ∀ i, w₀ * (Real.exp (d₀ i) - 1) + ∑ j, w j * (Real.exp (d i j) - 1) ≤
      (1 / 2) * w i := by
    intro i
    have e₀ := hexp (d₀ i) (hdn₀ i) (hbound i b hb0 hb1)
    have e₁ : ∀ j, Real.exp (d i j) - 1 ≤ 2 * d i j := fun j =>
      hexp (d i j) (hdn i j) (hbound i (fun p => inc pos p j) (fun p => hi0 p j) (fun p => hi1 p j))
    have t₀ : r * (w₀ * d₀ i) ≤ 4 * β * q * w i := by
      have h : ∀ p, r * (w₀ * (4 * (inc pos p i * b p))) ≤ 4 * inc pos p i * w i := by
        intro p
        by_cases h1 : ∃ m, pos p m = some i
        · by_cases h2 : bd p
          · obtain ⟨m, hm⟩ := h1
            have h3 := hww₀ p m i h2 hm
            rw [hinc1 ⟨m, hm⟩]
            simp only [b, ite_eq_left h2]
            linarith
          · rw [hinc1 h1]
            simp only [b, ite_eq_right h2]
            linarith [hw i]
        · rw [hinc h1]
          simp
      calc r * (w₀ * d₀ i) = β * ∑ p, r * (w₀ * (4 * (inc pos p i * b p))) := by
            simp only [d₀, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun p _ => by ring)
        _ ≤ β * ∑ p, 4 * inc pos p i * w i :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => h p)) hβ
        _ = 4 * β * w i * ∑ p, inc pos p i := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun p _ => by ring)
        _ ≤ 4 * β * w i * q := mul_le_mul_of_nonneg_left (hq i)
            (mul_nonneg (mul_nonneg (by norm_num) hβ) (hw i).le)
        _ = _ := by ring
    have t₁ : r * ∑ j, w j * d i j ≤ 16 * β * q * w i := by
      have h : ∀ p j, r * (w j * (4 * (inc pos p i * inc pos p j))) ≤
          4 * inc pos p i * w i * inc pos p j := by
        intro p j
        by_cases h1 : ∃ m, pos p m = some i
        · by_cases h2 : ∃ m, pos p m = some j
          · obtain ⟨m, hm⟩ := h1
            obtain ⟨m', hm'⟩ := h2
            have h3 := hww p m m' i j hm hm'
            rw [hinc1 ⟨m, hm⟩, hinc1 ⟨m', hm'⟩]
            linarith
          · rw [hinc h2]
            simp
        · rw [hinc h1]
          simp
      calc r * ∑ j, w j * d i j
          = β * ∑ p, ∑ j, r * (w j * (4 * (inc pos p i * inc pos p j))) := by
            rw [Finset.sum_comm]
            simp only [d, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun p _ => by ring))
        _ ≤ β * ∑ p, ∑ j, 4 * inc pos p i * w i * inc pos p j :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun j _ => h p j))) hβ
        _ ≤ β * ∑ p, 4 * inc pos p i * w i * 4 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => ?_)) hβ
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_inc_le p)
              (mul_nonneg (mul_nonneg (by norm_num) (hi0 p i)) (hw i).le)
        _ = 16 * β * w i * ∑ p, inc pos p i := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun p _ => by ring)
        _ ≤ 16 * β * w i * q := mul_le_mul_of_nonneg_left (hq i)
            (mul_nonneg (mul_nonneg (by norm_num) hβ) (hw i).le)
        _ = _ := by ring
    have s₀ := mul_le_mul_of_nonneg_left e₀ hw₀.le
    have s₁ : ∑ j, w j * (Real.exp (d i j) - 1) ≤ 2 * ∑ j, w j * d i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have := mul_le_mul_of_nonneg_left (e₁ j) (hw j).le
      linarith
    have s₂ : r * (w₀ * (Real.exp (d₀ i) - 1) + ∑ j, w j * (Real.exp (d i j) - 1)) ≤
        r * ((1 / 2) * w i) := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add s₀ s₁) hr.le
      have h2 := mul_le_mul_of_nonneg_right hsmall (hw i).le
      linarith
    exact le_of_mul_le_mul_left s₂ hr
  have hHm : ∀ a, Measurable (fun u => β * ∑ p, φ p a u) := fun a =>
    (Finset.measurable_fun_sum _ (fun p _ => hφ p a)).const_mul β
  have hHb : ∀ a u, |β * ∑ p, φ p a u| ≤ β * ∑ _p : P, 2 := by
    intro a u
    rw [abs_of_nonneg (mul_nonneg hβ (Finset.sum_nonneg (fun p _ => hφ₀ p a u)))]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => hφ₂ p a u)) hβ
  refine boundary_decay ν (H := fun a u => β * ∑ p, φ p a u) hHm hHb (d := d) (d₀ := d₀)
    ?_ ?_ hw hw₀ (α := 1 / 2) (by norm_num) (by norm_num) hdn hdn₀ hdob hf hM hD hO a a'
  · intro a u i j hij h g g'
    simp only [d, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => ?_)) hβ
    by_cases h1 : ∃ m, pos p m = some i
    · by_cases h2 : ∃ m, pos p m = some j
      · rw [hinc1 h1, hinc1 h2]
        have b1 := hφ₂ p a (Function.update (Function.update u j h) i g)
        have b2 := hφ₀ p a (Function.update u i g)
        have b3 := hφ₀ p a (Function.update (Function.update u j h) i g')
        have b4 := hφ₂ p a (Function.update u i g')
        linarith
      · rw [hinc h2, Function.update_comm hij, Function.update_comm hij, hloc' h2, hloc' h2]
        simp
    · rw [hinc h1, hloc' h1, hloc' h1, hloc' h1, hloc' h1]
      simp
  · intro a a' u i g g'
    simp only [d₀, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => ?_)) hβ
    by_cases h1 : ∃ m, pos p m = some i
    · by_cases h2 : bd p
      · rw [hinc1 h1]
        simp only [b, ite_eq_left h2]
        have b1 := hφ₂ p a (Function.update u i g)
        have b2 := hφ₀ p a' (Function.update u i g)
        have b3 := hφ₀ p a (Function.update u i g')
        have b4 := hφ₂ p a' (Function.update u i g')
        linarith
      · simp only [b, ite_eq_right h2]
        rw [hbd p a a' _ h2, hbd p a a' _ h2]
        simp
    · rw [hinc h1, hloc' h1, hloc' h1, hloc' h1, hloc' h1]
      simp
end Plaquettes
#print axioms plaquette_boundary_decay
end
end AxiomWilsonStationaryCandidate.OneSiteGibbs

/-! P2.SLAB The actual Wilson weight on `n` consecutive time slabs, as a finite Gibbs system whose
boundary parameter is the initial slice. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩

theorem spatialNext_injective (k : Fin 3 → Nat) (i : Fin 3) :
    Function.Injective (fun x : SpatialSite k => spatialNext k x i) := by
  intro x y h
  funext j
  by_cases hj : j = i
  · subst hj
    have h1 := congrArg Fin.val (congrFun h j)
    simp only [spatialNext_at_value, Nat.succ_eq_add_one] at h1
    have h2 : (x j).val ≡ (y j).val [MOD period k j] := Nat.ModEq.add_right_cancel' 1 h1
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 (x j).isLt (y j).isLt)
  · have h1 := congrFun h j
    simpa only [spatialNext_other k _ i j hj] using h1

/-- Links created in one time step: the new spatial slice and the temporal links leading to it. -/
abbrev SlabSite (k : Fin 3 → Nat) := (SpatialSite k × Fin 3) ⊕ SpatialSite k
abbrev SlabIndex (k : Fin 3 → Nat) (n : Nat) := Fin n × SlabSite k
abbrev SlabConfig (k : Fin 3 → Nat) (n : Nat) := SlabIndex k n → SU2
abbrev slabHaar (k : Fin 3 → Nat) (n : Nat) : Measure (SlabConfig k n) :=
  Measure.pi (fun _ : SlabIndex k n => su2NormalizedHaar)

/-- Slice `s` of a slab configuration; slice zero is the boundary slice. -/
def slabSlice (k : Fin 3 → Nat) (n : Nat) (a : Omega k) (u : SlabConfig k n) :
    Fin (n + 1) → Omega k := Fin.cons a (fun s l => u (s, .inl l))
def slabTemporal (k : Fin 3 → Nat) (n : Nat) (u : SlabConfig k n) (s : Fin n) : TemporalSlice k :=
  fun z => u (s, .inr z)

def stepEnergy (k : Fin 3 → Nat) (a : Omega k) (V : TemporalSlice k) (b : Omega k) : ℝ :=
  sliceAction k a / 2 + stepAction k a V b + sliceAction k b / 2

def slabEnergy (k : Fin 3 → Nat) (n : Nat) (a : Omega k) (u : SlabConfig k n) : ℝ :=
  ∑ s : Fin n, stepEnergy k (slabSlice k n a u s.castSucc) (slabTemporal k n u s)
    (slabSlice k n a u s.succ)

theorem slabSlice_measurable (k : Fin 3 → Nat) (n : Nat) (s : Fin (n + 1)) :
    Measurable (fun q : Omega k × SlabConfig k n => slabSlice k n q.1 q.2 s) := by
  refine Fin.cases ?_ (fun s => ?_) s
  · exact measurable_fst
  · exact Measurable.of_eval (fun l => (measurable_pi_apply (s, Sum.inl l)).comp measurable_snd)

theorem stepEnergy_measurable (k : Fin 3 → Nat) :
    Measurable (fun q : (Omega k × Omega k) × TemporalSlice k => stepEnergy k q.1.1 q.2 q.1.2) :=
  ((((sliceAction_continuous k).measurable.comp (measurable_fst.comp measurable_fst)).div_const 2).add
    (stepAction_continuous k).measurable).add
    (((sliceAction_continuous k).measurable.comp (measurable_snd.comp measurable_fst)).div_const 2)

theorem slabEnergy_measurable (k : Fin 3 → Nat) (n : Nat) :
    Measurable (fun q : Omega k × SlabConfig k n => slabEnergy k n q.1 q.2) := by
  unfold slabEnergy
  refine Finset.measurable_fun_sum _ (fun s _ => ?_)
  have h : Measurable (fun q : Omega k × SlabConfig k n => slabTemporal k n q.2 s) :=
    Measurable.of_eval (fun z => (measurable_pi_apply (s, Sum.inr z)).comp measurable_snd)
  have h1 := slabSlice_measurable k n s.castSucc
  have h2 := slabSlice_measurable k n s.succ
  generalize slabSlice k n = S at h1 h2 ⊢
  have h3 : Measurable (fun q : Omega k × SlabConfig k n =>
      ((S q.1 q.2 s.castSucc, S q.1 q.2 s.succ), slabTemporal k n q.2 s)) :=
    Measurable.prodMk (Measurable.prodMk h1 h2) h
  exact Measurable.comp
    (g := fun q : (Omega k × Omega k) × TemporalSlice k => stepEnergy k q.1.1 q.2 q.1.2)
    (f := fun q : Omega k × SlabConfig k n =>
      ((S q.1 q.2 s.castSucc, S q.1 q.2 s.succ), slabTemporal k n q.2 s))
    (stepEnergy_measurable k) h3

theorem stepEnergy_nonneg (k : Fin 3 → Nat) (a : Omega k) (V : TemporalSlice k) (b : Omega k) :
    0 ≤ stepEnergy k a V b := by
  have h1 := (sliceAction_bounds k a).1
  have h2 := (sliceAction_bounds k b).1
  have h3 := (stepAction_bounds k a V b).1
  unfold stepEnergy
  linarith

theorem slabEnergy_nonneg (k : Fin 3 → Nat) (n : Nat) (a : Omega k) (u : SlabConfig k n) :
    0 ≤ slabEnergy k n a u := Finset.sum_nonneg (fun _ _ => stepEnergy_nonneg k _ _ _)

/-- Prepend one time step to a slab configuration. -/
def slabCons (k : Fin 3 → Nat) (n : Nat) (q : (Omega k × TemporalSlice k) × SlabConfig k n) :
    SlabConfig k (n + 1) := fun i =>
  Fin.cases (motive := fun _ => SU2) (Sum.elim q.1.1 q.1.2 i.2) (fun s => q.2 (s, i.2)) i.1

theorem slabCons_measurable (k : Fin 3 → Nat) (n : Nat) : Measurable (slabCons k n) := by
  refine Measurable.of_eval (fun i => ?_)
  rcases i with ⟨s, x⟩
  refine Fin.cases ?_ (fun s => ?_) s
  · rcases x with l | z
    · exact (measurable_pi_apply l).comp (measurable_fst.comp measurable_fst)
    · exact (measurable_pi_apply z).comp (measurable_snd.comp measurable_fst)
  · exact (measurable_pi_apply (s, x)).comp measurable_snd

theorem slabCons_haar_preserving (k : Fin 3 → Nat) (n : Nat) :
    MeasurePreserving (slabCons k n) (((sliceHaar k).prod (temporalHaar k)).prod (slabHaar k n))
      (slabHaar k (n + 1)) := by
  refine ⟨slabCons_measurable k n, ?_⟩
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (slabCons_measurable k n) (MeasurableSet.univ_pi hs)]
  have hp : slabCons k n ⁻¹' (Set.univ.pi s) =
      ((Set.univ.pi (fun l : SpatialLink k => s (0, .inl l))) ×ˢ
        (Set.univ.pi (fun z : SpatialSite k => s (0, .inr z)))) ×ˢ
      (Set.univ.pi (fun i : SlabIndex k n => s (i.1.succ, i.2))) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · exact fun h => ⟨⟨fun l => h (0, .inl l), fun z => h (0, .inr z)⟩,
        fun i => h (i.1.succ, i.2)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ ⟨t, x⟩
      refine Fin.cases ?_ (fun t => ?_) t
      · rcases x with l | z
        · exact h1 l
        · exact h2 z
      · exact h3 (t, x)
  rw [hp, Measure.prod_prod, Measure.prod_prod]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type (f := fun i : SlabIndex k (n + 1) => su2NormalizedHaar (s i)),
    Fin.prod_univ_succ, Fintype.prod_sum_type,
    Fintype.prod_prod_type (f := fun i : SlabIndex k n => su2NormalizedHaar (s (i.1.succ, i.2)))]

theorem slabSlice_cons (k : Fin 3 → Nat) (n : Nat) (a b : Omega k) (V : TemporalSlice k)
    (u : SlabConfig k n) (s : Fin (n + 1)) :
    slabSlice k (n + 1) a (slabCons k n ((b, V), u)) s.succ = slabSlice k n b u s := by
  refine Fin.cases ?_ (fun s => ?_) s
  · rfl
  · rfl

theorem slabEnergy_cons (k : Fin 3 → Nat) (n : Nat) (a b : Omega k) (V : TemporalSlice k)
    (u : SlabConfig k n) :
    slabEnergy k (n + 1) a (slabCons k n ((b, V), u)) = stepEnergy k a V b + slabEnergy k n b u := by
  unfold slabEnergy
  rw [Fin.sum_univ_succ]
  have h1 : slabSlice k (n + 1) a (slabCons k n ((b, V), u)) (0 : Fin (n + 1)).castSucc = a := rfl
  have h2 : slabSlice k (n + 1) a (slabCons k n ((b, V), u)) (0 : Fin (n + 1)).succ = b :=
    slabSlice_cons k n a b V u 0
  have h3 : slabTemporal k (n + 1) (slabCons k n ((b, V), u)) 0 = V := rfl
  have h4 : ∀ s : Fin n, slabTemporal k (n + 1) (slabCons k n ((b, V), u)) s.succ =
      slabTemporal k n u s := fun _ => rfl
  have h5 : ∀ s : Fin n, slabSlice k (n + 1) a (slabCons k n ((b, V), u)) s.succ.castSucc =
      slabSlice k n b u s.castSucc := fun s => slabSlice_cons k n a b V u s.castSucc
  rw [h1, h2, h3]
  refine congrArg (fun x => stepEnergy k a V b + x) (Finset.sum_congr rfl (fun s _ => ?_))
  rw [h4, h5, slabSlice_cons k n a b V u s.succ]

/-- Unnormalized expectation of a function of the last slice. -/
def slabIntegral (k : Fin 3 → Nat) (β : ℝ) (n : Nat) (f : Omega k → ℝ) (a : Omega k) : ℝ :=
  ∫ u, f (slabSlice k n a u (Fin.last n)) * Real.exp (-(β * slabEnergy k n a u)) ∂slabHaar k n

theorem slabIntegrand_measurable (k : Fin 3 → Nat) (β : ℝ) (n : Nat) {f : Omega k → ℝ}
    (hf : Measurable f) : Measurable (fun q : Omega k × SlabConfig k n =>
      f (slabSlice k n q.1 q.2 (Fin.last n)) * Real.exp (-(β * slabEnergy k n q.1 q.2))) := by
  have h1 := slabSlice_measurable k n (Fin.last n)
  have h2 := slabEnergy_measurable k n
  generalize slabSlice k n = S at h1 ⊢
  generalize slabEnergy k n = E at h2 ⊢
  have h3 : Measurable (fun q : Omega k × SlabConfig k n => f (S q.1 q.2 (Fin.last n))) :=
    Measurable.comp (g := f) hf h1
  have h4 : Measurable (fun q : Omega k × SlabConfig k n => Real.exp (-(β * E q.1 q.2))) :=
    Measurable.comp (g := Real.exp) Real.measurable_exp (h2.const_mul β).neg
  exact h3.mul h4

theorem slabIntegrand_bound (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (n : Nat) {f : Omega k → ℝ}
    {M : ℝ} (hM : ∀ a, |f a| ≤ M) (a : Omega k) (u : SlabConfig k n) :
    ‖f (slabSlice k n a u (Fin.last n)) * Real.exp (-(β * slabEnergy k n a u))‖ ≤ M := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have h : Real.exp (-(β * slabEnergy k n a u)) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hβ (slabEnergy_nonneg k n a u)))
  exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (hM _)

set_option maxHeartbeats 1000000 in
/-- One time step of the slab integral is one application of the actual transfer kernel. -/
theorem slabIntegral_succ (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (n : Nat) {f : Omega k → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ a, |f a| ≤ M) (a : Omega k) :
    slabIntegral k β (n + 1) f a =
      ∫ b, transferKernel k β a b * slabIntegral k β n f b ∂sliceHaar k := by
  have hp := slabCons_haar_preserving k n
  have hm := (slabIntegrand_measurable k β (n + 1) hf).comp
    (measurable_const (a := a) |>.prodMk measurable_id)
  have hm' : Measurable (fun u : SlabConfig k (n + 1) =>
      f (slabSlice k (n + 1) a u (Fin.last (n + 1))) *
        Real.exp (-(β * slabEnergy k (n + 1) a u))) := hm
  have hi : Integrable (fun u : SlabConfig k (n + 1) =>
      f (slabSlice k (n + 1) a u (Fin.last (n + 1))) *
        Real.exp (-(β * slabEnergy k (n + 1) a u))) (slabHaar k (n + 1)) :=
    Integrable.of_bound hm'.aestronglyMeasurable M
      (Filter.Eventually.of_forall (slabIntegrand_bound k β hβ (n + 1) hM a))
  have hi2 := hp.integrable_comp_of_integrable hi
  have hfac : ∀ (b : Omega k) (V : TemporalSlice k) (u : SlabConfig k n),
      f (slabSlice k (n + 1) a (slabCons k n ((b, V), u)) (Fin.last (n + 1))) *
        Real.exp (-(β * slabEnergy k (n + 1) a (slabCons k n ((b, V), u)))) =
      stepWeight k β a V b * (f (slabSlice k n b u (Fin.last n)) *
        Real.exp (-(β * slabEnergy k n b u))) := by
    intro b V u
    have h1 : slabSlice k (n + 1) a (slabCons k n ((b, V), u)) (Fin.last (n + 1)) =
        slabSlice k n b u (Fin.last n) := slabSlice_cons k n a b V u (Fin.last n)
    have h2 : stepWeight k β a V b = Real.exp (-(β * stepEnergy k a V b)) := by
      unfold stepWeight stepEnergy
      rw [neg_mul]
    rw [h1, h2, slabEnergy_cons, mul_add, neg_add, Real.exp_add]
    ring
  unfold slabIntegral
  conv_lhs => rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable hm'.aestronglyMeasurable]
  refine (integral_prod _ hi2).trans ?_
  refine (integral_prod _ hi2.integral_prod_left).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall (fun b => ?_))
  change ∫ V, ∫ u, f (slabSlice k (n + 1) a (slabCons k n ((b, V), u)) (Fin.last (n + 1))) *
        Real.exp (-(β * slabEnergy k (n + 1) a (slabCons k n ((b, V), u)))) ∂slabHaar k n
        ∂temporalHaar k = transferKernel k β a b * _
  simp only [hfac, integral_const_mul, integral_mul_const]
  rfl

theorem slabIntegral_zero (k : Fin 3 → Nat) (β : ℝ) (f : Omega k → ℝ) (a : Omega k) :
    slabIntegral k β 0 f a = f a := by
  unfold slabIntegral
  have h : ∀ u : SlabConfig k 0, f (slabSlice k 0 a u (Fin.last 0)) *
      Real.exp (-(β * slabEnergy k 0 a u)) = f a := by
    intro u
    have h1 : slabEnergy k 0 a u = 0 := by
      unfold slabEnergy
      exact Finset.sum_empty
    have h2 : slabSlice k 0 a u (Fin.last 0) = a := rfl
    rw [h1, h2, mul_zero, neg_zero, Real.exp_zero, mul_one]
  simp only [h]
  rw [integral_const, probReal_univ, one_smul]

/-- On an eigenfunction of the kernel, the slab integral multiplies by a power. -/
theorem slabIntegral_eigen (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) {f : Omega k → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ a, |f a| ≤ M) {m : ℝ}
    (he : ∀ a, ∫ b, transferKernel k β a b * f b ∂sliceHaar k = m * f a) (n : Nat) (a : Omega k) :
    slabIntegral k β n f a = m ^ n * f a := by
  induction n generalizing a with
  | zero => rw [slabIntegral_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [slabIntegral_succ k β hβ n hf hM]
    simp only [ih]
    have h : (fun b => transferKernel k β a b * (m ^ n * f b)) =
        fun b => m ^ n * (transferKernel k β a b * f b) := by
      funext b
      ring
    rw [h, integral_const_mul, he, pow_succ]
    ring

/-! Plaquette decomposition of the slab energy. -/
abbrev PlaqLabel := (Bool × Fin 3 × Fin 3) ⊕ Fin 3
abbrev SlabPlaq (k : Fin 3 → Nat) (n : Nat) := (Fin n × SpatialSite k) × PlaqLabel

/-- The slab site carrying a spatial link of slice `t`; none for the boundary slice. -/
def linkSite (k : Fin 3 → Nat) (n : Nat) (t : Fin (n + 1)) (l : SpatialSite k × Fin 3) :
    Option (SlabIndex k n) :=
  Fin.cases (motive := fun _ => Option (SlabIndex k n)) none (fun s => some (s, .inl l)) t

def endSlice (n : Nat) (s : Fin n) (e : Bool) : Fin (n + 1) := if e then s.succ else s.castSucc

def slabPos (k : Fin 3 → Nat) (n : Nat) (p : SlabPlaq k n) : Fin 4 → Option (SlabIndex k n) :=
  match p.2 with
  | .inl (e, i, j) => ![linkSite k n (endSlice n p.1.1 e) (p.1.2, i),
      linkSite k n (endSlice n p.1.1 e) (spatialNext k p.1.2 i, j),
      linkSite k n (endSlice n p.1.1 e) (spatialNext k p.1.2 j, i),
      linkSite k n (endSlice n p.1.1 e) (p.1.2, j)]
  | .inr i => ![linkSite k n p.1.1.castSucc (p.1.2, i), some (p.1.1, .inr (spatialNext k p.1.2 i)),
      linkSite k n p.1.1.succ (p.1.2, i), some (p.1.1, .inr p.1.2)]

def slabTerm (k : Fin 3 → Nat) (n : Nat) (p : SlabPlaq k n) (a : Omega k) (u : SlabConfig k n) : ℝ :=
  match p.2 with
  | .inl (e, i, j) => if i.val < j.val then
      su2Defect (slabSlice k n a u (endSlice n p.1.1 e) (p.1.2, i) *
        slabSlice k n a u (endSlice n p.1.1 e) (spatialNext k p.1.2 i, j) *
        (slabSlice k n a u (endSlice n p.1.1 e) (spatialNext k p.1.2 j, i))⁻¹ *
        (slabSlice k n a u (endSlice n p.1.1 e) (p.1.2, j))⁻¹) / 2 else 0
  | .inr i => su2Defect (slabSlice k n a u p.1.1.castSucc (p.1.2, i) *
      slabTemporal k n u p.1.1 (spatialNext k p.1.2 i) *
      (slabSlice k n a u p.1.1.succ (p.1.2, i))⁻¹ * (slabTemporal k n u p.1.1 p.1.2)⁻¹)

theorem slabEnergy_eq_sum_terms (k : Fin 3 → Nat) (n : Nat) (a : Omega k) (u : SlabConfig k n) :
    slabEnergy k n a u = ∑ p, slabTerm k n p a u := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  unfold slabEnergy
  refine Finset.sum_congr rfl (fun s _ => ?_)
  unfold stepEnergy sliceAction stepAction
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [slabTerm, endSlice, ite_true, Bool.false_eq_true, ite_false, Finset.sum_div, ite_div,
    zero_div]
  ring

theorem slabTerm_bounds (k : Fin 3 → Nat) (n : Nat) (p : SlabPlaq k n) (a : Omega k)
    (u : SlabConfig k n) : 0 ≤ slabTerm k n p a u ∧ slabTerm k n p a u ≤ 2 := by
  have hd : ∀ U : SU2, 0 ≤ su2Defect U ∧ su2Defect U ≤ 2 := su2_trace_defect_bounded
  rcases p with ⟨⟨s, z⟩, ⟨e, i, j⟩ | i⟩
  · simp only [slabTerm]
    split_ifs
    · have h := hd (slabSlice k n a u (endSlice n s e) (z, i) *
        slabSlice k n a u (endSlice n s e) (spatialNext k z i, j) *
        (slabSlice k n a u (endSlice n s e) (spatialNext k z j, i))⁻¹ *
        (slabSlice k n a u (endSlice n s e) (z, j))⁻¹)
      constructor <;> linarith [h.1, h.2]
    · norm_num
  · exact hd _

theorem slabTerm_measurable (k : Fin 3 → Nat) (n : Nat) (p : SlabPlaq k n) (a : Omega k) :
    Measurable (slabTerm k n p a) := by
  have hs : ∀ t l, Continuous (fun u : SlabConfig k n => slabSlice k n a u t l) := by
    intro t l
    refine Fin.cases ?_ (fun s => ?_) t
    · exact continuous_const
    · exact continuous_apply (s, Sum.inl l)
  have ht : ∀ s z, Continuous (fun u : SlabConfig k n => slabTemporal k n u s z) :=
    fun s z => continuous_apply (s, Sum.inr z)
  rcases p with ⟨⟨s, z⟩, ⟨e, i, j⟩ | i⟩
  · by_cases h : i.val < j.val
    · have e1 : slabTerm k n ((s, z), Sum.inl (e, i, j)) a = fun u =>
          su2Defect (slabSlice k n a u (endSlice n s e) (z, i) *
            slabSlice k n a u (endSlice n s e) (spatialNext k z i, j) *
            (slabSlice k n a u (endSlice n s e) (spatialNext k z j, i))⁻¹ *
            (slabSlice k n a u (endSlice n s e) (z, j))⁻¹) / 2 := by
        funext u
        simp only [slabTerm, h, ite_true]
      rw [e1]
      exact ((su2Defect_word_continuous (hs _ _) (hs _ _) (hs _ _) (hs _ _)).div_const 2).measurable
    · have e1 : slabTerm k n ((s, z), Sum.inl (e, i, j)) a = fun _ => 0 := by
        funext u
        simp only [slabTerm, h, ite_false]
      rw [e1]
      exact measurable_const
  · exact (su2Defect_word_continuous (hs _ _) (ht _ _) (hs _ _) (ht _ _)).measurable

theorem slabSlice_update (k : Fin 3 → Nat) (n : Nat) (a : Omega k) (u : SlabConfig k n)
    (i : SlabIndex k n) (g : SU2) (t : Fin (n + 1)) (l : SpatialSite k × Fin 3)
    (h : linkSite k n t l ≠ some i) :
    slabSlice k n a (Function.update u i g) t l = slabSlice k n a u t l := by
  revert h
  refine Fin.cases (fun _ => rfl) (fun s h => ?_) t
  have h1 : (s, Sum.inl l) ≠ i := fun e => h (congrArg some e)
  exact Function.update_of_ne h1 _ _

theorem slabTerm_local (k : Fin 3 → Nat) (n : Nat) (p : SlabPlaq k n) (a : Omega k)
    (u : SlabConfig k n) (i : SlabIndex k n) (g : SU2) (h : ∀ m, slabPos k n p m ≠ some i) :
    slabTerm k n p a (Function.update u i g) = slabTerm k n p a u := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rcases p with ⟨⟨s, z⟩, ⟨e, c, d⟩ | c⟩
  · simp only [slabTerm]
    rw [slabSlice_update k n a u i g (endSlice n s e) (z, c) h0,
      slabSlice_update k n a u i g (endSlice n s e) (spatialNext k z c, d) h1,
      slabSlice_update k n a u i g (endSlice n s e) (spatialNext k z d, c) h2,
      slabSlice_update k n a u i g (endSlice n s e) (z, d) h3]
  · simp only [slabTerm]
    have t1 : slabTemporal k n (Function.update u i g) s (spatialNext k z c) =
        slabTemporal k n u s (spatialNext k z c) :=
      Function.update_of_ne (fun e => h1 (congrArg some e)) _ _
    have t3 : slabTemporal k n (Function.update u i g) s z = slabTemporal k n u s z :=
      Function.update_of_ne (fun e => h3 (congrArg some e)) _ _
    rw [slabSlice_update k n a u i g s.castSucc (z, c) h0,
      slabSlice_update k n a u i g s.succ (z, c) h2, t1, t3]

theorem slabSlice_bdry (k : Fin 3 → Nat) (n : Nat) (a a' : Omega k) (u : SlabConfig k n)
    (t : Fin (n + 1)) (h : t.val ≠ 0) : slabSlice k n a u t = slabSlice k n a' u t := by
  revert h
  refine Fin.cases (fun h => absurd rfl h) (fun s _ => rfl) t

theorem slabTerm_bdry (k : Fin 3 → Nat) (n : Nat) (p : SlabPlaq k n) (a a' : Omega k)
    (u : SlabConfig k n) (h : ¬ p.1.1.val = 0) : slabTerm k n p a u = slabTerm k n p a' u := by
  rcases p with ⟨⟨s, z⟩, ⟨e, c, d⟩ | c⟩
  · have h1 : (endSlice n s e).val ≠ 0 := by
      unfold endSlice
      split_ifs
      · simp
      · simpa using h
    simp only [slabTerm]
    rw [slabSlice_bdry k n a a' u _ h1]
  · simp only [slabTerm]
    rw [slabSlice_bdry k n a a' u s.castSucc (by simpa using h),
      slabSlice_bdry k n a a' u s.succ (by simp)]

theorem linkSite_time (k : Fin 3 → Nat) (n : Nat) (t : Fin (n + 1)) (l : SpatialSite k × Fin 3)
    (i : SlabIndex k n) (h : linkSite k n t l = some i) :
    i.1.val + 1 = t.val ∧ i.2 = .inl l := by
  revert h
  refine Fin.cases (fun h => by cases h) (fun s h => ?_) t
  have h1 : (s, Sum.inl l) = i := Option.some.inj h
  subst h1
  exact ⟨rfl, rfl⟩

theorem slabPos_time (k : Fin 3 → Nat) (n : Nat) (p : SlabPlaq k n) (m : Fin 4)
    (i : SlabIndex k n) (h : slabPos k n p m = some i) :
    i.1.val = p.1.1.val ∨ i.1.val + 1 = p.1.1.val := by
  have hl : ∀ (t : Fin (n + 1)) l, (t.val = p.1.1.val ∨ t.val = p.1.1.val + 1) →
      linkSite k n t l = some i → i.1.val = p.1.1.val ∨ i.1.val + 1 = p.1.1.val := by
    intro t l ht h
    have := (linkSite_time k n t l i h).1
    omega
  have he : ∀ e, (endSlice n p.1.1 e).val = p.1.1.val ∨ (endSlice n p.1.1 e).val = p.1.1.val + 1 := by
    intro e
    unfold endSlice
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  rcases p with ⟨⟨s, z⟩, ⟨e, c, d⟩ | c⟩
  · fin_cases m
    · exact hl _ _ (he e) h
    · exact hl _ _ (he e) h
    · exact hl _ _ (he e) h
    · exact hl _ _ (he e) h
  · fin_cases m
    · exact hl s.castSucc (z, c) (Or.inl rfl) h
    · left; rw [← Option.some.inj h]
    · exact hl s.succ (z, c) (Or.inr rfl) h
    · left; rw [← Option.some.inj h]

/-- For a fixed label and corner, a slab site determines the plaquette anchor. -/
theorem slabPos_injective (k : Fin 3 → Nat) (n : Nat) (c : PlaqLabel) (m : Fin 4)
    (i : SlabIndex k n) (x y : Fin n × SpatialSite k) (hx : slabPos k n (x, c) m = some i)
    (hy : slabPos k n (y, c) m = some i) : x = y := by
  have hl : ∀ (t t' : Fin (n + 1)) (l l' : SpatialSite k × Fin 3), linkSite k n t l = some i →
      linkSite k n t' l' = some i → t = t' ∧ l = l' := by
    intro t t' l l' h h'
    have h1 := linkSite_time k n t l i h
    have h2 := linkSite_time k n t' l' i h'
    exact ⟨Fin.ext (h1.1.symm.trans h2.1), Sum.inl.inj (h1.2.symm.trans h2.2)⟩
  have hs : ∀ e (s s' : Fin n), endSlice n s e = endSlice n s' e → s = s' := by
    intro e s s' h
    unfold endSlice at h
    split_ifs at h
    · exact Fin.succ_injective _ h
    · exact Fin.castSucc_injective _ h
  rcases x with ⟨s, z⟩
  rcases y with ⟨s', z'⟩
  rcases c with ⟨e, c, d⟩ | c
  · fin_cases m
    · obtain ⟨h1, h2⟩ := hl _ _ _ _ hx hy
      exact Prod.ext (hs e _ _ h1) (congrArg Prod.fst h2)
    · obtain ⟨h1, h2⟩ := hl _ _ _ _ hx hy
      exact Prod.ext (hs e _ _ h1) (spatialNext_injective k c (congrArg Prod.fst h2))
    · obtain ⟨h1, h2⟩ := hl _ _ _ _ hx hy
      exact Prod.ext (hs e _ _ h1) (spatialNext_injective k d (congrArg Prod.fst h2))
    · obtain ⟨h1, h2⟩ := hl _ _ _ _ hx hy
      exact Prod.ext (hs e _ _ h1) (congrArg Prod.fst h2)
  · fin_cases m
    · obtain ⟨h1, h2⟩ := hl s.castSucc s'.castSucc (z, c) (z', c) hx hy
      exact Prod.ext (Fin.castSucc_injective _ h1) (congrArg Prod.fst h2)
    · have h : (s, (Sum.inr (spatialNext k z c) : SlabSite k)) = (s', Sum.inr (spatialNext k z' c)) :=
        Option.some.inj (hx.trans hy.symm)
      have h1 : s = s' := congrArg Prod.fst h
      have h2 : spatialNext k z c = spatialNext k z' c := Sum.inr.inj (congrArg Prod.snd h)
      exact Prod.ext h1 (spatialNext_injective k c h2)
    · obtain ⟨h1, h2⟩ := hl s.succ s'.succ (z, c) (z', c) hx hy
      exact Prod.ext (Fin.succ_injective _ h1) (congrArg Prod.fst h2)
    · have h : (s, (Sum.inr z : SlabSite k)) = (s', Sum.inr z') :=
        Option.some.inj (hx.trans hy.symm)
      have h1 : s = s' := congrArg Prod.fst h
      have h2 : z = z' := Sum.inr.inj (congrArg Prod.snd h)
      exact Prod.ext h1 h2

/-- **Neighbor count.** Every link lies in at most 84 weighted plaquette terms, in every volume. -/
theorem slab_incidence_le (k : Fin 3 → Nat) (n : Nat) (i : SlabIndex k n) :
    ∑ p, OneSiteGibbs.inc (slabPos k n) p i ≤ 84 := by
  classical
  have h1 : ∀ p, OneSiteGibbs.inc (slabPos k n) p i ≤
      ∑ m : Fin 4, if slabPos k n p m = some i then (1 : ℝ) else 0 := by
    intro p
    unfold OneSiteGibbs.inc
    split_ifs with h
    · obtain ⟨m, hm⟩ := h
      refine le_trans (by rw [ite_eq_left hm]) (Finset.single_le_sum
        (f := fun m : Fin 4 => if slabPos k n p m = some i then (1 : ℝ) else 0)
        (fun m _ => by split_ifs <;> norm_num) (Finset.mem_univ m))
    · exact Finset.sum_nonneg (fun m _ => by split_ifs <;> norm_num)
  have h2 : ∀ (c : PlaqLabel) (m : Fin 4), ∑ x : Fin n × SpatialSite k,
      (if slabPos k n (x, c) m = some i then (1 : ℝ) else 0) ≤ 1 := by
    intro c m
    by_cases h : ∃ x, slabPos k n (x, c) m = some i
    · obtain ⟨x, hx⟩ := h
      rw [Finset.sum_eq_single x]
      · exact (ite_eq_left hx).le
      · intro y _ hy
        exact ite_eq_right (fun hy' => hy (slabPos_injective k n c m i y x hy' hx))
      · exact fun hn => absurd (Finset.mem_univ x) hn
    · refine le_trans (Finset.sum_nonpos (fun x _ => ?_)) zero_le_one
      exact (ite_eq_right (fun hx => h ⟨x, hx⟩)).le
  calc ∑ p, OneSiteGibbs.inc (slabPos k n) p i
      ≤ ∑ p : SlabPlaq k n, ∑ m : Fin 4, (if slabPos k n p m = some i then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun p _ => h1 p)
    _ = ∑ c : PlaqLabel, ∑ m : Fin 4, ∑ x : Fin n × SpatialSite k,
          (if slabPos k n (x, c) m = some i then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ ≤ ∑ _c : PlaqLabel, ∑ _m : Fin 4, (1 : ℝ) :=
        Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun m _ => h2 c m))
    _ = 84 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
        norm_num

/-- Normalized expectation of a last-slice observable given the initial slice. -/
def slabAverage (k : Fin 3 → Nat) (β : ℝ) (n : Nat) (f : Omega k → ℝ) (a : Omega k) : ℝ :=
  OneSiteGibbs.average (slabHaar k n) (fun u => β * ∑ p, slabTerm k n p a u)
    (fun u => f (slabSlice k n a u (Fin.last n)))

/-- **Volume-uniform decay in time.** For `6720 β ≤ r ≤ 1`, the influence of the initial slice
on the slice `n + 1` steps later is at most a constant times `r ^ (n + 1)`. The rate `r` does not
depend on the spatial volume. -/
theorem slabAverage_decay (k : Fin 3 → Nat) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsmall : 6720 * β ≤ r) (n : Nat) {f : Omega k → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ a, |f a| ≤ M) (a a' : Omega k) :
    |slabAverage k β (n + 1) f a - slabAverage k β (n + 1) f a'| ≤
      (Fintype.card (SlabSite k) * (2 * M)) * r ^ (n + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a)
  let z₀ : SpatialSite k := fun i => ⟨0, Nat.lt_of_lt_of_le (by decide) (period_ge_four k i)⟩
  have hne : Nonempty (SlabIndex k (n + 1)) := ⟨(0, .inr z₀)⟩
  let F : SlabConfig k (n + 1) → ℝ := fun u => f (fun l => u (Fin.last n, .inl l))
  have hF : ∀ b, (fun u => f (slabSlice k (n + 1) b u (Fin.last (n + 1)))) = F := fun b => rfl
  let D : SlabIndex k (n + 1) → ℝ := fun i => if i.1 = Fin.last n then 2 * M else 0
  have hpow : ∀ {x y : ℕ}, x ≤ y → r ^ y ≤ r ^ x := fun h => pow_le_pow_of_le_one hr.le hr1 h
  have h := OneSiteGibbs.plaquette_boundary_decay su2NormalizedHaar
    (φ := slabTerm k (n + 1)) (pos := slabPos k (n + 1)) (bd := fun p => p.1.1.val = 0)
    (slabTerm_measurable k (n + 1)) (fun p a u => (slabTerm_bounds k (n + 1) p a u).1)
    (fun p a u => (slabTerm_bounds k (n + 1) p a u).2) (slabTerm_local k (n + 1))
    (slabTerm_bdry k (n + 1)) (q := 84) (slab_incidence_le k (n + 1)) hβ hr hr1
    (by linarith) (w := fun i => r ^ (i.1.val + 1)) (w₀ := 1) (fun i => pow_pos hr _) one_pos
    ?_ ?_ (f := F) (M := M) ?_ (fun u => hM _) (D := D) ?_ ?_ a a'
  · rw [one_mul] at h
    unfold slabAverage
    rw [hF, hF]
    refine h.trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    simp only [D, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_last]
    ring
  · intro p m m' i j hi hj
    have h1 := slabPos_time k (n + 1) p m i hi
    have h2 := slabPos_time k (n + 1) p m' j hj
    rw [← pow_succ']
    exact hpow (by omega)
  · intro p m i hb hi
    have h1 := slabPos_time k (n + 1) p m i hi
    rw [mul_one]
    have h2 : i.1.val + 1 = 1 := by omega
    rw [h2, pow_one]
  · exact hf.comp (Measurable.of_eval (fun l => measurable_pi_apply (Fin.last n, Sum.inl l)))
  · intro i
    simp only [D]
    split_ifs
    · positivity
    · exact le_rfl
  · intro u i g
    simp only [D]
    split_ifs with hi
    · have h1 := hM (fun l => Function.update u i g (Fin.last n, .inl l))
      have h2 := hM (fun l => u (Fin.last n, .inl l))
      refine (abs_sub _ _).trans ?_
      linarith
    · have h1 : (fun l => Function.update u i g (Fin.last n, Sum.inl l)) =
          fun l => u (Fin.last n, Sum.inl l) := by
        funext l
        exact Function.update_of_ne (fun e => hi (congrArg Prod.fst e).symm) _ _
      simp only [F]
      rw [h1, sub_self, abs_zero]
#print axioms slabIntegral_succ
#print axioms slab_incidence_le
#print axioms slabAverage_decay
end
end AxiomWilsonStationaryCandidate

/-! P2.GAP A gap for the actual SU(2) transfer operator that is uniform in the spatial volume, at
small `β`. This is the strong-coupling regime. It does not reach `β → ∞`. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩

theorem slabTerms_measurable (k : Fin 3 → Nat) (β : ℝ) (n : Nat) (a : Omega k) :
    Measurable (fun u : SlabConfig k n => β * ∑ p, slabTerm k n p a u) :=
  (Finset.measurable_fun_sum _ (fun p _ => slabTerm_measurable k n p a)).const_mul β

theorem slabTerms_bound (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (n : Nat) (a : Omega k)
    (u : SlabConfig k n) : |β * ∑ p, slabTerm k n p a u| ≤ β * ∑ _p : SlabPlaq k n, 2 := by
  rw [abs_of_nonneg (mul_nonneg hβ (Finset.sum_nonneg (fun p _ => (slabTerm_bounds k n p a u).1)))]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun p _ => (slabTerm_bounds k n p a u).2)) hβ

def slabPartition (k : Fin 3 → Nat) (β : ℝ) (n : Nat) (a : Omega k) : ℝ :=
  OneSiteGibbs.partition (slabHaar k n) (fun u => β * ∑ p, slabTerm k n p a u)

theorem slabPartition_pos (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (n : Nat) (a : Omega k) :
    0 < slabPartition k β n a :=
  OneSiteGibbs.partition_pos _ (slabTerms_measurable k β n a) (slabTerms_bound k β hβ n a)

theorem slabIntegral_eq (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (n : Nat) (f : Omega k → ℝ)
    (a : Omega k) : slabIntegral k β n f a = slabPartition k β n a * slabAverage k β n f a := by
  have hp := slabPartition_pos k β hβ n a
  have h : slabAverage k β n f a = slabIntegral k β n f a / slabPartition k β n a := by
    unfold slabAverage OneSiteGibbs.average slabIntegral slabPartition
    simp only [slabEnergy_eq_sum_terms]
  rw [h, mul_div_cancel₀ _ hp.ne']

theorem lastSlice_measurable (k : Fin 3 → Nat) (n : Nat) (a : Omega k) {f : Omega k → ℝ}
    (hf : Measurable f) :
    Measurable (fun u : SlabConfig k n => f (slabSlice k n a u (Fin.last n))) :=
  Measurable.comp (g := f) hf (Measurable.comp
    (g := fun q : Omega k × SlabConfig k n => slabSlice k n q.1 q.2 (Fin.last n))
    (f := fun u : SlabConfig k n => (a, u))
    (slabSlice_measurable k n (Fin.last n)) (measurable_const.prodMk measurable_id))

theorem slabAverage_abs_le (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (n : Nat) {f : Omega k → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ a, |f a| ≤ M) (a : Omega k) :
    |slabAverage k β n f a| ≤ M :=
  OneSiteGibbs.average_abs_le _ (slabTerms_measurable k β n a) (slabTerms_bound k β hβ n a)
    (lastSlice_measurable k n a hf) (fun _ => hM _)

theorem slabAverage_lower (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (n : Nat) {f : Omega k → ℝ}
    (hf : Measurable f) {d W : ℝ} (hd0 : 0 ≤ d) (hd : ∀ a, d ≤ f a) (hW : ∀ a, f a ≤ W)
    (a : Omega k) : d ≤ slabAverage k β n f a := by
  have h := OneSiteGibbs.average_near (slabHaar k n) (slabTerms_measurable k β n a)
    (slabTerms_bound k β hβ n a) (lastSlice_measurable k n a hf) (M := W)
    (fun u => by rw [abs_of_nonneg (hd0.trans (hd _))]; exact hW _) (c := (d + W) / 2)
    (e := (W - d) / 2)
    (by rw [abs_of_nonneg (by linarith [hd a, hW a])]; linarith [hd a, hW a])
    (fun u => by
      have h1 := hd (slabSlice k n a u (Fin.last n))
      have h2 := hW (slabSlice k n a u (Fin.last n))
      rw [abs_le]
      constructor <;> linarith)
  have h1 := (abs_le.mp h).1
  change -((W - d) / 2) ≤ slabAverage k β n f a - (d + W) / 2 at h1
  linarith

/-- **Volume-uniform eigenvalue bound.** Any bounded real eigenfunction of the kernel is either a
multiple of the vacuum or has eigenvalue at most `r` times the top one. -/
theorem kernel_eigenvalue_bound (k : Fin 3 → Nat) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r)
    (hr1 : r ≤ 1) (hsmall : 6720 * β ≤ r) {w : Omega k → ℝ} {v : Lp ℂ 2 (sliceHaar k)}
    (hv : IsTransferVacuum k β hβ w v) {f : Omega k → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ a, |f a| ≤ M) {m : ℝ}
    (he : ∀ a, ∫ b, transferKernel k β a b * f b ∂sliceHaar k = m * f a) :
    |m| ≤ r * ‖transferOperator k β hβ‖ ∨ ∀ a a', f a * w a' = f a' * w a := by
  have hL := transferOperator_norm_pos k β hβ
  set L := ‖transferOperator k β hβ‖ with hLdef
  have hw := hv.kernel
  obtain ⟨d, hd, hdw⟩ := SymmetricKernelOperator.groundState_lower (sliceHaar k)
    (K := transferKernel k β) (transferKernel_measurable k β) (transferKernel_abs_le_one k β hβ)
    (transferFloor_pos k β) (fun a b => (transferKernel_bounds k β hβ a b).1) hL hw
  have hwabs : ∀ a, |w a| ≤ L⁻¹ := fun a => by rw [abs_of_pos (hw.pos a)]; exact hw.le a
  have hM0 : ∀ _ : Omega k, 0 ≤ M := fun a => (abs_nonneg _).trans (hM a)
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hm, hne⟩ := hcon
  rw [not_forall] at hne
  obtain ⟨a, hne⟩ := hne
  rw [not_forall] at hne
  obtain ⟨a', hne⟩ := hne
  let N : ℝ := Fintype.card (SlabSite k)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let δ := |f a * w a' - f a' * w a|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hLi : 0 < L⁻¹ := inv_pos.mpr hL
  have hstep : ∀ n : ℕ, (d ^ 2 * L ^ 2 * δ * (|m| / L)) * (|m| / L) ^ n ≤
      (2 * M * (N * (2 * L⁻¹)) * r) * r ^ n := by
    intro n
    have w1 := slabIntegral_eigen k β hβ hw.measurable hwabs hw.eigen (n + 1)
    have f1 := slabIntegral_eigen k β hβ hf hM he (n + 1)
    simp only [slabIntegral_eq k β hβ (n + 1)] at w1 f1
    have Aw := slabAverage_lower k β hβ (n + 1) hw.measurable hd.le hdw hw.le
    have Bb := slabAverage_abs_le k β hβ (n + 1) hf hM
    have Au := slabAverage_abs_le k β hβ (n + 1) hw.measurable hwabs
    have dw := slabAverage_decay k hβ hr hr1 hsmall n hw.measurable hwabs a a'
    have df := slabAverage_decay k hβ hr hr1 hsmall n hf hM a a'
    have za := slabPartition_pos k β hβ (n + 1) a
    have za' := slabPartition_pos k β hβ (n + 1) a'
    have w1a := w1 a
    have w1a' := w1 a'
    have f1a := f1 a
    have f1a' := f1 a'
    have Awa := Aw a
    have Awa' := Aw a'
    have Bba := Bb a
    have Bba' := Bb a'
    have Aua := Au a
    have Aua' := Au a'
    clear w1 f1 Aw Bb Au
    generalize slabAverage k β (n + 1) w a = A at *
    generalize slabAverage k β (n + 1) w a' = A' at *
    generalize slabAverage k β (n + 1) f a = B at *
    generalize slabAverage k β (n + 1) f a' = B' at *
    generalize slabPartition k β (n + 1) a = z at *
    generalize slabPartition k β (n + 1) a' = z' at *
    have hMa := hM0 a
    have hrp := pow_pos hr (n + 1)
    -- the cross product of averages is small
    have c1 : |B * A' - B' * A| ≤ 2 * M * (N * (2 * L⁻¹)) * r ^ (n + 1) := by
      have e1 : B * A' - B' * A = -(B * (A - A')) + A * (B - B') := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul]
      have t1 := mul_le_mul Bba dw (abs_nonneg _) hMa
      have t2 := mul_le_mul Aua df (abs_nonneg _) hLi.le
      refine (add_le_add t1 t2).trans (le_of_eq ?_)
      simp only [N]
      ring
    -- and it is computed exactly by the eigenvalue equations
    have c2 : z * z' * (B * A' - B' * A) = m ^ (n + 1) * L ^ (n + 1) * (f a * w a' - f a' * w a) := by
      linear_combination (z' * A') * f1a + (m ^ (n + 1) * f a) * w1a' -
        (z * A) * f1a' - (m ^ (n + 1) * f a') * w1a
    have c3 : z * d ≤ L ^ (n + 1) * L⁻¹ := by
      calc z * d ≤ z * A := mul_le_mul_of_nonneg_left Awa za.le
        _ = L ^ (n + 1) * w a := w1a
        _ ≤ _ := mul_le_mul_of_nonneg_left (hw.le a) (pow_pos hL _).le
    have c4 : z' * d ≤ L ^ (n + 1) * L⁻¹ := by
      calc z' * d ≤ z' * A' := mul_le_mul_of_nonneg_left Awa' za'.le
        _ = L ^ (n + 1) * w a' := w1a'
        _ ≤ _ := mul_le_mul_of_nonneg_left (hw.le a') (pow_pos hL _).le
    have c5 : (z * d) * (z' * d) ≤ (L ^ (n + 1) * L⁻¹) * (L ^ (n + 1) * L⁻¹) :=
      mul_le_mul c3 c4 (mul_nonneg za'.le hd.le) (mul_nonneg (pow_pos hL _).le hLi.le)
    have c6 : |m| ^ (n + 1) * L ^ (n + 1) * δ = z * z' * |B * A' - B' * A| := by
      have := congrArg abs c2
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos za, abs_of_pos za',
        abs_of_pos hL] at this
      exact this.symm
    have hLn := pow_pos hL (n + 1)
    have c7 : d ^ 2 * (|m| ^ (n + 1) * L ^ (n + 1) * δ) ≤
        (L ^ (n + 1) * L⁻¹) * (L ^ (n + 1) * L⁻¹) * (2 * M * (N * (2 * L⁻¹)) * r ^ (n + 1)) := by
      calc d ^ 2 * (|m| ^ (n + 1) * L ^ (n + 1) * δ)
          = ((z * d) * (z' * d)) * |B * A' - B' * A| := by rw [c6]; ring
        _ ≤ _ := mul_le_mul c5 c1 (abs_nonneg _)
          (mul_nonneg (mul_nonneg hLn.le hLi.le) (mul_nonneg hLn.le hLi.le))
    have hLL : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
    have c8 : (L ^ (n + 1) * L ^ (n + 1)) * ((d ^ 2 * L ^ 2 * δ * (|m| / L)) * (|m| / L) ^ n) ≤
        (L ^ (n + 1) * L ^ (n + 1)) * ((2 * M * (N * (2 * L⁻¹)) * r) * r ^ n) := by
      have e1 : (L ^ (n + 1) * L ^ (n + 1)) * ((d ^ 2 * L ^ 2 * δ * (|m| / L)) * (|m| / L) ^ n) =
          L ^ 2 * (d ^ 2 * (|m| ^ (n + 1) * L ^ (n + 1) * δ)) := by
        have : L ^ (n + 1) * ((|m| / L) * (|m| / L) ^ n) = |m| ^ (n + 1) := by
          rw [← pow_succ', div_pow, mul_div_cancel₀ _ hLn.ne']
        linear_combination (L ^ (n + 1) * d ^ 2 * L ^ 2 * δ) * this
      have e2 : (L ^ (n + 1) * L ^ (n + 1)) * ((2 * M * (N * (2 * L⁻¹)) * r) * r ^ n) =
          L ^ 2 * ((L ^ (n + 1) * L⁻¹) * (L ^ (n + 1) * L⁻¹) *
            (2 * M * (N * (2 * L⁻¹)) * r ^ (n + 1))) := by
        have h2 : L ^ 2 * (L⁻¹ * L⁻¹) = 1 := by
          rw [pow_two]
          linear_combination (L * L⁻¹ + 1) * hLL
        rw [pow_succ r n]
        linear_combination (-(L ^ (n + 1) * L ^ (n + 1) * (2 * M * (N * (2 * L⁻¹)) * (r ^ n * r)))) * h2
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left c7 (pow_pos hL 2).le
    exact le_of_mul_le_mul_left c8 (mul_pos hLn hLn)
  have hm0 : 0 < |m| := (mul_pos hr hL).trans (not_le.mp hm)
  have hrate := NeoYMSpectralCurriculum.one_mode_rate
    (mul_pos (mul_pos (mul_pos (pow_pos hd 2) (pow_pos hL 2)) hδ) (div_pos hm0 hL)) hr.le hstep
  exact hm ((div_le_iff₀ hL).mp hrate)

theorem transferOperator_real_eigenfunction (k : Fin 3 → Nat) {β : ℝ} (hβ : 0 ≤ β)
    {u : Lp ℂ 2 (sliceHaar k)} {m : ℝ} (hm : m ≠ 0)
    (hu : transferOperator k β hβ u = (m : ℂ) • u) (part : ℂ →L[ℝ] ℝ)
    (hpart : ∀ z, |part z| ≤ ‖z‖) :
    ∃ f : Omega k → ℝ, Measurable f ∧ (∀ a, |f a| ≤ |m|⁻¹ * ‖u‖) ∧
      (∀ a, ∫ b, transferKernel k β a b * f b ∂sliceHaar k = m * f a) ∧
      f =ᵐ[sliceHaar k] fun a => part (u a) := by
  let h : Omega k → ℂ := SymmetricKernelOperator.apply (sliceHaar k) (transferKernel k β) u
  have hKm := transferKernel_measurable k β
  have hKb := transferKernel_abs_le_one k β hβ
  have hh : ∀ a, h a = ∫ b, (transferKernel k β a b : ℂ) * u b ∂sliceHaar k := fun _ => rfl
  have hup := Lp.aestronglyMeasurable u
  have hhm : Measurable h := by
    have e : h = fun a => ∫ b, (transferKernel k β a b : ℂ) * hup.mk _ b ∂sliceHaar k := by
      funext a
      rw [hh]
      exact integral_congr_ae (hup.ae_eq_mk.mono (fun b hb => by simp only; rw [hb]))
    rw [e]
    exact (StronglyMeasurable.integral_prod_right' (ν := sliceHaar k)
      (f := fun q : Omega k × Omega k => (transferKernel k β q.1 q.2 : ℂ) * hup.mk _ q.2)
      ((Complex.measurable_ofReal.comp hKm).mul
        (hup.stronglyMeasurable_mk.measurable.comp measurable_snd)).stronglyMeasurable).measurable
  have hhb : ∀ a, ‖h a‖ ≤ ‖u‖ := SymmetricKernelOperator.norm_apply_le (sliceHaar k)
    (transferKernel k β) hKb u
  have hhu : h =ᵐ[sliceHaar k] fun a => (m : ℂ) * u a := by
    have h1 := transferOperator_apply k β hβ u
    have h2 := Lp.coeFn_smul (m : ℂ) u
    rw [← hu] at h2
    filter_upwards [h1, h2] with a ha hb
    rw [hh, ← ha, hb]
    rfl
  let f : Omega k → ℝ := fun a => m⁻¹ * part (h a)
  have hfu : f =ᵐ[sliceHaar k] fun a => part (u a) := by
    filter_upwards [hhu] with a ha
    have : (m : ℂ) * u a = m • u a := (Complex.real_smul).symm
    simp only [f]
    rw [ha, this, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hm]
  refine ⟨f, (part.continuous.measurable.comp hhm).const_mul _, fun a => ?_, fun a => ?_, hfu⟩
  · simp only [f]
    rw [abs_mul, abs_inv]
    exact mul_le_mul_of_nonneg_left ((hpart _).trans (hhb a)) (inv_nonneg.mpr (abs_nonneg _))
  · have h1 : ∫ b, transferKernel k β a b * f b ∂sliceHaar k =
        ∫ b, part ((transferKernel k β a b : ℂ) * u b) ∂sliceHaar k := by
      refine integral_congr_ae (hfu.mono (fun b hb => ?_))
      have : (transferKernel k β a b : ℂ) * u b = transferKernel k β a b • u b :=
        (Complex.real_smul).symm
      simp only
      rw [hb, this, map_smul, smul_eq_mul]
    rw [h1, part.integral_comp_comm
      (SymmetricKernelOperator.kernel_section_integrable (sliceHaar k) (transferKernel k β) hKm hKb u a),
      ← hh]
    simp only [f]
    rw [mul_inv_cancel_left₀ hm]

/-- **Volume-uniform gap at strong coupling.** If `6720 β ≤ r ≤ 1`, one step contracts the
vacuum complement by `r` relative to the top eigenvalue, for every spatial volume `k`. -/
theorem transferOperator_uniform_contraction (k : Fin 3 → Nat) {β r : ℝ} (hβ : 0 ≤ β)
    (hr : 0 < r) (hr1 : r ≤ 1) (hsmall : 6720 * β ≤ r) {w : Omega k → ℝ}
    {v : Lp ℂ 2 (sliceHaar k)} (hv : IsTransferVacuum k β hβ w v) (f : Lp ℂ 2 (sliceHaar k))
    (hf : ⟪v, f⟫_ℂ = 0) :
    ‖transferOperator k β hβ f‖ ≤ r * ‖transferOperator k β hβ‖ * ‖f‖ := by
  let T := transferOperator k β hβ
  let L : ℝ := ‖T‖
  have hL : 0 < L := transferOperator_norm_pos k β hβ
  have hsym : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := (transferOperator_selfAdjoint k β hβ).isSymmetric
  have hTv : T v = (L : ℂ) • v := hv.eigen
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv.norm]
    simp
  -- remove the vacuum
  let R : Lp ℂ 2 (sliceHaar k) →L[ℂ] Lp ℂ 2 (sliceHaar k) :=
    (innerSL ℂ v).smulRight ((L : ℂ) • v)
  have hR : ∀ x, R x = ⟪v, x⟫_ℂ • ((L : ℂ) • v) := fun _ => rfl
  let S := T - R
  have hS : ∀ x, S x = T x - ⟪v, x⟫_ℂ • ((L : ℂ) • v) := fun _ => rfl
  have hRc : IsCompactOperator R := by
    refine ⟨(fun z : ℂ => z • ((L : ℂ) • v)) '' Metric.closedBall 0 ‖v‖,
      (isCompact_closedBall _ _).image (continuous_id.smul continuous_const), ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : Lp ℂ 2 (sliceHaar k)) one_pos] with x hx
    refine ⟨⟪v, x⟫_ℂ, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (norm_inner_le_norm v x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have hSc : IsCompactOperator S := (transferOperator_compact k β hβ).sub hRc
  have hSs : IsSelfAdjoint S := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ
    rw [hS, hS, inner_sub_left, inner_sub_right, hsym, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_conj_symm, Complex.conj_ofReal]
    ring
  have hfS : S f = T f := by rw [hS, hf, zero_smul, sub_zero]
  have hSbound : ‖S‖ ≤ r * L := by
    by_cases h0 : S = 0
    · rw [h0, norm_zero]
      exact (mul_pos hr hL).le
    obtain ⟨z, u, hu0, hu, hz⟩ := SymmetricKernelOperator.exists_top_eigenvector S hSs hSc h0
    have hSn : 0 < ‖S‖ := norm_pos_iff.mpr h0
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact hSn.ne hz
    have hvS : ∀ x, ⟪v, S x⟫_ℂ = 0 := by
      intro x
      rw [hS, inner_sub_right, ← hsym, hTv, inner_smul_left, inner_smul_right, inner_smul_right,
        hvv, Complex.conj_ofReal]
      ring
    have hvu : ⟪v, u⟫_ℂ = 0 := by
      have h := hvS u
      rw [hu, inner_smul_right] at h
      exact (mul_eq_zero.mp h).resolve_left hz0
    have hTu : T u = z • u := by
      rw [← hu, hS, hvu, zero_smul, sub_zero]
    have hzr : z = ((z.re : ℝ) : ℂ) := by
      have h1 := hsym u u
      rw [hTu, inner_smul_left, inner_smul_right] at h1
      have h2 : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu0
      exact (Complex.conj_eq_iff_re.mp (mul_right_cancel₀ h2 h1)).symm
    set m := z.re with hmdef
    have hm0 : m ≠ 0 := by
      intro h
      rw [h, Complex.ofReal_zero] at hzr
      exact hz0 hzr
    have hzm : ‖z‖ = |m| := by rw [hzr, Complex.norm_real, Real.norm_eq_abs]
    rw [hzr] at hTu
    rw [← hz, hzm]
    by_contra hcon
    -- each real part of `u` is then a multiple of the vacuum
    have hpart : ∀ part : ℂ →L[ℝ] ℝ, (∀ x, |part x| ≤ ‖x‖) →
        ∃ c : ℝ, (fun a => part (u a)) =ᵐ[sliceHaar k] fun a => c * w a := by
      intro part hp
      obtain ⟨g, g1, g2, g3, g4⟩ := transferOperator_real_eigenfunction k hβ hm0 hTu part hp
      rcases kernel_eigenvalue_bound k hβ hr hr1 hsmall hv g1 g2 g3 with h | h
      · exact absurd h hcon
      · let a₀ : Omega k := fun _ => 1
        refine ⟨g a₀ / w a₀, g4.symm.trans (Filter.Eventually.of_forall (fun a => ?_))⟩
        have := h a a₀
        have h0 := (hv.kernel.pos a₀).ne'
        simp only
        rw [div_mul_eq_mul_div, eq_div_iff h0]
        exact this
    obtain ⟨c₁, h1⟩ := hpart Complex.reCLM (fun x => Complex.abs_re_le_norm x)
    obtain ⟨c₂, h2⟩ := hpart Complex.imCLM (fun x => Complex.abs_im_le_norm x)
    have hprop : u = (⟨c₁, c₂⟩ : ℂ) • v := by
      apply Lp.ext
      filter_upwards [h1, h2, hv.coe, Lp.coeFn_smul (⟨c₁, c₂⟩ : ℂ) v] with a e1 e2 e3 e4
      rw [e4, Pi.smul_apply, e3, smul_eq_mul]
      apply Complex.ext
      · simpa using e1
      · simpa using e2
    have hc : (⟨c₁, c₂⟩ : ℂ) = 0 := by
      rw [hprop, inner_smul_right, hvv, mul_one] at hvu
      exact hvu
    rw [hc, zero_smul] at hprop
    exact hu0 hprop
  calc ‖transferOperator k β hβ f‖ = ‖S f‖ := by rw [hfS]
    _ ≤ ‖S‖ * ‖f‖ := S.le_opNorm f
    _ ≤ r * L * ‖f‖ := mul_le_mul_of_nonneg_right hSbound (norm_nonneg _)

/-- **Strong-coupling mass gap in lattice units, uniform in volume.** For `0 < β ≤ 1/6720` the
gap is at least `log (1 / (6720 β))` on every periodic spatial lattice of the family. -/
theorem strongCoupling_uniform_gap {β : ℝ} (hβ : 0 < β) (hsmall : 6720 * β ≤ 1)
    (k : Fin 3 → Nat) : HasLatticeGap k β hβ.le (Real.log (1 / (6720 * β))) := by
  intro w v hv f hf
  have hr : 0 < 6720 * β := by positivity
  have h := transferOperator_uniform_contraction k hβ.le hr hsmall le_rfl hv f hf
  rwa [one_div, Real.log_inv, neg_neg, Real.exp_log hr]

theorem strongCoupling_gap_pos {β : ℝ} (hβ : 0 < β) (hsmall : 6720 * β < 1) :
    0 < Real.log (1 / (6720 * β)) :=
  Real.log_pos ((one_lt_div (by positivity)).mpr hsmall)
#print axioms kernel_eigenvalue_bound
#print axioms transferOperator_uniform_contraction
#print axioms strongCoupling_uniform_gap
end
end AxiomWilsonStationaryCandidate

/-! FIN-C04.STAT The time-stationary Wilson law at fixed spatial volume: a consistent, normalized,
shift-invariant family of finite-window laws, and its identification as the limit of the actual
periodic Wilson measure as the time period tends to infinity. -/
namespace AxiomWilsonStationaryCandidate.SymmetricKernelOperator
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans ((one_mul b).le.trans hb)

/-- Product of kernel values along a path. -/
def pathProd (K : X → X → ℝ) (n : ℕ) (C : Fin (n + 1) → X) : ℝ :=
  ∏ s : Fin n, K (C s.castSucc) (C s.succ)

/-- Density of a stationary window of `m + 1` consecutive slices. -/
def windowDensity (K : X → X → ℝ) (lam : ℝ) (w : X → ℝ) (m : ℕ) (A : Fin (m + 1) → X) : ℝ :=
  w (A 0) * pathProd K m A * w (A (Fin.last m)) / lam ^ m

def windowLaw (K : X → X → ℝ) (lam : ℝ) (w : X → ℝ) (m : ℕ) : Measure (Fin (m + 1) → X) :=
  (Measure.pi (fun _ => μ)).withDensity (fun A => ENNReal.ofReal (windowDensity K lam w m A))

omit [MeasurableSpace X] in
theorem pathProd_cons (K : X → X → ℝ) (n : ℕ) (b : X) (C : Fin (n + 1) → X) :
    pathProd K (n + 1) (Fin.cons b C) = K b (C 0) * pathProd K n C := by
  unfold pathProd
  rw [Fin.prod_univ_succ]
  rfl

omit [MeasurableSpace X] in
theorem pathProd_snoc (K : X → X → ℝ) (n : ℕ) (b : X) (C : Fin (n + 1) → X) :
    pathProd K (n + 1) (Fin.snoc C b) = pathProd K n C * K (C (Fin.last n)) b := by
  unfold pathProd
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl (fun s _ => ?_)
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

theorem pathProd_measurable {K : X → X → ℝ} (hK : Measurable (Function.uncurry K)) (n : ℕ) :
    Measurable (pathProd K n) :=
  Finset.measurable_fun_prod _ (fun s _ => Measurable.comp (g := Function.uncurry K)
    (f := fun C : Fin (n + 1) → X => (C s.castSucc, C s.succ)) hK
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))

omit [MeasurableSpace X] in
theorem pathProd_bounds {K : X → X → ℝ} (h0 : ∀ x y, 0 < K x y) (h1 : ∀ x y, K x y ≤ 1) (n : ℕ)
    (C : Fin (n + 1) → X) : 0 < pathProd K n C ∧ pathProd K n C ≤ 1 :=
  ⟨Finset.prod_pos (fun _ _ => h0 _ _), Finset.prod_le_one₀ (fun _ _ => (h0 _ _).le) (fun _ _ => h1 _ _)⟩

theorem consMap_preserving (n : ℕ) :
    MeasurePreserving (fun q : X × (Fin n → X) => (Fin.cons q.1 q.2 : Fin (n + 1) → X))
      (μ.prod (Measure.pi (fun _ => μ))) (Measure.pi (fun _ => μ)) := by
  have hm : Measurable (fun q : X × (Fin n → X) => (Fin.cons q.1 q.2 : Fin (n + 1) → X)) := by
    refine Measurable.of_eval (fun j => Fin.cases ?_ (fun j => ?_) j)
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hp : (fun q : X × (Fin n → X) => (Fin.cons q.1 q.2 : Fin (n + 1) → X)) ⁻¹' (Set.univ.pi s) =
      s 0 ×ˢ (Set.univ.pi (fun j => s j.succ)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ]
  rw [hp, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]

theorem snocMap_preserving (n : ℕ) :
    MeasurePreserving (fun q : X × (Fin n → X) => (Fin.snoc q.2 q.1 : Fin (n + 1) → X))
      (μ.prod (Measure.pi (fun _ => μ))) (Measure.pi (fun _ => μ)) := by
  have hm : Measurable (fun q : X × (Fin n → X) => (Fin.snoc q.2 q.1 : Fin (n + 1) → X)) := by
    refine Measurable.of_eval (fun j => Fin.lastCases ?_ (fun j => ?_) j)
    · simp only [Fin.snoc_last]
      exact measurable_fst
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hp : (fun q : X × (Fin n → X) => (Fin.snoc q.2 q.1 : Fin (n + 1) → X)) ⁻¹' (Set.univ.pi s) =
      s (Fin.last n) ×ˢ (Set.univ.pi (fun j => s j.castSucc)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Fin.forall_fin_succ', Fin.snoc_last,
      Fin.snoc_castSucc]
    exact and_comm
  rw [hp, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc, mul_comm]

/-- Integrating one coordinate out of a density gives the marginal law. -/
theorem marginal_law {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y}
    [SFinite ν] {π : Measure Z} {e : X × Y → Z} (he : MeasurePreserving e (μ.prod ν) π)
    {q : Z → Y} (hq : Measurable q) (hqe : ∀ b y, q (e (b, y)) = y) {ρ : Z → ℝ} (hρ : Measurable ρ)
    (hρ0 : ∀ z, 0 ≤ ρ z) {ρ' : Y → ℝ} (hi : ∀ y, Integrable (fun b => ρ (e (b, y))) μ)
    (hρ' : ∀ y, ∫ b, ρ (e (b, y)) ∂μ = ρ' y) :
    (π.withDensity (fun z => ENNReal.ofReal (ρ z))).map q =
      ν.withDensity (fun y => ENNReal.ofReal (ρ' y)) := by
  ext S hS
  have hm : Measurable (fun z => ENNReal.ofReal (ρ z)) := hρ.ennreal_ofReal
  rw [Measure.map_apply hq hS, withDensity_apply _ (hq hS), withDensity_apply _ hS,
    ← lintegral_indicator (hq hS), ← lintegral_indicator hS, ← he.map_eq,
    lintegral_map (hm.indicator (hq hS)) he.measurable]
  refine (lintegral_prod_symm _
    ((hm.indicator (hq hS)).comp he.measurable).aemeasurable).trans ?_
  refine lintegral_congr (fun y => ?_)
  change ∫⁻ b, (q ⁻¹' S).indicator (fun z => ENNReal.ofReal (ρ z)) (e (b, y)) ∂μ = _
  have h1 : ∀ b, (q ⁻¹' S).indicator (fun z => ENNReal.ofReal (ρ z)) (e (b, y)) =
      S.indicator (fun _ => ENNReal.ofReal (ρ (e (b, y)))) y := by
    intro b
    by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by simpa [hqe] using h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by simpa [hqe] using h)]
  by_cases h : y ∈ S
  · simp only [h1, Set.indicator_of_mem h]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi y) (Filter.Eventually.of_forall (fun _ => hρ0 _)),
      hρ']
  · simp only [h1, Set.indicator_of_notMem h, lintegral_zero]

section Window
variable {K : X → X → ℝ} (hK : Measurable (Function.uncurry K)) (h0 : ∀ x y, 0 < K x y)
  (h1 : ∀ x y, K x y ≤ 1) (hs : ∀ x y, K x y = K y x) {lam : ℝ} (hl : 0 < lam) {w : X → ℝ}
  (hw : IsKernelGroundState μ K lam w)

omit [IsProbabilityMeasure μ] in
include hK hw in
theorem windowDensity_measurable (m : ℕ) : Measurable (windowDensity K lam w m) :=
  (((hw.measurable.comp (measurable_pi_apply 0)).mul (pathProd_measurable hK m)).mul
    (hw.measurable.comp (measurable_pi_apply (Fin.last m)))).div_const _

omit [IsProbabilityMeasure μ] in
include h0 h1 hl hw in
theorem windowDensity_bounds (m : ℕ) (A : Fin (m + 1) → X) :
    0 ≤ windowDensity K lam w m A ∧ windowDensity K lam w m A ≤ lam⁻¹ * lam⁻¹ / lam ^ m := by
  have hp := pathProd_bounds h0 h1 m A
  have hli := (inv_pos.mpr hl).le
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg (hw.pos _).le hp.1.le) (hw.pos _).le)
      (pow_pos hl m).le
  · refine div_le_div_of_nonneg_right ?_ (pow_pos hl m).le
    refine mul_le_mul ?_ (hw.le _) (hw.pos _).le hli
    exact (mul_le_of_le_one_right (hw.pos _).le hp.2).trans (hw.le _)

include hK h0 h1 hs hl hw in
/-- Dropping the first slice of a window leaves the window law: stationarity in time. -/
theorem windowLaw_tail (m : ℕ) :
    (windowLaw μ K lam w (m + 1)).map (fun A => fun s : Fin (m + 1) => A s.succ) =
      windowLaw μ K lam w m := by
  refine marginal_law μ (consMap_preserving μ (m + 1))
    (Measurable.of_eval (fun s => measurable_pi_apply _)) (fun b y => rfl)
    (windowDensity_measurable μ hK hw (m + 1))
    (fun A => (windowDensity_bounds μ h0 h1 hl hw (m + 1) A).1) (fun A => ?_) (fun A => ?_)
  · refine Integrable.of_bound ((windowDensity_measurable μ hK hw (m + 1)).comp
      ((consMap_preserving μ (m + 1)).measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (lam⁻¹ * lam⁻¹ / lam ^ (m + 1)) (Filter.Eventually.of_forall (fun b => ?_))
    have h := windowDensity_bounds μ h0 h1 hl hw (m + 1) (Fin.cons b A : Fin (m + 1 + 1) → X)
    change ‖windowDensity K lam w (m + 1) (Fin.cons b A : Fin (m + 1 + 1) → X)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  · have e : (fun b => windowDensity K lam w (m + 1) (Fin.cons b A : Fin (m + 1 + 1) → X)) =
        fun b => (pathProd K m A * w (A (Fin.last m)) / lam ^ (m + 1)) * (K (A 0) b * w b) := by
      funext b
      unfold windowDensity
      rw [pathProd_cons, hs b (A 0)]
      change w b * (K (A 0) b * pathProd K m A) * w (A (Fin.last m)) / lam ^ (m + 1) = _
      ring
    simp only [e]
    rw [integral_const_mul, hw.eigen]
    unfold windowDensity
    have := hl.ne'
    rw [pow_succ]
    field_simp

include hK h0 h1 hl hw in
/-- Dropping the last slice of a window leaves the window law: consistency. -/
theorem windowLaw_init (m : ℕ) :
    (windowLaw μ K lam w (m + 1)).map (fun A => fun s : Fin (m + 1) => A s.castSucc) =
      windowLaw μ K lam w m := by
  refine marginal_law μ (snocMap_preserving μ (m + 1))
    (Measurable.of_eval (fun s => measurable_pi_apply _))
    (fun b y => funext (fun s => Fin.snoc_castSucc (α := fun _ => X) b y s))
    (windowDensity_measurable μ hK hw (m + 1))
    (fun A => (windowDensity_bounds μ h0 h1 hl hw (m + 1) A).1) (fun A => ?_) (fun A => ?_)
  · refine Integrable.of_bound ((windowDensity_measurable μ hK hw (m + 1)).comp
      ((snocMap_preserving μ (m + 1)).measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (lam⁻¹ * lam⁻¹ / lam ^ (m + 1)) (Filter.Eventually.of_forall (fun b => ?_))
    have h := windowDensity_bounds μ h0 h1 hl hw (m + 1) (Fin.snoc A b : Fin (m + 1 + 1) → X)
    change ‖windowDensity K lam w (m + 1) (Fin.snoc A b : Fin (m + 1 + 1) → X)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  · have e : (fun b => windowDensity K lam w (m + 1) (Fin.snoc A b : Fin (m + 1 + 1) → X)) =
        fun b => (w (A 0) * pathProd K m A / lam ^ (m + 1)) * (K (A (Fin.last m)) b * w b) := by
      funext b
      unfold windowDensity
      have z : (Fin.snoc A b : Fin (m + 1 + 1) → X) 0 = A 0 :=
        Fin.snoc_castSucc (α := fun _ => X) b A 0
      rw [pathProd_snoc, Fin.snoc_last, z]
      ring
    simp only [e]
    rw [integral_const_mul, hw.eigen]
    unfold windowDensity
    have := hl.ne'
    rw [pow_succ]
    field_simp

include hK h0 h1 hl hw in
theorem windowLaw_probability (m : ℕ) : IsProbabilityMeasure (windowLaw μ K lam w m) := by
  induction m with
  | zero =>
    constructor
    have hd : ∀ A : Fin 1 → X, windowDensity K lam w 0 A = w (A 0) ^ 2 := by
      intro A
      unfold windowDensity pathProd
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, div_one]
      exact (pow_two _).symm
    have hi : Integrable (fun x => w x ^ 2) μ := by
      by_contra h
      have := hw.normalized
      rw [integral_undef h] at this
      exact zero_ne_one this
    unfold windowLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [hd]
    have hp := measurePreserving_eval (fun _ : Fin 1 => μ) 0
    have h2 := lintegral_map (μ := Measure.pi (fun _ : Fin 1 => μ))
      ((hw.measurable.pow_const 2).ennreal_ofReal) hp.measurable
    rw [hp.map_eq] at h2
    refine h2.symm.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
      hw.normalized, ENNReal.ofReal_one]
  | succ m ih =>
    constructor
    have h : ((windowLaw μ K lam w (m + 1)).map (fun A => fun s : Fin (m + 1) => A s.castSucc))
        Set.univ = windowLaw μ K lam w m Set.univ := by rw [windowLaw_init μ hK h0 h1 hl hw m]
    rw [Measure.map_apply (Measurable.of_eval (fun s => measurable_pi_apply _)) MeasurableSet.univ,
      Set.preimage_univ] at h
    exact h.trans measure_univ

omit [IsProbabilityMeasure μ] in
include hK h0 h1 hl hw in
theorem integral_windowLaw (m : ℕ) (F : (Fin (m + 1) → X) → ℝ) :
    ∫ A, F A ∂windowLaw μ K lam w m =
      ∫ A, windowDensity K lam w m A * F A ∂Measure.pi (fun _ => μ) := by
  unfold windowLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    ((windowDensity_measurable μ hK hw m).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun A => ?_))
  change (ENNReal.ofReal (windowDensity K lam w m A)).toReal • F A = _
  rw [ENNReal.toReal_ofReal (windowDensity_bounds μ h0 h1 hl hw m A).1, smul_eq_mul]
end Window

/-- Iterated kernel with `n` intermediate points. -/
def kpow (K : X → X → ℝ) : ℕ → X → X → ℝ
  | 0, a, b => K a b
  | n + 1, a, b => ∫ c, K a c * kpow K n c b ∂μ

section Paths
variable {K : X → X → ℝ} (hK : Measurable (Function.uncurry K)) (h0 : ∀ x y, 0 < K x y)
  (h1 : ∀ x y, K x y ≤ 1)

include hK in
theorem kpow_measurable (n : ℕ) : Measurable (Function.uncurry (kpow μ K n)) := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    have h : Measurable (fun q : (X × X) × X => K q.1.1 q.2 * kpow μ K n q.2 q.1.2) :=
      (Measurable.comp (g := Function.uncurry K) (f := fun q : (X × X) × X => (q.1.1, q.2)) hK
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (Measurable.comp (g := Function.uncurry (kpow μ K n))
        (f := fun q : (X × X) × X => (q.2, q.1.2)) ih
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (StronglyMeasurable.integral_prod_right' (ν := μ) h.stronglyMeasurable).measurable

include h0 h1 in
theorem kpow_abs_le_one (n : ℕ) (a b : X) : |kpow μ K n a b| ≤ 1 := by
  induction n generalizing a with
  | zero =>
    change |K a b| ≤ 1
    rw [abs_of_pos (h0 a b)]
    exact h1 a b
  | succ n ih =>
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (f := fun c => K a c * kpow μ K n c b) (Filter.Eventually.of_forall (fun c => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (h0 a c)]
        exact mul_le_one_aux (h1 a c) (abs_nonneg _) (ih c)))
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact h

include hK h0 h1 in
theorem integral_path (n : ℕ) (a b : X) :
    ∫ C : Fin (n + 1) → X, K a (C 0) * pathProd K n C * K (C (Fin.last n)) b
      ∂Measure.pi (fun _ => μ) = kpow μ K (n + 1) a b := by
  induction n generalizing a with
  | zero =>
    have hp := measurePreserving_eval (fun _ : Fin 1 => μ) 0
    have hm : Measurable (fun c => K a c * K c b) :=
      (hK.comp (measurable_const.prodMk measurable_id)).mul
        (hK.comp (measurable_id.prodMk measurable_const))
    have h2 := integral_map (μ := Measure.pi (fun _ : Fin 1 => μ)) hp.measurable.aemeasurable
      (f := fun c => K a c * K c b) hm.aestronglyMeasurable
    rw [hp.map_eq] at h2
    refine Eq.trans ?_ h2.symm
    refine integral_congr_ae (Filter.Eventually.of_forall (fun C => ?_))
    unfold pathProd
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl
  | succ n ih =>
    have hp := consMap_preserving μ (n + 1)
    have hm : Measurable (fun C : Fin (n + 1 + 1) → X =>
        K a (C 0) * pathProd K (n + 1) C * K (C (Fin.last (n + 1))) b) :=
      ((Measurable.comp (g := Function.uncurry K) (f := fun C : Fin (n + 1 + 1) → X => (a, C 0)) hK
        (measurable_const.prodMk (measurable_pi_apply _))).mul (pathProd_measurable hK (n + 1))).mul
        (Measurable.comp (g := Function.uncurry K)
          (f := fun C : Fin (n + 1 + 1) → X => (C (Fin.last (n + 1)), b)) hK
          ((measurable_pi_apply _).prodMk measurable_const))
    have hb : ∀ C : Fin (n + 1 + 1) → X,
        ‖K a (C 0) * pathProd K (n + 1) C * K (C (Fin.last (n + 1))) b‖ ≤ 1 := by
      intro C
      have p := pathProd_bounds h0 h1 (n + 1) C
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos (h0 _ _) p.1) (h0 _ _))]
      exact mul_le_one_aux (mul_le_one_aux (h1 _ _) p.1.le p.2) (h0 _ _).le (h1 _ _)
    have hi : Integrable _ (Measure.pi (fun _ : Fin (n + 1 + 1) => μ)) :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
    conv_lhs => rw [← hp.map_eq]
    rw [integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
    refine (integral_prod _ (hp.integrable_comp_of_integrable hi)).trans ?_
    change _ = ∫ c, K a c * kpow μ K (n + 1) c b ∂μ
    refine integral_congr_ae (Filter.Eventually.of_forall (fun c => ?_))
    simp only
    rw [← ih c, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun C => ?_))
    change K a c * pathProd K (n + 1) (Fin.cons c C : Fin (n + 1 + 1) → X) *
      K (C (Fin.last n)) b = _
    rw [pathProd_cons]
    ring

theorem appendMap_preserving (p q : ℕ) :
    MeasurePreserving (fun x : (Fin p → X) × (Fin q → X) => (Fin.append x.1 x.2 : Fin (p + q) → X))
      ((Measure.pi (fun _ => μ)).prod (Measure.pi (fun _ => μ))) (Measure.pi (fun _ => μ)) := by
  have hm : Measurable (fun x : (Fin p → X) × (Fin q → X) =>
      (Fin.append x.1 x.2 : Fin (p + q) → X)) := by
    refine Measurable.of_eval (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j)
    · simp only [Fin.append_left]
      exact (measurable_pi_apply j).comp measurable_fst
    · simp only [Fin.append_right]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hp : (fun x : (Fin p → X) × (Fin q → X) => (Fin.append x.1 x.2 : Fin (p + q) → X)) ⁻¹'
      (Set.univ.pi s) = (Set.univ.pi (fun j => s (Fin.castAdd q j))) ×ˢ
        (Set.univ.pi (fun j => s (Fin.natAdd p j))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun j => by simpa using h (Fin.castAdd q j), fun j => by simpa using h (Fin.natAdd p j)⟩
    · rintro ⟨h1, h2⟩ j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa using h1 j
      · simpa using h2 j
  rw [hp, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

/-- Cyclic successor. -/
def cycNext {N : ℕ} (j : Fin N) : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ (Fin.pos j)⟩

omit [MeasurableSpace X] in
theorem cyclic_append (K : X → X → ℝ) (m n : ℕ) (B : Fin (m + 1) → X) (C : Fin (n + 1) → X) :
    ∏ j : Fin ((m + 1) + (n + 1)), K ((Fin.append B C : Fin ((m + 1) + (n + 1)) → X) j)
      ((Fin.append B C : Fin ((m + 1) + (n + 1)) → X) (cycNext j)) =
    pathProd K m B * (K (B (Fin.last m)) (C 0) * pathProd K n C * K (C (Fin.last n)) (B 0)) := by
  have e1 : ∀ s : Fin m, cycNext (Fin.castAdd (n + 1) s.castSucc) = Fin.castAdd (n + 1) s.succ := by
    intro s
    apply Fin.ext
    simp only [cycNext, Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : cycNext (Fin.castAdd (n + 1) (Fin.last m)) = Fin.natAdd (m + 1) (0 : Fin (n + 1)) := by
    apply Fin.ext
    simp only [cycNext, Fin.val_castAdd, Fin.val_last, Fin.val_natAdd, Fin.val_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have e3 : ∀ s : Fin n, cycNext (Fin.natAdd (m + 1) s.castSucc) = Fin.natAdd (m + 1) s.succ := by
    intro s
    apply Fin.ext
    simp only [cycNext, Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ]
    exact Nat.mod_eq_of_lt (by omega)
  have e4 : cycNext (Fin.natAdd (m + 1) (Fin.last n)) = Fin.castAdd (n + 1) (0 : Fin (m + 1)) := by
    apply Fin.ext
    simp only [cycNext, Fin.val_natAdd, Fin.val_last, Fin.val_castAdd, Fin.val_zero]
    rw [show m + 1 + n + 1 = m + 1 + (n + 1) by omega, Nat.mod_self]
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [e1, e2, e3, e4, Fin.append_left, Fin.append_right]
  unfold pathProd
  ring

/-- First `m + 1` coordinates, read cyclically so that the map is total. -/
def firstSlices {N : ℕ} (hN : 0 < N) (m : ℕ) (A : Fin N → X) : Fin (m + 1) → X :=
  fun s => A ⟨s.val % N, Nat.mod_lt _ hN⟩

include hK h0 h1 in
/-- The cyclic path integral of a window observable. -/
theorem cyclic_integral {N : ℕ} (hN : 0 < N) (m n : ℕ) (hmn : N = (m + 1) + (n + 1))
    {F : (Fin (m + 1) → X) → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ B, |F B| ≤ M) :
    ∫ A : Fin N → X, F (firstSlices hN m A) * ∏ j, K (A j) (A (cycNext j))
      ∂Measure.pi (fun _ => μ) =
    ∫ B, F B * (pathProd K m B * kpow μ K (n + 1) (B (Fin.last m)) (B 0))
      ∂Measure.pi (fun _ => μ) := by
  subst hmn
  have hp := appendMap_preserving μ (m + 1) (n + 1)
  have hfs : Measurable (firstSlices (X := X) hN m) :=
    Measurable.of_eval (fun s => measurable_pi_apply _)
  have hm : Measurable (fun A : Fin ((m + 1) + (n + 1)) → X =>
      F (firstSlices hN m A) * ∏ j, K (A j) (A (cycNext j))) :=
    (hF.comp hfs).mul (Finset.measurable_fun_prod _ (fun j _ =>
      Measurable.comp (g := Function.uncurry K)
        (f := fun A : Fin ((m + 1) + (n + 1)) → X => (A j, A (cycNext j))) hK
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _))))
  have hi : Integrable (fun A : Fin ((m + 1) + (n + 1)) → X =>
      F (firstSlices hN m A) * ∏ j, K (A j) (A (cycNext j))) (Measure.pi (fun _ => μ)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall (fun A => ?_))
    have q0 : 0 ≤ ∏ j, K (A j) (A (cycNext j)) := Finset.prod_nonneg (fun _ _ => (h0 _ _).le)
    have q1 : ∏ j, K (A j) (A (cycNext j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (h0 _ _).le) (fun _ _ => h1 _ _)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg q0]
    exact (mul_le_of_le_one_right (abs_nonneg _) q1).trans (hM _)
  conv_lhs => rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  refine (integral_prod _ (hp.integrable_comp_of_integrable hi)).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall (fun B => ?_))
  have hfst : ∀ C : Fin (n + 1) → X,
      firstSlices hN m (Fin.append B C : Fin ((m + 1) + (n + 1)) → X) = B := by
    intro C
    funext s
    have e : (⟨s.val % ((m + 1) + (n + 1)), Nat.mod_lt _ hN⟩ : Fin ((m + 1) + (n + 1))) =
        Fin.castAdd (n + 1) s := Fin.ext (Nat.mod_eq_of_lt (by have := s.isLt; omega))
    unfold firstSlices
    rw [e, Fin.append_left]
  have hall : ∀ C : Fin (n + 1) → X,
      F (firstSlices hN m (Fin.append B C : Fin ((m + 1) + (n + 1)) → X)) *
        ∏ j, K ((Fin.append B C : Fin ((m + 1) + (n + 1)) → X) j)
          ((Fin.append B C : Fin ((m + 1) + (n + 1)) → X) (cycNext j)) =
      F B * (pathProd K m B *
        (K (B (Fin.last m)) (C 0) * pathProd K n C * K (C (Fin.last n)) (B 0))) := by
    intro C
    rw [hfst, cyclic_append]
  refine (integral_congr_ae (Filter.Eventually.of_forall hall)).trans ?_
  rw [integral_const_mul, integral_const_mul, integral_path μ hK h0 h1]
end Paths
end
end AxiomWilsonStationaryCandidate.SymmetricKernelOperator

/-! FIN-C04.STAT for the actual SU(2) Wilson measure. -/
namespace AxiomWilsonStationaryCandidate
open MeasureTheory TopologicalSpace MassGapArchive.ConstructedDomain Filter Topology
open SymmetricKernelOperator
open scoped ENNReal ComplexConjugate InnerProductSpace
local instance : CompactSpace SU2 := su2_compactSpace
local instance : IsTopologicalGroup SU2 := su2_topological_group
local instance : SecondCountableTopology Mat2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
noncomputable section
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsProbabilityMeasure su2NormalizedHaar := ⟨su2NormalizedHaar_univ⟩

theorem transferKernel_pos (k : Fin 3 → Nat) {β : ℝ} (hβ : 0 ≤ β) (a b : Omega k) :
    0 < transferKernel k β a b :=
  (transferFloor_pos k β).trans_le (transferKernel_bounds k β hβ a b).1

/-- Law of `m + 1` consecutive time slices of the infinite-time theory at fixed spatial volume. -/
def stationaryWilsonLaw (k : Fin 3 → Nat) (β : ℝ) (hβ : 0 ≤ β) (w : Omega k → ℝ) (m : ℕ) :
    Measure (Fin (m + 1) → Omega k) :=
  windowLaw (sliceHaar k) (transferKernel k β) ‖transferOperator k β hβ‖ w m

/-- The window laws are probability measures, are consistent, and are invariant under the time
shift. -/
theorem stationaryWilsonLaw_stationary (k : Fin 3 → Nat) {β : ℝ} {hβ : 0 ≤ β} {w : Omega k → ℝ}
    {v : Lp ℂ 2 (sliceHaar k)} (hv : IsTransferVacuum k β hβ w v) (m : ℕ) :
    IsProbabilityMeasure (stationaryWilsonLaw k β hβ w m) ∧
    (stationaryWilsonLaw k β hβ w (m + 1)).map (fun A => fun s : Fin (m + 1) => A s.castSucc) =
      stationaryWilsonLaw k β hβ w m ∧
    (stationaryWilsonLaw k β hβ w (m + 1)).map (fun A => fun s : Fin (m + 1) => A s.succ) =
      stationaryWilsonLaw k β hβ w m := by
  have hK : Measurable (Function.uncurry (transferKernel k β)) := transferKernel_measurable k β
  have h0 := transferKernel_pos k hβ
  have h1 : ∀ a b, transferKernel k β a b ≤ 1 := fun a b => (transferKernel_bounds k β hβ a b).2
  have hL := transferOperator_norm_pos k β hβ
  exact ⟨windowLaw_probability _ hK h0 h1 hL hv.kernel m,
    windowLaw_init _ hK h0 h1 hL hv.kernel m,
    windowLaw_tail _ hK h0 h1 (transferKernel_symm k β) hL hv.kernel m⟩

/-- Iterated kernels converge to the vacuum projection at the fixed-volume gap rate. -/
theorem kpow_vacuum_bound (k : Fin 3 → Nat) {β : ℝ} {hβ : 0 ≤ β} {w : Omega k → ℝ}
    {v : Lp ℂ 2 (sliceHaar k)} (hv : IsTransferVacuum k β hβ w v) (n : ℕ) (a b : Omega k) :
    |kpow (sliceHaar k) (transferKernel k β) (n + 1) a b -
      ‖transferOperator k β hβ‖ ^ (n + 2) * (w a * w b)| ≤
      (‖transferOperator k β hβ‖ * (1 - transferFloor k β * ‖transferOperator k β hβ‖)) ^ n * 2 := by
  have hL := transferOperator_norm_pos k β hβ
  have hK : Measurable (Function.uncurry (transferKernel k β)) := transferKernel_measurable k β
  have hb := transferKernel_abs_le_one k β hβ
  have hw := hv.kernel
  have hgap := hv.decay
  have hTapp := transferOperator_apply k β hβ
  have hTe := hv.eigen
  set T := transferOperator k β hβ with hT
  set L := ‖T‖ with hLdef
  -- the column of the kernel at `b`, minus its vacuum component
  have hsec : Measurable (fun c => transferKernel k β c b) :=
    Measurable.comp (g := Function.uncurry (transferKernel k β)) (f := fun c : Omega k => (c, b)) hK
      (measurable_id.prodMk measurable_const)
  let g : Omega k → ℝ := fun c => transferKernel k β c b - L * w b * w c
  have hgm : Measurable g := hsec.sub (hw.measurable.const_mul _)
  have hLw : ∀ c, 0 ≤ L * w c ∧ L * w c ≤ 1 := fun c =>
    ⟨(mul_pos hL (hw.pos c)).le, (mul_le_mul_of_nonneg_left (hw.le c) hL.le).trans
      (mul_inv_cancel₀ hL.ne').le⟩
  have hgi : Integrable (fun c => g c ^ 2) (sliceHaar k) := by
    have hB : ∀ c, |g c| ≤ 1 + L * w b * L⁻¹ := by
      intro c
      refine (abs_sub _ _).trans (add_le_add (hb c b) ?_)
      rw [abs_of_nonneg (mul_nonneg (hLw b).1 (hw.pos c).le)]
      exact mul_le_mul_of_nonneg_left (hw.le c) (hLw b).1
    refine Integrable.of_bound (hgm.pow_const 2).aestronglyMeasurable ((1 + L * w b * L⁻¹) ^ 2)
      (Filter.Eventually.of_forall (fun c => ?_))
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB c) 2
  have hgL : MemLp (fun c => (g c : ℂ)) 2 (sliceHaar k) := by
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.measurable_ofReal.comp hgm).aestronglyMeasurable).mpr ?_
    refine hgi.congr (Filter.Eventually.of_forall (fun c => ?_))
    change g c ^ 2 = ‖(g c : ℂ)‖ ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let G : Lp ℂ 2 (sliceHaar k) := hgL.toLp _
  have hG : G =ᵐ[sliceHaar k] fun c => (g c : ℂ) := hgL.coeFn_toLp
  have hwi : Integrable w (sliceHaar k) := groundState_integrable _ hw
  have hw2 : Integrable (fun c => w c ^ 2) (sliceHaar k) := by
    by_contra h
    have := hw.normalized
    rw [integral_undef h] at this
    exact zero_ne_one this
  have hKw : Integrable (fun c => transferKernel k β c b * w c) (sliceHaar k) :=
    hwi.bdd_mul (c := 1) hsec.aestronglyMeasurable (Filter.Eventually.of_forall (fun c => hb c b))
  have hKwv : ∫ c, transferKernel k β c b * w c ∂sliceHaar k = L * w b := by
    rw [← hw.eigen b]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun c => by
      simp only [transferKernel_symm k β c b]))
  have horth : ⟪v, G⟫_ℂ = 0 := by
    rw [L2.inner_def]
    have h1 : ∫ c, ⟪v c, G c⟫_ℂ ∂sliceHaar k =
        ((∫ c, (transferKernel k β c b * w c - L * w b * w c ^ 2) ∂sliceHaar k : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hv.coe, hG] with c h1 h2
      rw [h1, h2]
      simp only [RCLike.inner_apply, Complex.conj_ofReal, g]
      push_cast
      ring
    rw [h1, integral_sub hKw (hw2.const_mul _), integral_const_mul, hKwv, hw.normalized, mul_one,
      sub_self, Complex.ofReal_zero]
  have hGn : ‖G‖ ≤ 2 := by
    have h1 : ‖G‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_integral, integral_congr_ae (hG.mono (fun c hc => by
        simp only [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]) :
        (fun c => ‖G c‖ ^ 2) =ᵐ[sliceHaar k] fun c => g c ^ 2)]
      have e : (fun c => g c ^ 2) = fun c => transferKernel k β c b ^ 2 -
          (2 * (L * w b)) * (transferKernel k β c b * w c) + (L * w b) ^ 2 * w c ^ 2 := by
        funext c
        simp only [g]
        ring
      have hK2 : Integrable (fun c => transferKernel k β c b ^ 2) (sliceHaar k) :=
        Integrable.of_bound (hsec.pow_const 2).aestronglyMeasurable 1
          (Filter.Eventually.of_forall (fun c => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (hb c b)))
      have hK2' : ∫ c, transferKernel k β c b ^ 2 ∂sliceHaar k ≤ 1 := by
        calc _ ≤ ∫ _c, (1 : ℝ) ∂sliceHaar k := integral_mono hK2 (integrable_const _) (fun c => by
              have := pow_le_one₀ (n := 2) (abs_nonneg _) (hb c b)
              rwa [sq_abs] at this)
          _ = 1 := by simp
      have i1 : Integrable (fun c => transferKernel k β c b ^ 2 -
          (2 * (L * w b)) * (transferKernel k β c b * w c)) (sliceHaar k) :=
        hK2.sub (hKw.const_mul _)
      rw [e, integral_add i1 (hw2.const_mul _),
        integral_sub hK2 (hKw.const_mul _), integral_const_mul, integral_const_mul, hKwv,
        hw.normalized]
      nlinarith [sq_nonneg (L * w b)]
    nlinarith [norm_nonneg G]
  -- iterating the operator iterates the kernel
  have h0 := transferKernel_pos k hβ
  have h1 : ∀ a b, transferKernel k β a b ≤ 1 := fun a b => (transferKernel_bounds k β hβ a b).2
  have hsecL : ∀ a, Measurable (fun c => transferKernel k β a c) := fun a =>
    Measurable.comp (g := Function.uncurry (transferKernel k β)) (f := fun c : Omega k => (a, c)) hK
      (measurable_const.prodMk measurable_id)
  have hstep : ∀ n : ℕ, ((T^[n] G : Lp ℂ 2 (sliceHaar k)) =ᵐ[sliceHaar k] fun c =>
      ((kpow (sliceHaar k) (transferKernel k β) n c b - L ^ (n + 1) * w b * w c : ℝ) : ℂ)) →
      ∀ a, SymmetricKernelOperator.apply (sliceHaar k) (transferKernel k β) (T^[n] G) a =
        ((kpow (sliceHaar k) (transferKernel k β) (n + 1) a b - L ^ (n + 2) * w b * w a : ℝ) : ℂ) := by
    intro n hn a
    have i1 : Integrable (fun c => transferKernel k β a c *
        kpow (sliceHaar k) (transferKernel k β) n c b) (sliceHaar k) := by
      refine Integrable.of_bound ((hsecL a).mul (Measurable.comp
        (g := Function.uncurry (kpow (sliceHaar k) (transferKernel k β) n))
        (f := fun c : Omega k => (c, b)) (kpow_measurable _ hK n)
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun c => ?_))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_one_aux (hb a c) (abs_nonneg _) (kpow_abs_le_one _ h0 h1 n c b)
    have i2 : Integrable (fun c => transferKernel k β a c * w c) (sliceHaar k) :=
      hwi.bdd_mul (c := 1) (hsecL a).aestronglyMeasurable (Filter.Eventually.of_forall (hb a))
    have e1 : SymmetricKernelOperator.apply (sliceHaar k) (transferKernel k β) (T^[n] G) a =
        ((∫ c, (transferKernel k β a c * kpow (sliceHaar k) (transferKernel k β) n c b -
          L ^ (n + 1) * w b * (transferKernel k β a c * w c)) ∂sliceHaar k : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (hn.mono (fun c hc => ?_))
      simp only [hc]
      push_cast
      ring
    rw [e1, integral_sub i1 (i2.const_mul _), integral_const_mul, hw.eigen a]
    congr 1
    change kpow (sliceHaar k) (transferKernel k β) (n + 1) a b - _ = _
    ring
  have hiter : ∀ n : ℕ, (T^[n] G : Lp ℂ 2 (sliceHaar k)) =ᵐ[sliceHaar k] fun c =>
      ((kpow (sliceHaar k) (transferKernel k β) n c b - L ^ (n + 1) * w b * w c : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero =>
      refine hG.trans (Filter.Eventually.of_forall (fun c => ?_))
      simp only [g, zero_add, pow_one]
      rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (hTapp (T^[n] G)).trans (Filter.Eventually.of_forall (fun a => ?_))
      exact hstep n ih a
  have hfin := hstep n (hiter n) a
  have hnorm := SymmetricKernelOperator.norm_apply_le (sliceHaar k) (transferKernel k β) hb
    (T^[n] G) a
  rw [hfin, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hd := (hgap G horth n).2
  have e2 : L ^ (n + 2) * (w a * w b) = L ^ (n + 2) * w b * w a := by ring
  rw [e2]
  refine hnorm.trans (hd.trans (mul_le_mul_of_nonneg_left hGn ?_))
  exact pow_nonneg (transferGap_factor_nonneg k β hβ) n

/-- Window observables of the actual periodic Wilson weight are cyclic kernel integrals. -/
theorem wilson_slice_integral (k : Fin 3 → Nat) (t : Nat) {β : ℝ} (hβ : 0 ≤ β)
    {F : (FiniteTime t → Omega k) → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ A, |F A| ≤ M) :
    ∫ u, F (sliceAt k t u) * Real.exp (-β * finiteWilsonAction k t u) ∂finiteProductHaar k t =
      ∫ A, F A * ∏ j, transferKernel k β (A j) (A (finiteTimeNext t j))
        ∂Measure.pi (fun _ : FiniteTime t => sliceHaar k) := by
  have hp := assembleField_haar_preserving k t
  have hs : Measurable (sliceAt k t) :=
    Measurable.of_eval (fun j => Measurable.of_eval (fun l => measurable_pi_apply _))
  have hw : Measurable (fun u : FiniteRawLink k t → SU2 =>
      Real.exp (-β * finiteWilsonAction k t u)) :=
    (Real.continuous_exp.comp (continuous_const.mul (finiteWilsonAction_continuous k t))).measurable
  have hm : Measurable (fun u : FiniteRawLink k t → SU2 =>
      F (sliceAt k t u) * Real.exp (-β * finiteWilsonAction k t u)) :=
    (Measurable.comp (g := F) hF hs).mul hw
  have hb : ∀ u : FiniteRawLink k t → SU2,
      ‖F (sliceAt k t u) * Real.exp (-β * finiteWilsonAction k t u)‖ ≤ M := by
    intro u
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    have h : Real.exp (-β * finiteWilsonAction k t u) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (finiteWilsonAction_nonneg k t u))
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (hM _)
  have hi : Integrable (fun u : FiniteRawLink k t → SU2 =>
      F (sliceAt k t u) * Real.exp (-β * finiteWilsonAction k t u)) (finiteProductHaar k t) := by
    have : IsProbabilityMeasure (finiteProductHaar k t) := ⟨finiteProductHaar_univ k t⟩
    exact Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hb)
  conv_lhs => rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  refine (integral_prod _ (hp.integrable_comp_of_integrable hi)).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall (fun A => ?_))
  change ∫ W, F A * Real.exp (-β * finiteWilsonAction k t (assembleField k t (A, W))) ∂_ = _
  rw [integral_const_mul]
  simp only [wilsonWeight_step_product]
  rw [integral_fintype_prod_eq_prod
    (fun j (V : TemporalSlice k) => stepWeight k β (A j) V (A (finiteTimeNext t j)))]
  rfl

theorem finiteTimePeriod_pos (t : Nat) : 0 < finiteTimePeriod t :=
  Nat.pow_pos (by norm_num)

/-- Expectations in the actual finite periodic Wilson measure as ratios of cyclic integrals. -/
theorem finiteWilsonMeasure_slice_expectation (k : Fin 3 → Nat) (t : Nat) {β : ℝ} (hβ : 0 ≤ β)
    {F : (FiniteTime t → Omega k) → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ A, |F A| ≤ M) :
    ∫ u, F (sliceAt k t u) ∂finiteWilsonMeasure k t β =
      (∫ A, F A * ∏ j, transferKernel k β (A j) (A (finiteTimeNext t j))
        ∂Measure.pi (fun _ : FiniteTime t => sliceHaar k)) /
      ∫ A, 1 * ∏ j, transferKernel k β (A j) (A (finiteTimeNext t j))
        ∂Measure.pi (fun _ : FiniteTime t => sliceHaar k) := by
  have hZ : (finiteWilsonZ k t β).toReal = ∫ A : FiniteTime t → Omega k,
      1 * ∏ j, transferKernel k β (A j) (A (finiteTimeNext t j))
        ∂Measure.pi (fun _ : FiniteTime t => sliceHaar k) := by
    simp only [one_mul]
    exact finiteWilsonZ_eq_transfer_trace k t β
  unfold finiteWilsonMeasure
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (finiteWilsonWeight_measurable k t β)
    (Filter.Eventually.of_forall (finiteWilsonWeight_lt_top k t β)), ENNReal.toReal_inv, hZ,
    smul_eq_mul, inv_mul_eq_div, ← wilson_slice_integral k t hβ hF hM]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  change (ENNReal.ofReal (Real.exp (-β * finiteWilsonAction k t u))).toReal • F (sliceAt k t u) = _
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- Normalized cyclic integrals converge to stationary-window expectations. -/
theorem cyclic_integral_limit (k : Fin 3 → Nat) {β : ℝ} {hβ : 0 ≤ β} {w : Omega k → ℝ}
    {v : Lp ℂ 2 (sliceHaar k)} (hv : IsTransferVacuum k β hβ w v) (m : ℕ)
    {F : (Fin (m + 1) → Omega k) → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ B, |F B| ≤ M) :
    Tendsto (fun n : ℕ => (∫ B, F B * (pathProd (transferKernel k β) m B *
      kpow (sliceHaar k) (transferKernel k β) (n + 1) (B (Fin.last m)) (B 0))
      ∂Measure.pi (fun _ => sliceHaar k)) / ‖transferOperator k β hβ‖ ^ (m + n + 2)) atTop
      (𝓝 (∫ B, F B ∂stationaryWilsonLaw k β hβ w m)) := by
  have hL := transferOperator_norm_pos k β hβ
  have hK : Measurable (Function.uncurry (transferKernel k β)) := transferKernel_measurable k β
  have h0 := transferKernel_pos k hβ
  have h1 : ∀ a b, transferKernel k β a b ≤ 1 := fun a b => (transferKernel_bounds k β hβ a b).2
  have hw := hv.kernel
  have hbd := kpow_vacuum_bound k hv
  have hr0 := transferGap_factor_nonneg k β hβ
  have hr1 := transferGap_factor_lt k β hβ
  unfold stationaryWilsonLaw
  rw [integral_windowLaw _ hK h0 h1 hL hw]
  set L := ‖transferOperator k β hβ‖ with hLdef
  generalize L * (1 - transferFloor k β * L) = r at hbd hr0 hr1
  have hq0 : 0 ≤ r / L := div_nonneg hr0 hL.le
  have hq1 : r / L < 1 := (div_lt_one hL).mpr hr1
  have hker : ∀ (n : ℕ) a b, |kpow (sliceHaar k) (transferKernel k β) (n + 1) a b / L ^ (n + 2) -
      w a * w b| ≤ (r / L) ^ n * (2 / L ^ 2) := by
    intro n a b
    have hLn := pow_pos hL (n + 2)
    have e : kpow (sliceHaar k) (transferKernel k β) (n + 1) a b / L ^ (n + 2) - w a * w b =
        (kpow (sliceHaar k) (transferKernel k β) (n + 1) a b - L ^ (n + 2) * (w a * w b)) /
          L ^ (n + 2) := by
      field_simp
    rw [e, abs_div, abs_of_pos hLn, div_le_iff₀ hLn]
    refine (hbd n a b).trans (le_of_eq ?_)
    rw [div_pow, pow_add]
    field_simp
  have hpt : ∀ a b, Tendsto (fun n : ℕ =>
      kpow (sliceHaar k) (transferKernel k β) (n + 1) a b / L ^ (n + 2)) atTop (𝓝 (w a * w b)) := by
    intro a b
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => (r / L) ^ n * (2 / L ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (2 / L ^ 2)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hker n a b) hlim
  have hkb : ∀ (n : ℕ) a b, |kpow (sliceHaar k) (transferKernel k β) (n + 1) a b / L ^ (n + 2)| ≤
      L⁻¹ * L⁻¹ + 2 / L ^ 2 := by
    intro n a b
    have t1 := hker n a b
    have t2 : |w a * w b| ≤ L⁻¹ * L⁻¹ := by
      rw [abs_of_pos (mul_pos (hw.pos a) (hw.pos b))]
      exact mul_le_mul (hw.le a) (hw.le b) (hw.pos b).le (inv_pos.mpr hL).le
    have t3 : (r / L) ^ n * (2 / L ^ 2) ≤ 2 / L ^ 2 :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq0 hq1.le)
    have t4 := abs_sub_abs_le_abs_sub
      (kpow (sliceHaar k) (transferKernel k β) (n + 1) a b / L ^ (n + 2)) (w a * w b)
    linarith
  have hform : ∀ n : ℕ, (∫ B, F B * (pathProd (transferKernel k β) m B *
      kpow (sliceHaar k) (transferKernel k β) (n + 1) (B (Fin.last m)) (B 0))
      ∂Measure.pi (fun _ => sliceHaar k)) / L ^ (m + n + 2) =
      ∫ B, F B * pathProd (transferKernel k β) m B / L ^ m *
        (kpow (sliceHaar k) (transferKernel k β) (n + 1) (B (Fin.last m)) (B 0) / L ^ (n + 2))
      ∂Measure.pi (fun _ => sliceHaar k) := by
    intro n
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun B => ?_))
    have e : L ^ (m + n + 2) = L ^ m * L ^ (n + 2) := by rw [← pow_add, add_assoc]
    simp only [e]
    field_simp
  simp only [hform]
  have hPm := pathProd_measurable hK m
  refine tendsto_integral_of_dominated_convergence
    (fun _ => M / L ^ m * (L⁻¹ * L⁻¹ + 2 / L ^ 2)) (fun n => ?_) (integrable_const _)
    (fun n => Filter.Eventually.of_forall (fun B => ?_))
    (Filter.Eventually.of_forall (fun B => ?_))
  · have hkm : Measurable (fun B : Fin (m + 1) → Omega k =>
        kpow (sliceHaar k) (transferKernel k β) (n + 1) (B (Fin.last m)) (B 0)) :=
      Measurable.comp (g := Function.uncurry (kpow (sliceHaar k) (transferKernel k β) (n + 1)))
        (f := fun B : Fin (m + 1) → Omega k => (B (Fin.last m), B 0)) (kpow_measurable _ hK (n + 1))
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    exact (((hF.mul hPm).div_const _).mul (hkm.div_const _)).aestronglyMeasurable
  · have p := pathProd_bounds h0 h1 m B
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM B)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul ?_ (hkb n _ _) (abs_nonneg _) (div_nonneg hM0 (pow_pos hL m).le)
    rw [abs_div, abs_of_pos (pow_pos hL m), abs_mul, abs_of_pos p.1]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) p.2).trans (hM B)) (pow_pos hL m).le
  · have h := (hpt (B (Fin.last m)) (B 0)).const_mul
      (F B * pathProd (transferKernel k β) m B / L ^ m)
    have e : windowDensity (transferKernel k β) L w m B * F B =
        F B * pathProd (transferKernel k β) m B / L ^ m * (w (B (Fin.last m)) * w (B 0)) := by
      unfold windowDensity
      ring
    rw [e]
    exact h

/-- **Original-time stationary law.** At fixed spatial volume and `β ≥ 0`, the law of any
`m + 1` consecutive time slices under the actual periodic SU(2) Wilson measure converges, as the
time period tends to infinity, to the stationary window law built from the transfer vacuum. -/
theorem finiteWilsonMeasure_tendsto_stationary (k : Fin 3 → Nat) {β : ℝ} {hβ : 0 ≤ β}
    {w : Omega k → ℝ} {v : Lp ℂ 2 (sliceHaar k)} (hv : IsTransferVacuum k β hβ w v) (m : ℕ)
    {F : (Fin (m + 1) → Omega k) → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ B, |F B| ≤ M) :
    Tendsto (fun t : ℕ => ∫ u, F (firstSlices (finiteTimePeriod_pos t) m (sliceAt k t u))
      ∂finiteWilsonMeasure k t β) atTop (𝓝 (∫ B, F B ∂stationaryWilsonLaw k β hβ w m)) := by
  have hL := transferOperator_norm_pos k β hβ
  have hK : Measurable (Function.uncurry (transferKernel k β)) := transferKernel_measurable k β
  have h0 := transferKernel_pos k hβ
  have h1 : ∀ a b, transferKernel k β a b ≤ 1 := fun a b => (transferKernel_bounds k β hβ a b).2
  have hP := (stationaryWilsonLaw_stationary k hv m).1
  have hone := cyclic_integral_limit k hv m (F := fun _ => 1) measurable_const (M := 1) (by simp)
  have hnum := cyclic_integral_limit k hv m hF hM
  have h1' : ∫ _B, (1 : ℝ) ∂stationaryWilsonLaw k β hβ w m = 1 := by simp
  rw [h1'] at hone
  have hrat := hnum.div hone one_ne_zero
  rw [div_one] at hrat
  -- the number of integrated slices tends to infinity
  have hsub : Tendsto (fun t : ℕ => finiteTimePeriod t - (m + 2)) atTop atTop := by
    refine (tendsto_sub_atTop_nat (m + 2)).comp ?_
    refine tendsto_atTop_mono (fun t => ?_) tendsto_id
    exact ((Nat.le_add_right t 2).trans (Nat.lt_two_pow_self).le)
  refine (hrat.comp hsub).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (m + 2)] with t ht
  have hN : m + 2 ≤ finiteTimePeriod t :=
    ht.trans ((Nat.le_add_right t 2).trans (Nat.lt_two_pow_self).le)
  have hmn : finiteTimePeriod t = (m + 1) + ((finiteTimePeriod t - (m + 2)) + 1) := by omega
  have hfs : Measurable (firstSlices (X := Omega k) (finiteTimePeriod_pos t) m) :=
    Measurable.of_eval (fun s => measurable_pi_apply _)
  have hexp := finiteWilsonMeasure_slice_expectation k t hβ
    (F := fun A => F (firstSlices (finiteTimePeriod_pos t) m A))
    (Measurable.comp (g := F) hF hfs) (M := M) (fun _ => hM _)
  have c1 := cyclic_integral (sliceHaar k) hK h0 h1 (finiteTimePeriod_pos t) m _ hmn hF hM
  have c2 := cyclic_integral (sliceHaar k) hK h0 h1 (finiteTimePeriod_pos t) m _ hmn
    (F := fun _ => 1) measurable_const (M := 1) (by simp)
  have e1 : (∫ u, F (firstSlices (finiteTimePeriod_pos t) m (sliceAt k t u))
      ∂finiteWilsonMeasure k t β) = _ := hexp.trans (congrArg₂ (fun x y : ℝ => x / y) c1 c2)
  rw [e1]
  have hLn := pow_pos hL (m + (finiteTimePeriod t - (m + 2)) + 2)
  exact div_div_div_cancel_right₀ hLn.ne' _ _
#print axioms stationaryWilsonLaw_stationary
#print axioms kpow_vacuum_bound
#print axioms finiteWilsonMeasure_tendsto_stationary
end
end AxiomWilsonStationaryCandidate

/-! Verified endpoint of the strong-coupling program. -/
namespace AxiomWilsonStationaryCandidate
/-- There is an explicit coupling window in which one positive lattice gap serves every spatial
volume. This says nothing about large `β`; `SU2UniformPhysicalGap` remains open. -/
def su2StrongCouplingVolumeUniformGap : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β), 6720 * β < 1 → ∃ g : ℝ, 0 < g ∧ ∀ k, HasLatticeGap k β hβ.le g

theorem su2StrongCouplingVolumeUniformGap_verified : su2StrongCouplingVolumeUniformGap :=
  fun _ hβ hs => ⟨_, strongCoupling_gap_pos hβ hs, strongCoupling_uniform_gap hβ hs.le⟩
#print axioms su2StrongCouplingVolumeUniformGap_verified
end AxiomWilsonStationaryCandidate

#massgapAuditAll
