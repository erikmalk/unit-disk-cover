module
public import Universal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Adaptive pair weights in a loss argument

Perrault's comparison can be charged with coefficients depending on the *current*
orientation. The star around a hole cannot have many large intersections:
competitors outside the star consume a guaranteed minimum loss of their own.
In particular the admissible coefficient of a large intersection is much bigger
than `1 / 13`. See `Loss.md` for the analytic bounds still needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace DiskCover.Loss

variable {ι X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Comparing sites `0` and `b` is a scalar test along any ray `s • u`.
It is not necessary to assume `u` has unit length here. -/
theorem polar_comparison (s : ℝ) (u b : ℂ) (hb : b ≠ 0) :
    dist (s • u) 0 ≤ dist (s • u) b ↔
    s * (2 * (u.re * b.re + u.im * b.im) / ‖b‖ ^ 2) ≤ 1 := by
  have hp : 0 < ‖b‖ ^ 2 := pow_pos (norm_pos_iff.mpr hb) _
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, ← mul_div_assoc, div_le_iff₀ hp,
    dist_zero_right, dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  constructor <;> intro h <;> nlinarith

/-- The active competitor at radius one can depend on direction. It exists
even though the disks are open: the competing holes are closed. -/
theorem boundary (s : Finset ι) (H : ι → Set ℝ) (hc : ∀ i ∈ s, IsClosed (H i))
    (cover : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ i ∈ s, t ∈ H i) :
    ∃ i ∈ s, (1 : ℝ) ∈ H i := by
  have h : IsClosed (⋃ i ∈ s, H i) := isClosed_biUnion_finset hc
  have hs : Set.Ioo (0 : ℝ) 1 ⊆ ⋃ i ∈ s, H i := by
    intro x hx
    simpa using cover x hx
  suffices (1 : ℝ) ∈ ⋃ i ∈ s, H i by simpa using this
  apply closure_minimal hs h
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  exact Set.right_mem_Icc.mpr (by norm_num)

/-- A hole indicator is `h`; `l` marks the part assigned to other points.
At most one indicator can be retained. No assumptions about tie-breaking. -/
theorem star_at (s : Finset ι) (i : ι) (h l : ι → ℝ)
    (hl : ∀ j ∈ s, 0 ≤ l j)
    (hb : h i = 0 ∨ h i = 1)
    (retain : ∑ j ∈ s, (h j - l j) ≤ 1) (hi : i ∈ s) :
    ∑ j ∈ s.erase i, h i * h j ≤ ∑ j ∈ s, l j := by
  rw [← mul_sum]
  rcases hb with h0 | h1
  · rw [h0, zero_mul]
    exact sum_nonneg hl
  · rw [h1, one_mul]
    rw [sum_sub_distrib, ← add_sum_erase _ h hi, h1] at retain
    linarith

/-- Intersection charges for *every* substar, not just the full star. -/
theorem star (s : Finset ι) (i : ι) (hi : i ∈ s) (h l : ι → X → ℝ)
    (hb : ∀ x, h i x = 0 ∨ h i x = 1)
    (hl : ∀ j ∈ s, ∀ x, 0 ≤ l j x)
    (ht : ∀ x, ∑ j ∈ s, (h j x - l j x) ≤ 1)
    (hhm : ∀ j ∈ s, Integrable (fun x => h i x * h j x) μ)
    (hlm : ∀ j ∈ s, Integrable (l j) μ) :
    ∑ j ∈ s.erase i, (∫ x, h i x * h j x ∂μ) ≤ ∑ j ∈ s, (∫ x, l j x ∂μ) := by
  have hm : ∀ j ∈ s.erase i, Integrable (fun x => h i x * h j x) μ :=
    fun j hj => hhm j (mem_of_mem_erase hj)
  rw [← integral_finsetSum _ hm, ← integral_finsetSum _ hlm]
  apply integral_mono (integrable_finsetSum _ hm) (integrable_finsetSum _ hlm)
  intro x
  exact star_at s i (fun j => h j x) (fun j => l j x)
    (fun j hj => hl j hj x) (hb x) (ht x) hi

/-- `over` is the *whole* pair intersection, not its half. -/
def charge (floor budget over : ℝ) := max (over - floor) 0 / budget

theorem charges_le_one (s : Finset ι) (i : ι) (hi : i ∈ s)
    (over loss : ι → ℝ) (floor budget : ℝ) (hb : 0 < budget)
    (ht : ∑ j ∈ s, loss j ≤ budget + ((s.erase i).card : ℝ) * floor)
    (hf : ∀ j ∈ s, floor ≤ loss j)
    (hs : ∀ t ⊆ s, i ∈ t → ∑ j ∈ t.erase i, over j ≤ ∑ j ∈ t, loss j) :
    ∑ j ∈ s.erase i, charge floor budget (over j) ≤ 1 := by
  let t := (s.erase i).filter (fun j => floor < over j)
  have hsub : t ⊆ s.erase i := filter_subset _ _
  have hn : i ∉ t := fun h => notMem_erase _ _ (hsub h)
  have ht' := hs (insert i t) (insert_subset hi (hsub.trans (erase_subset _ _)))
    (mem_insert_self _ _)
  rw [erase_insert hn, sum_insert hn] at ht'
  have hcomp : ∑ j ∈ t, (loss j - floor) ≤ ∑ j ∈ s.erase i, (loss j - floor) := by
    exact sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => sub_nonneg.mpr (hf _ (mem_of_mem_erase hj)))
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hcomp
  rw [← add_sum_erase _ loss hi] at ht
  have hm : ∑ j ∈ s.erase i, max (over j - floor) 0 = ∑ j ∈ t, (over j - floor) := by
    unfold t
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    split <;> simp <;> linarith
  unfold charge
  rw [← sum_div, hm, div_le_one hb, sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

/-- The positive and negative parts are separated: only the negative part
consumes weight. Inactive competitors have zero loss density. -/
def shortfall (w l : ℝ) (a : Prop) := if a then max (w - l) 0 else 0

def excess (w l : ℝ) := max (l - w) 0

theorem ray (s : Finset ι) (a : ι → Prop) (l c : ι → ℝ) (w m : ℝ)
    (active : ∃ j ∈ s, a j) (upper : ∀ j ∈ s, l j ≤ m)
    (hc : ∀ j ∈ s, 0 ≤ c j) (hs : ∑ j ∈ s, c j ≤ 1) :
    w - m ≤ ∑ j ∈ s, (shortfall w (l j) (a j) - c j * excess w (l j)) := by
  have hn (j : ι) : 0 ≤ shortfall w (l j) (a j) := by
    unfold shortfall
    split <;> simp
  by_cases h : w ≤ m
  · calc
      w - m ≤ ∑ j ∈ s, c j * (w - m) := by
        rw [← sum_mul]
        nlinarith
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have he : excess w (l j) ≤ m - w := max_le (by linarith [upper j hj]) (by linarith)
        nlinarith [hn j, mul_le_mul_of_nonneg_left he (hc j hj)]
  · have he (j : ι) (hj : j ∈ s) : excess w (l j) = 0 :=
      max_eq_right (by linarith [upper j hj])
    obtain ⟨k, hk, ha⟩ := active
    have hle : w - m ≤ shortfall w (l k) (a k) := by
      rw [shortfall, ite_eq_left ha]
      exact le_trans (by linarith [upper k hk]) (le_max_left _ _)
    refine hle.trans ((single_le_sum (f := fun j => shortfall w (l j) (a j))
      (fun j _ => hn j) hk).trans ?_)
    apply sum_le_sum
    intro j hj
    simp [he j hj]

theorem row (s : Finset ι) (a : ι → X → Prop) (l : ι → X → ℝ) (c : ι → ℝ)
    (w m : X → ℝ) (active : ∀ x, ∃ j ∈ s, a j x)
    (upper : ∀ j ∈ s, ∀ x, l j x ≤ m x)
    (hc : ∀ j ∈ s, 0 ≤ c j) (hs : ∑ j ∈ s, c j ≤ 1)
    (hw : Integrable w μ) (hm : Integrable m μ)
    (hk : ∀ j ∈ s, Integrable (fun x => shortfall (w x) (l j x) (a j x)) μ)
    (he : ∀ j ∈ s, Integrable (fun x => excess (w x) (l j x)) μ) :
    (∫ x, w x ∂μ) - (∫ x, m x ∂μ) ≤ ∑ j ∈ s,
      ((∫ x, shortfall (w x) (l j x) (a j x) ∂μ) - c j * (∫ x, excess (w x) (l j x) ∂μ)) := by
  let F := fun j x => shortfall (w x) (l j x) (a j x) - c j * excess (w x) (l j x)
  have hf (j) (hj : j ∈ s) : Integrable (F j) μ := (hk j hj).sub ((he j hj).const_mul (c j))
  rw [← integral_sub hw hm]
  calc
    _ ≤ ∫ x, ∑ j ∈ s, F j x ∂μ := by
      apply integral_mono (hw.sub hm) (integrable_finsetSum _ hf)
      intro x
      exact ray s (fun j => a j x) (fun j => l j x) c (w x) (m x)
        (active x) (fun j hj => upper j hj x) hc hs
    _ = _ := by
      rw [integral_finsetSum _ hf]
      apply sum_congr rfl
      intro j hj
      unfold F
      rw [integral_sub (hk j hj) ((he j hj).const_mul _), integral_const_mul]

section Fourteen

variable {s : Finset ι}

/-- The full orientation-dependent coefficient, applied only to excess. -/
def coeff := charge 0.023 0.7521

theorem coeff_nonneg (x : ℝ) : 0 ≤ coeff x :=
  div_nonneg (le_max_right _ _) (by norm_num)

/-- One-sided propagation of support errors. `l'` is the loss computed
from an upper support, and `c` is a cap on that loss. -/
theorem clipped_mono {l' l c : ℝ} (h : l' ≤ l) :
    l' - max (l' - c) 0 ≤ l - max (l - c) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- No independent upper estimate on the excess is needed. -/
theorem support_bound {A A' J J' E E' : ℝ}
    (ha : A ≤ A') (hj : J' ≤ J) (he : E' ≤ E) (he0 : 0 ≤ E')
    (hc : J' - E' ≤ J - E) :
    A - J + E - coeff (2 * J) * E ≤ A' - J' + E' - coeff (2 * J') * E' := by
  have hm : coeff (2 * J') ≤ coeff (2 * J) := by
    unfold coeff charge
    exact div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) (by norm_num)
  have hp := mul_le_mul hm he he0 (coeff_nonneg _)
  linarith

/-- Only projections beating the unperturbed hexagon need to be
enclosed. A single rescaled vector suffices when `err < base`. -/
theorem support_rescale {base err p p' : ℝ} (he : 0 ≤ err) (hb : err < base)
    (h : p' ≤ p + err) : p' ≤ max base ((1 + err / (base - err)) * p) := by
  by_cases hs : p' ≤ base
  · exact hs.trans (le_max_left _ _)
  have hd : 0 < base - err := by linarith
  refine le_trans ?_ (le_max_right _ _)
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  apply h.trans
  exact add_le_add_right ((le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (by linarith) he)) _

theorem size13 (h : s.card = 14) {i : ι} (hi : i ∈ s) : ((s.erase i).card : ℝ) = 13 := by
  rw [card_erase_of_mem hi, h]
  norm_num

/-- Total loss on the translation cell when the holes cover it. -/
theorem total14 [IsFiniteMeasure μ] (h : s.card = 14) (hole lost : ι → X → ℝ)
    (mass : μ.real Set.univ = 2 * Real.sqrt 3)
    (area : ∀ i ∈ s, (∫ x, hole i x ∂μ) = 2 * Real.sqrt 3 - Real.pi)
    (hh : ∀ i ∈ s, Integrable (hole i) μ) (hl : ∀ i ∈ s, Integrable (lost i) μ)
    (assign : ∀ x, ∑ i ∈ s, (hole i x - lost i x) = 1) :
    ∑ i ∈ s, (∫ x, lost i x ∂μ) ≤ 1.05103 := by
  have eq : (∫ x, ∑ i ∈ s, (hole i x - lost i x) ∂μ) = ∫ _x, (1 : ℝ) ∂μ := by
    simp only [assign]
  have hm (i : ι) (hi : i ∈ s) : Integrable (fun x => hole i x - lost i x) μ :=
    (hh i hi).sub (hl i hi)
  rw [integral_finsetSum _ hm, integral_const, mass, smul_eq_mul, mul_one] at eq
  have he (i : ι) (hi : i ∈ s) : (∫ x, hole i x - lost i x ∂μ) =
      2 * Real.sqrt 3 - Real.pi - (∫ x, lost i x ∂μ) := by
    rw [integral_sub (hh i hi) (hl i hi), area i hi]
  rw [sum_congr rfl he, sum_sub_distrib, sum_const, nsmul_eq_mul, h] at eq
  have hs : Real.sqrt 3 ≤ 1.73205081 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  norm_num at eq
  linarith [Real.pi_gt_d20]

/-- The smaller cap comparison: each hole loses at least .023. -/
theorem floor14 (h : s.card = 14) {i : ι} (hi : i ∈ s) {loss : ℝ} (K : ι → ℝ)
    (hk : ∀ j ∈ s.erase i, K j ≤ 0.00289)
    (hrow : 0.06059 - loss ≤ ∑ j ∈ s.erase i, K j) : 0.023 ≤ loss := by
  have ha := hrow.trans (sum_le_sum hk)
  rw [sum_const, nsmul_eq_mul, size13 h hi] at ha
  linarith

theorem coeff14 (h : s.card = 14) {i : ι} (hi : i ∈ s) (over loss : ι → ℝ)
    (ht : ∑ j ∈ s, loss j ≤ 1.05103) (hf : ∀ j ∈ s, 0.023 ≤ loss j)
    (hs : ∀ t ⊆ s, i ∈ t → ∑ j ∈ t.erase i, over j ≤ ∑ j ∈ t, loss j) :
    ∑ j ∈ s.erase i, coeff (over j) ≤ 1 := by
  apply charges_le_one s i hi over loss _ _ (by norm_num) _ hf hs
  rw [size13 h hi]
  linarith

/-- Abstract angular data for one point, at one orientation. -/
structure Row (μ : Measure X) (t : Finset ι) (loss P : ℝ) (K E : ι → ℝ) where
  a : ι → X → Prop
  l : ι → X → ℝ
  w : X → ℝ
  m : X → ℝ
  active : ∀ x, ∃ j ∈ t, a j x
  upper : ∀ j ∈ t, ∀ x, l j x ≤ m x
  hw : Integrable w μ
  hm : Integrable m μ
  hk : ∀ j ∈ t, Integrable (fun x => shortfall (w x) (l j x) (a j x)) μ
  he : ∀ j ∈ t, Integrable (fun x => excess (w x) (l j x)) μ
  cap : P ≤ ∫ x, w x ∂μ
  total : (∫ x, m x ∂μ) ≤ loss
  short : ∀ j ∈ t, (∫ x, shortfall (w x) (l j x) (a j x) ∂μ) = K j
  extra : ∀ j ∈ t, (∫ x, excess (w x) (l j x) ∂μ) = E j

theorem Row.bound {t : Finset ι} {L P : ℝ} {K E : ι → ℝ}
    (r : Row μ t L P K E) (c : ι → ℝ) (hc : ∀ j ∈ t, 0 ≤ c j)
    (hs : ∑ j ∈ t, c j ≤ 1) : P - L ≤ ∑ j ∈ t, (K j - c j * E j) := by
  refine (sub_le_sub r.cap r.total).trans ((row t r.a r.l c r.w r.m r.active r.upper
    hc hs r.hw r.hm r.hk r.he).trans ?_)
  apply sum_le_sum
  intro j hj
  rw [r.short j hj, r.extra j hj]

theorem obstruction14 (h : s.card = 14) (loss : ι → ℝ) (over K₀ E₀ K E : ι → ι → ℝ)
    (ht : ∑ j ∈ s, loss j ≤ 1.05103)
    (hs : ∀ i ∈ s, ∀ t ⊆ s, i ∈ t → ∑ j ∈ t.erase i, over i j ≤ ∑ j ∈ t, loss j)
    (small : ∀ i ∈ s, Row μ (s.erase i) (loss i) 0.06059 (K₀ i) (E₀ i))
    (large : ∀ i ∈ s, Row μ (s.erase i) (loss i) 0.114611 (K i) (E i))
    (hk : ∀ i ∈ s, ∀ j ∈ s.erase i, K₀ i j ≤ 0.00289) :
    0.553524 ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, (K i j - coeff (over i j) * E i j) := by
  have hf (i : ι) (hi : i ∈ s) : 0.023 ≤ loss i := by
    apply floor14 h hi (K₀ i) (hk i hi)
    simpa using (small i hi).bound (fun _ => 0) (by simp) (by simp)
  have hrow (i : ι) (hi : i ∈ s) := (large i hi).bound (fun j => coeff (over i j))
    (fun _ _ => coeff_nonneg _) (coeff14 h hi (over i) loss ht hf (hs i hi))
  refine le_trans ?_ (sum_le_sum hrow)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h]
  norm_num
  linarith

/-- In this form even the substar bounds follow from the assigned hole
indicators. The direction measure `μ` and translation measure `ν` are
independent; the latter is not normalized. -/
theorem assigned14 {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (h : s.card = 14) (hole lost : ι → Y → ℝ) (K₀ E₀ K E : ι → ι → ℝ)
    (hb : ∀ i ∈ s, ∀ y, hole i y = 0 ∨ hole i y = 1)
    (hl : ∀ i ∈ s, ∀ y, 0 ≤ lost i y)
    (ht : ∀ i ∈ s, ∀ y, lost i y ≤ hole i y)
    (retain : ∀ y, ∑ i ∈ s, (hole i y - lost i y) ≤ 1)
    (hhm : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun y => hole i y * hole j y) ν)
    (hlm : ∀ i ∈ s, Integrable (lost i) ν)
    (total : ∑ i ∈ s, (∫ y, lost i y ∂ν) ≤ 1.05103)
    (small : ∀ i ∈ s, Row μ (s.erase i) (∫ y, lost i y ∂ν) 0.06059 (K₀ i) (E₀ i))
    (large : ∀ i ∈ s, Row μ (s.erase i) (∫ y, lost i y ∂ν) 0.114611 (K i) (E i))
    (hk : ∀ i ∈ s, ∀ j ∈ s.erase i, K₀ i j ≤ 0.00289) :
    0.553524 ≤ ∑ i ∈ s, ∑ j ∈ s.erase i,
      (K i j - coeff (∫ y, hole i y * hole j y ∂ν) * E i j) := by
  refine obstruction14 h (fun i => ∫ y, lost i y ∂ν)
    (fun i j => ∫ y, hole i y * hole j y ∂ν) K₀ E₀ K E total ?_ small large hk
  intro i hi t hts hit
  refine star t i hit hole lost (hb _ hi) (fun j hj => hl _ (hts hj)) ?_
    (fun j hj => hhm i hi _ (hts hj)) (fun j hj => hlm _ (hts hj))
  intro y
  exact le_trans (sum_le_sum_of_subset_of_nonneg hts (fun j hj _ => sub_nonneg.mpr (ht j hj y)))
    (retain y)

/-- Average over orientations. Congruence exceptions may be discarded. -/
theorem contradiction14 [IsProbabilityMeasure μ] (h : s.card = 14) (F : ι → ι → X → ℝ)
    (hm : ∀ i ∈ s, ∀ j ∈ s.erase i, Integrable (F i j) μ)
    (hp : ∀ i ∈ s, ∀ j ∈ s.erase i, (∫ x, F i j x ∂μ) ≤ 0.00304)
    (ho : ∀ᵐ x ∂μ, 0.553524 ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, F i j x) : False := by
  have hm' (i : ι) (hi : i ∈ s) := integrable_finsetSum _ (hm i hi)
  have hl := integral_mono_ae (integrable_const _) (integrable_finsetSum s hm') ho
  rw [integral_const, integral_finsetSum _ hm'] at hl
  have hh (i : ι) (hi : i ∈ s) : (∫ x, ∑ j ∈ s.erase i, F i j x ∂μ) ≤ 13 * (0.00304 : ℝ) := by
    rw [integral_finsetSum _ (hm i hi)]
    have ht := sum_le_sum (hp i hi)
    rw [sum_const, nsmul_eq_mul, size13 h hi] at ht
    exact ht
  have hz := hl.trans (sum_le_sum hh)
  rw [sum_const, nsmul_eq_mul, h] at hz
  norm_num [Measure.real] at hz

end Fourteen
end DiskCover.Loss
