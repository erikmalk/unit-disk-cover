module
public import Universal.Combined
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum

/-!
# Geometry of the loss argument

Work with actual planar Lebesgue measure, changing the fundamental domain for
one row at a time. Use weak comparison for *all* competitors, including ties;
this only affects a null set of translations at nonexceptional orientations.
No numerical pair estimates are assumed except in explicit hypotheses.
-/
@[expose] public section
noncomputable section
open MeasureTheory Metric Finset
open scoped Real
open scoped Classical Pointwise ENNReal
namespace DiskCover.Loss.Geometry
open DiskCover.Area

abbrev torus := (volume : Measure ℂ).restrict cell
abbrev angles := (volume : Measure ℝ).restrict (Set.Ioo (-π) π)

def d (x : ℂ) : ℝ := infDist x (lattice : Set ℂ)

theorem d_cont : Continuous d := continuous_infDist_pt _

theorem nearest (x : ℂ) : ∃ g : lattice, d x = ‖x - (g : ℂ)‖ := by
  have hc : IsClosed (lattice : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology
  obtain ⟨g,hg,he⟩ := hc.exists_infDist_eq_dist ⟨0,lattice.zero_mem⟩ x
  exact ⟨⟨g,hg⟩, he.trans (dist_eq_norm _ _)⟩

theorem d_le (x : ℂ) (g : lattice) : d x ≤ ‖x - (g : ℂ)‖ := by
  rw [← dist_eq_norm]
  exact infDist_le_dist_of_mem g.property

theorem d_norm (x : ℂ) : d x ≤ ‖x‖ := by simpa using d_le x 0

theorem d_add (x : ℂ) (g : lattice) : d ((g : ℂ) + x) = d x := by
  apply le_antisymm
  · obtain ⟨h,he⟩ := nearest x
    rw [he]
    simpa using d_le ((g : ℂ) + x) (g + h)
  · obtain ⟨h,he⟩ := nearest ((g : ℂ) + x)
    rw [he, show (g : ℂ) + x - h = x - ((h - g : lattice) : ℂ) by simp; abel]
    exact d_le _ _

theorem d_neg (x : ℂ) : d (-x) = d x := by
  have h (z : ℂ) : d (-z) ≤ d z := by
    obtain ⟨g,he⟩ := nearest z
    rw [he, ← norm_neg, neg_sub]
    simpa [sub_eq_add_neg, add_comm] using d_le (-z) (-g)
  exact le_antisymm (h x) (by simpa using h (-x))

theorem bisectors_null {p q : ℂ} (h : p ≠ q) :
    ∀ᵐ x : ℂ, dist x p ≠ dist x q := by
  have htop : AffineSubspace.perpBisector p q ≠ ⊤ := by
    intro he
    have hm : p ∈ AffineSubspace.perpBisector p q := by simp [he]
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_self] at hm
    exact h (dist_eq_zero.mp hm.symm)
  rw [ae_iff]
  exact measure_mono_null (fun _ hx => AffineSubspace.mem_perpBisector_iff_dist_eq.mpr
    (not_not.mp hx)) (Measure.addHaar_affineSubspace volume _ htop)

theorem ties_null {p q : ℂ} (hne : q - p ∉ lattice) :
    ∀ᵐ x ∂torus, d (x - p) ≠ d (x - q) := by
  have h : ∀ᵐ x : ℂ, ∀ g h : lattice, dist x (p + g) ≠ dist x (q + h) := by
    refine ae_all_iff.mpr fun g => ae_all_iff.mpr fun h => bisectors_null ?_
    intro he
    exact hne (show q - p ∈ lattice by
      rw [show q - p = (g : ℂ) - h by linear_combination -he]
      exact lattice.sub_mem g.property h.property)
  apply ae_restrict_of_ae
  filter_upwards [h] with x hx
  obtain ⟨g,hg⟩ := nearest (x - p)
  obtain ⟨k,hk⟩ := nearest (x - q)
  rw [hg,hk, sub_sub, sub_sub, ← dist_eq_norm, ← dist_eq_norm]
  exact hx g k

def V : Set ℂ := {x | d x = ‖x‖}

theorem V_meas : MeasurableSet V := (isClosed_eq d_cont continuous_norm).measurableSet

theorem V_fd : IsAddFundamentalDomain lattice V volume := by
  refine IsAddFundamentalDomain.mk'' V_meas.nullMeasurableSet ?_ ?_
    (fun g => (measurePreserving_vadd g volume).quasiMeasurePreserving)
  · refine Filter.Eventually.of_forall fun x => ?_
    obtain ⟨g,hg⟩ := nearest x
    refine ⟨-g, ?_⟩
    change d (((-g : lattice) : ℂ) + x) = ‖((-g : lattice) : ℂ) + x‖
    rw [d_add,hg]
    simp [sub_eq_add_neg, add_comm]
  · intro g hg
    have hn := bisectors_null (p := (g : ℂ)) (q := 0) (fun he => hg (Subtype.ext he))
    refine measure_mono_null ?_ (ae_iff.mp hn)
    rintro x ⟨⟨y,hy,rfl⟩,hx⟩
    change d y = ‖y‖ at hy
    change d ((g : ℂ) + y) = ‖(g : ℂ) + y‖ at hx
    rw [d_add,hy] at hx
    change ¬ dist ((g : ℂ) + y) g ≠ dist ((g : ℂ) + y) 0
    simpa [dist_eq_norm] using hx

theorem cell_fd : IsAddFundamentalDomain lattice cell volume :=
  ZSpan.isAddFundamentalDomain' basis volume

theorem V_finite : volume V ≠ ∞ := by
  rw [V_fd.measure_eq cell_fd,cell_volume]
  exact ENNReal.ofReal_ne_top

theorem transport (p : ℂ) {f : ℂ → ℝ} (hf : ∀ (g : lattice) x, f ((g : ℂ) + x) = f x) :
    (∫ x, f x ∂torus) = ∫ x in V, f (p + x) := by
  refine (cell_fd.setIntegral_eq (V_fd.vadd_of_comm p) hf).trans ?_
  exact (measurePreserving_add_left volume p).setIntegral_image_emb
    (measurableEmbedding_addLeft _) _ _

def u (θ : ℝ) : ℂ := Real.cos θ + (Real.sin θ : ℂ) * Complex.I

theorem u_cont : Continuous u := by unfold u; fun_prop

theorem u_norm (θ : ℝ) : ‖u θ‖ = 1 := by
  simp [u]

theorem u_inj : Set.InjOn u (Set.Ioo (-π) π) := by
  have inv (θ : ℝ) (hθ : θ ∈ Set.Ioo (-π) π) : (u θ).arg = θ := by
    simpa [u] using Complex.arg_cos_add_sin_mul_I (θ := θ) ⟨hθ.1,hθ.2.le⟩
  exact fun a ha b hb h => (inv a ha).symm.trans ((congrArg Complex.arg h).trans (inv b hb))

theorem nonexceptional {z : ℂ} (hz : z ≠ 0) : ∀ᵐ θ ∂angles, u θ * z ∉ lattice := by
  have h : ∀ᵐ θ ∂angles, ∀ g : lattice, u θ * z ≠ g := by
    refine ae_all_iff.mpr fun g => ?_
    by_cases he : ∃ a ∈ Set.Ioo (-π) π, u a * z = g
    · obtain ⟨a,ha,hg⟩ := he
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (Measure.ae_ne volume a)] with θ hθ hne he
      exact hne (u_inj hθ ha (mul_right_cancel₀ hz (he.trans hg.symm)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ heq
      exact he ⟨θ,hθ,heq⟩
  filter_upwards [h] with θ hθ he
  exact hθ ⟨_,he⟩ rfl

def mark (s : Set ℂ) : ℂ → ℝ := s.indicator (fun _ => 1)

theorem mark_val (s : Set ℂ) (x : ℂ) : mark s x = if x ∈ s then 1 else 0 := by
  simp only [mark,Set.indicator]

theorem mark_nn (s : Set ℂ) (x : ℂ) : 0 ≤ mark s x := by
  rw [mark_val]; split <;> norm_num

theorem mark_le (s : Set ℂ) (x : ℂ) : mark s x ≤ 1 := by
  rw [mark_val]; split <;> norm_num

theorem mark_meas {s : Set ℂ} (hs : MeasurableSet s) : Measurable (mark s) :=
  measurable_const.indicator hs

theorem mark_int {s : Set ℂ} (hs : MeasurableSet s) : Integrable (mark s) torus :=
  (integrable_const _).indicator hs

abbrev radii := (volume : Measure ℝ).restrict (Set.Ioi 0)

def slice (s : Set ℂ) (θ : ℝ) : ℝ := ∫ r, r * mark (V ∩ s) (r • u θ) ∂radii

theorem slice_nn (s : Set ℂ) (θ : ℝ) : 0 ≤ slice s θ := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (le_of_lt hr) (mark_nn _ _)

theorem polar (s : Set ℂ) (hs : MeasurableSet s) :
    Integrable (slice s) angles ∧ (∫ θ, slice s θ ∂angles) = ∫ x in V, mark s x := by
  let f : ℝ × ℝ → ℝ := fun p => p.1 * mark (V ∩ s) (Complex.polarCoord.symm p)
  have hfm : Measurable f := by
    apply measurable_fst.mul
    apply (mark_meas (V_meas.inter hs)).comp
    change Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hfn : 0 ≤ᵐ[radii.prod angles] f := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    exact mul_nonneg (le_of_lt hp.1) (mark_nn _ _)
  have hfi : Integrable f (radii.prod angles) := by
    refine ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hfn).mpr ?_⟩
    rw [Measure.prod_restrict, ← polarCoord_target, ← Measure.volume_eq_prod]
    have he : (fun p => ENNReal.ofReal (f p)) = fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 • ENNReal.ofReal (mark (V ∩ s) (Complex.polarCoord.symm p)) := by
      funext p
      exact ENNReal.ofReal_mul' (mark_nn _ _)
    rw [he, Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal (mark (V ∩ s) z))]
    have hi : Integrable (mark (V ∩ s)) volume := by
      refine (integrable_indicator_iff (V_meas.inter hs)).mpr ?_
      exact integrableOn_const (measure_ne_top_of_subset Set.inter_subset_left V_finite)
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (mark_nn _))).mp hi.2
  have he (r θ : ℝ) : f (r,θ) = r * mark (V ∩ s) (r • u θ) := by
    simp only [f,Complex.polarCoord_symm_apply,u,Complex.real_smul]
  have hi := hfi.integral_prod_right
  simp_rw [he] at hi
  refine ⟨hi, ?_⟩
  refine Eq.trans ?_ ((integral_prod_symm f hfi).symm.trans ?_)
  · simp only [slice, he]
  rw [Measure.prod_restrict, ← polarCoord_target, ← Measure.volume_eq_prod]
  refine (Complex.integral_comp_polarCoord_symm (mark (V ∩ s))).trans ?_
  rw [← integral_indicator V_meas,mark,mark,Set.indicator_indicator]

theorem V_bound : ∃ B : ℝ, ∀ x ∈ V, ‖x‖ ≤ B := by
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (ZSpan.fundamentalDomain_isBounded basis)
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨g,hg⟩ := (ZSpan.exist_unique_vadd_mem_fundamentalDomain basis x).exists
  change d x = ‖x‖ at hx
  rw [← hx, ← d_add x (show lattice from g)]
  exact (d_norm _).trans (hB _ hg)

theorem norm_ray (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖r • u θ‖ = r := by
  rw [norm_smul, u_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]

theorem ray_int {s : Set ℂ} (hs : MeasurableSet s) (θ : ℝ) :
    Integrable (fun r : ℝ => r * mark (V ∩ s) (r • u θ)) radii := by
  obtain ⟨B,hB⟩ := V_bound
  have h : Integrable ((Set.Icc 0 B).indicator (fun r : ℝ => r)) volume :=
    (continuous_id.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine h.restrict.mono (measurable_id.mul ((mark_meas (V_meas.inter hs)).comp
    (measurable_id.smul_const _))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 ≤ r := le_of_lt hr
  rw [mark_val]
  split
  · next hx =>
      have hb := hB _ hx.1
      rw [norm_ray _ hr'] at hb
      simp [Set.indicator_of_mem (show r ∈ Set.Icc 0 B from ⟨hr',hb⟩)]
  · simp

theorem slice_mono {s t : Set ℂ} (ht : MeasurableSet t) (h : s ⊆ t) (θ : ℝ) :
    slice s θ ≤ slice t θ := by
  apply integral_mono_of_nonneg _ (ray_int ht θ)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hr)
    rw [mark_val]
    split
    · next hx => rw [mark_val,ite_eq_left (show r • u θ ∈ V ∩ t from ⟨hx.1,h hx.2⟩)]
    · exact mark_nn _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (le_of_lt hr) (mark_nn _ _)

/-! ### Translation predicates and reflection -/

def D : Set ℂ := {x | 1 ≤ d x}

def half (v : ℂ) : Set ℂ := {x | 1 ≤ d x ∧ d x ≤ d (x - v)}

def hole (p x : ℂ) : ℝ := mark D (x - p)

def J (v : ℂ) : ℝ := ∫ θ, slice (half v) θ ∂angles

theorem D_meas : MeasurableSet D := measurableSet_le measurable_const d_cont.measurable

theorem half_meas (v : ℂ) : MeasurableSet (half v) :=
  D_meas.inter (measurableSet_le d_cont.measurable
    (d_cont.measurable.comp (measurable_id.sub_const v)))

theorem D_iff (p x : ℂ) : x - p ∈ D ↔ x ∉ hit p 1 := by
  simp only [D,Set.mem_ofPred_eq,hit,Set.mem_iUnion,mem_ball,not_exists,not_lt]
  constructor
  · intro h g
    rw [dist_eq_norm,add_comm,← sub_sub]
    exact h.trans (d_le _ g)
  · intro h
    obtain ⟨g,hg⟩ := nearest (x-p)
    rw [hg,sub_sub,add_comm,← dist_eq_norm]
    exact h g

theorem hole_eq (p : ℂ) : hole p = mark (hit p 1)ᶜ := by
  funext x
  simp only [hole, mark_val, Set.mem_compl_iff, D_iff]

theorem hole_int (p : ℂ) : Integrable (hole p) torus := by
  rw [hole_eq]; exact mark_int (measurableSet_hit _ _).compl

theorem hole_area (p : ℂ) : (∫ x, hole p x ∂torus) = 2 * √3 - π := by
  rw [hole_eq, mark, integral_indicator (measurableSet_hit _ _).compl, setIntegral_const,
    measureReal_compl (measurableSet_hit _ _), measureReal_restrict_apply_univ,cell_real,
    hit_real _ (by simp),smul_eq_mul,mul_one,one_pow,one_mul]

theorem half_add (v : ℂ) (g : lattice) (x : ℂ) : (g : ℂ) + x ∈ half v ↔ x ∈ half v := by
  simp only [half,Set.mem_ofPred_eq,add_sub_assoc,d_add]

theorem integral_half (p q : ℂ) :
    (∫ x, mark (half (q-p)) (x-p) ∂torus) = J (q-p) := by
  have hf (g : lattice) (x : ℂ) :
      mark (half (q-p)) ((g : ℂ) + x - p) = mark (half (q-p)) (x-p) := by
    simp only [mark_val,add_sub_assoc,half_add]
  rw [transport p (f := fun x => mark (half (q-p)) (x-p)) hf, J, (polar _ (half_meas _)).2]
  simp

theorem J_neg (v : ℂ) : J (-v) = J v := by
  rw [J,J,(polar _ (half_meas _)).2,(polar _ (half_meas _)).2,
    ← integral_indicator V_meas,← integral_indicator V_meas,
    ← integral_neg_eq_self (V.indicator (mark (half (-v))))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have he : -x ∈ V ↔ x ∈ V := by simp [V,d_neg]
  have hh : -x ∈ half (-v) ↔ x ∈ half v := by
    simp only [half, Set.mem_ofPred_eq, show -x - -v = -(x - v) by abel,d_neg]
  simp only [Set.indicator_apply,he,mark_val,hh]

theorem half_test (p q x : ℂ) : x - p ∈ half (q-p) ↔
    1 ≤ d (x-p) ∧ d (x-p) ≤ d (x-q) := by
  simp only [half, Set.mem_ofPred_eq, sub_sub_sub_cancel_right]

theorem product_int (p q : ℂ) : Integrable (fun x => hole p x * hole q x) torus := by
  rw [hole_eq,hole_eq]
  have h := (measurableSet_hit p 1).compl.inter (measurableSet_hit q 1).compl
  refine (mark_int h).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [mark_val,Set.mem_inter_iff]
  split_ifs <;> simp_all

theorem whole {p q : ℂ} (hne : q - p ∉ lattice) :
    (∫ x, hole p x * hole q x ∂torus) = 2 * J (q-p) := by
  have hi (a b : ℂ) : Integrable (fun x => mark (half (b-a)) (x-a)) torus := by
    refine (integrable_const (1 : ℝ)).mono
      (((mark_meas (half_meas _)).comp (measurable_id.sub_const a)).aestronglyMeasurable) ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs,abs_of_nonneg (mark_nn _ _),abs_one]
    exact mark_le _ _
  calc
    _ = ∫ x, mark (half (q-p)) (x-p) + mark (half (p-q)) (x-q) ∂torus := by
      apply integral_congr_ae
      filter_upwards [ties_null hne] with x hx
      simp only [hole,mark_val,half_test,D,Set.mem_ofPred_eq]
      rcases hx.lt_or_gt with h|h
      · simp only [h.le,not_le.mpr h,and_true,and_false,ite_false,add_zero]
        by_cases he : 1 ≤ d (x-p)
        · simp [he, he.trans h.le]
        · simp [he]
      · simp only [h.le,not_le.mpr h,and_true,and_false,ite_false,zero_add]
        by_cases he : 1 ≤ d (x-q)
        · simp [he, he.trans h.le]
        · simp [he]
    _ = _ := by
      rw [integral_add (hi p q) (hi q p),integral_half,integral_half,
        show p-q = -(q-p) by abel,J_neg,two_mul]

variable {ι : Type*}

def losses (s : Finset ι) (p : ι → ℂ) (i : ι) : Set ℂ :=
  ⋃ j ∈ s.erase i, half (p j - p i)

def lost (s : Finset ι) (p : ι → ℂ) (i : ι) (x : ℂ) := mark (losses s p i) (x - p i)

def active (v : ℂ) (θ : ℝ) := 1 ≤ d (u θ - v)

theorem losses_meas (s : Finset ι) (p : ι → ℂ) (i : ι) : MeasurableSet (losses s p i) :=
  MeasurableSet.biUnion (s.erase i).countable_toSet (fun _ _ => half_meas _)

theorem lost_test (s : Finset ι) (p : ι → ℂ) (i : ι) (x : ℂ) :
    x - p i ∈ losses s p i ↔ ∃ j ∈ s.erase i, 1 ≤ d (x-p i) ∧ d (x-p i) ≤ d (x-p j) := by
  simp only [losses,Set.mem_iUnion,exists_prop,half_test]

theorem lost_int (s : Finset ι) (p : ι → ℂ) (i : ι) : Integrable (lost s p i) torus := by
  refine (integrable_const (1 : ℝ)).mono
    (((mark_meas (losses_meas s p i)).comp (measurable_id.sub_const (p i))).aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [lost,Real.norm_eq_abs,abs_of_nonneg (mark_nn _ _),abs_one]
  exact mark_le _ _

theorem lost_area (s : Finset ι) (p : ι → ℂ) (i : ι) :
    (∫ θ, slice (losses s p i) θ ∂angles) = ∫ x, lost s p i x ∂torus := by
  have hf (g : lattice) (x : ℂ) : lost s p i ((g : ℂ) + x) = lost s p i x := by
    simp only [lost,mark_val,losses,Set.mem_iUnion,add_sub_assoc,half_add]
  rw [(polar _ (losses_meas s p i)).2,transport (p i) hf]
  simp [lost]

theorem active_exists {s : Finset ι} {p : ι → ℂ}
    (bad : ∀ x, ∃ i ∈ s, 1 ≤ d (x - p i)) (i : ι) (θ : ℝ) :
    ∃ j ∈ s.erase i, active (p j - p i) θ := by
  let C (j : ι) := {r : ℝ | 1 ≤ d (r • u θ - (p j - p i))}
  have hc (j : ι) (_ : j ∈ s.erase i) : IsClosed (C j) :=
    isClosed_le continuous_const (d_cont.comp ((continuous_id.smul continuous_const).sub continuous_const))
  have cover (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : ∃ j ∈ s.erase i, r ∈ C j := by
    obtain ⟨j,hj,h⟩ := bad (p i + r • u θ)
    have hne : j ≠ i := by
      rintro rfl
      simp only [add_sub_cancel_left] at h
      exact hr.2.not_ge ((h.trans (d_norm _)).trans_eq (norm_ray _ hr.1.le))
    refine ⟨j,mem_erase.mpr ⟨hne,hj⟩,?_⟩
    change 1 ≤ d _
    rwa [show r • u θ - (p j - p i) = p i + r • u θ - p j by abel]
  simpa only [C,Set.mem_ofPred_eq,one_smul,active] using Loss.boundary _ C hc cover

theorem lost_le (s : Finset ι) (p : ι → ℂ) (i : ι) (x : ℂ) : lost s p i x ≤ hole (p i) x := by
  rw [lost,hole,mark_val]
  split
  · next h =>
      obtain ⟨_,_,hd,_⟩ := (lost_test _ _ _ _).mp h
      rw [mark_val,ite_eq_left (show x - p i ∈ D from hd)]
  · exact mark_nn _ _

theorem retained (s : Finset ι) (p : ι → ℂ) {x : ℂ} {i : ι} (hi : i ∈ s)
    (hm : 1 ≤ d (x-p i)) (h : ∀ j ∈ s, d (x-p j) ≤ d (x-p i)) :
    (∑ j ∈ s, (hole (p j) x - lost s p j x)) = 1 - lost s p i x := by
  rw [sum_eq_single_of_mem i hi]
  · rw [hole,mark_val,ite_eq_left (show x - p i ∈ D from hm)]
  intro j hj hne
  apply sub_eq_zero.mpr
  apply le_antisymm _ (lost_le _ _ _ _)
  rw [hole,mark_val]
  split
  · next hmem =>
      rw [lost,mark_val,ite_eq_left ((lost_test _ _ _ _).mpr
        ⟨i,mem_erase.mpr ⟨hne.symm,hi⟩,hmem,h j hj⟩)]
  · exact mark_nn _ _

theorem assignment {s : Finset ι} {p : ι → ℂ}
    (bad : ∀ x, ∃ i ∈ s, 1 ≤ d (x - p i)) (x : ℂ) :
    (∑ i ∈ s, (hole (p i) x - lost s p i x)) ≤ 1 ∧
    ((∀ i ∈ s, ∀ j ∈ s.erase i, d (x-p i) ≠ d (x-p j)) →
      (∑ i ∈ s, (hole (p i) x - lost s p i x)) = 1) := by
  obtain ⟨j,hj,h⟩ := bad x
  obtain ⟨i,hi,hm⟩ := exists_max_image s (fun k => d (x-p k)) ⟨j,hj⟩
  rw [retained s p hi (h.trans (hm j hj)) hm]
  refine ⟨sub_le_self _ (mark_nn _ _),fun hne => ?_⟩
  have hn : x - p i ∉ losses s p i := by
    intro hx
    obtain ⟨k,hk,_,he⟩ := (lost_test _ _ _ _).mp hx
    exact hne i hi k hk (le_antisymm he (hm k (mem_of_mem_erase hk)))
  rw [lost, mark_val,ite_eq_right hn,sub_zero]

theorem total {s : Finset ι} {p : ι → ℂ} (h : s.card = 14)
    (bad : ∀ x, ∃ i ∈ s, 1 ≤ d (x - p i))
    (hne : ∀ i ∈ s, ∀ j ∈ s.erase i, p j - p i ∉ lattice) :
    ∑ i ∈ s, (∫ x, lost s p i x ∂torus) ≤ 1.05103 := by
  have he : (∫ x, ∑ i ∈ s, (hole (p i) x - lost s p i x) ∂torus) = ∫ _, (1 : ℝ) ∂torus := by
    have ht : ∀ᵐ x ∂torus, ∀ i ∈ s, ∀ j ∈ s.erase i, d (x-p i) ≠ d (x-p j) := by
      exact (ae_ball_iff s.countable_toSet).mpr fun i hi =>
        (ae_ball_iff (s.erase i).countable_toSet).mpr fun j hj => ties_null (hne i hi j hj)
    apply integral_congr_ae
    filter_upwards [ht] with x hx using (assignment bad x).2 hx
  have hi (i : ι) (_ : i ∈ s) : Integrable (fun x => hole (p i) x - lost s p i x) torus :=
    (hole_int (p i)).sub (lost_int s p i)
  rw [integral_finsetSum _ hi,integral_const,measureReal_restrict_apply_univ,cell_real,
    smul_eq_mul,mul_one] at he
  have hsub (i : ι) : (∫ x, hole (p i) x - lost s p i x ∂torus) =
      2 * √3 - π - (∫ x, lost s p i x ∂torus) := by
    rw [integral_sub (hole_int _) (lost_int _ _ _),hole_area]
  simp_rw [hsub] at he
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,h] at he
  norm_num at he
  have hs : √3 ≤ 1.73205081 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  linarith [Real.pi_gt_d20]

/-! ### Integrable directional data for a row -/

def w (c θ : ℝ) := min (slice D θ) c
def cap (c : ℝ) := ∫ θ, w c θ ∂angles
def ell (v : ℂ) := slice (half v)
def K (c : ℝ) (v : ℂ) := ∫ θ, shortfall (w c θ) (ell v θ) (active v θ) ∂angles
def E (c : ℝ) (v : ℂ) := ∫ θ, excess (w c θ) (ell v θ) ∂angles
def F (v : ℂ) := K 0.0255 v - coeff (2 * J v) * E 0.0255 v

instance : IsFiniteMeasure angles := by
  rw [isFiniteMeasure_restrict,Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

theorem w_int (c : ℝ) : Integrable (w c) angles :=
  (polar _ D_meas).1.inf (integrable_const c)

theorem ell_int (v : ℂ) : Integrable (ell v) angles := (polar _ (half_meas v)).1

theorem short_int (c : ℝ) (v : ℂ) :
    Integrable (fun θ => shortfall (w c θ) (ell v θ) (active v θ)) angles := by
  have hm : MeasurableSet {θ | active v θ} :=
    measurableSet_le measurable_const (d_cont.comp (u_cont.sub continuous_const)).measurable
  apply ((((w_int c).sub (ell_int v)).sup (integrable_const (0 : ℝ))).indicator hm).congr
  filter_upwards with θ
  simp [shortfall,Set.indicator]

theorem excess_int (c : ℝ) (v : ℂ) :
    Integrable (fun θ => excess (w c θ) (ell v θ)) angles :=
  ((ell_int v).sub (w_int c)).sup (integrable_const 0)

def physicalRow {s : Finset ι} {p : ι → ℂ} (bad : ∀ x, ∃ i ∈ s, 1 ≤ d (x - p i))
    (i : ι) {c P : ℝ} (hc : P ≤ cap c) :
    Row angles (s.erase i) (∫ x, lost s p i x ∂torus) P (fun j => K c (p j-p i))
      (fun j => E c (p j-p i)) where
  a j := active (p j-p i)
  l j := ell (p j-p i)
  w := w c
  m := slice (losses s p i)
  active := active_exists bad i
  upper j hj := slice_mono (losses_meas _ _ _)
    (fun _ hx => Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hx⟩⟩)
  hw := w_int _
  hm := (polar _ (losses_meas _ _ _)).1
  hk _ _ := short_int _ _
  he _ _ := excess_int _ _
  cap := hc
  total := (lost_area _ _ _).le
  short _ _ := rfl
  extra _ _ := rfl

theorem obstruction {s : Finset ι} {p : ι → ℂ} (h : s.card = 14)
    (bad : ∀ x, ∃ i ∈ s, 1 ≤ d (x - p i))
    (hne : ∀ i ∈ s, ∀ j ∈ s.erase i, p j - p i ∉ lattice)
    (hc₀ : 0.06059 ≤ cap 0.012) (hc : 0.114611 ≤ cap 0.0255)
    (hk : ∀ v ∉ lattice, K 0.012 v ≤ 0.00289) :
    0.553524 ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, F (p j-p i) := by
  have hb (i : ι) (_ : i ∈ s) (x : ℂ) : hole (p i) x = 0 ∨ hole (p i) x = 1 := by
    rw [hole,mark_val]; split <;> simp
  refine (assigned14 h (fun i => hole (p i)) (lost s p) _ _ _ _ hb
    (fun _ _ _ => mark_nn _ _) (fun i _ => lost_le s p i)
    (fun x => (assignment bad x).1) (fun _ _ _ _ => product_int _ _)
    (fun i _ => lost_int _ _ i) (total h bad hne)
    (fun i _ => physicalRow bad i hc₀) (fun i _ => physicalRow bad i hc)
    (fun i hi j hj => hk _ (hne i hi j hj))).trans_eq ?_
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [whole (hne i hi j hj)]; rfl

/-! ### Joint measurability, bounds and the rotation average -/

theorem slice_meas {s : Set ℂ} (hs : MeasurableSet s) : Measurable (slice s) := by
  have hm : Measurable (fun p : ℝ × ℝ => p.2 * mark (V ∩ s) (p.2 • u p.1)) :=
    measurable_snd.mul ((mark_meas (V_meas.inter hs)).comp
      (measurable_snd.smul (u_cont.measurable.comp measurable_fst)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := radii)).measurable

theorem ell_meas : Measurable (fun p : ℂ × ℝ => ell p.1 p.2) := by
  let z := fun p : (ℂ × ℝ) × ℝ => p.2 • u p.1.2
  have hz : Measurable z := measurable_snd.smul (u_cont.measurable.comp measurable_fst.snd)
  have hm : MeasurableSet {p : (ℂ × ℝ) × ℝ | z p ∈ V ∩ half p.1.1} :=
    (hz V_meas).inter ((hz D_meas).inter (measurableSet_le (d_cont.measurable.comp hz)
      (d_cont.measurable.comp (hz.sub measurable_fst.fst))))
  have hi : Measurable (fun p : (ℂ × ℝ) × ℝ => p.2 * mark (V ∩ half p.1.1) (z p)) := by
    simp only [mark_val]
    exact measurable_snd.mul (Measurable.ite hm measurable_const measurable_const)
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := radii)).measurable

theorem F_meas : Measurable F := by
  have hm : Measurable (fun p : ℂ × ℝ => w 0.0255 p.2) :=
    ((slice_meas D_meas).comp measurable_snd).min measurable_const
  have ha : MeasurableSet {p : ℂ × ℝ | active p.1 p.2} :=
    measurableSet_le measurable_const (d_cont.measurable.comp
      ((u_cont.measurable.comp measurable_snd).sub measurable_fst))
  have hk : Measurable (fun p : ℂ × ℝ =>
      shortfall (w 0.0255 p.2) (ell p.1 p.2) (active p.1 p.2)) :=
    Measurable.ite ha ((hm.sub ell_meas).max measurable_const) measurable_const
  have he : Measurable (fun p : ℂ × ℝ => excess (w 0.0255 p.2) (ell p.1 p.2)) :=
    (ell_meas.sub hm).max measurable_const
  have hj : Measurable J := (ell_meas.stronglyMeasurable.integral_prod_right' (ν := angles)).measurable
  have hk' : Measurable (K 0.0255) := (hk.stronglyMeasurable.integral_prod_right' (ν := angles)).measurable
  have he' : Measurable (E 0.0255) := (he.stronglyMeasurable.integral_prod_right' (ν := angles)).measurable
  unfold F coeff charge
  fun_prop

theorem F_bounded : ∃ B : ℝ, ∀ v : ℂ, ‖F v‖ ≤ B := by
  let H := ∫ θ, slice D θ ∂angles
  refine ⟨H + coeff (2*H)*H, fun v => ?_⟩
  have hle (θ : ℝ) : ell v θ ≤ slice D θ :=
    slice_mono (s := half v) D_meas (fun _ hx => hx.1) θ
  have hw (θ : ℝ) : 0 ≤ w 0.0255 θ := le_min (slice_nn _ _) (by norm_num)
  have hj : J v ≤ H := integral_mono (ell_int v) (polar _ D_meas).1 hle
  have hk : K 0.0255 v ≤ H := by
    apply integral_mono (short_int _ _) (polar _ D_meas).1
    intro θ
    simp only [shortfall]
    split
    · exact max_le ((sub_le_self _ (slice_nn _ _)).trans (min_le_left _ _)) (slice_nn _ _)
    · exact slice_nn _ _
  have he : E 0.0255 v ≤ H := by
    apply integral_mono (excess_int _ _) (polar _ D_meas).1
    intro θ
    exact max_le ((sub_le_self _ (hw θ)).trans (hle θ)) (slice_nn _ _)
  have hkn : 0 ≤ K 0.0255 v := by
    apply integral_nonneg; intro θ; simp only [shortfall,Pi.zero_apply]; split <;> simp
  have hen : 0 ≤ E 0.0255 v := integral_nonneg (fun _ => le_max_right _ _)
  have hc : coeff (2 * J v) ≤ coeff (2 * H) := by
    unfold coeff charge
    exact div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) (by norm_num)
  rw [F,Real.norm_eq_abs]
  apply abs_sub_le_iff.mpr
  constructor
  · linarith [mul_nonneg (coeff_nonneg (2 * J v)) hen,
      mul_nonneg (coeff_nonneg (2*H)) (hen.trans he)]
  · linarith [mul_le_mul hc he hen (coeff_nonneg (2*H))]

abbrev rot := (angles Set.univ)⁻¹ • angles

instance : IsProbabilityMeasure rot := by
  constructor
  have h : angles Set.univ = ENNReal.ofReal (2 * π) := by
    rw [Measure.restrict_apply_univ,Real.volume_Ioo,show π - -π = 2 * π by ring]
  rw [smul_apply,smul_eq_mul,h,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]

theorem F_int (v : ℂ) : Integrable (fun θ => F (u θ * v)) rot := by
  obtain ⟨B,hB⟩ := F_bounded
  exact Integrable.of_bound (F_meas.comp (u_cont.mul continuous_const).measurable).aestronglyMeasurable
    B (Filter.Eventually.of_forall (fun _ => hB _))

theorem u_add (x y : ℝ) : u (x+y) = u x * u y := by
  apply Complex.ext <;> simp [u, Real.sin_add,Real.cos_add]
  ring

theorem shift_mean (G : ℂ → ℝ) (v : ℂ) :
    (∫ θ, G (u θ * v) ∂rot) = ∫ θ, G (‖v‖ • u θ) ∂rot := by
  let f := fun θ => G (‖v‖ • u θ)
  have hp : Function.Periodic f (2*π) := by
    intro θ; simp only [f,u,Real.sin_add_two_pi,Real.cos_add_two_pi]
  have hv : (‖v‖ : ℂ) * u v.arg = v := by simp [u]
  have hs (θ : ℝ) : G (u θ * v) = f (θ + v.arg) := by
    rw [show f (θ + v.arg) = G (‖v‖ • u (θ+v.arg)) from rfl,u_add,Complex.real_smul,
      mul_left_comm, hv]
  simp_rw [hs]
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  rw [integral_smul_measure,integral_smul_measure,← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo (f := f), ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_of_le hle,intervalIntegral.integral_comp_add_right]
  have he := hp.intervalIntegral_add_eq (-π + v.arg) (-π)
  rw [show -π + v.arg + 2 * π = π + v.arg by ring,show -π + 2 * π = π by ring] at he
  rw [he]

/-- Exact reduction to cap and pair inequalities. The exceptional values of F on
the lattice need not agree with the numerical envelope, by `nonexceptional`. -/
theorem universal_of_bounds (hc₀ : 0.06059 ≤ cap 0.012) (hc : 0.114611 ≤ cap 0.0255)
    (hk : ∀ v ∉ lattice, K 0.012 v ≤ 0.00289)
    (hf : ∀ r : ℝ, 0 < r → r ≤ 24 → (∫ θ, F (r • u θ) ∂rot) ≤ 0.00304) : Universal 14 := by
  apply universal14_iff_diameter.mpr
  intro s h hd
  by_contra hbad
  have bad (θ : ℝ) (x : ℂ) : ∃ i ∈ s, 1 ≤ d (x - u θ * i) := by
    by_contra hmiss
    apply hbad
    apply Coverable.of_unit_mul (u_norm θ)
    apply coverable_of_hit x
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact by_contra (fun hn => hmiss ⟨i,hi,(D_iff _ _).mpr hn⟩)
  apply contradiction14 (μ := rot) h (fun i j θ => F (u θ * (j - i)))
  · exact fun _ _ _ _ => F_int _
  · intro i hi j hj
    rw [shift_mean]
    apply hf _ (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hj).1))
    rw [← dist_eq_norm]; exact hd j (mem_of_mem_erase hj) i hi
  · apply Measure.ae_smul_measure
    have ht : ∀ᵐ θ ∂angles, ∀ i ∈ s, ∀ j ∈ s.erase i, u θ * (j-i) ∉ lattice :=
      (ae_ball_iff s.countable_toSet).mpr fun i _ =>
        (ae_ball_iff (s.erase i).countable_toSet).mpr fun _ hj =>
          nonexceptional (sub_ne_zero.mpr (mem_erase.mp hj).1)
    filter_upwards [ht] with θ hθ
    simp_rw [mul_sub] at hθ ⊢
    exact obstruction h (p := fun i => u θ * i) (bad θ) hθ hc₀ hc hk

/-! ### Hexagonal Voronoi cell and radial loss formula -/

theorem turn_u : u (π/3) = turn := by
  apply Complex.ext <;> simp [u,turn,Real.cos_pi_div_three,Real.sin_pi_div_three]

theorem turn_norm : ‖turn‖ = 1 := turn_u ▸ u_norm (π/3)

theorem turn_lattice (g : lattice) : turn * (g : ℂ) ∈ lattice := by
  obtain ⟨m,n,h⟩ := lattice_coords g
  have ha : Axis turn := by simpa using axis_one.turn
  have he : turn * (g : ℂ) = m • (2*turn) + n • (2*turn*turn) := by
    rw [h,show generators 1 = 2 * turn by
      apply Complex.ext <;> norm_num [generators,turn]; ring]
    simp only [generators,zsmul_eq_mul,Matrix.cons_val_zero]; ring
  rw [he]
  exact lattice.add_mem (lattice.zsmul_mem ha.2.1 _) (lattice.zsmul_mem ha.2.2 _)

theorem d_turn (z : ℂ) : d (turn * z) = d z := by
  have h (x : ℂ) : d (turn * x) ≤ d x := by
    obtain ⟨g,hg⟩ := nearest x
    refine (d_le _ ⟨_,turn_lattice g⟩).trans ?_
    change ‖turn * x - turn * (g : ℂ)‖ ≤ _
    rw [← mul_sub,norm_mul,turn_norm,one_mul,hg]
  have he : turn * (turn * (turn * z)) = -z := by
    rw [← mul_assoc,turn_sq,sub_mul,one_mul,← mul_assoc,turn_sq,sub_mul,one_mul]
    abel
  have h' := (h (turn * (turn * z))).trans (h (turn * z))
  rw [he,d_neg] at h'
  exact le_antisymm (h z) h'

theorem q_period : Function.Periodic (slice D) (π / 3) := by
  intro θ
  apply integral_congr_ae
  filter_upwards with r
  have he : r • u (θ + π/3) = turn * (r • u θ) := by
    rw [u_add,turn_u,mul_comm (u θ),mul_smul_comm]
  simp only [he,mark_val,Set.mem_inter_iff,V,D,Set.mem_ofPred_eq,d_turn,norm_mul,turn_norm,one_mul]

theorem integer_ineq (m n : ℤ) :
    2 * (|2 * (m : ℝ) + n| + |(n : ℝ)|) ≤ (2 * (m : ℝ) + n)^2 + 3 * (n : ℝ)^2 := by
  by_cases h : n = 0
  · subst n
    have hm : |(m : ℝ)| ≤ (m : ℝ)^2 := by
      by_cases h : m = 0
      · simp [h]
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast (show 1 ≤ |m| from abs_pos.mpr h)
      nlinarith [sq_abs (m : ℝ)]
    rw [Int.cast_zero,add_zero,abs_zero,add_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hn : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast (show 1 ≤ |n| from abs_pos.mpr h)
  have ha := sq_nonneg (|2 * (m : ℝ) + n| - 1)
  rw [sub_sq,sq_abs] at ha
  nlinarith [sq_abs (n : ℝ)]

theorem box_in_V {z : ℂ} (hx : |z.re| ≤ 1) (hy : |√3 * z.im| ≤ 1) : z ∈ V := by
  change d z = ‖z‖
  apply le_antisymm (d_norm _)
  obtain ⟨g,hg⟩ := nearest z
  rw [hg]
  obtain ⟨m,n,he⟩ := lattice_coords g
  have hre : (g : ℂ).re = 2 * m + (n : ℝ) := by
    rw [he]; simp [generators,zsmul_eq_mul]; ring
  have him : (g : ℂ).im = (n : ℝ) * √3 := by
    rw [he]; simp [generators,zsmul_eq_mul]
  have hl (a b : ℝ) (h : |a| ≤ 1) : a*b ≤ |b| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hre,him]
  have hn : ((n : ℝ) * √3)^2 = (n : ℝ)^2 * 3 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith only [hn,integer_ineq m n,hl _ (2 * m + n) hx,hl _ n hy]

theorem V_re {z : ℂ} (hz : z ∈ V) : z.re ≤ 1 := by
  have h2 : (2 : ℂ) ∈ lattice := by simpa using axis_one.2.1
  have h : ‖z‖ ≤ ‖z - 2‖ := (show d z = ‖z‖ from hz).symm.le.trans (d_le _ ⟨_,h2⟩)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.re_ofNat,Complex.im_ofNat] at h
  linarith

theorem sec_pos {θ : ℝ} (hθ : θ ∈ Set.Icc (-(π/6)) (π/6)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos], by linarith [hθ.2,Real.pi_pos]⟩

theorem sector_V {θ r : ℝ} (hθ : θ ∈ Set.Icc (-(π/6)) (π/6)) (hr : 0 ≤ r) :
    r • u θ ∈ V ↔ r * Real.cos θ ≤ 1 := by
  have hre : (r • u θ).re = r * Real.cos θ := by simp [u,-Complex.ofReal_cos]
  have him : (r • u θ).im = r * Real.sin θ := by simp [u,-Complex.ofReal_sin]
  constructor
  · intro h; rw [← hre]; exact V_re h
  intro h
  apply box_in_V
  · rw [hre, abs_of_nonneg (mul_nonneg hr (sec_pos hθ).le)]; exact h
  have hs : |Real.sin θ| ≤ 1/2 := by
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(π/2) ≤ -(π/6))
      (by linarith [hθ.2,Real.pi_pos] : θ ≤ π/2) hθ.1
    have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hθ.1,Real.pi_pos] : -(π/2) ≤ θ)
      (by linarith [Real.pi_pos] : π/6 ≤ π/2) hθ.2
    rw [Real.sin_neg,Real.sin_pi_div_six] at h1
    rw [Real.sin_pi_div_six] at h2
    exact abs_le.mpr ⟨h1,h2⟩
  have hc : √3 / 2 ≤ Real.cos θ := by
    have he := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
      (by linarith [Real.pi_pos] : π/6 ≤ π) (abs_le.mpr hθ)
    rwa [Real.cos_abs,Real.cos_pi_div_six] at he
  rw [him,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg hr]
  linarith only [h,mul_le_mul_of_nonneg_left hc hr,
    mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.sqrt_nonneg 3) hr)]

theorem radial_integral {s : Set ℂ} {θ R : ℝ} (h : ∀ r : ℝ, 0 < r →
    (r • u θ ∈ V ∩ s ↔ 1 ≤ r ∧ r ≤ R)) :
    slice s θ = ((max 1 R)^2 - 1)/2 := by
  have he : slice s θ = ∫ r : ℝ in Set.Icc 1 R, r := by
    rw [← integral_indicator measurableSet_Icc]
    unfold slice radii
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : 0 < r
    · simp only [Set.indicator_apply,Set.mem_Ioi,hr,ite_true,mark_val,h r hr,Set.mem_Icc]
      split <;> simp
    · simp [Set.indicator,hr,show ¬ 1 ≤ r by linarith]
  rw [he]
  rcases le_total 1 R with hR|hR
  · rw [max_eq_right hR, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR,integral_id,one_pow]
  · rw [max_eq_left hR, integral_Icc_eq_integral_Ioc,Set.Ioc_eq_empty_of_le hR]
    simp

theorem q_sector {θ : ℝ} (hθ : θ ∈ Set.Icc (-(π/6)) (π/6)) :
    slice D θ = Real.tan θ ^ 2 / 2 := by
  have hc := sec_pos hθ
  have hu : 1 ≤ 1 / Real.cos θ := (le_div_iff₀ hc).mpr (by simpa using Real.cos_le_one θ)
  have he : ∀ r : ℝ, 0 < r → (r • u θ ∈ V ∩ D ↔ 1 ≤ r ∧ r ≤ 1 / Real.cos θ) := by
    intro r hr
    rw [Set.mem_inter_iff,le_div_iff₀ hc,← sector_V hθ hr.le]
    by_cases hv : r • u θ ∈ V
    · have hd : d (r • u θ) = r := (show d _ = ‖r • u θ‖ from hv).trans (norm_ray _ hr.le)
      simp only [D,Set.mem_ofPred_eq,hd,hv,true_and,and_true]
    · simp only [hv,false_and,and_false]
  rw [radial_integral he,max_eq_right hu,one_div,inv_pow,← Real.inv_one_add_tan_sq hc.ne',inv_inv]
  ring

/-! ### Exact cap formula and rational lower bounds -/

theorem w_period (c : ℝ) : Function.Periodic (w c) (π / 3) := by
  intro θ; rw [w,w,q_period θ]

theorem w_interval (c a b : ℝ) : IntervalIntegrable (w c) volume a b := by
  have h : 0 < π/3 := by positivity
  apply (w_period c).intervalIntegrable (t := 0) h.ne' _ a b
  rw [zero_add,intervalIntegrable_iff_integrableOn_Ioc_of_le h.le]
  exact IntegrableOn.mono_set (t := Set.Ioo (-π) π) (w_int c)
    (fun _ ht => ⟨by linarith [ht.1,Real.pi_pos], by linarith [ht.2,Real.pi_pos]⟩)

theorem cap_sector (c : ℝ) : cap c = 12 * (∫ θ in (0 : ℝ)..(π/6), w c θ) := by
  have hp := w_period c
  have he := hp.intervalIntegral_add_zsmul_eq (6 : ℤ) (-π) (w_interval c)
  rw [zsmul_eq_mul,zsmul_eq_mul] at he
  norm_num at he
  rw [show -π + 6 * (π / 3) = π by ring,
    hp.intervalIntegral_add_eq (-π) (-(π/6)), show -(π/6) + π/3 = π/6 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (w_interval c (-(π/6)) 0)
      (w_interval c 0 (π/6))] at he
  have heven : (∫ θ in -(π/6)..0, w c θ) = ∫ θ in (0 : ℝ)..(π/6), w c θ := by
    have h := intervalIntegral.integral_comp_neg (w c) (a := 0) (b := π/6)
    rw [neg_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π/6)]
    intro θ hθ
    have h1 : θ ∈ Set.Icc (-(π/6)) (π/6) := ⟨by linarith [hθ.1,Real.pi_pos], hθ.2⟩
    have h2 : -θ ∈ Set.Icc (-(π/6)) (π/6) := ⟨by linarith [hθ.2],by linarith [hθ.1,Real.pi_pos]⟩
    simp only [w,q_sector h1,q_sector h2,Real.tan_neg,neg_sq]
  rw [heven] at he
  rw [cap,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -π ≤ π),he]
  ring

theorem cap_formula {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    cap (a^2/2) = 6 * (a - Real.arctan a) + 12 * (a^2/2) * (π/6 - Real.arctan a) := by
  let t := Real.arctan a
  have ht : 0 ≤ t := Real.arctan_nonneg.mpr ha
  have ht' : t ≤ π/6 := by
    exact (Real.arctan_le_self ha).trans (ha'.trans (by linarith [Real.pi_gt_d20]))
  have htan : Real.tan t = a := Real.tan_arctan _
  have hmem (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ π/6) : x ∈ Set.Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hw (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ π/6) :
      w (a^2/2) x = min (Real.tan x ^ 2 / 2) (a^2 / 2) := by
    rw [w,q_sector ⟨by linarith [Real.pi_pos],hx'⟩]
  have h1 : (∫ x in (0 : ℝ)..t, w (a^2/2) x) = (a-t)/2 := by
    have he : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun z => (Real.tan z - z) / 2) (w (a^2/2) x) x := by
      rw [Set.uIcc_of_le ht]
      intro x hx
      have hxx := hmem x hx.1 (hx.2.trans ht')
      have hc := Real.cos_pos_of_mem_Ioo hxx
      have hle := Real.strictMonoOn_tan.monotoneOn hxx (hmem t ht ht') hx.2
      rw [htan] at hle
      have hnn := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx.1 hxx.2.le
      have hsq := pow_le_pow_left₀ hnn hle 2
      rw [hw x hx.1 (hx.2.trans ht'),min_eq_left (by linarith)]
      have hd := ((Real.hasDerivAt_tan hc.ne').sub (hasDerivAt_id' x)).div_const 2
      rw [one_div,← Real.inv_one_add_tan_sq hc.ne',inv_inv,add_sub_cancel_left] at hd
      exact hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he (w_interval _ _ _),htan]
    simp
  have h2 : (∫ x in t..(π/6), w (a^2/2) x) = (π/6-t)*(a^2/2) := by
    have he : Set.EqOn (w (a^2/2)) (fun _ => a^2/2) (Set.uIcc t (π/6)) := by
      rw [Set.uIcc_of_le ht']
      intro x hx
      have hle := Real.strictMonoOn_tan.monotoneOn (hmem t ht ht') (hmem x (ht.trans hx.1) hx.2) hx.1
      rw [htan] at hle
      have hsq := pow_le_pow_left₀ ha hle 2
      rw [hw x (ht.trans hx.1) hx.2,min_eq_right (by linarith)]
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul]
  rw [cap_sector, ← intervalIntegral.integral_add_adjacent_intervals (w_interval _ _ t)
    (w_interval _ t _),h1,h2]
  unfold t; ring

theorem atan_upper {a : ℝ} (ha : 0 ≤ a) :
    Real.arctan a ≤ a - a^3/3 + a^5/5 - a^7/7 + a^9/9 := by
  have hi (n : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ n) volume 0 a :=
    (continuous_id.pow _).intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun x : ℝ => 1 / (1 + x ^ 2)) volume 0 a :=
    (continuous_const.div (continuous_const.add (continuous_id.pow _))
      (by intro x; dsimp; positivity)).intervalIntegrable _ _
  have hp := (((((intervalIntegrable_const (c := (1 : ℝ))).sub (hi 2)).add (hi 4)).sub
    (hi 6)).add (hi 8))
  have hh := intervalIntegral.integral_mono_on ha hi' hp (by
    intro x _
    rw [div_le_iff₀ (by positivity)]
    linarith only [show 0 ≤ x^10 by positivity])
  rw [intervalIntegral.integral_add (((intervalIntegrable_const.sub (hi 2)).add (hi 4)).sub
      (hi 6)) (hi 8), intervalIntegral.integral_sub ((intervalIntegrable_const.sub (hi 2)).add
      (hi 4)) (hi 6), intervalIntegral.integral_add (intervalIntegrable_const.sub (hi 2)) (hi 4),
    intervalIntegral.integral_sub intervalIntegrable_const (hi 2), intervalIntegral.integral_const,
    integral_pow,integral_pow,integral_pow,integral_pow,integral_one_div_one_add_sq] at hh
  norm_num at hh
  linarith only [hh]

theorem cap_mono {c c' : ℝ} (h : c ≤ c') : cap c ≤ cap c' :=
  integral_mono (w_int c) (w_int c') (fun _ => min_le_min le_rfl h)

theorem cap_small : 0.06059 ≤ cap 0.012 := by
  refine le_trans ?_ (cap_mono (c := 0.154919 ^ 2 / 2) (by norm_num))
  rw [cap_formula (by norm_num) (by norm_num)]
  have h := atan_upper (a := 0.154919) (by norm_num)
  linarith only [h,Real.pi_gt_d20]

theorem cap_large : 0.114611 ≤ cap 0.0255 := by
  refine le_trans ?_ (cap_mono (c := 0.2258317 ^ 2 / 2) (by norm_num))
  rw [cap_formula (by norm_num) (by norm_num)]
  have h := atan_upper (a := 0.2258317) (by norm_num)
  linarith only [h,Real.pi_gt_d20]

/-- Only the two continuum pair inequalities remain for this implication. -/
theorem universal_of_pairs (hk : ∀ v ∉ lattice, K 0.012 v ≤ 0.00289)
    (hf : ∀ r : ℝ, 0 < r → r ≤ 24 → (∫ θ, F (r • u θ) ∂rot) ≤ 0.00304) : Universal 14 :=
  universal_of_bounds cap_small cap_large hk hf

/-! ### Identification with the inverted-copy support used for the estimates -/

def project (θ : ℝ) (b : ℂ) := 2 * (u θ / b).re
def m (v : ℂ) (θ : ℝ) := ⨆ g : lattice, project θ (v + g)

theorem project_eq (θ : ℝ) (b : ℂ) : project θ b =
    2 * ((u θ).re * b.re + (u θ).im * b.im) / ‖b‖^2 := by
  rw [project,Complex.div_re,Complex.normSq_eq_norm_sq]; ring

theorem project_le (θ : ℝ) (b : ℂ) : project θ b ≤ 2 / ‖b‖ := by
  have h := Complex.re_le_norm (u θ / b)
  rw [norm_div,u_norm] at h
  rw [project, div_eq_mul_inv (2 : ℝ)]
  rw [one_div] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem inversion_error {b b' : ℂ} {δ : ℝ} (hδ : dist b b' ≤ δ) (hb : δ < ‖b‖)
    (θ : ℝ) : |project θ b - project θ b'| ≤ 2 * δ / (‖b‖ * (‖b‖ - δ)) := by
  have hδ' := dist_nonneg.trans hδ
  have hd : ‖b‖ - δ ≤ ‖b'‖ := by linarith [norm_sub_norm_le b b',dist_eq_norm b b']
  have hp : 0 < ‖b‖ := hδ'.trans_lt hb
  have hp' : 0 < ‖b'‖ := (sub_pos.mpr hb).trans_le hd
  rw [project,project,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    ← Complex.sub_re,div_eq_mul_inv,div_eq_mul_inv,← mul_sub]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_mul,u_norm,one_mul,← dist_eq_norm,dist_inv_inv₀ (norm_pos_iff.mp hp)
    (norm_pos_iff.mp hp'),← mul_div_assoc]
  exact div_le_div₀ (by positivity) (by linarith) (mul_pos hp (sub_pos.mpr hb))
    (mul_le_mul_of_nonneg_left hd hp.le)

theorem copy_ne {v : ℂ} (hv : v ∉ lattice) (g : lattice) : v + (g : ℂ) ≠ 0 := by
  intro he
  rw [eq_neg_of_add_eq_zero_left he] at hv
  exact hv (lattice.neg_mem g.property)

theorem project_test {v : ℂ} (hv : v ∉ lattice) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    r ≤ d (r • u θ - v) ↔ ∀ g : lattice, r * project θ (v + g) ≤ 1 := by
  have he (g : lattice) : r * project θ (v + g) ≤ 1 ↔ r ≤ ‖r • u θ - v - g‖ := by
    rw [project_eq, ← polar_comparison _ _ _ (copy_ne hv g),dist_zero_right,
      norm_ray θ hr,dist_eq_norm,sub_sub]
  simp_rw [he]
  constructor
  · exact fun h g => h.trans (d_le _ _)
  · intro h
    obtain ⟨g,hg⟩ := nearest (r • u θ - v)
    rw [hg]; exact h g

theorem project_positive {v : ℂ} (hv : v ∉ lattice) (θ : ℝ) :
    ∃ g : lattice, 0 < project θ (v + g) := by
  obtain ⟨B,hB⟩ := V_bound
  let R := max B 0 + 1
  have hr : 0 ≤ R := by unfold R; positivity
  have hl : d (R • u θ - v) ≤ B := by
    let x := R • u θ - v
    obtain ⟨g,hg⟩ := nearest x
    have hm : x - (g : ℂ) ∈ V := by
      change d (x - (g : ℂ)) = ‖x - (g : ℂ)‖
      rw [show x - (g : ℂ) = ((-g : lattice) : ℂ) + x by simp; abel,d_add]
      simpa [sub_eq_add_neg,add_comm] using hg
    change d x ≤ B
    exact hg.le.trans (hB _ hm)
  by_contra! hn
  have hc : R ≤ d (R • u θ - v) := (project_test hv hr θ).mpr fun g =>
    (mul_nonpos_of_nonneg_of_nonpos hr (hn g)).trans zero_le_one
  unfold R at hc hl
  linarith [le_max_left B 0]

theorem project_max {v : ℂ} (hv : v ∉ lattice) (θ : ℝ) :
    ∃ g : lattice, ∀ h : lattice, project θ (v+h) ≤ project θ (v+g) := by
  obtain ⟨k,hk⟩ := project_positive hv θ
  let a := project θ (v+k)
  have ha : 0 < a := hk
  let S := closedBall (-v) (2/a) ∩ (lattice : Set ℂ)
  have hfin : S.Finite := finite_isBounded_inter_isClosed
    (SetLike.isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology lattice))
    isBounded_closedBall
    AddSubgroup.isClosed_of_discreteTopology
  have hm (g : lattice) (hg : a ≤ project θ (v+g)) : (g : ℂ) ∈ S := by
    refine ⟨?_,g.property⟩
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add,add_comm,le_div_iff₀ ha,mul_comm]
    exact (le_div_iff₀ (norm_pos_iff.mpr (copy_ne hv g))).mp (hg.trans (project_le _ _))
  have hk' := hfin.mem_toFinset.mpr (hm k le_rfl)
  obtain ⟨g,hg,hmax⟩ := exists_max_image hfin.toFinset (fun g => project θ (v+g)) ⟨_,hk'⟩
  refine ⟨⟨g,(hfin.mem_toFinset.mp hg).2⟩,fun h => ?_⟩
  rcases le_total a (project θ (v+h)) with hh|hh
  · exact hmax _ (hfin.mem_toFinset.mpr (hm _ hh))
  · exact hh.trans (hmax _ hk')

theorem m_le {v : ℂ} (hv : v ∉ lattice) (θ B : ℝ) :
    m v θ ≤ B ↔ ∀ g : lattice, project θ (v+g) ≤ B := by
  obtain ⟨g,hg⟩ := project_max hv θ
  exact ciSup_le_iff ⟨_,Set.forall_mem_range.mpr hg⟩

theorem active_iff {v : ℂ} (hv : v ∉ lattice) (θ : ℝ) : active v θ ↔ m v θ ≤ 1 := by
  simpa only [active,one_smul,one_mul,m_le hv] using (project_test hv zero_le_one θ)

theorem V_period (r : ℝ) : Function.Periodic (fun θ => r • u θ ∈ V) (π/3) := by
  intro θ
  have he : r • u (θ + π/3) = turn * (r • u θ) := by
    rw [u_add,turn_u,mul_comm (u θ),mul_smul_comm]
  simp only [he,V,Set.mem_ofPred_eq,d_turn,norm_mul,turn_norm,one_mul]

def phase (θ : ℝ) := toIcoMod (by positivity : 0 < π/3) (-(π/6)) θ
def base (θ : ℝ) := Real.cos (phase θ)
def M (v : ℂ) (θ : ℝ) := max (base θ) (m v θ)

theorem phase_mem (θ : ℝ) : phase θ ∈ Set.Icc (-(π/6)) (π/6) := by
  have h := toIcoMod_mem_Ico (by positivity : 0 < π/3) (-(π/6)) θ
  rw [show -(π/6) + π/3 = π/6 by ring] at h
  exact ⟨h.1,h.2.le⟩

theorem base_le (θ : ℝ) : √3 / 2 ≤ base θ := by
  have he := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (phase θ))
    (by linarith [Real.pi_pos] : π/6 ≤ π) (abs_le.mpr (phase_mem θ))
  rwa [Real.cos_abs,Real.cos_pi_div_six] at he

theorem V_test (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) : r • u θ ∈ V ↔ r * base θ ≤ 1 := by
  have he : r • u (phase θ) ∈ V ↔ r • u θ ∈ V := by
    unfold phase toIcoMod
    exact iff_of_eq (((V_period r).zsmul _).sub_eq θ)
  rw [← he,sector_V (phase_mem θ) hr]; rfl

theorem M_pos (v : ℂ) (θ : ℝ) : 0 < M v θ :=
  (sec_pos (phase_mem θ)).trans_le (le_max_left _ _)

theorem ray_test {v : ℂ} (hv : v ∉ lattice) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    r • u θ ∈ V ∩ half v ↔ 1 ≤ r ∧ r ≤ 1 / M v θ := by
  have he : r ≤ d (r • u θ - v) ↔ r * m v θ ≤ 1 := by
    rw [project_test hv hr.le, mul_comm, ← le_div_iff₀ hr,m_le hv]
    simp_rw [le_div_iff₀ hr,mul_comm _ r]
  rw [Set.mem_inter_iff,le_div_iff₀ (M_pos v θ),M,mul_max_of_nonneg _ _ hr.le,
    max_le_iff,← V_test θ hr.le,← he]
  by_cases hm : r • u θ ∈ V
  · have hd : d (r • u θ) = r := (show d _ = ‖r • u θ‖ from hm).trans (norm_ray _ hr.le)
    simp only [hm,half,Set.mem_ofPred_eq,hd,true_and]
  · simp only [hm,false_and,and_false]

def density (S : ℝ) := max (((1/S)^2 - 1)/2) 0

theorem density_eq {S : ℝ} (hp : 0 < S) : ((max 1 (1/S))^2 - 1)/2 = density S := by
  unfold density
  rcases le_total 1 (1/S) with h|h
  · rw [max_eq_right h,max_eq_left (by nlinarith)]
  · rw [max_eq_left h,max_eq_right (by nlinarith [show 0 < 1/S by positivity])]; norm_num

theorem ell_formula {v : ℂ} (hv : v ∉ lattice) (θ : ℝ) : ell v θ = density (M v θ) := by
  rw [ell,radial_integral (fun _ hr => ray_test hv θ hr),density_eq (M_pos v θ)]

theorem inactive_zero {v : ℂ} (hv : v ∉ lattice) {θ : ℝ} (h : ¬active v θ) : ell v θ = 0 := by
  rw [active_iff hv] at h
  have hp := M_pos v θ
  have h1 : 1 ≤ M v θ := (not_le.mp h).le.trans (le_max_right _ _)
  rw [ell_formula hv,density, max_eq_right]
  have h2 : 1 / M v θ ≤ 1 := by rwa [div_le_iff₀ hp,one_mul]
  nlinarith [show 0 < 1/M v θ by positivity]

/-! ### Whole-ball support and the signed excess term -/

theorem density_anti {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : density b ≤ density a := by
  have h1 := one_div_le_one_div_of_le ha h
  have h2 : 0 ≤ 1 / b := one_div_nonneg.mpr (ha.le.trans h)
  exact max_le_max (by linarith [pow_le_pow_left₀ h2 h1 2]) le_rfl

theorem M_bound {v : ℂ} (hv : v ∉ lattice) (θ : ℝ) {S : ℝ} (hs : base θ ≤ S)
    (h : ∀ g : lattice, ‖v + (g : ℂ)‖ ≤ 2.31 → project θ (v+g) ≤ S) : M v θ ≤ S := by
  refine max_le hs ((m_le hv _ _).mpr fun g => ?_)
  rcases le_total ‖v + (g : ℂ)‖ 2.31 with hle|hle
  · exact h _ hle
  refine (project_le _ _).trans (le_trans ?_ ((base_le θ).trans hs))
  have h3 : 1.732 ≤ √3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem ball_support {v z : ℂ} {δ : ℝ} (hv : v ∉ lattice) (hz : dist v z ≤ δ)
    (θ : ℝ) {S : ℝ} (hs : base θ ≤ S)
    (h : ∀ g : lattice, ‖z + (g : ℂ)‖ ≤ 2.31 + δ →
      δ < ‖z + (g : ℂ)‖ ∧ project θ (z+g) +
        2*δ / (‖z + (g : ℂ)‖ * (‖z + (g : ℂ)‖ - δ)) ≤ S) : M v θ ≤ S := by
  apply M_bound hv θ hs
  intro g hg
  have he : dist (z + (g : ℂ)) (v + g) ≤ δ := by rw [dist_add_right,dist_comm]; exact hz
  obtain ⟨hd,hs'⟩ := h g (by
    linarith [norm_sub_norm_le (z+(g : ℂ)) (v+g),dist_eq_norm (z+(g : ℂ)) (v+g)])
  linarith [(abs_le.mp (inversion_error he hd θ)).1]

theorem ball_rescaled {v z : ℂ} {δ : ℝ} (hv : v ∉ lattice) (hz : dist v z ≤ δ)
    (θ : ℝ) {S : ℝ} (hs : base θ ≤ S)
    (h : ∀ g : lattice, ‖z + (g : ℂ)‖ ≤ 2.31 + δ →
      let b := z + (g : ℂ)
      let e := 2*δ / (‖b‖ * (‖b‖ - δ))
      δ < ‖b‖ ∧ (project θ b + e ≤ S ∨
        (e < √3/2 ∧ (1 + e / (√3/2 - e)) * project θ b ≤ S))) : M v θ ≤ S := by
  apply ball_support hv hz θ hs
  intro g hg
  obtain ⟨hd,hc⟩ := h g hg
  refine ⟨hd, ?_⟩
  rcases hc with hc|⟨he,hr⟩
  · exact hc
  have hδ := dist_nonneg.trans hz
  have hp := sub_pos.mpr hd
  have hn := hδ.trans_lt hd
  exact (support_rescale (p := project θ (z+g)) (by positivity) he le_rfl).trans
    (max_le ((base_le θ).trans hs) hr)

def A (c : ℝ) (v : ℂ) (θ : ℝ) := if active v θ then w c θ else 0

theorem A_int (c : ℝ) (v : ℂ) : Integrable (A c v) angles := by
  have hm : MeasurableSet {θ | active v θ} :=
    measurableSet_le measurable_const (d_cont.comp (u_cont.sub continuous_const)).measurable
  exact (w_int c).indicator hm

theorem ell_le (v : ℂ) (θ : ℝ) : ell v θ ≤ slice D θ :=
  slice_mono (s := half v) D_meas (fun _ hx => hx.1) θ

theorem E_integrand (c : ℝ) (v : ℂ) (θ : ℝ) :
    excess (w c θ) (ell v θ) = max (ell v θ - c) 0 := by
  unfold excess w
  have h := ell_le v θ
  simp only [min_def,max_def]; split_ifs <;> linarith

theorem K_identity {v : ℂ} (hv : v ∉ lattice) {c : ℝ} (hc : 0 ≤ c) :
    K c v = (∫ θ, A c v θ ∂angles) - J v + E c v := by
  change _ = (∫ θ, A c v θ ∂angles) - (∫ θ, ell v θ ∂angles) + E c v
  have hi : Integrable (fun θ => A c v θ - ell v θ) angles := (A_int _ _).sub (ell_int _)
  rw [E,← integral_sub (A_int _ _) (ell_int _),← integral_add hi (excess_int _ _)]
  apply integral_congr_ae
  filter_upwards with θ
  simp only [A,shortfall,excess]
  by_cases ha : active v θ
  · simp only [ha,ite_true,max_def]; split_ifs <;> linarith
  · have hw : 0 ≤ w c θ := le_min (slice_nn _ _) hc
    simp only [ha,ite_false,inactive_zero hv ha,max_eq_right (sub_nonpos.mpr hw)]
    ring

def J' (S : ℝ → ℝ) := ∫ θ, density (S θ) ∂angles
def E' (c : ℝ) (S : ℝ → ℝ) := ∫ θ, max (density (S θ) - c) 0 ∂angles

theorem lower_integrals {v : ℂ} (hv : v ∉ lattice) {c : ℝ} {S : ℝ → ℝ}
    (hm : Measurable S) (hs : ∀ θ, M v θ ≤ S θ) :
    J' S ≤ J v ∧ E' c S ≤ E c v ∧ 0 ≤ E' c S ∧ J' S - E' c S ≤ J v - E c v := by
  have hd (θ : ℝ) : density (S θ) ≤ ell v θ := by
    rw [ell_formula hv]; exact density_anti (M_pos _ _) (hs _)
  have hi : Integrable (fun θ => density (S θ)) angles := by
    refine (ell_int v).mono (Measurable.aestronglyMeasurable ?_) ?_
    · unfold density; fun_prop
    filter_upwards with θ
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
    exact (hd _).trans (le_abs_self _)
  have hi' : Integrable (fun θ => max (density (S θ) - c) 0) angles :=
    (hi.sub (integrable_const c)).sup (integrable_const _)
  refine ⟨integral_mono hi (ell_int v) hd,integral_mono hi' (excess_int c v) ?_,
    integral_nonneg (fun _ => le_max_right _ _),?_⟩
  · intro θ; simp only [E_integrand]; exact max_le_max (by linarith [hd θ]) le_rfl
  · change J' S - E' c S ≤ (∫ θ, ell v θ ∂angles) - E c v
    rw [J',E',E,← integral_sub hi hi',← integral_sub (ell_int v) (excess_int _ _)]
    apply integral_mono (hi.sub hi') ((ell_int v).sub (excess_int _ _))
    intro θ
    simp only [E_integrand]
    exact clipped_mono (hd θ)

theorem upper_K {v : ℂ} (hv : v ∉ lattice) {c : ℝ} (hc : 0 ≤ c) {S : ℝ → ℝ}
    (hm : Measurable S) (hs : ∀ θ, M v θ ≤ S θ) {B : ℝ}
    (ha : (∫ θ, A c v θ ∂angles) ≤ B) : K c v ≤ B - J' S + E' c S := by
  rw [K_identity hv hc]
  linarith only [ha,(lower_integrals (c := c) hv hm hs).2.2.2]

theorem upper_F {v : ℂ} (hv : v ∉ lattice) {S : ℝ → ℝ}
    (hm : Measurable S) (hs : ∀ θ, M v θ ≤ S θ) {B : ℝ}
    (ha : (∫ θ, A 0.0255 v θ ∂angles) ≤ B) :
    F v ≤ B - J' S + E' 0.0255 S - coeff (2 * J' S) * E' 0.0255 S := by
  obtain ⟨hj,he,hn,hc⟩ := lower_integrals (c := 0.0255) hv hm hs
  rw [F,K_identity hv (by norm_num)]
  exact support_bound ha hj he hn hc

/-! ### Dihedral and translation symmetry of the pair estimates -/

open scoped ComplexConjugate

theorem d_conj (z : ℂ) : d (conj z) = d z := by
  have hlat (g : lattice) : conj (g : ℂ) ∈ lattice := by
    obtain ⟨m,n,he⟩ := lattice_coords g
    have h₀ : generators 0 ∈ lattice := by simpa [generators] using axis_one.2.1
    have h₁ : generators 1 ∈ lattice := by
      rw [← basis_eq]; exact Submodule.subset_span (Set.mem_range_self _)
    have hc : conj (g : ℂ) = m • generators 0 + n • (generators 0 - generators 1) := by
      have htwo : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
      rw [he]; simp [generators,zsmul_eq_mul,htwo]; ring
    rw [hc]
    exact lattice.add_mem (lattice.zsmul_mem h₀ _) (lattice.zsmul_mem (lattice.sub_mem h₀ h₁) _)
  have h (x : ℂ) : d (conj x) ≤ d x := by
    obtain ⟨g,hg⟩ := nearest x
    refine (d_le _ ⟨_,hlat g⟩).trans ?_
    change ‖conj x - conj (g : ℂ)‖ ≤ _
    rw [← map_sub, Complex.norm_conj,hg]
  exact le_antisymm (h z) (by simpa using h (conj z))

theorem u_neg (θ : ℝ) : u (-θ) = conj (u θ) := by
  simp [u,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem ell_turn (v : ℂ) (θ : ℝ) : ell (turn * v) (θ + π/3) = ell v θ := by
  apply integral_congr_ae
  filter_upwards with r
  have he : r • u (θ + π/3) = turn * (r • u θ) := by
    rw [u_add,turn_u,mul_comm (u θ),mul_smul_comm]
  simp only [he,mark_val,Set.mem_inter_iff,V,half,Set.mem_ofPred_eq,← mul_sub,
    d_turn,norm_mul,turn_norm,one_mul]

theorem ell_conj (v : ℂ) (θ : ℝ) : ell (conj v) (-θ) = ell v θ := by
  apply integral_congr_ae
  filter_upwards with r
  have he : r • u (-θ) = conj (r • u θ) := by rw [u_neg]; simp
  simp only [he,mark_val,Set.mem_inter_iff,V,half,Set.mem_ofPred_eq,← map_sub,
    d_conj,Complex.norm_conj]

theorem w_neg (c θ : ℝ) : w c (-θ) = w c θ := by
  apply congrArg (fun x => min x c)
  apply integral_congr_ae
  filter_upwards with r
  have he : r • u (-θ) = conj (r • u θ) := by rw [u_neg]; simp
  simp only [he,mark_val,Set.mem_inter_iff,V,D,Set.mem_ofPred_eq,d_conj,Complex.norm_conj]

theorem ell_add (v : ℂ) (g : lattice) (θ : ℝ) : ell ((g : ℂ) + v) θ = ell v θ := by
  have he : half ((g : ℂ) + v) = half v := by
    ext x
    have h : x - ((g : ℂ) + v) = ((-g : lattice) : ℂ) + (x-v) := by simp; abel
    simp only [half,Set.mem_ofPred_eq,h,d_add]
  rw [ell,ell,he]

def kernel (L : ℝ → ℝ → Prop → ℝ) (c : ℝ) (v : ℂ) (θ : ℝ) :=
  L (w c θ) (ell v θ) (active v θ)

theorem angle_shift (f : ℝ → ℝ) (hp : Function.Periodic f (2*π)) (a : ℝ) :
    (∫ θ, f θ ∂angles) = ∫ θ, f (θ+a) ∂angles := by
  have h : -π ≤ π := by linarith [Real.pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo (f := fun θ => f (θ+a)),
    ← intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_add_right]
  have he := hp.intervalIntegral_add_eq (-π) (-π+a)
  rwa [show -π+a+2*π = π+a by ring,show -π+2*π = π by ring] at he

theorem kernel_turn (L : ℝ → ℝ → Prop → ℝ) (c : ℝ) (v : ℂ) :
    (∫ θ, kernel L c (turn*v) θ ∂angles) = ∫ θ, kernel L c v θ ∂angles := by
  have hp : Function.Periodic (kernel L c (turn*v)) (2*π) := by
    intro θ
    have he : u (θ + 2*π) = u θ := by simp only [u,Real.sin_add_two_pi,Real.cos_add_two_pi]
    simp only [kernel,w,ell,slice,active,he]
  rw [angle_shift _ hp (π/3)]
  apply integral_congr_ae
  filter_upwards with θ
  unfold kernel
  rw [w_period c θ,ell_turn,active,active,u_add,turn_u,mul_comm (u θ),← mul_sub,d_turn]

theorem kernel_conj (L : ℝ → ℝ → Prop → ℝ) (c : ℝ) (v : ℂ) :
    (∫ θ, kernel L c (conj v) θ ∂angles) = ∫ θ, kernel L c v θ ∂angles := by
  have h : -π ≤ π := by linarith [Real.pi_pos]
  have he := intervalIntegral.integral_comp_neg (kernel L c (conj v)) (a := -π) (b := π)
  rw [neg_neg,intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards with θ
  unfold kernel
  rw [w_neg,ell_conj,active,active,u_neg,← map_sub,d_conj]

theorem kernel_add (L : ℝ → ℝ → Prop → ℝ) (c : ℝ) (v : ℂ) (g : lattice) :
    (∫ θ, kernel L c ((g : ℂ)+v) θ ∂angles) = ∫ θ, kernel L c v θ ∂angles := by
  apply integral_congr_ae
  filter_upwards with θ
  have he : u θ - ((g : ℂ) + v) = ((-g : lattice) : ℂ) + (u θ - v) := by simp; abel
  unfold kernel
  rw [ell_add,active,active,he,d_add]

theorem F_congr {v v' : ℂ} (h : ∀ (L : ℝ → ℝ → Prop → ℝ) c,
    (∫ θ, kernel L c v' θ ∂angles) = ∫ θ, kernel L c v θ ∂angles) : F v' = F v := by
  have hk : K 0.0255 v' = K 0.0255 v := h shortfall _
  have he : E 0.0255 v' = E 0.0255 v := h (fun a b _ => excess a b) _
  have hj : J v' = J v := h (fun _ b _ => b) 0
  rw [F,F,hk,he,hj]

theorem F_turn (v : ℂ) : F (turn*v) = F v := F_congr (fun L c => kernel_turn L c v)
theorem F_conj (v : ℂ) : F (conj v) = F v := F_congr (fun L c => kernel_conj L c v)
theorem F_add (v : ℂ) (g : lattice) : F ((g : ℂ)+v) = F v :=
  F_congr (fun L c => kernel_add L c v g)

theorem F_sector (r : ℝ) : (∫ θ, F (r • u θ) ∂rot) =
    (∫ θ in (0 : ℝ)..(π/6), F (r • u θ)) / (π/6) := by
  let f := fun θ => F (r • u θ)
  have hp : Function.Periodic f (π/3) := by
    intro θ; unfold f; rw [u_add,turn_u,mul_comm (u θ),← mul_smul_comm,F_turn]
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff,Set.uIoc]
    obtain ⟨B,hB⟩ := F_bounded
    refine Integrable.of_bound ?_ B (Filter.Eventually.of_forall fun _ => hB _)
    exact (F_meas.comp (u_cont.const_smul r).measurable).aestronglyMeasurable
  have he := hp.intervalIntegral_add_zsmul_eq (6 : ℤ) (-π) hi
  rw [zsmul_eq_mul,zsmul_eq_mul] at he
  norm_num at he
  rw [show -π + 6 * (π/3) = π by ring,hp.intervalIntegral_add_eq (-π) (-(π/6)),
    show -(π/6) + π/3 = π/6 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(π/6)) 0) (hi 0 (π/6))] at he
  have heven (θ : ℝ) : f (-θ) = f θ := by
    have hz : r • u (-θ) = conj (r • u θ) := by rw [u_neg]; simp
    unfold f; rw [hz,F_conj]
  have hneg := intervalIntegral.integral_comp_neg f (a := 0) (b := π/6)
  simp_rw [heven,neg_zero] at hneg
  rw [← hneg] at he
  change (∫ θ, f θ ∂rot) = (∫ θ in (0 : ℝ)..(π/6), f θ) / (π/6)
  have hvol : angles Set.univ = ENNReal.ofReal (2 * π) := by
    rw [Measure.restrict_apply_univ,Real.volume_Ioo,show π - -π = 2 * π by ring]
  rw [integral_smul_measure,hvol,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos] : -π ≤ π),he]
  ring

theorem universal_of_sectors (hk : ∀ v ∉ lattice, K 0.012 v ≤ 0.00289)
    (hf : ∀ r : ℝ, 0 < r → r ≤ 24 →
      (∫ θ in (0 : ℝ)..(π/6), F (r • u θ)) ≤ 0.00304 * (π/6)) : Universal 14 := by
  apply universal_of_pairs hk
  intro r hr hr'
  rw [F_sector,div_le_iff₀ (by positivity)]
  exact hf r hr hr'

/-! ### Interface to equal-angle bin certificates -/

def endpoint (n k : ℕ) : ℝ := k * ((π/6) / n)

theorem bin_bound {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (b : ℕ → ℤ)
    (major : ∀ k < n, ∀ θ ∈ Set.Icc (endpoint n k) (endpoint n (k+1)),
      r • u θ ∉ lattice → F (r • u θ) ≤ (b k : ℝ) / 100000000)
    (budget : ∑ k ∈ range n, b k ≤ 304000 * (n : ℤ)) :
    (∫ θ in (0 : ℝ)..(π/6), F (r • u θ)) ≤ 0.00304 * (π/6) := by
  let f := fun θ => F (r • u θ)
  let step := (π/6) / (n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < step := by unfold step; positivity
  have he (k : ℕ) : endpoint n (k+1) - endpoint n k = step := by
    simp only [endpoint,step,Nat.cast_add,Nat.cast_one]; ring
  have hel (k : ℕ) : endpoint n k ≤ endpoint n (k+1) := sub_nonneg.mp ((he k).symm ▸ hp.le)
  have hen : endpoint n n = π/6 := by unfold endpoint; field_simp
  have hi (k : ℕ) (_ : k < n) : IntervalIntegrable f volume (endpoint n k) (endpoint n (k+1)) := by
    rw [intervalIntegrable_iff,Set.uIoc]
    obtain ⟨B,hB⟩ := F_bounded
    refine Integrable.of_bound ?_ B (Filter.Eventually.of_forall fun _ => hB _)
    exact (F_meas.comp (u_cont.const_smul r).measurable).aestronglyMeasurable
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := endpoint n) hi
  rw [hen,show endpoint n 0 = 0 by simp [endpoint]] at hsum
  have hb (k : ℕ) (hk : k ∈ range n) : (∫ θ in endpoint n k..endpoint n (k+1), f θ) ≤
      step * ((b k : ℝ) / 100000000) := by
    have hkn := mem_range.mp hk
    have hs : Set.Icc (endpoint n k) (endpoint n (k+1)) ⊆ Set.Ioo (-π) π := by
      have h0 : 0 ≤ endpoint n k := mul_nonneg (Nat.cast_nonneg k) hp.le
      have h1 : endpoint n (k+1) ≤ endpoint n n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show k+1 ≤ n from hkn)) hp.le
      intro θ hθ; constructor <;> linarith [hθ.1,hθ.2,Real.pi_pos]
    have hne := (nonexceptional (z := (r : ℂ)) (by exact_mod_cast hr.ne')).filter_mono
      (ae_mono (Measure.restrict_mono hs le_rfl))
    have hle : f ≤ᵐ[volume.restrict (Set.Icc (endpoint n k) (endpoint n (k+1)))]
        fun _ => (b k : ℝ) / 100000000 := by
      filter_upwards [hne,ae_restrict_mem measurableSet_Icc] with θ hθ hc
      apply major k hkn θ hc
      rw [Complex.real_smul,mul_comm]; exact hθ
    have h := intervalIntegral.integral_mono_ae_restrict (hel k) (hi k hkn)
      intervalIntegrable_const hle
    rwa [intervalIntegral.integral_const,he,smul_eq_mul] at h
  have h := sum_le_sum hb
  rw [hsum,← mul_sum,← sum_div,← Int.cast_sum] at h
  refine h.trans ?_
  have hreal : ((∑ k ∈ range n, b k : ℤ) : ℝ) ≤ 304000 * (n : ℝ) := by exact_mod_cast budget
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hreal
    (by norm_num : (0:ℝ) ≤ 100000000)) hp.le).trans ?_
  unfold step
  apply le_of_eq; field_simp; ring

theorem universal_of_bins (hk : ∀ v ∉ lattice, K 0.012 v ≤ 0.00289)
    (bins : ∀ r : ℝ, 0 < r → r ≤ 24 → ∃ n : ℕ, 0 < n ∧ ∃ b : ℕ → ℤ,
      (∀ k < n, ∀ θ ∈ Set.Icc (endpoint n k) (endpoint n (k+1)),
        r • u θ ∉ lattice → F (r • u θ) ≤ (b k : ℝ) / 100000000) ∧
      ∑ k ∈ range n, b k ≤ 304000 * (n : ℤ)) : Universal 14 := by
  apply universal_of_sectors hk
  intro r hr hr'
  obtain ⟨n,hn,b,hb,hc⟩ := bins r hr hr'
  exact bin_bound hr hn b hb hc

/-! ### Signed integral over a polygon side (Loss.md, lines 94–96)

`R` is squared norm, not norm. The proof is for a given pair of endpoints
in the open right half-plane of the vertex, not for a convex hull algorithm.
-/

def sideDensity (R z x : ℝ) := max ((1 / (R * Real.cos x ^ 2) - z) / 2) 0
def cut (R z : ℝ) := √(max (z * R - 1) 0)
def primitive (R z t : ℝ) := ((t - cut R z)/R - z*(Real.arctan t - Real.arctan (cut R z))) / 2
def side (R z t : ℝ) := if |t| ≤ cut R z then 0 else
  if 0 ≤ t then primitive R z t else -primitive R z (-t)

theorem atan_segment {a b : ℝ} {x : ℝ} (hx : x ∈ Set.uIcc (Real.arctan a) (Real.arctan b)) :
    x ∈ Set.Ioo (-(π/2)) (π/2) := by
  exact ⟨lt_of_lt_of_le (lt_min (Real.arctan_mem_Ioo a).1 (Real.arctan_mem_Ioo b).1) hx.1,
    lt_of_le_of_lt hx.2 (max_lt (Real.arctan_mem_Ioo a).2 (Real.arctan_mem_Ioo b).2)⟩

theorem side_interval {R : ℝ} (hR : 0 < R) (z a b : ℝ) : IntervalIntegrable (sideDensity R z)
    volume (Real.arctan a) (Real.arctan b) := by
  apply ContinuousOn.intervalIntegrable
  unfold sideDensity
  refine (((continuousOn_const.div
    (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow _)) ?_).sub
      continuousOn_const).div_const _).sup continuousOn_const
  exact fun x hx => mul_ne_zero hR.ne' (pow_ne_zero _ (Real.cos_pos_of_mem_Ioo (atan_segment hx)).ne')

theorem density_tan {x R z : ℝ} (_hR : 0 < R) (hx : x ∈ Set.Ioo (-(π/2)) (π/2)) :
    sideDensity R z x = max (((1 + Real.tan x ^ 2) / R - z) / 2) 0 := by
  have hc := Real.cos_pos_of_mem_Ioo hx
  unfold sideDensity
  rw [one_div,mul_inv,← Real.inv_one_add_tan_sq hc.ne',inv_inv,mul_comm R⁻¹,← div_eq_mul_inv]

theorem side_zero {R t : ℝ} (hR : 0 < R) (z : ℝ) (ht : 0 ≤ t) (hle : t ≤ cut R z) :
    (∫ x in (0:ℝ)..Real.arctan t, sideDensity R z x) = 0 := by
  rcases ht.eq_or_lt with ht|ht
  · subst t; simp
  have ht' : 0 < Real.arctan t := Real.arctan_pos.mpr ht
  have hp : 0 < z*R - 1 := by
    by_contra! hn
    rw [cut,max_eq_right hn,Real.sqrt_zero] at hle
    linarith
  have hs : t^2 ≤ z*R - 1 := by
    have he := pow_le_pow_left₀ ht.le hle 2
    rwa [cut,max_eq_left hp.le, Real.sq_sqrt hp.le] at he
  have he : Set.EqOn (sideDensity R z) (fun _ => 0) (Set.uIcc 0 (Real.arctan t)) := by
    rw [Set.uIcc_of_le ht'.le]
    intro x hx
    have hx' : x ∈ Set.Ioo (-(π/2)) (π/2) :=
      ⟨by linarith [hx.1,Real.pi_pos], hx.2.trans_lt (Real.arctan_lt_pi_div_two _)⟩
    have hle' := Real.strictMonoOn_tan.monotoneOn hx' (Real.arctan_mem_Ioo t) hx.2
    rw [Real.tan_arctan] at hle'
    have h2 := pow_le_pow_left₀ (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx.1 hx'.2.le) hle' 2
    have hl : (1 + Real.tan x ^ 2) / R ≤ z := (div_le_iff₀ hR).mpr (by linarith)
    rw [density_tan hR hx',max_eq_right (by linarith)]
  rw [intervalIntegral.integral_congr he]; simp

theorem side_pos {R t : ℝ} (hR : 0 < R) (z : ℝ) (ht : cut R z ≤ t) :
    (∫ x in Real.arctan (cut R z)..Real.arctan t, sideDensity R z x) = primitive R z t := by
  have hc : 0 ≤ cut R z := Real.sqrt_nonneg _
  have he : ∀ x ∈ Set.uIcc (Real.arctan (cut R z)) (Real.arctan t),
      HasDerivAt (fun x => (Real.tan x / R - z * x) / 2) (sideDensity R z x) x := by
    intro x hx
    have hx' := atan_segment hx
    rw [Set.uIcc_of_le (Real.arctan_le_arctan_iff.mpr ht)] at hx
    have hle := Real.strictMonoOn_tan.monotoneOn (Real.arctan_mem_Ioo _) hx' hx.1
    rw [Real.tan_arctan] at hle
    have h2 := pow_le_pow_left₀ hc hle 2
    rw [cut, Real.sq_sqrt (le_max_right _ _)] at h2
    have hl : z ≤ (1 + Real.tan x ^ 2) / R :=
      (le_div_iff₀ hR).mpr (by linarith [le_max_left (z*R-1) 0])
    rw [density_tan hR hx',max_eq_left (by linarith)]
    have hcos := Real.cos_pos_of_mem_Ioo hx'
    have hd := (((Real.hasDerivAt_tan hcos.ne').div_const R).sub
      ((hasDerivAt_id' x).const_mul z)).div_const 2
    rw [one_div,← Real.inv_one_add_tan_sq hcos.ne',inv_inv,mul_one] at hd
    exact hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he (side_interval hR _ _ _),
    Real.tan_arctan,Real.tan_arctan,primitive]; ring

theorem side_nonneg {R t : ℝ} (hR : 0 < R) (z : ℝ) (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..Real.arctan t, sideDensity R z x) = side R z t := by
  rw [side,abs_of_nonneg ht,ite_eq_left ht]
  split
  · next h => exact side_zero hR z ht h
  · next h =>
      have hi := side_interval hR z 0 (cut R z)
      rw [Real.arctan_zero] at hi
      rw [← intervalIntegral.integral_add_adjacent_intervals hi (side_interval hR _ _ _),
        side_zero hR z (show 0 ≤ cut R z from Real.sqrt_nonneg _) le_rfl,zero_add,
        side_pos hR z (not_le.mp h).le]

theorem side_integral {R : ℝ} (hR : 0 < R) (z t : ℝ) :
    (∫ x in (0:ℝ)..Real.arctan t, sideDensity R z x) = side R z t := by
  by_cases ht : 0 ≤ t
  · exact side_nonneg hR z ht
  have ht' := neg_nonneg.mpr (not_le.mp ht).le
  have he := intervalIntegral.integral_comp_neg (sideDensity R z) (a := 0) (b := Real.arctan t)
  simp only [sideDensity,Real.cos_neg,neg_zero,← Real.arctan_neg] at he
  change (∫ x in (0 : ℝ)..Real.arctan t, sideDensity R z x) =
    ∫ x in Real.arctan (-t)..0, sideDensity R z x at he
  rw [he,intervalIntegral.integral_symm,side_nonneg hR z ht',side,side,abs_neg,
    ite_eq_left ht',ite_eq_right ht]
  split <;> simp

theorem cone_integral {R : ℝ} (hR : 0 < R) (z left right : ℝ) :
    (∫ x in -Real.arctan left..Real.arctan right, sideDensity R z x) =
      side R z left + side R z right := by
  have h1 := side_interval hR z (-left) 0
  have h2 := side_interval hR z 0 right
  rw [Real.arctan_zero,Real.arctan_neg] at h1
  rw [Real.arctan_zero] at h2
  have he := intervalIntegral.integral_comp_neg (sideDensity R z) (a := 0) (b := Real.arctan left)
  simp only [sideDensity,Real.cos_neg,neg_zero] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← side_integral hR z left,← side_integral hR z right]
  exact congrArg (· + ∫ x in (0:ℝ)..Real.arctan right, sideDensity R z x) he.symm

/-! ### Sharp robust inactivity for a displacement ball

The subarc half-width in the draft is sufficient but not necessary. The exact
test for the *same copy* to be strictly inside its unit disk throughout the
closed perturbation ball is distance less than `1 - δ` from the nominal copy.
This eliminates the asin correction and uncorrelates no dependent variables.
-/

def inactiveArc (b : ℂ) (δ : ℝ) := {θ | dist (u θ) b < 1 - δ}

theorem inactiveArc_meas (b : ℂ) (δ : ℝ) : MeasurableSet (inactiveArc b δ) :=
  (isOpen_lt (u_cont.dist continuous_const) continuous_const).measurableSet

theorem robust_iff {δ : ℝ} (hδ : 0 ≤ δ) (b : ℂ) (θ : ℝ) :
    θ ∈ inactiveArc b δ ↔ ∀ z : ℂ, dist z b ≤ δ → dist (u θ) z < 1 := by
  change dist (u θ) b < 1 - δ ↔ _
  constructor
  · intro h z hz
    linarith [dist_triangle_right (u θ) z b]
  intro h
  by_cases he : b = u θ
  · subst b
    have hm := h (u θ + (δ : ℂ)) (by simp [dist_eq_norm,abs_of_nonneg hδ])
    rw [dist_self]
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hδ] at hm
    linarith
  let a := b - u θ
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let t := δ / ‖a‖
  have ht : 0 ≤ t := div_nonneg hδ ha.le
  have heq : t * ‖a‖ = δ := div_mul_cancel₀ _ ha.ne'
  have hz : dist (b + t • a) b ≤ δ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,heq]
  have hm := h _ hz
  have hs : b + t • a - u θ = (1+t) • a := by rw [add_smul,one_smul]; unfold a; abel
  rw [dist_comm,dist_eq_norm,hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    add_mul,one_mul,heq] at hm
  rw [dist_comm,dist_eq_norm]
  exact lt_sub_iff_add_lt.mpr hm

def arcCosine (d δ : ℝ) := (d ^ 2 + 2 * δ - δ ^ 2) / (2 * d)

theorem inactiveArc_cos {b : ℂ} (hb : b ≠ 0) {δ : ℝ} (hδ : δ < 1) (θ : ℝ) :
    θ ∈ inactiveArc b δ ↔ arcCosine ‖b‖ δ < Real.cos (θ - b.arg) := by
  have hd := norm_pos_iff.mpr hb
  have he : dist (u θ) b ^ 2 = 1 + ‖b‖ ^ 2 - 2 * ‖b‖ * Real.cos (θ - b.arg) := by
    have hu : (u θ).re = Real.cos θ := by simp [u,-Complex.ofReal_cos]
    have hv : (u θ).im = Real.sin θ := by simp [u,-Complex.ofReal_sin]
    have hg : ‖b‖ ^ 2 = b.re * b.re + b.im * b.im := by rw [Complex.sq_norm,Complex.normSq_apply]
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hu,hv,
      Real.cos_sub,Complex.cos_arg hb,Complex.sin_arg]
    have h1 : 2 * ‖b‖ * (Real.cos θ * (b.re / ‖b‖) + Real.sin θ * (b.im / ‖b‖)) =
        2 * (Real.cos θ * b.re + Real.sin θ * b.im) := by field_simp
    rw [h1,hg]
    linarith only [Real.sin_sq_add_cos_sq θ]
  change dist (u θ) b < 1 - δ ↔ _
  rw [← sq_lt_sq₀ dist_nonneg (sub_nonneg.mpr hδ.le),he,arcCosine,div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem inactiveArc_halfwidth {b : ℂ} (hb : b ≠ 0) {δ : ℝ} (hδ : δ < 1)
    (hlo : -1 ≤ arcCosine ‖b‖ δ) (hhi : arcCosine ‖b‖ δ ≤ 1)
    {θ : ℝ} (h : |θ - b.arg| < Real.arccos (arcCosine ‖b‖ δ)) : θ ∈ inactiveArc b δ := by
  rw [inactiveArc_cos hb hδ]
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (Real.arccos_le_pi _) h
  rwa [Real.cos_abs,Real.cos_arccos hlo hhi] at hc

theorem inactiveArc_disjoint (z : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) {g h : lattice} (hne : g ≠ h) :
    Disjoint (inactiveArc (z+g) δ) (inactiveArc (z+h) δ) := by
  apply Set.disjoint_left.mpr
  intro θ h1 h2
  change dist (u θ) (z + g) < 1 - δ at h1
  change dist (u θ) (z + h) < 1 - δ at h2
  have ht := dist_triangle_left (z + g) (z + h) (u θ)
  rw [dist_add_left] at ht
  linarith [lattice_sep hne]

theorem active_bound {v z : ℂ} {δ c : ℝ} (hz : dist v z ≤ δ) (hc : 0 ≤ c)
    (s : Finset lattice) :
    (∫ θ, A c v θ ∂angles) ≤ cap c -
      ∑ g ∈ s, ∫ θ in inactiveArc (z + (g : ℂ)) δ, w c θ ∂angles := by
  let U := ⋃ g ∈ s, inactiveArc (z + (g : ℂ)) δ
  have hδ : 0 ≤ δ := dist_nonneg.trans hz
  have hm : MeasurableSet U := MeasurableSet.biUnion s.countable_toSet
    (fun _ _ => inactiveArc_meas _ _)
  have hu : (∫ θ in U, w c θ ∂angles) =
      ∑ g ∈ s, ∫ θ in inactiveArc (z + (g : ℂ)) δ, w c θ ∂angles := by
    exact integral_biUnion_finset s (s := fun g => inactiveArc (z + (g : ℂ)) δ)
      (fun _ _ => inactiveArc_meas _ _) (fun _ _ _ _ h => inactiveArc_disjoint z hδ h)
      (fun _ _ => (w_int c).integrableOn)
  rw [← hu,cap,← integral_add_compl hm (w_int c),add_sub_cancel_left,← integral_indicator hm.compl]
  apply integral_mono (A_int _ _) ((w_int c).indicator hm.compl)
  intro θ
  have hw : 0 ≤ w c θ := le_min (slice_nn _ _) hc
  by_cases h : θ ∈ U
  · obtain ⟨g,hg⟩ := Set.mem_iUnion.mp h
    obtain ⟨_,hg⟩ := Set.mem_iUnion.mp hg
    have hin := (robust_iff hδ _ _).mp hg (v+g) (by rw [dist_add_right]; exact hz)
    have hna : ¬ active v θ := by
      intro ha
      rw [dist_eq_norm,← sub_sub] at hin
      exact hin.not_ge (ha.trans (d_le _ g))
    rw [A,ite_eq_right hna,Set.indicator_of_notMem (by simpa using h)]
  · rw [Set.indicator_of_mem (Set.mem_compl h),A]
    split <;> simp [hw]

/-! ### Near a lattice point: the stable semicircle -/

theorem q_density (θ : ℝ) : slice D θ = density (base θ) := by
  have he : slice D (phase θ) = slice D θ := q_period.zsmul _ |>.sub_eq θ
  rw [← he,q_sector (phase_mem θ),density,base,one_div,inv_pow,
    ← Real.inv_one_add_tan_sq (sec_pos (phase_mem θ)).ne',inv_inv,add_sub_cancel_left,
    max_eq_left (by positivity)]

theorem project_lattice (θ : ℝ) (g : lattice) (hg : g ≠ 0) : project θ g ≤ base θ := by
  have hp : 0 < base θ := sec_pos (phase_mem θ)
  let r := (base θ)⁻¹
  have hr : 0 ≤ r := (inv_pos.mpr hp).le
  have hV : r • u θ ∈ V := (V_test _ hr).mpr (inv_mul_cancel₀ hp.ne').le
  have hd : ‖r • u θ‖ ≤ ‖r • u θ - g‖ :=
    (show d _ = ‖r • u θ‖ from hV).symm.le.trans (d_le _ g)
  rw [← dist_zero_right,← dist_eq_norm,polar_comparison _ _ _ (fun h => hg (Subtype.ext h)),
    ← project_eq] at hd
  rw [show r = (base θ)⁻¹ by rfl, inv_mul_le_iff₀ hp,mul_one] at hd
  exact hd

theorem near_support {v : ℂ} (hv : v ∉ lattice) (hd : ‖v‖ ≤ 0.00241)
    {θ : ℝ} (hθ : project θ v ≤ 0) : M v θ ≤ base θ + 0.001207 := by
  have hb := base_le θ
  have hp : 0 < base θ := sec_pos (phase_mem θ)
  refine max_le (by linarith) ((m_le hv _ _).mpr fun g => ?_)
  by_cases hg : g = 0
  · subst g; simp only [AddSubgroup.coe_zero,add_zero]; linarith
  have h2 := lattice_norm g hg
  have he : dist (g : ℂ) (v+g) ≤ 0.00241 := by simpa [dist_eq_norm] using hd
  have h1 := (abs_le.mp (inversion_error he (by linarith) θ)).1
  have hs : 2 * (0.00241:ℝ) / (‖(g : ℂ)‖ * (‖(g : ℂ)‖ - 0.00241)) ≤ 0.001207 := by
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith
  linarith only [h1,hs,project_lattice θ g hg]

theorem density_stability {a b : ℝ} (ha : 0.866 ≤ a) (hb : a ≤ b) (he : b ≤ a + 0.001207) :
    density a - 0.00186 ≤ density b := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := ha'.trans_le hb
  have ha1 : 1/a ≤ 1/0.866 := one_div_le_one_div_of_le (by norm_num) ha
  have hb1 : 1/b ≤ 1/0.866 := (one_div_le_one_div_of_le ha' hb).trans ha1
  have hdiff : 1/a - 1/b ≤ 0.001207 / (0.866 * 0.866) := by
    rw [show 1/a - 1/b = (b-a)/(a*b) by field_simp]
    exact div_le_div₀ (by norm_num) (by linarith) (by norm_num)
      (mul_le_mul ha (ha.trans hb) (by norm_num) ha'.le)
  have hsq := mul_le_mul hdiff (add_le_add ha1 hb1)
    (by positivity : 0 ≤ 1/a + 1/b) (by norm_num)
  rw [density,density,sub_le_iff_le_add]
  apply max_le
  · linarith only [hsq,le_max_left (((1/b)^2-1)/2) 0]
  · exact add_nonneg (le_max_right _ _) (by norm_num)

theorem near_loss {v : ℂ} (hv : v ∉ lattice) (hd : ‖v‖ ≤ 0.00241)
    {θ : ℝ} (hθ : project θ v ≤ 0) : slice D θ - 0.00186 ≤ ell v θ := by
  have ha : 0.866 ≤ base θ := by
    have hs : 1.732 ≤ √3 := by
      nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    linarith [base_le θ]
  rw [q_density,ell_formula hv]
  exact density_stability ha (le_max_left _ _) (near_support hv hd hθ)

theorem near_short {v : ℂ} (hv : v ∉ lattice) (hd : ‖v‖ ≤ 0.00241)
    {θ : ℝ} (hθ : project θ v ≤ 0) (c : ℝ) :
    shortfall (w c θ) (ell v θ) (active v θ) ≤ 0.00186 + w c θ - w (c+0.00186) θ := by
  have hl := near_loss hv hd hθ
  simp only [shortfall,w,min_def,max_def]
  split_ifs <;> linarith

/-! At a lattice coincidence the whole-intersection formula is not used. The
actual extensions of the kernels chosen above already satisfy the estimates
assigned to those isolated points by the manuscript. -/

theorem ell_zero (θ : ℝ) : ell 0 θ = slice D θ := by
  have he : half 0 = D := by ext; simp [half,D]
  rw [ell,he]

theorem K_lattice {v : ℂ} (hv : v ∈ lattice) (c : ℝ) : K c v = 0 := by
  have he (θ : ℝ) : ell v θ = slice D θ := by
    simpa only [add_zero,ell_zero] using ell_add 0 ⟨v,hv⟩ θ
  have hs (θ : ℝ) : shortfall (w c θ) (ell v θ) (active v θ) = 0 := by
    have hl : w c θ ≤ ell v θ := by rw [he]; exact min_le_left _ _
    rw [shortfall,max_eq_right (sub_nonpos.mpr hl)]; simp
  simp only [K,hs,integral_zero]

theorem J_zero : J 0 = 2 * √3 - π := by
  have he : half 0 = D := by ext; simp [half,D]
  have h := integral_half 0 0
  rw [sub_zero,he] at h
  exact h.symm.trans (hole_area 0)

theorem F_lattice {v : ℂ} (hv : v ∈ lattice) : F v ≤ -0.010 := by
  have he : F v = F 0 := by simpa only [add_zero] using F_add 0 ⟨v,hv⟩
  have hl : J 0 - 2*π*0.0255 ≤ E 0.0255 0 := by
    have h : (∫ θ, ell 0 θ - 0.0255 ∂angles) ≤ E 0.0255 0 := by
      apply integral_mono ((ell_int 0).sub (integrable_const _)) (excess_int _ _)
      intro θ; simp only [E_integrand]; exact le_max_left _ _
    rw [integral_sub (ell_int 0) (integrable_const _),integral_const,
      measureReal_restrict_apply_univ, Real.volume_real_Ioo,smul_eq_mul,
      show π - -π = 2 * π by ring,max_eq_left (by positivity)] at h
    exact h
  have hj : 0.32 ≤ J 0 := by
    rw [J_zero]
    have hs : 1.732 ≤ √3 := by
      nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    linarith [Real.pi_lt_d20]
  have hc : 0.8 ≤ coeff (2 * J 0) := by
    rw [coeff,charge,le_div_iff₀ (by norm_num)]
    linarith [le_max_left (2 * J 0 - 0.023) 0]
  have he' : 0.15 ≤ E 0.0255 0 := by linarith [Real.pi_lt_d20]
  rw [he,F,K_lattice lattice.zero_mem]
  linarith [mul_le_mul hc he' (by norm_num) (coeff_nonneg _)]

theorem atan_lower {a : ℝ} (ha : 0 ≤ a) :
    a - a^3/3 + a^5/5 - a^7/7 ≤ Real.arctan a := by
  have hi (n : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ n) volume 0 a :=
    (continuous_id.pow _).intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun x : ℝ => 1 / (1 + x ^ 2)) volume 0 a :=
    (continuous_const.div (continuous_const.add (continuous_id.pow _))
      (by intro x; dsimp; positivity)).intervalIntegrable _ _
  have hp := (((intervalIntegrable_const (c := (1 : ℝ))).sub (hi 2)).add (hi 4)).sub (hi 6)
  have hh := intervalIntegral.integral_mono_on ha hp hi' (by
    intro x _
    rw [le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ x^8 by positivity])
  rw [intervalIntegral.integral_sub ((intervalIntegrable_const.sub (hi 2)).add (hi 4)) (hi 6),
    intervalIntegral.integral_add (intervalIntegrable_const.sub (hi 2)) (hi 4),
    intervalIntegral.integral_sub intervalIntegrable_const (hi 2), intervalIntegral.integral_const,
    integral_pow,integral_pow,integral_pow,integral_one_div_one_add_sq] at hh
  norm_num at hh
  linarith only [hh]

theorem cap_large_upper : cap 0.0255 ≤ 0.11462 := by
  refine (cap_mono (c' := 0.225832 ^ 2 / 2) (by norm_num)).trans ?_
  rw [cap_formula (by norm_num) (by norm_num)]
  have h := atan_lower (a := 0.225832) (by norm_num)
  linarith only [h,Real.pi_lt_d20]

theorem near_F_scalar {v : ℂ}
    (hk : K 0.0255 v ≤ 0.00268)
    (hj : (2*√3 - π)/2 - π*0.00186 ≤ J v)
    (he : (2*√3 - π - cap 0.0255)/2 - π*0.00186 ≤ E 0.0255 v) : F v < -0.034 := by
  have hs : 1.732 ≤ √3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hj' : 0.155 ≤ J v := by linarith only [hj,hs,Real.pi_lt_d20]
  have he' : 0.098 ≤ E 0.0255 v := by linarith only [he,hs,Real.pi_lt_d20,cap_large_upper]
  have hc : 0.38 ≤ coeff (2 * J v) := by
    rw [coeff,charge,le_div_iff₀ (by norm_num)]
    linarith [le_max_left (2 * J v - 0.023) 0]
  rw [F]
  linarith only [hk,mul_le_mul hc he' (by norm_num) (coeff_nonneg _)]

end DiskCover.Loss.Geometry
