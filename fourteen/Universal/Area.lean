module

public import Universal.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Averaging translates of a triangular packing

The lattice with generators `2` and `1 + √3 i` has cell area `2 √3` and minimum
separation `2`. Each target point is hit on a set of translates of area exactly `π`.

For eleven points we use the vertical slices of Aloupis–Hearn–Iwasawa–Uehara
with the corrected threshold of Bundo–Nakai (arXiv:2612.13642, §4.1).
We prove the needed polarization estimate directly: sort the horizontal residues,
then cut at a minimum of a cyclic primitive. The lifted residues majorize the
midpoints in the direction needed for concavity of the chord lengths.
The proof works with open disks throughout; in particular the vertical windows
are open arcs of the additive circle of circumference `2 √3`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Module Real
open scoped ENNReal Pointwise Classical
namespace DiskCover.Area

def generators : Fin 2 → ℂ := ![2, 1 + (√3 : ℝ) * Complex.I]

theorem det_generators : Complex.basisOneI.det generators = 2 * √3 := by
  simp [generators, Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply,
    Complex.coe_basisOneI_repr]

def basis : Basis (Fin 2) ℝ ℂ := by
  refine basisOfLinearIndependentOfCardEqFinrank (b := generators) ?_ (by simp)
  by_contra h
  have e := Complex.basisOneI.det.map_linearDependent generators h
  rw [det_generators] at e
  exact (by positivity : 0 < 2 * √3).ne' e

theorem basis_eq : ⇑basis = generators := by
  rw [basis, coe_basisOfLinearIndependentOfCardEqFinrank]

abbrev lattice : AddSubgroup ℂ := (Submodule.span ℤ (Set.range basis)).toAddSubgroup

instance : Countable lattice := countable_of_Lindelof_of_discrete

def cell : Set ℂ := ZSpan.fundamentalDomain basis

theorem cell_volume : volume cell = ENNReal.ofReal (2 * √3) := by
  have h : volume (ZSpan.fundamentalDomain Complex.basisOneI) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped Complex.basisOneI volume)]
    exact Complex.orthonormalBasisOneI.volume_parallelepiped
  rw [cell, ZSpan.measure_fundamentalDomain basis volume Complex.basisOneI, h, mul_one,
    basis_eq, det_generators, abs_of_pos (by positivity)]

theorem lattice_coords (g : lattice) : ∃ m n : ℤ, (g : ℂ) = m • generators 0 + n • generators 1 := by
  let b := basis.restrictScalars ℤ
  let u : Submodule.span ℤ (Set.range basis) := g
  refine ⟨b.repr u 0, b.repr u 1, ?_⟩
  have h := congrArg (fun z : Submodule.span ℤ (Set.range basis) => (z : ℂ)) (b.sum_repr u)
  simp only [b, Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
    Basis.restrictScalars_apply] at h
  rw [← basis_eq]
  exact h.symm

/-- The squared norm is four times a positive integer. -/
theorem lattice_norm (g : lattice) (hg : g ≠ 0) : 2 ≤ ‖(g : ℂ)‖ := by
  obtain ⟨m, n, h⟩ := lattice_coords g
  have eq : ‖(g : ℂ)‖ ^ 2 = 4 * (↑(m ^ 2 + m * n + n ^ 2) : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, h]
    simp [generators, zsmul_eq_mul]
    have e : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (n : ℝ) ^ 2 * e
  have hpos : 0 < ‖(g : ℂ)‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr (fun he => hg (Subtype.ext he))) _
  have hpos' : 0 < (↑(m ^ 2 + m * n + n ^ 2) : ℝ) := by linarith
  have hi : 0 < m ^ 2 + m * n + n ^ 2 := by exact_mod_cast hpos'
  have hge : 1 ≤ (↑(m ^ 2 + m * n + n ^ 2) : ℝ) := by
    exact_mod_cast (show 1 ≤ m ^ 2 + m * n + n ^ 2 from hi)
  nlinarith [norm_nonneg (g : ℂ)]

theorem lattice_sep {g h : lattice} (hne : g ≠ h) : 2 ≤ dist (g : ℂ) (h : ℂ) := by
  rw [dist_eq_norm]
  exact lattice_norm (g - h) (sub_ne_zero.mpr hne)

/-- Translations `x` for which some center `x - g` is within `r` of `p`. -/
def hit (p : ℂ) (r : ℝ) : Set ℂ := ⋃ g : lattice, ball ((g : ℂ) + p) r

theorem measurableSet_hit (p : ℂ) (r : ℝ) : MeasurableSet (hit p r) :=
  MeasurableSet.iUnion fun _ => measurableSet_ball

theorem hit_volume (p : ℂ) {r : ℝ} (hr : r ≤ 1) :
    volume.restrict cell (hit p r) = ENNReal.ofReal r ^ 2 * NNReal.pi := by
  have hf : IsAddFundamentalDomain lattice cell volume := ZSpan.isAddFundamentalDomain' basis volume
  rw [Measure.restrict_apply (measurableSet_hit p r), hit, Set.iUnion_inter, measure_iUnion]
  · have e := hf.measure_eq_tsum (ball p r)
    rw [Complex.volume_ball] at e
    rw [e]
    apply tsum_congr
    intro g
    change volume (ball ((g : ℂ) + p) r ∩ cell) = volume (((g : ℂ) +ᵥ ball p r) ∩ cell)
    rw [Metric.vadd_ball]
    rfl
  · intro g h hne
    exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (ball_disjoint_ball (by rw [dist_add_right]; linarith [lattice_sep hne]))
  · exact fun _ => measurableSet_ball.inter (ZSpan.fundamentalDomain_measurableSet basis)

theorem mem_hit {p x : ℂ} {r : ℝ} :
    x ∈ hit p r ↔ ∃ g : lattice, dist p (x - g) < r := by
  simp only [hit, Set.mem_iUnion, mem_ball, dist_sub_eq_dist_add_right]
  exact exists_congr fun g => by rw [add_comm, dist_comm]

theorem cell_real : volume.real cell = 2 * √3 := by
  rw [measureReal_def, cell_volume, ENNReal.toReal_ofReal (by positivity)]

theorem hit_real (p : ℂ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (volume.restrict cell).real (hit p r) = r ^ 2 * π := by
  rw [measureReal_def, hit_volume p hr.2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.1, ENNReal.coe_toReal, NNReal.coe_real_pi]

instance finite_cell : IsFiniteMeasure (volume.restrict cell) := by
  rw [isFiniteMeasure_restrict, cell_volume]
  exact ENNReal.ofReal_ne_top

theorem cell_nonzero : volume.restrict cell ≠ 0 := by
  rw [Ne, Measure.restrict_eq_zero, cell_volume]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- Weighted targets may require different clearances, and weights need not be positive. -/
theorem weighted_hit (s : Finset ℂ) (r w : ℂ → ℝ)
    (hr : ∀ p ∈ s, r p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x : ℂ, (∑ p ∈ s, (r p) ^ 2 * π * w p) ≤
      (2 * √3) * (∑ p ∈ s with x ∈ hit p (r p), w p) := by
  let f := fun p : ℂ => (hit p (r p)).indicator (fun _ => w p)
  have hf : ∀ p ∈ s, Integrable (f p) (volume.restrict cell) :=
    fun p _ => (integrable_const _).indicator (measurableSet_hit _ _)
  obtain ⟨x, hx⟩ := exists_average_le cell_nonzero (integrable_finsetSum s hf)
  rw [setAverage_eq, cell_real, smul_eq_mul, inv_mul_le_iff₀ (by positivity),
    integral_finsetSum s hf] at hx
  refine ⟨x, ?_⟩
  have hfi (p : ℂ) (hp : p ∈ s) : (∫ y in cell, f p y) = (r p) ^ 2 * π * w p := by
    dsimp only [f]
    rw [integral_indicator (measurableSet_hit _ _), setIntegral_const, hit_real _ (hr p hp),
      smul_eq_mul]
  rw [Finset.sum_congr rfl hfi] at hx
  simpa only [f, Finset.sum_filter, Set.indicator_apply] using hx

/-- A concrete good translation for ordinary, unweighted coverage. -/
theorem exists_hit (s : Finset ℂ) :
    ∃ x : ℂ, s.card * π ≤ (2 * √3) * (s.filter (fun p => x ∈ hit p 1)).card := by
  obtain ⟨x, hx⟩ := weighted_hit s (fun _ => 1) (fun _ => 1) (by simp)
  exact ⟨x, by simpa using hx⟩

theorem coverable_of_hit {s : Finset ℂ} (x : ℂ) (h : ∀ p ∈ s, x ∈ hit p 1) : Coverable s := by
  have he (p : ℂ) (hp : p ∈ s) := mem_hit.mp (h p hp)
  let g (p : ℂ) : lattice := if hp : p ∈ s then (he p hp).choose else 0
  refine ⟨fun p => x - g p, ?_, ?_⟩
  · intro p hp
    simp only [g, dite_eq_left hp]
    exact (he p hp).choose_spec
  · intro p _ q _
    by_cases e : g p = g q
    · exact Or.inl (by simp only [e])
    · exact Or.inr (by rw [dist_sub_left]; exact lattice_sep e)

theorem exists_subset (s : Finset ℂ) :
    ∃ t ⊆ s, Coverable t ∧ s.card * π ≤ (2 * √3) * t.card := by
  obtain ⟨x, hx⟩ := exists_hit s
  exact ⟨_, Finset.filter_subset _ _, coverable_of_hit x (fun _ hp => (Finset.mem_filter.mp hp).2), hx⟩

theorem density_bound : 90689 * (2 * √3) < 100000 * π := by
  have hs : √3 < 1.732051 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  linarith [Real.pi_gt_d6]

theorem exists_few_misses (s : Finset ℂ) :
    ∃ t ⊆ s, Coverable t ∧ 100000 * (s.card - t.card) ≤ 9311 * s.card := by
  obtain ⟨t, ht, hc, ha⟩ := exists_subset s
  refine ⟨t, ht, hc, ?_⟩
  have h : (90689 : ℝ) * s.card ≤ 100000 * t.card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * √3)
    linarith [mul_le_mul_of_nonneg_right density_bound.le (Nat.cast_nonneg (α := ℝ) s.card)]
  have hj : 90689 * s.card ≤ 100000 * t.card := by exact_mod_cast h
  omega

end DiskCover.Area

namespace DiskCover

/-- Inaba's ten-point result via continuous translation averaging. -/
theorem universal_ten : Universal 10 := by
  intro s hs
  obtain ⟨t, ht, hc, h⟩ := Area.exists_few_misses s
  rwa [Finset.eq_of_subset_of_card_le ht (by omega)] at hc

theorem card_ge_eleven {s : Finset ℂ} (h : ¬Coverable s) : 11 ≤ s.card :=
  Nat.lt_of_not_ge fun hs => h (universal_ten s hs)

end DiskCover

open Finset
namespace DiskCover.Area

section Polarization
variable {n : ℕ}

/-- A cyclic primitive of a zero-sum sequence. -/
theorem cyclic_primitive (d : Fin (n + 1) → ℝ) (hd : ∑ i, d i = 0) :
    ∃ P : Fin (n + 1) → ℝ, ∀ i, P (i + 1) = P i + d i := by
  refine ⟨fun i => ∑ j ∈ Iio i, d j, fun i => ?_⟩
  dsimp only
  rw [sum_Iio_add_eq_sum_Iic]
  by_cases h : i = Fin.last n
  · subst i
    rw [Fin.last_add_one, show Iic (Fin.last n) = univ from Iic_top, hd,
      show Iio (0 : Fin (n + 1)) = ∅ from Iio_bot, sum_empty]
  · rw [Fin.Iio_add_one_eq_Iic (b := i) (by
      have : i.val < n := Fin.lt_last_iff_ne_last.mpr h
      omega)]

theorem cyclic_dot_nonneg {d P w : Fin (n + 1) → ℝ} (hP : ∀ i, P (i + 1) = P i + d i)
    (h0 : P 0 = 0) (hp : ∀ i, 0 ≤ P i) (hw : Antitone w) :
    0 ≤ ∑ i, w i * d i := by
  have e : (∑ i, w (i + 1) * P (i + 1)) = ∑ i, w i * P i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => w i * P i)
  have aux : ∑ i, w (i + 1) * P (i + 1) ≤ ∑ i, w i * P (i + 1) := by
    apply sum_le_sum
    intro i _
    by_cases h : i = Fin.last n
    · simp [h, h0]
    · have hv := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr h)
      exact mul_le_mul_of_nonneg_right (hw (by rw [Fin.le_def, hv]; omega : i ≤ i + 1)) (hp _)
  simp_rw [hP, mul_add, sum_add_distrib] at aux e
  linarith

/-- Midpoints of `n+1` equal subdivisions of `[0,1]`. -/
def midpoint (i : Fin (n + 1)) : ℝ := (i.val + (1/2 : ℝ)) / (n + 1)

theorem midpoint_mem (i : Fin (n + 1)) : midpoint i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hi' : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold midpoint
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- A cut of the circle making each initial segment have at least as large a
sum as the corresponding segment in the midpoint grid, with total sums equal. -/
theorem cyclic_cut (a : Fin (n + 1) → ℝ) (ha : Monotone a)
    (ha' : ∀ i, a i ∈ Set.Ico (0 : ℝ) 1) :
    ∃ (k : Fin (n + 1)) (t : ℝ) (y P : Fin (n + 1) → ℝ),
      Monotone y ∧ (∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i, Int.fract (a (i + k) - t) = y i) ∧ P 0 = 0 ∧ (∀ i, 0 ≤ P i) ∧
      ∀ i, P (i + 1) = P i + (y i - midpoint i) := by
  let v (i : Fin (n + 1)) := a i - midpoint i
  let m : ℝ := (∑ i, v i) / (n + 1)
  let d (i : Fin (n + 1)) := v i - m
  have nn : (0 : ℝ) < n + 1 := by positivity
  have hd : ∑ i, d i = 0 := by
    simp only [d, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      m, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel₀ _ nn.ne', sub_self]
  obtain ⟨Q, hQ⟩ := cyclic_primitive d hd
  obtain ⟨k, -, hk⟩ := exists_min_image univ Q univ_nonempty
  let P (i : Fin (n + 1)) := Q (i + k) - Q k
  let y (i : Fin (n + 1)) := midpoint i + d (i + k)
  let t := m + (k.val : ℝ) / (n + 1)
  have hP : ∀ i, P (i + 1) = P i + (y i - midpoint i) := by
    intro i
    dsimp only [P, y]
    rw [add_right_comm i 1 k, hQ]
    ring
  have hp : ∀ i, 0 ≤ P i := fun i => sub_nonneg.mpr (hk _ (mem_univ _))
  have h0 : P 0 = 0 := by simp [P]
  have hy : ∀ i, y i = a (i + k) - t + (if n + 1 ≤ i.val + k.val then 1 else 0) := by
    intro i
    dsimp only [y, d, v, t, midpoint]
    rw [Fin.val_add_eq_ite]
    split
    · rename_i h
      rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    · rw [Nat.cast_add]
      ring
  have hmono : Monotone y := by
    intro i j hij
    rw [hy, hy]
    have hle : i.val ≤ j.val := hij
    have h1 : (a (i + k)) < 1 := (ha' _).2
    have h2 : 0 ≤ a (j + k) := (ha' _).1
    split_ifs <;> try omega
    · have h := ha (show i + k ≤ j + k by
        rw [Fin.le_def, Fin.val_add_eq_ite, Fin.val_add_eq_ite]; split_ifs; omega)
      linarith
    · linarith
    · have h := ha (show i + k ≤ j + k by
        rw [Fin.le_def, Fin.val_add_eq_ite, Fin.val_add_eq_ite]; split_ifs; omega)
      linarith
  have hmem (i) : y i ∈ Set.Ioo (0 : ℝ) 1 := by
    have hl := hP (Fin.last n)
    rw [Fin.last_add_one] at hl
    have lo : 0 < y 0 := by linarith [hP 0, hp (0 + 1), (midpoint_mem (0 : Fin (n + 1))).1]
    have hi : y (Fin.last n) < 1 := by linarith [hp (Fin.last n), (midpoint_mem (Fin.last n)).2]
    exact ⟨lo.trans_le (hmono (Fin.zero_le _)), (hmono (Fin.le_last _)).trans_lt hi⟩
  refine ⟨k, t, y, P, hmono, hmem, ?_, h0, hp, hP⟩
  intro i
  apply Eq.trans _ (Int.fract_eq_self.mpr ⟨(hmem i).1.le, (hmem i).2⟩)
  rw [hy]
  split
  · simp
  · simp

def chord (x : ℝ) : ℝ := √(1 - x ^ 2)

def width (x : ℝ) : ℝ := chord x + chord (1 - x)

def ratio (x y : ℝ) := (x + y) / (chord x + chord y)

theorem chord_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : chord x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (by nlinarith [hx.1, hx.2])

theorem chord_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < chord x :=
  Real.sqrt_pos_of_pos (by nlinarith [hx.1, hx.2])

theorem chord_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : chord y ≤ chord x :=
  Real.sqrt_le_sqrt (by nlinarith)

theorem ratio_mono {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hxu : x ≤ u) (hyv : y ≤ v) :
    ratio x y ≤ ratio u v := by
  have hpos := add_pos (chord_pos hu) (chord_pos hv)
  have hle := add_le_add (chord_anti hx hxu) (chord_anti hy hyv)
  exact (div_le_div_of_nonneg_left (add_nonneg hx hy) hpos hle).trans
    (div_le_div_of_nonneg_right (add_le_add hxu hyv) hpos.le)

theorem chord_sub {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    chord y - chord x = ratio x y * (x - y) := by
  unfold ratio
  rw [div_mul_eq_mul_div, eq_div_iff (add_pos (chord_pos hx) (chord_pos hy)).ne']
  nlinarith [chord_sq (Set.Ioo_subset_Icc_self hx), chord_sq (Set.Ioo_subset_Icc_self hy)]

theorem reflect_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩

theorem width_majorize {x y P : Fin (n + 1) → ℝ} (hxm : Monotone x) (hym : Monotone y)
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : P 0 = 0) (hp : ∀ i, 0 ≤ P i) (hP : ∀ i, P (i + 1) = P i + (y i - x i)) :
    ∑ i, width (x i) ≤ ∑ i, width (y i) := by
  let w i := ratio (1 - x i) (1 - y i) - ratio (x i) (y i)
  have hw : Antitone w := by
    intro i j hij
    exact sub_le_sub (ratio_mono (reflect_mem (hx j)).1.le (reflect_mem (hy j)).1.le
      (reflect_mem (hx i)) (reflect_mem (hy i)) (sub_le_sub_left (hxm hij) _)
      (sub_le_sub_left (hym hij) _)) (ratio_mono (hx i).1.le (hy i).1.le (hx j) (hy j)
      (hxm hij) (hym hij))
  rw [← sub_nonneg, ← sum_sub_distrib]
  apply (cyclic_dot_nonneg hP h0 hp hw).trans_eq
  apply sum_congr rfl
  intro i _
  dsimp only [w, width]
  linarith [chord_sub (hx i) (hy i), chord_sub (reflect_mem (hx i)) (reflect_mem (hy i))]

theorem polarization (a : Fin (n + 1) → ℝ) :
    ∃ t : ℝ, ∑ i : Fin (n + 1), width (midpoint i) ≤ ∑ i, width (Int.fract (a i - t)) := by
  let f := Int.fract ∘ a
  let b := f ∘ Tuple.sort f
  have hb (i) : b i ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨k, t, y, P, hym, hy, he, h0, hp, hP⟩ := cyclic_cut b (Tuple.monotone_sort f) hb
  have hxm : Monotone (midpoint (n := n)) := by
    intro i j hij
    unfold midpoint
    exact div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hij) _) (by positivity)
  refine ⟨t, (width_majorize hxm hym midpoint_mem hy h0 hp hP).trans_eq ?_⟩
  let e := (Equiv.addRight k).trans (Tuple.sort f)
  rw [← Equiv.sum_comp e (fun i => width (Int.fract (a i - t)))]
  apply sum_congr rfl
  intro i _
  rw [← he]
  change width (Int.fract (Int.fract (a (e i)) - t)) = _
  congr 1
  apply Int.fract_eq_fract.mpr
  exact ⟨-⌊a (e i)⌋, by rw [Int.cast_neg, Int.fract]; ring⟩

end Polarization

/-- The vertical period when the shortest lattice vector is horizontal. -/
def period : ℝ := 2 * √3
local instance period_pos : Fact (0 < period) := ⟨by unfold period; positivity⟩

abbrev Circle := AddCircle period

def window (a r : ℝ) : Set Circle := ball (a : Circle) r

theorem window_measure (a r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) (√3)) :
    volume.real (window a r) = 2 * r := by
  rw [measureReal_def, window, measure_congr AddCircle.closedBall_ae_eq_ball.symm,
    AddCircle.volume_closedBall, min_eq_right (by unfold period; linarith [hr.2]),
    ENNReal.toReal_ofReal (by linarith [hr.1])]

theorem window_disjoint (a r s : ℝ) (hrs : r + s ≤ √3) :
    Disjoint (window a r) (window (a - √3) s) := by
  apply ball_disjoint_ball
  rw [dist_eq_norm, ← AddCircle.coe_sub, sub_sub_cancel,
    show √3 = period / 2 by unfold period; ring, AddCircle.norm_half_period_eq,
    abs_of_pos period_pos.out]
  unfold period
  linarith

theorem chord_bound (x : ℝ) : chord x ∈ Set.Icc (0 : ℝ) (√3) := by
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])⟩

theorem width_bound {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : width x ≤ √3 := by
  apply Real.le_sqrt_of_sq_le
  unfold width
  have hy : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  nlinarith [chord_sq hx, chord_sq hy, sq_nonneg (chord x - chord (1 - x)), sq_nonneg (2*x - 1)]

/-- Two adjacent columns of disks have disjoint windows of vertical translations. -/
def windows (t : ℝ) (p : ℂ) : Set Circle :=
  let a := p.im - (⌊p.re - t⌋ : ℝ) * √3
  let x := Int.fract (p.re - t)
  window a (chord x) ∪ window (a - √3) (chord (1 - x))

theorem windows_measure (t : ℝ) (p : ℂ) :
    volume.real (windows t p) = 2 * width (Int.fract (p.re - t)) := by
  have h := width_bound (x := Int.fract (p.re - t)) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  unfold windows
  dsimp only
  rw [measureReal_union (window_disjoint _ _ _ h) measurableSet_ball,
    window_measure _ _ (chord_bound _), window_measure _ _ (chord_bound _), width, mul_add]

theorem column_mem (j k : ℤ) : (⟨j, (j : ℝ) * √3 - (k : ℝ) * period⟩ : ℂ) ∈ lattice := by
  have h (i : Fin 2) : generators i ∈ lattice := by
    rw [← basis_eq]
    exact Submodule.subset_span (Set.mem_range_self i)
  have e : (⟨j, (j : ℝ) * √3 - (k : ℝ) * period⟩ : ℂ) =
      j • generators 1 - k • (2 • generators 1 - generators 0) := by
    apply Complex.ext <;> norm_num [generators, zsmul_eq_mul, two_smul, period]
    ring
  rw [e]
  exact lattice.sub_mem (lattice.zsmul_mem (h 1) j)
    (lattice.zsmul_mem (lattice.sub_mem (lattice.nsmul_mem (h 1) 2) (h 0)) k)

theorem hit_column {p : ℂ} {t y d : ℝ} {j : ℤ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (he : (p.re - t - j) ^ 2 = d ^ 2)
    (hy : (y : Circle) ∈ window (p.im - j * √3) (chord d)) :
    (⟨t, y⟩ : ℂ) ∈ hit p 1 := by
  rw [window, mem_ball, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at hy
  let k := round (period⁻¹ * (y - (p.im - j * √3)))
  let g : lattice := ⟨_, column_mem j k⟩
  apply mem_hit.mpr
  refine ⟨-g, ?_⟩
  rw [dist_eq_norm, ← abs_of_nonneg (norm_nonneg _), ← sq_lt_one_iff_abs_lt_one,
    Complex.sq_norm, Complex.normSq_apply]
  have hs : (y - (p.im - j * √3) - k * period) ^ 2 < (chord d) ^ 2 := by
    exact sq_lt_sq.mpr (hy.trans_le (le_abs_self _))
  rw [chord_sq hd] at hs
  simp only [g, AddSubgroup.coe_neg, sub_neg_eq_add, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im]
  linarith

theorem hit_windows {p : ℂ} {t y : ℝ} (hy : (y : Circle) ∈ windows t p) :
    (⟨t, y⟩ : ℂ) ∈ hit p 1 := by
  let x := Int.fract (p.re - t)
  let j := ⌊p.re - t⌋
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rcases hy with h | h
  · exact hit_column (j := j) hx rfl h
  · have hd : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    apply hit_column (j := j + 1) hd
    · dsimp only [x, j, Int.fract]; push_cast; ring
    · rw [show p.im - ↑(j + 1) * √3 = p.im - (j : ℝ) * √3 - √3 by push_cast; ring]
      exact h

theorem hit_of_width (s : Finset ℂ) (t : ℝ)
    (h : ((s.card : ℝ) - 1) * √3 < ∑ p ∈ s, width (Int.fract (p.re - t))) :
    ∃ x, ∀ p ∈ s, x ∈ hit p 1 := by
  have hvol : volume.real (Set.univ : Set Circle) = period := by
    rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal period_pos.out.le]
  have hne : (⋃ p ∈ s, (windows t p)ᶜ) ≠ Set.univ := by
    intro he
    have hle := measureReal_biUnion_finset_le (μ := volume) s (fun p => (windows t p)ᶜ)
    have hm (p : ℂ) : MeasurableSet (windows t p) := measurableSet_ball.union measurableSet_ball
    simp only [he, measureReal_compl (hm _), hvol, windows_measure, sum_sub_distrib,
      sum_const, nsmul_eq_mul, ← mul_sum] at hle
    unfold period at hle
    linarith
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  obtain ⟨y⟩ := u
  refine ⟨⟨t,y⟩, fun p hp => hit_windows ?_⟩
  exact of_not_not fun hnp => hu (Set.mem_biUnion hp hnp)

theorem coverable_of_width (s : Finset ℂ) (t : ℝ)
    (h : ((s.card : ℝ) - 1) * √3 < ∑ p ∈ s, width (Int.fract (p.re - t))) : Coverable s := by
  obtain ⟨x, hx⟩ := hit_of_width s t h
  exact coverable_of_hit x hx

private def chordFloor : Fin 11 → ℝ :=
  ![0.9989, 0.9906, 0.9738, 0.9480, 0.9124, 0.8660, 0.8067, 0.7315, 0.6347, 0.5041, 0.2980]

private theorem chordFloor_le (i : Fin 11) : chordFloor i ≤ chord (midpoint i) := by
  apply Real.le_sqrt_of_sq_le
  fin_cases i <;> norm_num [midpoint, chordFloor]

private theorem chordFloor_sum : ∑ i, chordFloor i = 8.6647 := by
  norm_num [chordFloor, Fin.sum_univ_succ]

theorem eleven_width : 10 * √3 < ∑ i : Fin 11, width (midpoint i) := by
  have h : (∑ i : Fin 11, chord (1 - midpoint i)) = ∑ i : Fin 11, chord (midpoint i) := by
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    change chord (1 - midpoint i) = chord (midpoint i.rev)
    congr 1
    rw [midpoint, midpoint, Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [width, sum_add_distrib, h]
  have ht := sum_le_sum (s := univ) (fun i _ => chordFloor_le i)
  rw [chordFloor_sum] at ht
  have hs : √3 < 1.7321 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  linarith

theorem hit_eleven (s : Finset ℂ) (hs : s.card = 11) : ∃ x, ∀ p ∈ s, x ∈ hit p 1 := by
  let e := (Finset.equivFinOfCardEq hs).symm
  obtain ⟨t, ht⟩ := polarization (fun i : Fin 11 => (e i).val.re)
  apply hit_of_width s t
  rw [hs, ← Finset.sum_coe_sort, ← Equiv.sum_comp e]
  norm_num
  exact eleven_width.trans_le ht

theorem coverable_eleven (s : Finset ℂ) (hs : s.card = 11) : Coverable s := by
  obtain ⟨x, hx⟩ := hit_eleven s hs
  exact coverable_of_hit x hx

end DiskCover.Area

namespace DiskCover

theorem universal_eleven : Universal 11 := by
  intro s hs
  rcases hs.eq_or_lt with h | h
  · exact Area.coverable_eleven s h
  · exact universal_ten s (by omega)

end DiskCover

/-! ## Lattice axes -/

namespace DiskCover.Area

def turn : ℂ := ⟨1 / 2, √3 / 2⟩

theorem turn_sq : turn * turn = turn - 1 := by
  apply Complex.ext <;> simp only [turn, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

def Axis (u : ℂ) : Prop := ‖u‖ = 1 ∧ 2*u ∈ lattice ∧ 2*u*turn ∈ lattice

theorem axis_one : Axis 1 := by
  have h (i : Fin 2) : generators i ∈ lattice := by
    rw [← basis_eq]
    exact Submodule.subset_span (Set.mem_range_self i)
  refine ⟨norm_one, ?_, ?_⟩
  · rw [mul_one]; exact h 0
  · rw [show 2 * 1 * turn = generators 1 by
      apply Complex.ext <;> norm_num [turn, generators]; ring]
    exact h 1

theorem Axis.turn {u : ℂ} (h : Axis u) : Axis (u * Area.turn) := by
  have ht : ‖Area.turn‖ = 1 := by
    have he : ‖Area.turn‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Area.turn]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg Area.turn]
  refine ⟨by rw [norm_mul, h.1, ht, one_mul], ?_, ?_⟩
  · rw [← mul_assoc]; exact h.2.2
  · rw [← mul_assoc, mul_assoc (2*u), turn_sq, mul_sub, mul_one]
    exact lattice.sub_mem h.2.2 h.2.1
end DiskCover.Area
