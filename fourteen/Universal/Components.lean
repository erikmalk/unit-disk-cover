module
public import Universal.Basic

/-!
# Localization of counterexamples

Disks assigned across a cut of width ≥ 4 cannot interfere, so every proper
nonempty subset of an inclusion-minimal obstruction has a short edge to its
complement. Concentric radial cuts then force every target to see sufficiently
many near neighbors. This gives a small sum of distances and the diameter
bound used by the 14-point reduction.
-/
@[expose] public section
noncomputable section
open scoped Classical
namespace DiskCover

variable {s t : Finset ℂ} {n : ℕ} {x y : ℂ}

/-- A point gap of 4 already gives a strict gap of 2 between assigned centers. -/
theorem centers_apart {a b : ℂ} (h : 4 ≤ dist x y)
    (hx : dist x a < 1) (hy : dist y b < 1) : 2 < dist a b := by
  linarith only [h, hx, hy, dist_triangle4_right x y a b]

/-- Glue two covers along a cut with separated assigned centers. -/
theorem Fits.glue {f g : ℂ → ℂ} (hs : Fits s f) (ht : Fits t g)
    (cross : ∀ p ∈ s, ∀ q ∈ t, 2 ≤ dist (f p) (g q)) : Coverable (s ∪ t) := by
  obtain ⟨hf, hfs⟩ := hs
  obtain ⟨hg, hgs⟩ := ht
  have mem (p : ℂ) (hp : p ∈ s ∪ t) (hps : p ∉ s) : p ∈ t :=
    (Finset.mem_union.mp hp).resolve_left hps
  refine ⟨fun p => if p ∈ s then f p else g p, ?_, ?_⟩
  · intro p hp
    dsimp only
    split
    · exact hf _ ‹_›
    · exact hg _ (mem p hp ‹_›)
  · intro p hp q hq
    by_cases hps : p ∈ s <;> by_cases hqs : q ∈ s <;> simp only [hps, hqs, ite_true, ite_false]
    · exact hfs p hps q hqs
    · exact Or.inr (cross p hps q (mem q hq hqs))
    · exact Or.inr ((dist_comm (f q) (g p)) ▸ cross q hqs p (mem p hp hps))
    · exact hgs p (mem p hp hps) q (mem q hq hqs)

/-- Combine two arbitrary covers when the input sets are sufficiently far apart. -/
theorem Coverable.union_of_far (hs : Coverable s) (ht : Coverable t)
    (h : ∀ p ∈ s, ∀ q ∈ t, 4 ≤ dist p q) : Coverable (s ∪ t) := by
  obtain ⟨_, hf⟩ := hs
  obtain ⟨_, hg⟩ := ht
  exact hf.glue hg fun p hp q hq =>
    (centers_apart (h p hp q hq) (hf.1 _ hp) (hg.1 _ hq)).le

/-- A bad set contains an inclusion-minimal bad subset. -/
theorem exists_minimalBad_subset (h : ¬ Coverable s) : ∃ t ⊆ s, MinimalBad t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hall : ∀ t : Finset ℂ, t ⊂ s → Coverable t
    · exact ⟨s, Finset.Subset.refl _, h, hall⟩
    · obtain ⟨t, ht, hbad⟩ := not_forall₂.mp hall
      obtain ⟨u, hu, hmin⟩ := ih t ht hbad
      exact ⟨u, Finset.Subset.trans hu (Finset.ssubset_def.mp ht).1, hmin⟩

theorem MinimalBad.close_pair (hs : MinimalBad s) :
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ dist p q < 2 := by
  by_contra! h
  exact hs.1 (separated h)

theorem MinimalBad.nonempty (hs : MinimalBad s) : s.Nonempty := by
  obtain ⟨p, hp, -⟩ := hs.close_pair
  exact ⟨p, hp⟩

/-- Every proper nonempty subset has a short edge to its complement. -/
theorem MinimalBad.cut (hs : MinimalBad s) (ht : t ⊂ s) (hne : t.Nonempty) :
    ∃ p ∈ t, ∃ q ∈ s \ t, dist p q < 4 := by
  have hsub := (Finset.ssubset_def.mp ht).1
  obtain ⟨p, hp⟩ := hne
  have hrest : s \ t ⊂ s := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
    ⟨p, hsub hp, Finset.notMem_sdiff_of_mem_right hp⟩
  by_contra! h
  exact hs.1 (Finset.union_sdiff_of_subset hsub ▸
    (hs.2 t ht).union_of_far (hs.2 _ hrest) h)

/-! ## Radial cuts

An empty annulus of width 4 splits the set. More strongly, an annulus of
width `4 + 2 k` with only `k` points inside permits removing a subannulus
and covering those points by **concentric levels**: choose centers on their
own rays, at radii `a+3, a+5, …` two units apart. We prove this without a
general-position hypothesis by choosing a minimal violating interval.
-/

namespace Shell

def band (s : Finset ℂ) (z : ℂ) (a b : ℝ) : Finset ℂ :=
  s.filter fun p => a < dist p z ∧ dist p z < b

variable {a b : ℝ} {z p q : ℂ}

@[simp] theorem mem_band : p ∈ band s z a b ↔ p ∈ s ∧ a < dist p z ∧ dist p z < b :=
  Finset.mem_filter

private theorem on_ray (z p : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ c : ℂ, dist c z = r ∧ dist p c = |dist p z - r| := by
  by_cases hp : p = z
  · subst p
    refine ⟨z + (r : ℂ), ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr]
    · rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg hr, dist_self,
        zero_sub, abs_neg, abs_of_nonneg hr]
  let t := r / dist p z
  have hpos := dist_pos.mpr hp
  have ht : 0 ≤ t := div_nonneg hr hpos.le
  have he : t * dist p z = r := div_mul_cancel₀ _ hpos.ne'
  refine ⟨z + t • (p - z), ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm, he]
  · rw [dist_eq_norm, ← sub_sub, show p - z - t • (p - z) = (1 - t) • (p - z) by
          rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
        ← abs_of_pos hpos, ← abs_mul, sub_mul, one_mul, he, abs_of_pos hpos]

private theorem lower_ssub (hp : p ∈ band s z a b) :
    band s z a (dist p z) ⊂ band s z a b := by
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨p, hp, by simp⟩
  intro q hq
  obtain ⟨hq, hq₁, hq₂⟩ := mem_band.mp hq
  exact mem_band.mpr ⟨hq, hq₁, hq₂.trans (mem_band.mp hp).2.2⟩

private theorem upper_ssub (hp : p ∈ band s z a b) :
    band s z (dist p z) b ⊂ band s z a b := by
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨p, hp, by simp⟩
  intro q hq
  obtain ⟨hq, hq₁, hq₂⟩ := mem_band.mp hq
  exact mem_band.mpr ⟨hq, (mem_band.mp hp).2.1.trans hq₁, hq₂⟩

/-- Count all strictly smaller and larger radii, excluding the entire tied level. -/
private theorem count (hp : p ∈ band s z a b) :
    (band s z a (dist p z)).card + (band s z (dist p z) b).card + 1 ≤ (band s z a b).card ∧
    (∀ q ∈ band s z a b, q ≠ p → dist q z = dist p z →
      (band s z a (dist p z)).card + (band s z (dist p z) b).card + 1 < (band s z a b).card) := by
  let l := band s z a (dist p z)
  let r := band s z (dist p z) b
  have hd : Disjoint l r := Finset.disjoint_left.mpr fun _ hl hr =>
    (mem_band.mp hl).2.2.asymm (mem_band.mp hr).2.1
  have hi : insert p (l ∪ r) ⊆ band s z a b := Finset.insert_subset hp
    (Finset.union_subset (Finset.ssubset_def.mp (lower_ssub hp)).1
      (Finset.ssubset_def.mp (upper_ssub hp)).1)
  have he : (insert p (l ∪ r)).card = l.card + r.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [l, r]), Finset.card_union_of_disjoint hd]
  change l.card + r.card + 1 ≤ _ ∧ ∀ q ∈ _, q ≠ p → dist q z = dist p z → l.card + r.card + 1 < _
  rw [← he]
  refine ⟨Finset.card_le_card hi, fun q hq hne heq => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset hi).mpr ⟨q, hq, ?_⟩)⟩
  simp [l, r, heq, hne]

private theorem empty_cut (hs : MinimalBad s) (hlo : ∃ x ∈ s, dist x z ≤ a)
    (hhi : ∃ y ∈ s, b ≤ dist y z) (hab : a + 4 ≤ b) : (band s z a b).Nonempty := by
  obtain ⟨p, hp, hpa⟩ := hlo
  obtain ⟨q, hq, hqb⟩ := hhi
  let u := s.filter fun x => dist x z < b
  have hsub : u ⊂ s := Finset.filter_ssubset.mpr ⟨q, hq, hqb.not_gt⟩
  have hne : u.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, by linarith only [hpa, hab]⟩⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hs.cut hsub hne
  obtain ⟨hxs, hxb⟩ := Finset.mem_filter.mp hx
  obtain ⟨hys, hyu⟩ := Finset.mem_sdiff.mp hy
  have hby : b ≤ dist y z := le_of_not_gt fun h => hyu (Finset.mem_filter.mpr ⟨hys, h⟩)
  exact ⟨x, mem_band.mpr ⟨hxs, by linarith only [hab, hxy, hby, dist_triangle_left y z x], hxb⟩⟩

private theorem rank_lt (hp : p ∈ band s z a b) (_hq : q ∈ band s z a b)
    (hlt : dist p z < dist q z) :
    (band s z a (dist p z)).card < (band s z a (dist q z)).card := by
  obtain ⟨hps, hpa, -⟩ := mem_band.mp hp
  exact Finset.card_lt_card (lower_ssub (mem_band.mpr ⟨hps, hpa, hlt⟩))

/-- At least one point per two units of annular width, with a four-unit
boundary allowance. The inequality is strict even for tied input radii. -/
theorem density (hs : MinimalBad s) (z : ℂ) {a b : ℝ}
    (hlo : ∃ x ∈ s, dist x z ≤ a) (hhi : ∃ y ∈ s, b ≤ dist y z) :
    b - a < 2 * (band s z a b).card + 4 := by
  suffices ∀ t : Finset ℂ, ∀ a b : ℝ, t = band s z a b →
      (∃ x ∈ s, dist x z ≤ a) → (∃ y ∈ s, b ≤ dist y z) →
      b - a < 2 * (t.card : ℝ) + 4 from this _ a b rfl hlo hhi
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rintro a b rfl hlo hhi
    by_contra! hwide
    have hne := empty_cut hs hlo hhi (by
      linarith only [hwide, Nat.cast_nonneg (α := ℝ) (band s z a b).card])
    let l (p : ℂ) := (band s z a (dist p z)).card
    let r (p : ℂ) := (band s z (dist p z) b).card
    let rad (p : ℂ) : ℝ := a + 3 + 2 * l p
    have levels (p : ℂ) (hp : p ∈ band s z a b) :
        |dist p z - rad p| < 1 ∧ l p + r p + 1 = (band s z a b).card := by
      have hps := (mem_band.mp hp).1
      have hl : dist p z - a < 2 * (l p : ℝ) + 4 :=
        ih _ (lower_ssub hp) a _ rfl hlo ⟨p, hps, le_rfl⟩
      have hr : b - dist p z < 2 * (r p : ℝ) + 4 :=
        ih _ (upper_ssub hp) _ b rfl ⟨p, hps, le_rfl⟩ hhi
      have hc : l p + r p + 1 ≤ (band s z a b).card := (count hp).1
      have he : l p + r p + 1 = (band s z a b).card := by
        apply le_antisymm hc
        by_contra! h
        have h' : (l p : ℝ) + r p + 1 + 1 ≤ (band s z a b).card := by
          exact_mod_cast Nat.succ_le_of_lt h
        linarith only [hl, hr, h', hwide]
      refine ⟨?_, he⟩
      have he' : (l p : ℝ) + r p + 1 = (band s z a b).card := by exact_mod_cast he
      rw [abs_lt]
      unfold rad
      constructor <;> linarith only [hl, hr, he', hwide]
    obtain ⟨x, -, hxa⟩ := hlo
    have ha : 0 ≤ a := dist_nonneg.trans hxa
    have hrad (p : ℂ) : a + 3 ≤ rad p := by
      unfold rad
      linarith only [Nat.cast_nonneg (α := ℝ) (l p)]
    choose c hc using fun p => on_ray z p (rad p) (by linarith only [hrad p, ha])
    have sep (p : ℂ) (hp : p ∈ band s z a b) (q : ℂ) (hq : q ∈ band s z a b)
        (hlt : dist p z < dist q z) : 2 ≤ dist (c p) (c q) := by
      have h : (l p : ℝ) + 1 ≤ l q := by exact_mod_cast Nat.succ_le_of_lt (rank_lt hp hq hlt)
      have hd := dist_triangle_left (c q) z (c p)
      rw [(hc p).1, (hc q).1] at hd
      unfold rad at hd
      linarith only [hd, h]
    have fits : Fits (band s z a b) c := by
      refine ⟨fun p hp => (hc p).2.trans_lt (levels p hp).1, ?_⟩
      intro p hp q hq
      rcases lt_trichotomy (dist p z) (dist q z) with h | h | h
      · exact Or.inr (sep p hp q hq h)
      · have eq : q = p := by
          by_contra hne
          exact ((levels p hp).2.not_lt ((count hp).2 _ hq hne h.symm))
        exact Or.inl (congrArg c eq.symm)
      · exact Or.inr (by rw [dist_comm]; exact sep q hq p hp h)
    have hsub : band s z a b ⊆ s := Finset.filter_subset _ _
    obtain ⟨g, hg⟩ := hs.2 _ (Finset.sdiff_ssubset hsub hne)
    apply hs.1
    rw [← Finset.union_sdiff_of_subset hsub]
    refine fits.glue hg fun p hp q hq => ?_
    have hd : 3 ≤ dist (c p) q := by
      obtain ⟨hqs, hqo⟩ := Finset.mem_sdiff.mp hq
      rcases le_or_gt (dist q z) a with hqa | hqa
      · linarith only [dist_triangle (c p) q z, (hc p).1, hqa, hrad p]
      · have hqb : b ≤ dist q z := le_of_not_gt fun h => hqo (mem_band.mpr ⟨hqs, hqa, h⟩)
        have he : (l p : ℝ) + r p + 1 = (band s z a b).card := by exact_mod_cast (levels p hp).2
        have hd := dist_triangle_left q z (c p)
        rw [(hc p).1] at hd
        unfold rad at hd
        linarith only [hd, he, hwide, hqb, Nat.cast_nonneg (α := ℝ) (r p)]
    linarith only [hd, dist_triangle_right (c p) q (g q), hg.1 q hq]

/-- A ball containing `k` points and excluding at least one cannot extend
more than `2k` beyond the nearest point or radius 1, whichever is larger.
The 1 is needed to ensure all prescribed radii are nonnegative. -/
theorem inner_density (hs : MinimalBad s) (z : ℂ) {b : ℝ}
    (hp : p ∈ s) (hhi : ∃ y ∈ s, b ≤ dist y z) :
    b - max 1 (dist p z) ≤ 2 * ((s.filter fun x => dist x z < b).card : ℝ) := by
  let ball (d : ℝ) := s.filter fun x => dist x z < d
  suffices ∀ t : Finset ℂ, ∀ d : ℝ, t = ball d →
      (∃ y ∈ s, d ≤ dist y z) → d - max 1 (dist p z) ≤ 2 * (t.card : ℝ) from
    this _ b rfl hhi
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rintro d rfl hhi
    by_contra! hwide
    have hpd : dist p z < d := by
      linarith only [hwide, Nat.cast_nonneg (α := ℝ) (ball d).card, le_max_right 1 (dist p z)]
    have hne : (ball d).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hpd⟩⟩
    let l (x : ℂ) := (ball (dist x z)).card
    let r (x : ℂ) := (band s z (dist x z) d).card
    let base (x : ℂ) := d - 3 - 2 * (r x : ℝ)
    have hband (e : ℝ) : ball e = band s z (-1) e := by
      ext x
      have h : -1 < dist x z := by linarith only [dist_nonneg (x := x) (y := z)]
      simp [ball, h]
    have levels (x : ℂ) (hx : x ∈ ball d) :
        -1 < dist x z - base x ∧ dist x z - base x < 1 ∧
        l x + r x + 1 = (ball d).card := by
      have hxs := (Finset.mem_filter.mp hx).1
      have hm := (hband d) ▸ hx
      have hsub : ball (dist x z) ⊂ ball d := by
        rw [hband, hband]; exact lower_ssub hm
      have hl : dist x z - max 1 (dist p z) ≤ 2 * (l x : ℝ) :=
        ih _ hsub _ rfl ⟨x, hxs, le_rfl⟩
      have hr : d - dist x z < 2 * (r x : ℝ) + 4 :=
        density hs z ⟨x, hxs, le_rfl⟩ hhi
      have hc : l x + r x + 1 ≤ (ball d).card := by
        unfold l r
        rw [hband, hband]; exact (count hm).1
      have he : l x + r x + 1 = (ball d).card := by
        apply le_antisymm hc
        by_contra! h
        have h' : (l x : ℝ) + r x + 1 + 1 ≤ (ball d).card := by
          exact_mod_cast Nat.succ_le_of_lt h
        linarith only [hl, hr, h', hwide]
      have he' : (l x : ℝ) + r x + 1 = (ball d).card := by exact_mod_cast he
      unfold base
      exact ⟨by linarith only [hr], by linarith only [hl, he', hwide], he⟩
    have hpos (x : ℂ) (hx : x ∈ ball d) : 0 ≤ base x := by
      have he : (l x : ℝ) + r x + 1 = (ball d).card := by exact_mod_cast (levels x hx).2.2
      unfold base
      linarith only [hwide, he, Nat.cast_nonneg (α := ℝ) (l x), le_max_left 1 (dist p z)]
    let rad (x : ℂ) := max 0 (base x)
    choose c hc using fun x => on_ray z x (rad x) (le_max_left _ _)
    have hrad (x : ℂ) (hx : x ∈ ball d) : dist (c x) z = base x :=
      (hc x).1.trans (max_eq_right (hpos x hx))
    have sep (x : ℂ) (hx : x ∈ ball d) (y : ℂ) (hy : y ∈ ball d)
        (hlt : dist x z < dist y z) : 2 ≤ dist (c x) (c y) := by
      have hys := Finset.mem_filter.mp hy
      have hsub := upper_ssub (mem_band.mpr ⟨hys.1, hlt, hys.2⟩)
      have h : (r y : ℝ) + 1 ≤ r x := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.card_lt_card hsub)
      have hd := dist_triangle_left (c y) z (c x)
      rw [hrad x hx, hrad y hy] at hd
      unfold base at hd
      linarith only [hd, h]
    have fits : Fits (ball d) c := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [(hc x).2, show rad x = base x from max_eq_right (hpos x hx), abs_lt]
        exact ⟨(levels x hx).1, (levels x hx).2.1⟩
      intro x hx y hy
      rcases lt_trichotomy (dist x z) (dist y z) with h | h | h
      · exact Or.inr (sep x hx y hy h)
      · have eq : y = x := by
          by_contra hne
          have he := (levels x hx).2.2
          unfold l r at he
          rw [hband, hband] at he
          rw [hband] at hx hy
          exact he.not_lt ((count hx).2 _ hy hne h.symm)
        exact Or.inl (congrArg c eq.symm)
      · exact Or.inr (by rw [dist_comm]; exact sep y hy x hx h)
    have hsub : ball d ⊆ s := Finset.filter_subset _ _
    obtain ⟨g, hg⟩ := hs.2 _ (Finset.sdiff_ssubset hsub hne)
    apply hs.1
    rw [← Finset.union_sdiff_of_subset hsub]
    refine fits.glue hg fun x hx y hy => ?_
    have hyd : d ≤ dist y z := le_of_not_gt fun h =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, h⟩)
    have hd := dist_triangle_left y z (c x)
    rw [hrad x hx] at hd
    unfold base at hd
    linarith only [hd, hyd, Nat.cast_nonneg (α := ℝ) (r x),
      dist_triangle_right (c x) y (g y), hg.1 y hy]

/-- For the outside of a circle there is no obstruction at the origin: a cap
containing `k` points cannot reach more than `2k` beyond the circle. -/
theorem outer_density (hs : MinimalBad s) (z : ℂ) {a : ℝ}
    (hp : p ∈ s) (hlo : ∃ y ∈ s, dist y z ≤ a) :
    dist p z - a ≤ 2 * ((s.filter fun x => a < dist x z).card : ℝ) := by
  let cap (d : ℝ) := s.filter fun x => d < dist x z
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun x => dist x z) hs.nonempty
  have hband (e : ℝ) : cap e = band s z e (dist m z + 1) := by
    ext x
    simp only [cap, Finset.mem_filter, mem_band]
    exact ⟨fun h => ⟨h.1, h.2, by linarith only [hmax x h.1]⟩, fun h => ⟨h.1, h.2.1⟩⟩
  suffices ∀ t : Finset ℂ, ∀ d : ℝ, t = cap d →
      (∃ y ∈ s, dist y z ≤ d) → dist p z - d ≤ 2 * (t.card : ℝ) from
    this _ a rfl hlo
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rintro d rfl hlo
    by_contra! hwide
    have hpd : d < dist p z := by
      linarith only [hwide, Nat.cast_nonneg (α := ℝ) (cap d).card]
    have hne : (cap d).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hpd⟩⟩
    let l (x : ℂ) := (band s z d (dist x z)).card
    let r (x : ℂ) := (cap (dist x z)).card
    let rad (x : ℂ) := d + 3 + 2 * (l x : ℝ)
    have levels (x : ℂ) (hx : x ∈ cap d) :
        |dist x z - rad x| < 1 ∧ l x + r x + 1 = (cap d).card := by
      have hxs := (Finset.mem_filter.mp hx).1
      have hm' := (hband d) ▸ hx
      have hsub : cap (dist x z) ⊂ cap d := by
        rw [hband, hband]; exact upper_ssub hm'
      have hr : dist p z - dist x z ≤ 2 * (r x : ℝ) :=
        ih _ hsub _ rfl ⟨x, hxs, le_rfl⟩
      have hl : dist x z - d < 2 * (l x : ℝ) + 4 :=
        density hs z hlo ⟨x, hxs, le_rfl⟩
      have hc : l x + r x + 1 ≤ (cap d).card := by
        unfold l r
        rw [hband, hband]; exact (count hm').1
      have he : l x + r x + 1 = (cap d).card := by
        apply le_antisymm hc
        by_contra! h
        have h' : (l x : ℝ) + r x + 1 + 1 ≤ (cap d).card := by
          exact_mod_cast Nat.succ_le_of_lt h
        linarith only [hl, hr, h', hwide]
      have he' : (l x : ℝ) + r x + 1 = (cap d).card := by exact_mod_cast he
      refine ⟨?_, he⟩
      rw [abs_lt]
      unfold rad
      constructor <;> linarith only [hl, hr, he', hwide]
    obtain ⟨w, -, hwd⟩ := hlo
    have hd : 0 ≤ d := dist_nonneg.trans hwd
    have hrad (x : ℂ) : d + 3 ≤ rad x := by
      unfold rad
      linarith only [Nat.cast_nonneg (α := ℝ) (l x)]
    choose c hc using fun x => on_ray z x (rad x) (by linarith only [hrad x, hd])
    have sep (x : ℂ) (hx : x ∈ cap d) (y : ℂ) (hy : y ∈ cap d)
        (hlt : dist x z < dist y z) : 2 ≤ dist (c x) (c y) := by
      rw [hband] at hx hy
      have h : (l x : ℝ) + 1 ≤ l y := by exact_mod_cast Nat.succ_le_of_lt (rank_lt hx hy hlt)
      have he := dist_triangle_left (c y) z (c x)
      rw [(hc x).1, (hc y).1] at he
      unfold rad at he
      linarith only [he, h]
    have fits : Fits (cap d) c := by
      refine ⟨fun x hx => (hc x).2.trans_lt (levels x hx).1, ?_⟩
      intro x hx y hy
      rcases lt_trichotomy (dist x z) (dist y z) with h | h | h
      · exact Or.inr (sep x hx y hy h)
      · have eq : y = x := by
          by_contra hne
          have he := (levels x hx).2
          unfold l r at he
          rw [hband, hband] at he
          rw [hband] at hx hy
          exact he.not_lt ((count hx).2 _ hy hne h.symm)
        exact Or.inl (congrArg c eq.symm)
      · exact Or.inr (by rw [dist_comm]; exact sep y hy x hx h)
    have hsub : cap d ⊆ s := Finset.filter_subset _ _
    obtain ⟨g, hg⟩ := hs.2 _ (Finset.sdiff_ssubset hsub hne)
    apply hs.1
    rw [← Finset.union_sdiff_of_subset hsub]
    refine fits.glue hg fun x hx y hy => ?_
    have hyd : dist y z ≤ d := le_of_not_gt fun h =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, h⟩)
    linarith only [hyd, hrad x, (hc x).1, dist_triangle (c x) y z,
      dist_triangle_right (c x) y (g y), hg.1 y hy]

/-- A large radial spread would let us put the *entire* set on concentric
levels two apart. In particular, a unit displacement of the reference point
away from the centroid is allowed, which is useful for moment bounds. -/
theorem spread (hs : MinimalBad s) (z : ℂ) (hp : p ∈ s) (hq : q ∈ s) :
    dist q z - max 1 (dist p z) ≤ 2 * (s.card : ℝ) - 4 := by
  by_contra! hwide
  let a := max 1 (dist p z)
  let l (x : ℂ) := (s.filter fun y => dist y z < dist x z).card
  let r (x : ℂ) := (s.filter fun y => dist x z < dist y z).card
  let rad (x : ℂ) := (dist q z + a) / 2 - (s.card : ℝ) + 1 + 2 * (l x : ℝ)
  have hband (x : ℂ) : s.filter (fun y => dist y z < dist x z) = band s z (-1) (dist x z) := by
    ext y
    have h : -1 < dist y z := by linarith only [dist_nonneg (x := y) (y := z)]
    simp [h]
  have hrad (x : ℂ) : 0 ≤ rad x := by
    unfold rad a
    linarith only [hwide, le_max_left 1 (dist p z), Nat.cast_nonneg (α := ℝ) (l x)]
  choose c hc using fun x => on_ray z x (rad x) (hrad x)
  have hcount (x : ℂ) (hx : x ∈ s) : l x + r x + 1 ≤ s.card := by
    let L := s.filter fun y => dist y z < dist x z
    let R := s.filter fun y => dist x z < dist y z
    have hd : Disjoint L R := Finset.disjoint_left.mpr fun _ hl hr =>
      (Finset.mem_filter.mp hl).2.asymm (Finset.mem_filter.mp hr).2
    have hi : insert x (L ∪ R) ⊆ s := Finset.insert_subset hx
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have he := Finset.card_le_card hi
    rw [Finset.card_insert_of_notMem (by simp [L, R]), Finset.card_union_of_disjoint hd] at he
    exact he
  have hit (x : ℂ) (hx : x ∈ s) : dist x (c x) < 1 := by
    have hl : dist x z - a ≤ 2 * (l x : ℝ) := inner_density hs z hp ⟨x, hx, le_rfl⟩
    have hr : dist q z - dist x z ≤ 2 * (r x : ℝ) := outer_density hs z hq ⟨x, hx, le_rfl⟩
    have he : (l x : ℝ) + r x + 1 ≤ s.card := by exact_mod_cast hcount x hx
    rw [(hc x).2, abs_lt]
    unfold rad a
    unfold a at hl
    constructor <;> linarith only [hl, hr, he, hwide]
  have sep (x : ℂ) (hx : x ∈ s) (y : ℂ) (hlt : dist x z < dist y z) :
      2 ≤ dist (c x) (c y) := by
    have h : l x < l y := by
      unfold l
      rw [hband, hband]
      have hn : -1 < dist x z := by linarith only [dist_nonneg (x := x) (y := z)]
      exact Finset.card_lt_card (lower_ssub (mem_band.mpr ⟨hx, hn, hlt⟩))
    have h' : (l x : ℝ) + 1 ≤ l y := by exact_mod_cast Nat.succ_le_of_lt h
    have hd := dist_triangle_left (c y) z (c x)
    rw [(hc x).1, (hc y).1] at hd
    unfold rad at hd
    linarith only [hd, h']
  apply hs.1
  refine ⟨c, hit, ?_⟩
  intro x hx y hy
  rcases lt_trichotomy (dist x z) (dist y z) with h | h | h
  · exact Or.inr (sep x hx y h)
  · have eq : x = y := by
      by_contra hne
      let L := s.filter fun w => dist w z < dist x z
      let R := s.filter fun w => dist x z < dist w z
      have hd : Disjoint L R := Finset.disjoint_left.mpr fun _ hl hr =>
        (Finset.mem_filter.mp hl).2.asymm (Finset.mem_filter.mp hr).2
      have hi : insert x (L ∪ R) ⊆ s := Finset.insert_subset hx
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hi).mpr
        ⟨y, hy, by simp [L, R, h, Ne.symm hne]⟩)
      rw [Finset.card_insert_of_notMem (by simp [L, R]), Finset.card_union_of_disjoint hd] at hlt
      have he : (l x : ℝ) + r x + 1 + 1 ≤ s.card := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have hl : dist x z - max 1 (dist p z) ≤ 2 * (l x : ℝ) := inner_density hs z hp ⟨x, hx, le_rfl⟩
      have hr : dist q z - dist x z ≤ 2 * (r x : ℝ) := outer_density hs z hq ⟨x, hx, le_rfl⟩
      linarith only [hl, hr, he, hwide]
    exact Or.inl (congrArg c eq)
  · exact Or.inr (by rw [dist_comm]; exact sep y hy x h)

end Shell

/-- The ranks count ordered pairs of unequal values in one direction only.
Summing the two orientations is enough; no tie-breaking convention is needed. -/
private theorem sum_ranks (s : Finset ℂ) (f : ℂ → ℝ) :
    2 * (∑ p ∈ s, ((s.filter fun q => f q < f p).card : ℝ)) ≤
      (s.card : ℝ) * (s.card - 1 : ℝ) := by
  let a := fun p q : ℂ => if f q < f p then (1 : ℝ) else 0
  have h (p : ℂ) (hp : p ∈ s) :
      (∑ q ∈ s, (a p q + a q p)) ≤ (s.card : ℝ) - 1 := by
    have hle : (∑ q ∈ s, (a p q + a q p)) ≤ ∑ q ∈ s, (1 - if p = q then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases he : p = q
      · simp [he, a]
      rcases lt_trichotomy (f q) (f p) with h | h | h
      · simp [a, h, h.not_gt, he]
      · simp [a, h, he]
      · simp [a, h, h.not_gt, he]
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq, ite_eq_left hp] using hle
  have he : (∑ p ∈ s, ∑ q ∈ s, a q p) = ∑ p ∈ s, ∑ q ∈ s, a p q := Finset.sum_comm
  have hsum := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib, he, Finset.sum_const, nsmul_eq_mul, ← two_mul] at hsum
  simpa only [a, Finset.sum_boole] using hsum

/-- First moments on **all** nonempty subsets. In the sorted list of distances,
this bounds every tail by the corresponding tail of `1, 3, ..., 2n-3, 2n-3`.
We only charge omitted points once per rank and leave out one farthest point
to exploit the stronger global spread bound, even if that distance is tied. -/
theorem MinimalBad.sum_dist_subset (hs : MinimalBad s) (hx : x ∈ s) {z : ℂ}
    (hxz : dist x z ≤ 1) (ht : t ⊆ s) (hne : t.Nonempty) :
    (∑ y ∈ t, dist y z) ≤ (t.card : ℝ) * (2 * s.card - t.card : ℝ) - 2 := by
  obtain ⟨m, hm, hmax⟩ := t.exists_max_image (fun y => dist y z) hne
  let u := t.erase m
  have hle (y : ℂ) (hy : y ∈ u) : dist y z ≤
      2 * ((u.filter fun q => dist q z < dist y z).card : ℝ) +
        (2 * ((s.card : ℝ) - t.card) + 1) := by
    have hyt := Finset.mem_of_mem_erase hy
    have h := Shell.inner_density hs z hx (b := dist y z) ⟨y, ht hyt, le_rfl⟩
    rw [max_eq_left hxz] at h
    let f := fun q : ℂ => dist q z < dist y z
    have hsub : s.filter f ⊆ u.filter f ∪ (s \ t) := by
      intro q hq
      obtain ⟨hqs, hqf⟩ := Finset.mem_filter.mp hq
      by_cases hqt : q ∈ t
      · have hqm : q ≠ m := by
          rintro rfl
          exact (hmax y hyt).not_gt hqf
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqm, hqt⟩, hqf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hqs, hqt⟩)
    have hc : ((s.filter f).card : ℝ) ≤ (u.filter f).card + ((s.card : ℝ) - t.card) := by
      rw [← Nat.cast_sub (Finset.card_le_card ht), ← Finset.card_sdiff_of_subset ht]
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    unfold f at hc
    linarith only [h, hc]
  have h := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  have hsum : (∑ y ∈ u, dist y z) ≤ (u.card : ℝ) ^ 2 +
      u.card * (2 * ((s.card : ℝ) - t.card)) := by
    linarith only [h, sum_ranks u (fun y => dist y z)]
  have hc : (u.card : ℝ) = t.card - 1 := by
    rw [show u = t.erase m from rfl, Finset.card_erase_of_mem hm,
      Nat.cast_sub (Finset.card_pos.mpr hne), Nat.cast_one]
  rw [hc] at hsum
  have hw := Shell.spread hs z hx (ht hm)
  rw [max_eq_left hxz] at hw
  rw [← Finset.sum_erase_add _ _ hm]
  change (∑ y ∈ u, dist y z) + dist m z ≤ _
  linarith only [hsum, hw]

/-- Move one unit from `x` away from `y`, including when `x = y`. -/
private theorem extend_one (x y : ℂ) : ∃ w : ℂ, dist x w = 1 ∧ dist y w = dist x y + 1 := by
  by_cases heq : x = y
  · subst y
    exact ⟨x + 1, by simp [dist_self_add_right], by simp [dist_self_add_right]⟩
  have hd := dist_pos.mpr heq
  let r := (dist x y)⁻¹
  have hr : 0 < r := inv_pos.mpr hd
  have hmul : r * dist x y = 1 := inv_mul_cancel₀ hd.ne'
  refine ⟨x + r • (x - y), ?_, ?_⟩
  · rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm, hmul]
  · rw [dist_comm, dist_eq_norm, add_sub_right_comm,
      show x - y + r • (x - y) = (1 + r) • (x - y) by rw [add_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (by linarith only [hr]), ← dist_eq_norm,
      add_mul, one_mul, hmul]

/-- Move the radial reference point one unit beyond the target, away from
the mean of `t`. For each `k`, all means of `k`-element subsets must lie
in the intersection of the radius `2n-k-1-2/k` disks about **all** targets. -/
theorem MinimalBad.radial_subset_mean (hs : MinimalBad s) {p : ℂ} (hp : p ∈ s)
    (ht : t ⊆ s) (hne : t.Nonempty) :
    (t.card : ℝ) * dist p ((t.card : ℝ)⁻¹ • ∑ q ∈ t, q) ≤
      (t.card : ℝ) * (2 * s.card - t.card - 1 : ℝ) - 2 := by
  have hn : 0 < (t.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  let z := (t.card : ℝ)⁻¹ • ∑ p ∈ t, p
  obtain ⟨w, hw, hzw⟩ := extend_one p z
  have he : (t.card : ℝ) • (z - w) = ∑ q ∈ t, (q - w) := by
    rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_const]
    unfold z
    rw [smul_inv_smul₀ hn.ne', Nat.cast_smul_eq_nsmul]
  have h : (t.card : ℝ) * dist z w ≤ (t.card : ℝ) * (2 * s.card - t.card : ℝ) - 2 := by
    rw [dist_eq_norm]
    conv_lhs => rw [← Real.norm_of_nonneg hn.le, ← norm_smul, he]
    exact (norm_sum_le _ _).trans (by
      simpa only [dist_eq_norm] using hs.sum_dist_subset hp hw.le ht hne)
  rw [hzw] at h
  change (t.card : ℝ) * dist p z ≤ _
  linarith only [h]

theorem MinimalBad.radial_diameter (hs : MinimalBad s) (hx : x ∈ s) (hy : y ∈ s) :
    dist x y ≤ 2 * (s.card : ℝ) - 4 := by
  have h := hs.radial_subset_mean hx (Finset.singleton_subset_iff.mpr hy)
    (Finset.singleton_nonempty y)
  simp only [Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one,
    one_smul, one_mul] at h
  linarith only [h]

private theorem unit_dist {u : ℂ} (hu : ‖u‖ = 1) (x y : ℂ) : dist (u*x) (u*y) = dist x y := by
  rw [dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul, dist_eq_norm]

theorem Coverable.of_unit_mul {u : ℂ} (hu : ‖u‖ = 1) (h : Coverable (s.image (u * ·))) :
    Coverable s := by
  obtain ⟨f, hf, hsep⟩ := h
  have h0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have mem (p : ℂ) (hp : p ∈ s) := Finset.mem_image_of_mem (u * ·) hp
  refine ⟨fun p => f (u*p) / u, ?_, ?_⟩
  · intro p hp
    dsimp only
    rw [← unit_dist hu, mul_div_cancel₀ _ h0]
    exact hf _ (mem p hp)
  · intro p hp q hq
    rcases hsep _ (mem p hp) _ (mem q hq) with h | h
    · exact Or.inl (congrArg (· / u) h)
    right
    dsimp only
    rw [← unit_dist hu, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
    exact h

end DiskCover
