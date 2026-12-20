module
public import Universal.Area
public import Universal.Components
public import Universal.Loss
import Mathlib.Tactic.NormNum

/-! The diameter reduction used by the 14-point argument. No external numerical
estimate is assumed in a theorem claiming an unconditional cover. -/
@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace DiskCover

/-- This implication concerns arbitrary disk centers, not a single lattice pose
on the entire unbounded configuration. It cuts off the pair calculation at 24. -/
theorem universal14_iff_diameter : Universal 14 ↔
    ∀ s : Finset ℂ, s.card = 14 → (∀ p ∈ s, ∀ q ∈ s, dist p q ≤ 24) → Coverable s := by
  constructor
  · exact fun h s hs _ => h s hs.le
  intro h s hs
  by_contra bad
  obtain ⟨t, ht, hm⟩ := exists_minimalBad_subset bad
  have hcard := (card_le_card ht).trans hs
  -- Pad a smaller minimal obstruction within its diameter bound, using points
  -- near a fixed member. For fewer than 14 points the bound leaves slack 2.
  have dia (p : ℂ) (hp : p ∈ t) (q : ℂ) (hq : q ∈ t) := hm.radial_diameter hp hq
  apply hm.1
  rcases hcard.eq_or_lt with he|hlt
  · apply h t he
    intro p hp q hq
    have hd := dia p hp q hq
    rw [he] at hd
    norm_num at hd
    exact hd
  obtain ⟨a, ha⟩ := hm.nonempty
  have grow (m : ℕ) (le : t.card ≤ m) : ∃ u : Finset ℂ, t ⊆ u ∧ u.card = m ∧
      ∀ p ∈ u, p ∈ t ∨ dist p a < 1 := by
    induction m, le using Nat.le_induction with
    | base => exact ⟨t, Subset.refl _, rfl, fun _ hp => Or.inl hp⟩
    | succ m _ ih =>
      obtain ⟨u, hu, hc, hnear⟩ := ih
      have hi : (Metric.ball a 1).Infinite := infinite_of_mem_nhds a (Metric.ball_mem_nhds a one_pos)
      obtain ⟨p, hp, hpu⟩ := hi.exists_notMem_finset u
      refine ⟨insert p u, hu.trans (subset_insert _ _), by rw [card_insert_of_notMem hpu,hc], ?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact Or.inr (Metric.mem_ball.mp hp)
      · exact hnear q hq
  obtain ⟨u, hu, hc, hnear⟩ := grow 14 hcard
  have hn : (t.card : ℝ) ≤ 13 := by exact_mod_cast (show t.card ≤ 13 by omega)
  have near (p : ℂ) (hp : p ∈ u) : ∃ q ∈ t, dist p q < 1 := by
    rcases hnear _ hp with ht'|ha'
    · exact ⟨p, ht', by simp⟩
    · exact ⟨a, ha, ha'⟩
  refine (h u hc ?_).mono hu
  intro p hp q hq
  obtain ⟨x, hx, hpx⟩ := near p hp
  obtain ⟨y, hy, hqy⟩ := near q hq
  linarith only [hn, dia x hx y hy, hpx, hqy, dist_triangle4_right p q x y]

end DiskCover
