module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-! A center can serve any number of points. Distinct centers may be tangent.
The complex norm is the ordinary Euclidean norm, not a product sup norm. -/
@[expose] public section
noncomputable section
open scoped Classical
namespace DiskCover

/-- Explicit finite assignments, represented by a total function whose values off `s` do not matter. -/
def Fits (s : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  (∀ p ∈ s, dist p (f p) < 1) ∧
  ∀ p ∈ s, ∀ q ∈ s, f p = f q ∨ 2 ≤ dist (f p) (f q)

def Coverable (s : Finset ℂ) : Prop := ∃ f : ℂ → ℂ, Fits s f

def Universal (n : ℕ) : Prop := ∀ s : Finset ℂ, s.card ≤ n → Coverable s

def MinimalBad (s : Finset ℂ) : Prop :=
  ¬ Coverable s ∧ ∀ t : Finset ℂ, t ⊂ s → Coverable t

theorem coverable_iff (s : Finset ℂ) : Coverable s ↔
    ∃ c : Finset ℂ, c.card ≤ s.card ∧
      (∀ a ∈ c, ∀ b ∈ c, a ≠ b → 2 ≤ dist a b) ∧
      ∀ p ∈ s, ∃ a ∈ c, dist p a < 1 := by
  constructor
  · rintro ⟨f, hf, hs⟩
    refine ⟨s.image f, Finset.card_image_le, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact (hs p hp q hq).resolve_left hab
    · exact fun p hp => ⟨f p, Finset.mem_image_of_mem f hp, hf p hp⟩
  · rintro ⟨c, -, hsep, h⟩
    let f : ℂ → ℂ := fun p => if hp : p ∈ s then (h p hp).choose else 0
    have hf (p : ℂ) (hp : p ∈ s) : f p ∈ c ∧ dist p (f p) < 1 := by
      simp only [f, dite_eq_left hp]
      exact (h p hp).choose_spec
    exact ⟨f, fun p hp => (hf p hp).2, fun p hp q hq =>
      or_iff_not_imp_left.mpr (hsep _ (hf p hp).1 _ (hf q hq).1)⟩

theorem Coverable.mono {s t : Finset ℂ} (h : Coverable s) (ht : t ⊆ s) : Coverable t := by
  obtain ⟨f, hf, hs⟩ := h
  exact ⟨f, fun p hp => hf p (ht hp), fun p hp q hq => hs p (ht hp) q (ht hq)⟩

theorem Universal.mono {m n : ℕ} (h : Universal n) (hm : m ≤ n) : Universal m :=
  fun s hs => h s (hs.trans hm)

theorem one_disk {s : Finset ℂ} (z : ℂ) (h : ∀ p ∈ s, dist p z < 1) : Coverable s :=
  ⟨fun _ => z, h, fun _ _ _ _ => Or.inl rfl⟩

theorem separated {s : Finset ℂ} (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 2 ≤ dist p q) :
    Coverable s := by
  refine ⟨id, by simp, ?_⟩
  exact fun p hp q hq => or_iff_not_imp_left.mpr (h p hp q hq)

end DiskCover
