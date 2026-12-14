module

public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Finite branching lemmas for the support moment count. -/

namespace AnalyticKP

variable {α : Type*}

/-- Prescribing the images of K inside S leaves at most (|S| - |K|)! permutations
supported in S. The codomain of the injection is permutations of S \ K,
not arbitrary maps S \ K → S. -/
theorem card_pinned_factorial_le
    (S K : Finset α) (T : Finset (Equiv.Perm α)) (value : α → α)
    (hKS : K ⊆ S)
    (hfix : ∀ f ∈ T, ∀ x ∉ S, f x = x)
    (hpin : ∀ f ∈ T, ∀ x ∈ K, f x = value x) :
    T.card ≤ (S.card - K.card).factorial := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨g, hg⟩ := hT
    let E := S \ K
    let rel (f : ↥T) : Equiv.Perm α := f.val.trans g.symm
    have rel_fix (f : ↥T) (x : α) (hx : x ∉ E) : rel f x = x := by
      have hfg : f.val x = g x := by
        by_cases hxS : x ∈ S
        · have hxK : x ∈ K := by
            by_contra not_in
            exact hx (Finset.mem_sdiff.mpr ⟨hxS, not_in⟩)
          exact (hpin f.val f.property x hxK).trans (hpin g hg x hxK).symm
        · exact (hfix f.val f.property x hxS).trans (hfix g hg x hxS).symm
      change g.symm (f.val x) = x
      rw [hfg, g.symm_apply_apply]
    have rel_maps (f : ↥T) (x : α) (hx : x ∈ E) : rel f x ∈ E := by
      by_contra not_in
      have heq : rel f x = x := (rel f).injective (rel_fix f (rel f x) not_in)
      exact not_in (heq.symm ▸ hx)
    let enc (f : ↥T) : Equiv.Perm ↥E :=
      Equiv.Perm.subtypePermOfFintype (rel f) (rel_maps f)
    have enc_inj : Function.Injective enc := by
      intro f q hh
      apply Subtype.ext
      apply Equiv.ext
      intro x
      apply g.symm.injective
      change rel f x = rel q x
      by_cases hx : x ∈ E
      · have hhx := congrArg (fun v : Equiv.Perm ↥E => (v ⟨x, hx⟩).val) hh
        exact hhx
      · exact (rel_fix f x hx).trans (rel_fix q x hx).symm
    calc
      T.card = Fintype.card ↥T := (Fintype.card_coe T).symm
      _ ≤ Fintype.card (Equiv.Perm ↥E) := Fintype.card_le_of_injective enc enc_inj
      _ = (S.card - K.card).factorial := by
        rw [Fintype.card_perm, Fintype.card_coe]
        exact congrArg Nat.factorial (Finset.card_sdiff_of_subset hKS)
  · have hEq : T = ∅ := by
      by_contra hne
      exact hT (Finset.nonempty_iff_ne_empty.mpr hne)
    simp [hEq]

/-- At one step of an identity-product word, all letters in L are seeing their final
active step. Continuations for different moves may differ. Once the prefix is fixed,
the images of pre(L) are forced, and the factorial bound applies. -/
theorem last_touch_branch_factorial_le
    (S L : Finset α) (T : Finset (Equiv.Perm α)) (pre : Equiv.Perm α)
    (hLS : L ⊆ S)
    (hfix : ∀ f ∈ T, ∀ x ∉ S, f x = x)
    (hpost : ∀ f ∈ T, ∃ post : Equiv.Perm α,
      (∀ x ∈ L, post x = x) ∧ (∀ x ∈ L, post (f (pre x)) = x)) :
    T.card ≤ (S.card - L.card).factorial := by
  classical
  have forced (f : Equiv.Perm α) (hf : f ∈ T) (x : α) (hx : x ∈ L) :
      f (pre x) = x := by
    obtain ⟨post, h₁, h₂⟩ := hpost f hf
    exact post.injective ((h₂ x hx).trans (h₁ x hx).symm)
  by_cases hT : T.Nonempty
  · obtain ⟨g, hg⟩ := hT
    let pins : Finset α := L.image pre
    have pins_sub : pins ⊆ S := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      by_contra not_in
      have h := forced g hg x hx
      rw [hfix g hg (pre x) not_in] at h
      apply not_in
      rw [h]
      exact hLS hx
    have pins_card : pins.card = L.card :=
      Finset.card_image_of_injective L pre.injective
    have agrees (f : Equiv.Perm α) (hf : f ∈ T) (y : α) (hy : y ∈ pins) :
        f y = pre.symm y := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simpa only [pre.symm_apply_apply] using forced f hf x hx
    simpa only [pins_card] using
      card_pinned_factorial_le S pins T pre.symm pins_sub hfix agrees
  · have hEq : T = ∅ := by
      by_contra hne
      exact hT (Finset.nonempty_iff_ne_empty.mpr hne)
    simp [hEq]

/-- Prefix tree counting step. Iteration on truncated prefix sets multiplies the
one-step bounds, without choosing a globally consistent continuation. -/
theorem card_le_mul_of_fibres {β γ : Type*} [DecidableEq γ]
    (T : Finset β) (parent : β → γ) (N : ℕ)
    (h : ∀ q ∈ T.image parent, (T.filter (fun p => parent p = q)).card ≤ N) :
    T.card ≤ (T.image parent).card * N := by
  classical
  calc
    T.card = ∑ q ∈ T.image parent, (T.filter (fun p => parent p = q)).card :=
      Finset.card_eq_sum_card_image parent T
    _ ≤ ∑ _q ∈ T.image parent, N := Finset.sum_le_sum (fun q hq => h q hq)
    _ = _ := by simp [Nat.mul_comm]

end AnalyticKP

#print axioms AnalyticKP.card_pinned_factorial_le
#print axioms AnalyticKP.last_touch_branch_factorial_le
#print axioms AnalyticKP.card_le_mul_of_fibres
