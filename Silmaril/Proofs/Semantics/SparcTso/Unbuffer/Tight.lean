module

public import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Pairing
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Tight pairings and the uniqueness of `ω`

A pairing is *tight* when a buffer write `b` that precedes the global write of
another buffer write `b'` is comparable with `b'`, and when every buffer write
still pending at the end is comparable with every buffer write. Both hold for
the pairings built from the denotation: a buffer write and its global write lie in
the same `∥` branch, and a `∥` ends with the empty buffer.

On a finite pomset, a tight `ω` is the only `ω`. Another `ω'` differs from it by an
order automorphism `σ` of the buffer writes that sends every `b` to a comparable
`σ(b)`. Iterating `σ` from a `b` with `b < σ(b)` gives `b < σⁿ(b) = b`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Unbuffer

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.Semantics.SparcTso.BufPairing

universe v w

variable {Loc : Type v} {Val : Type w}

/-- `a` and `b` are equal or ordered. -/
def Comparable (P : TPomset Loc Val) (a b : P.E) : Prop := a = b ∨ P.lt a b ∨ P.lt b a

theorem Comparable.of_iso {P Q : TPomset Loc Val} (e : Iso P Q) {a b : P.E}
    (h : Comparable P a b) : Comparable Q (e.toEquiv a) (e.toEquiv b) := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ((e.lt_iff a b).2 h))
  · exact Or.inr (Or.inr ((e.lt_iff b a).2 h))

theorem Comparable.concat_inl {P Q : TPomset Loc Val} {a b : P.E} (h : Comparable P a b) :
    Comparable (Pomset.concat P Q) (.inl a) (.inl b) := by
  rcases h with h | h | h
  exacts [Or.inl (congrArg Sum.inl h), Or.inr (Or.inl h), Or.inr (Or.inr h)]

theorem Comparable.concat_inr {P Q : TPomset Loc Val} {a b : Q.E} (h : Comparable Q a b) :
    Comparable (Pomset.concat P Q) (.inr a) (.inr b) := by
  rcases h with h | h | h
  exacts [Or.inl (congrArg Sum.inr h), Or.inr (Or.inl h), Or.inr (Or.inr h)]

/-- The tightness conditions of a pairing. -/
def Pairing.Tight {P : TPomset Loc Val} {L L' : Buf Loc Val} (h : Pairing P L L') : Prop :=
  (∀ (b b' : BW P) w, h.f (.inr b') = .inl w → P.lt b.1 w.1 → Comparable P b.1 b'.1) ∧
    ∀ (b b' : BW P) j, h.f (.inr b') = .inr j → Comparable P b.1 b'.1

/-- Some tight pairing exists. -/
def TPairing (P : TPomset Loc Val) (L L' : Buf Loc Val) : Prop := ∃ h : Pairing P L L', h.Tight

theorem tight_of_subsingleton {P : TPomset Loc Val} {L L' : Buf Loc Val} (h : Pairing P L L')
    (hs : ∀ b b' : BW P, b = b') : h.Tight :=
  ⟨fun b b' _ _ _ => Or.inl (congrArg Subtype.val (hs b b')),
    fun b b' _ _ => Or.inl (congrArg Subtype.val (hs b b'))⟩

theorem TPairing.single {a : Act Loc Val} (hw : ¬ a.IsWrite) (hb : ¬ a.IsBufWrite)
    (L : Buf Loc Val) : TPairing (Pomset.single a) L L :=
  ⟨Pairing.single hw hb L, tight_of_subsingleton _ fun b => absurd b.2 hb⟩

theorem TPairing.bufWrite (x : Loc) (v : Val) (L : Buf Loc Val) :
    TPairing (Pomset.single (.bufWrite x v)) L (L ++ [(x, v)]) :=
  ⟨Pairing.bufWrite x v L, tight_of_subsingleton _ fun _ _ => Subtype.ext rfl⟩

theorem TPairing.flush (L₁ L₂ : Buf Loc Val) : TPairing (Buf.pomset L₁) (L₁ ++ L₂) L₂ :=
  ⟨Pairing.flush L₁ L₂, tight_of_subsingleton _ fun b => ((isEmpty_bufBW L₁).false b).elim⟩

theorem TPairing.flushAll (L : Buf Loc Val) : TPairing (Buf.pomset L) L [] := by
  have h := TPairing.flush L []
  rwa [List.append_nil] at h

theorem Pairing.Tight.ofIso {P Q : TPomset Loc Val} {L L' : Buf Loc Val} (e : Iso P Q)
    {h : Pairing P L L'} (ht : h.Tight) : (h.ofIso e).Tight := by
  have key : ∀ b' : BW Q, (h.ofIso e).f (.inr b') =
      RelIso.sumLexCongr (evIso e _) (RelIso.refl (idxLt L'.length))
        (h.f (.inr ((evIso e _).symm b'))) := fun _ => rfl
  constructor
  · intro b b' w hw hlt
    rw [key] at hw
    rcases h1 : h.f (.inr ((evIso e _).symm b')) with w₀ | j <;> rw [h1] at hw
    · simp only [sumLexCongr_inl, Sum.inl.injEq] at hw
      subst hw
      have hlt' : P.lt ((evIso e _).symm b).1 w₀.1 := by
        rw [← e.lt_iff]; simpa using hlt
      have := Comparable.of_iso e (ht.1 _ _ _ h1 hlt')
      simpa using this
    · simp at hw
  · intro b b' j hj
    rw [key] at hj
    rcases h1 : h.f (.inr ((evIso e _).symm b')) with w₀ | j₀ <;> rw [h1] at hj
    · simp at hj
    · have := Comparable.of_iso e (ht.2 ((evIso e _).symm b) _ _ h1)
      simpa using this

theorem Pairing.Tight.concat {P Q : TPomset Loc Val} {L M C : Buf Loc Val}
    {hP : Pairing P L M} {hQ : Pairing Q M C} (tP : hP.Tight) (tQ : hQ.Tight) :
    (hP.concat hQ).Tight := by
  constructor
  · rintro ⟨b | b, hb⟩ ⟨b' | b', hb'⟩ w hw hlt
    · simp only [Pairing.concat, RelIso.trans_apply, sumLexCongr_inr, evConcat_inl,
        lexAssoc_symm_inr_inl, sumLexCongr_inl] at hw
      rcases h1 : hP.f (.inr ⟨b', hb'⟩) with w₁ | m <;> rw [h1] at hw
      · simp only [lexAssoc_inl_inl, sumLexCongr_inl, RelIso.refl_apply, lexAssoc_symm_inl,
          evConcat_symm_inl, Sum.inl.injEq] at hw
        subst hw
        exact (tP.1 ⟨b, hb⟩ ⟨b', hb'⟩ w₁ h1 hlt).concat_inl
      · exact (tP.2 ⟨b, hb⟩ ⟨b', hb'⟩ m h1).concat_inl
    · exact Or.inr (Or.inl trivial)
    · simp only [Pairing.concat, RelIso.trans_apply, sumLexCongr_inr, evConcat_inl,
        lexAssoc_symm_inr_inl, sumLexCongr_inl] at hw
      exact Or.inr (Or.inr trivial)
    · simp only [Pairing.concat, RelIso.trans_apply, sumLexCongr_inr, evConcat_inr,
        lexAssoc_symm_inr_inr, RelIso.refl_apply, lexAssoc_inr] at hw
      rcases h2 : hQ.f (.inr ⟨b', hb'⟩) with w₂ | c <;> rw [h2] at hw
      · simp only [lexAssoc_symm_inr_inl, sumLexCongr_inl, evConcat_symm_inr,
          Sum.inl.injEq] at hw
        subst hw
        exact (tQ.1 ⟨b, hb⟩ ⟨b', hb'⟩ w₂ h2 hlt).concat_inr
      · simp at hw
  · rintro ⟨b | b, hb⟩ ⟨b' | b', hb'⟩ j hj
    · simp only [Pairing.concat, RelIso.trans_apply, sumLexCongr_inr, evConcat_inl,
        lexAssoc_symm_inr_inl, sumLexCongr_inl] at hj
      rcases h1 : hP.f (.inr ⟨b', hb'⟩) with w₁ | m <;> rw [h1] at hj
      · simp at hj
      · exact (tP.2 ⟨b, hb⟩ ⟨b', hb'⟩ m h1).concat_inl
    · exact Or.inr (Or.inl trivial)
    · exact Or.inr (Or.inr trivial)
    · simp only [Pairing.concat, RelIso.trans_apply, sumLexCongr_inr, evConcat_inr,
        lexAssoc_symm_inr_inr, RelIso.refl_apply, lexAssoc_inr] at hj
      rcases h2 : hQ.f (.inr ⟨b', hb'⟩) with w₂ | c <;> rw [h2] at hj
      · simp at hj
      · exact (tQ.2 ⟨b, hb⟩ ⟨b', hb'⟩ c h2).concat_inr

theorem TPairing.seq {P Q : TPomset Loc Val} {L M C : Buf Loc Val} (hf : Finite P.E)
    (hP : TPairing P L M) (hQ : TPairing Q M C) : TPairing (Pomset.seq P Q) L C :=
  let ⟨hP, tP⟩ := hP
  let ⟨hQ, tQ⟩ := hQ
  ⟨Pairing.seq hf hP hQ, (tP.concat tQ).ofIso _⟩

theorem Pairing.Tight.closed {P : TPomset Loc Val} {h : Pairing P [] []} (ht : h.Tight)
    (b b' : BW P) (hlt : P.lt b.1 (h.closed b').1) : Comparable P b.1 b'.1 :=
  ht.1 b b' _ (h.f_inr b') hlt

theorem tight_ofClosed {P : TPomset Loc Val} (g : evLt P Act.IsBufWrite ≃r evLt P Act.IsWrite)
    (he : ∀ b, Act.entry (P.label (g b).1) = Act.entry (P.label b.1)) (hc : ∀ b, P.lt b.1 (g b).1)
    (hg : ∀ b b' : BW P, P.lt b.1 (g b').1 → Comparable P b.1 b'.1) :
    (Pairing.ofClosed g he hc).Tight :=
  ⟨fun b b' w hw hlt => by
      change Sum.inl (g b') = Sum.inl w at hw
      cases hw
      exact hg b b' hlt,
    fun _ _ j _ => isEmptyElim j⟩

theorem TPairing.par {P Q : TPomset Loc Val} (hP : TPairing P [] []) (hQ : TPairing Q [] []) :
    TPairing (Pomset.par P Q) [] [] := by
  obtain ⟨hP, tP⟩ := hP
  obtain ⟨hQ, tQ⟩ := hQ
  refine ⟨Pairing.par hP hQ, tight_ofClosed _ _ _ ?_⟩
  rintro ⟨b | b, hb⟩ ⟨b' | b', hb'⟩ hlt
  · have := tP.closed ⟨b, hb⟩ ⟨b', hb'⟩ hlt
    rcases this with h | h | h
    · exact Or.inl (congrArg Sum.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact hlt.elim
  · exact hlt.elim
  · have := tQ.closed ⟨b, hb⟩ ⟨b', hb'⟩ hlt
    rcases this with h | h | h
    · exact Or.inl (congrArg Sum.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-! ## Uniqueness -/

/-- An order automorphism of a finite order that moves every element to a comparable
one is the identity. -/
theorem perm_eq_self {α : Type*} [Finite α] (r : α → α → Prop)
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    (hirr : ∀ a, ¬ r a a) (σ : Equiv.Perm α) (hσ : ∀ a b, r (σ a) (σ b) ↔ r a b)
    (hcmp : ∀ a, σ a = a ∨ r a (σ a) ∨ r (σ a) a) (a : α) : σ a = a := by
  have hpow : ∀ k : ℕ, ∀ x, r x (σ x) → r x ((σ ^ (k + 1)) x) := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
        intro x hx
        have h1 := ih (σ x) ((hσ _ _).2 hx)
        have : (σ ^ (k + 1 + 1)) x = (σ ^ (k + 1)) (σ x) := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        rw [this]
        exact htrans hx h1
  have hpow' : ∀ k : ℕ, ∀ x, r (σ x) x → r ((σ ^ (k + 1)) x) x := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
        intro x hx
        have h1 := ih (σ x) ((hσ _ _).2 hx)
        have : (σ ^ (k + 1 + 1)) x = (σ ^ (k + 1)) (σ x) := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        rw [this]
        exact htrans h1 hx
  have hn := (isOfFinOrder_of_finite σ).orderOf_pos
  obtain ⟨k, hk⟩ : ∃ k, orderOf σ = k + 1 := ⟨orderOf σ - 1, by omega⟩
  have hone : (σ ^ (k + 1)) a = a := by rw [← hk, pow_orderOf_eq_one]; rfl
  rcases hcmp a with h | h | h
  · exact h
  · have h' := hpow k a h
    rw [hone] at h'
    exact absurd h' (hirr a)
  · have h' := hpow' k a h
    rw [hone] at h'
    exact absurd h' (hirr a)

/-- On a finite pomset, the `ω` of a tight closed pairing is the only `ω`. -/
theorem balancing_eq_of_tight {P : TPomset Loc Val} [Finite P.E] {h : Pairing P [] []}
    (ht : h.Tight) (ω : Balancing P) (b : BW P) : ω.toIso.toEquiv b = h.closed b := by
  let g := h.closed
  let σ : Equiv.Perm (BW P) := ω.toIso.toEquiv.trans g.toEquiv.symm
  have hσ : ∀ x, g (σ x) = ω.toIso.toEquiv x := fun x => g.apply_symm_apply _
  have hlt : ∀ a b : BW P, P.lt (σ a).1 (σ b).1 ↔ P.lt a.1 b.1 := by
    intro a b
    have h1 := g.symm.map_rel_iff (a := ω.toIso.toEquiv a) (b := ω.toIso.toEquiv b)
    have h2 := ω.toIso.lt_iff a b
    exact h1.trans h2
  have hcmp : ∀ a : BW P, σ a = a ∨ P.lt a.1 (σ a).1 ∨ P.lt (σ a).1 a.1 := by
    intro a
    have hc := ht.closed a (σ a) (by rw [hσ]; exact ω.lt_apply a)
    rcases hc with hc | hc | hc
    · exact Or.inl (Subtype.ext hc.symm)
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hc)
  have hfin : Finite (BW P) := Finite.of_injective Subtype.val Subtype.val_injective
  have := perm_eq_self (fun a b : BW P => P.lt a.1 b.1) (fun h₁ h₂ => P.lt_trans h₁ h₂)
    (fun a => P.lt_irrefl a.1) σ hlt hcmp b
  rw [← hσ, this]

end Silmaril.Proofs.Semantics.SparcTso.Unbuffer
