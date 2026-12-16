module

public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Replay
public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Syntax

/-! # Replaying one return under opposite ownership splits -/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

attribute [local instance] pieces

abbrev good : Fills := regFill (region true true)

theorem has_good : Has good := (valid true true).has

variable {X : Type} [Nominal ℤ X] {Q : Finset ℤ → Set (X × Piece)}
  {Sp : Finset ℤ → Set Piece} {D : Finset ℤ}
  {Φ : Fills → threads.Tr X} {r : Fills}

abbrev Safe {X : Type} [Nominal ℤ X] := Pool.Holed (X := X) I.Mt threads.sem contract

private theorem other_ne : other ≠ on := by
  intro e
  exact Finset.singleton_ne_empty _ (Obs.obs.inj e).2

/-- A witness chosen just from the exit and the whole state would have
to satisfy both contracts at the next call. -/
theorem no_common_token (γ : I.env args) :
    ¬ ∃ o, piece red ∈ contract.pre .unit (γ, o) ∧ piece blue ∈ contract.pre .unit (γ, o) := by
  have ne : piece red ≠ piece blue := fun e => by cases congrArg (fun v : Piece => v.1.1) e
  rintro ⟨o, a | a, b | b⟩
  · exact ne (Prod.mk.inj b).1.symm
  · exact other_ne ((Prod.mk.inj b).2.symm.trans (Prod.mk.inj a).2)
  · exact ne (Prod.mk.inj a).1
  · exact ne (Prod.mk.inj a).1

open Classical in
/-- Use the original hole quantifier. Intermediate fillings may consult
the obligation even when the two fillings being compared cannot. -/
private def mix (r : Fills) : Fills :=
  fun i z => if z.2 = on then good i z else r i z

private theorem has_mix (hr : Has r) : Has (mix r) := by
  constructor
  · intro i π hπ z
    have e : (π • z).2 = z.2 := rfl
    unfold mix
    rw [e]
    split
    · exact has_good.1 i π hπ z
    · exact hr.1 i π hπ z
  · intro i z D p hs hz hp hm
    unfold mix
    split
    · exact has_good.2 i z D p hs hz hp hm
    · exact hr.2 i z D p hs hz hp hm

/-- Two derivations need not have the same structure. Replay the same
whole-state path through each, using a valid mixed filling in between. -/
theorem independent {p q : Piece} {w : World} {n t x}
    (hp : Safe Φ Q Sp D p) (hq : Safe Φ Q Sp D q)
    (jp : Join p.1 blue w) (jq : Join q.1 red w)
    (h : Trace n (D, w) (Φ good) t x) (hr : Has r) :
    Trace n (D, w) (Φ r) t x := by
  have hm : Trace n (D, w) (Φ (mix r)) t x := by
    refine replay has_good ?_ hp jp h
    rintro i ⟨γ, o⟩ v (e | e) ⟨u, j⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    · simp only [mix, ↓reduceIte]
    · exact (Obs.not_join_obs j.2).elim
  refine replay (has_mix hr) ?_ hq jq hm
  rintro i ⟨γ, o⟩ v (e | e) ⟨u, j⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  · exact (Obs.not_join_obs j.1).elim
  · simp only [mix, other_ne, ↓reduceIte]

/-- At most one query constrains a returning path. In the constrained
case its endpoint admits a second split with red kept outside. -/
@[expose] def Control {X : Type} (P : Fills → Prop) (Q : Finset ℤ → Set (X × Piece)) (t : Snap) (x : X) :
    Prop :=
  (∀ r, Has r → P r) ∨
    (∃ γ, ∀ r, Has r → good .unit (γ, on) = r .unit (γ, on) → P r) ∧
      ∃ q : Piece, Join q.1 red t.2 ∧ (x, q) ∈ Q t.1

omit [Nominal ℤ X] in
theorem Control.map {Y : Type} {P P' : Fills → Prop}
    {Q' : Finset ℤ → Set (Y × Piece)} {t x y}
    (h : Control P Q t x) (f : ∀ r, Has r → P r → P' r)
    (g : ∀ q, (x, q) ∈ Q t.1 → (y, q) ∈ Q' t.1) : Control P' Q' t y := by
  rcases h with h | ⟨⟨γ, h⟩, q, j, m⟩
  · exact .inl fun r hr => f r hr (h r hr)
  · exact .inr ⟨⟨γ, fun r hr e => f r hr (h r hr e)⟩, q, j, g q m⟩

/-- Compose two finite paths. Either the first places no restriction,
or the suffix is safe with both splits and hence independent. -/
theorem compose {Y : Type} {H : Finset ℤ → Set (Y × Piece)} {P P' : Fills → Prop}
    {u t : Snap} {x y n} {p : Piece}
    (h : Control P H u y) (j : Join p.1 blue u.2) (m : (y, p) ∈ H u.1)
    (safe : ∀ q, (y, q) ∈ H u.1 → Safe Φ Q Sp u.1 q)
    (k : Trace n u (Φ good) t x)
    (hk : Control (fun r => Trace n u (Φ r) t x) Q t x)
    (f : ∀ r, P r → Trace n u (Φ r) t x → P' r) : Control P' Q t x := by
  rcases h with h | ⟨⟨γ, h⟩, q, jq, mq⟩
  · exact hk.map (fun r hr => f r (h r hr)) (fun _ e => e)
  · obtain ⟨_, _, v, hv, mv⟩ := post k jq ((safe q mq).safe has_good (Finset.empty_subset _))
    exact .inr ⟨⟨γ, fun r hr e => f r (h r hr e)
      (independent (safe p m) (safe q mq) j jq k hr)⟩, (v, q.2), hv, mv⟩

end SSA.ContextsComparison.Opaque.Proofs
