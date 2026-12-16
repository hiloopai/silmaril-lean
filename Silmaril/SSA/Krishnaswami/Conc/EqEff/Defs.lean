module

public import Silmaril.SSA.Krishnaswami.Conc.EqSem.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffValid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqEff.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What `eq-effect` asks of an equality of thread trees (notes/concurrent/theorems.md (T4))

The rule `eq-effect` gives a term the effect of a term that it is equal to.  Its soundness asks
one more property of the equality of thread trees at a part of `Conc/EqSem.lean`.

* `EqSem.KeepsEffAt E Es π`: (T4) (b) at one predicate.  If two trees are equal at a part and the
  second is `π`-safe there, for a postcondition that is within that of the equality, so is the
  first; the predicate as `Es` reads it.
* `EqSem.KeepsEff E Es`: (T4) (b): it at each of the three predicates (`EqSem.keepsEff_iff`).
* `EffAt.of_eq_at`, `CEffReg.of_eq_at`: (T4) (c) from (b) at the predicates that the effect has.
* `EffAt.of_eq`, `CEffReg.of_eq`, `CEffLab.of_eq`: (T4) (c).  So the first of two equal terms has
  the effect clause of the second.

The relation in which two trees are equal when both are safe (`EqSem.ofSafe`) does not have the
property.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- (T4) (b) at the predicate `π`: equal trees have the same predicate of effects.  If `c` and
`c'` are equal at the part `p`, for the postcondition `Q₀` with the names of the part known, and
`c'` is `π`-safe with `p` for a postcondition `Q₁` within `Q₀`, with the names of the part known,
then so is `c`.  The names known support the two trees and the part. -/
def EqSem.KeepsEffAt (E : EqSem T) (Es : EffSem I) (π : Pred) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {Q₀ Q₁ : Set (X × Part 𝔸 W T.Fml)} {D : Finset 𝔸}
    {c c' : T.Tr X} {p : Part 𝔸 W T.Fml}, Q₁ ⊆ Q₀ → Supports (↑D : Set 𝔸) c →
    Supports (↑D : Set 𝔸) c' → supp p ⊆ D →
    E.Rel (Machine.namesPost Q₀) (fun _ => ∅) D c c' p →
    I.Mt.PiSafe T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Q₁) (fun _ => ∅) D c' p →
    I.Mt.PiSafe T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Q₁) (fun _ => ∅) D c p

/-- (T4) (b): equal trees have the same predicates of effects: (T4) (b) at each of the three
predicates. -/
def EqSem.KeepsEff (E : EqSem T) (Es : EffSem I) : Prop := ∀ π, E.KeepsEffAt Es π

variable {E : EqSem T} {Es : EffSem I} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- (T4) (b) is (T4) (b) at each of the three predicates. -/
theorem EqSem.keepsEff_iff : E.KeepsEff Es ↔ ∀ π, E.KeepsEffAt Es π := Iff.rfl

/-- An exit of the effect clause is an exit of the safety clause. -/
theorem postE_subset_postD (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) (π : Pred) :
    postE L γ o π ⊆ postD L γ o := fun _ hy => by
  obtain ⟨⟨O, hO, -⟩, -⟩ := hy
  exact ⟨O, hO⟩

/-- Equal trees at a part of the calculus: the first is `π`-safe if the second is, from (T4) (b)
at `π`. -/
theorem EffAt.of_eq_at (hW1 : NomSepAlg.W1 𝔸 W) {π : Pred} (hK : E.KeepsEffAt Es π)
    {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAt E L γ D c c' q) (h : EffAt Es π L γ D c' q) : EffAt Es π L γ D c q :=
  Machine.PiSafe.conseq
    (hK (postE_subset_postD L γ q.2 π) hc hc' hq he (h.names hW1 hq))
    (fun _ _ hy => hy.1) fun _ => subset_rfl

end Ref

end SSA
