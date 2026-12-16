module

public import Silmaril.SSA.Krishnaswami.Conc.EqEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSem.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffValid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqEff.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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
def EqSemRev.KeepsEffAt (E : EqSemRev T) (Es : EffSem I) (π : Pred) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {Q₀ Q₁ : Set (X × Part 𝔸 W T.Fml)} {D : Finset 𝔸}
    {c c' : T.Tr X} {p : Part 𝔸 W T.Fml}, Q₁ ⊆ Q₀ → Supports (↑D : Set 𝔸) c →
    Supports (↑D : Set 𝔸) c' → supp p ⊆ D →
    E.Rel (Machine.namesPost Q₀) (fun _ => ∅) D c c' p →
    I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Q₁) (fun _ => ∅) D c' p →
    I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Q₁) (fun _ => ∅) D c p

/-- (T4) (b): equal trees have the same predicates of effects: (T4) (b) at each of the three
predicates. -/
def EqSemRev.KeepsEff (E : EqSemRev T) (Es : EffSem I) : Prop := ∀ π, E.KeepsEffAt Es π

variable {E : EqSemRev T} {Es : EffSem I} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- (T4) (b) is (T4) (b) at each of the three predicates. -/
theorem EqSemRev.keepsEff_iff : E.KeepsEff Es ↔ ∀ π, E.KeepsEffAt Es π := Iff.rfl

/-- Equal trees at a part of the calculus: the first is `π`-safe if the second is, from (T4) (b)
at `π`. -/
theorem EffAtRev.of_eq_at (hW1 : NomSepAlg.W1 𝔸 W) {π : Pred} (hK : E.KeepsEffAt Es π)
    {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAtRev E L γ D c c' q) (h : EffAtRev Es π L γ D c' q) : EffAtRev Es π L γ D c q :=
  Machine.PiSafeRev.conseq
    (hK (postE_subset_postD L γ q.2 π) hc hc' hq he (h.names hW1 hq))
    (fun _ _ hy => hy.1) fun _ => subset_rfl

end Ref

end SSA
