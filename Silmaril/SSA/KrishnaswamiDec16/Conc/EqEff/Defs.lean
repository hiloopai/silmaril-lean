module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSem.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffValid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqEff.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

/-- (T4) (b) at the predicate `π`: equal trees have the same predicate of effects.  If `c` and
`c'` are equal at the part `p`, for the postcondition `Q₀` with the names of the part known, and
`c'` is `π`-safe with `p` for a postcondition `Q₁` within `Q₀`, with the names of the part known,
then so is `c`.  The names known support the two trees and the part. -/
def EqSemD16.KeepsEffAt (E : EqSemD16 T) (Es : EffSemD16 I) (π : Pred) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {Q₀ Q₁ : Set (X × Part 𝔸 W T.Fml)} {D : Finset 𝔸}
    {c c' : T.Tr X} {p : Part 𝔸 W T.Fml}, Q₁ ⊆ Q₀ → Supports (↑D : Set 𝔸) c →
    Supports (↑D : Set 𝔸) c' → supp p ⊆ D →
    E.Rel (Machine.namesPost Q₀) (fun _ => ∅) D c c' p →
    I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Q₁) (fun _ => ∅) D c' p →
    I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Q₁) (fun _ => ∅) D c p

/-- (T4) (b): equal trees have the same predicates of effects: (T4) (b) at each of the three
predicates. -/
def EqSemD16.KeepsEff (E : EqSemD16 T) (Es : EffSemD16 I) : Prop := ∀ π, E.KeepsEffAt Es π

variable {E : EqSemD16 T} {Es : EffSemD16 I} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- (T4) (b) is (T4) (b) at each of the three predicates. -/
theorem EqSemD16.keepsEff_iff : E.KeepsEff Es ↔ ∀ π, E.KeepsEffAt Es π := Iff.rfl

/-- An exit of the effect clause is an exit of the safety clause. -/
theorem postE_subset_postDD16 (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs) (π : Pred) :
    postED16 L γ o π ⊆ postDD16 L γ o := fun _ hy => by
  obtain ⟨⟨O, hO, -⟩, -⟩ := hy
  exact ⟨O, hO⟩

/-- Equal trees at a part of the calculus: the first is `π`-safe if the second is, from (T4) (b)
at `π`. -/
theorem EffAtD16.of_eq_at (hW1 : NomSepAlg.W1 𝔸 W) {π : Pred} (hK : E.KeepsEffAt Es π)
    {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAtD16 E L γ D c c' q) (h : EffAtD16 Es π L γ D c' q) : EffAtD16 Es π L γ D c q :=
  Machine.PiSafeRev.conseq
    (hK (postE_subset_postDD16 L γ q.2 π) hc hc' hq he (h.names hW1 hq))
    (fun _ _ hy => hy.1) fun _ => subset_rfl

end Ref

end SSA
