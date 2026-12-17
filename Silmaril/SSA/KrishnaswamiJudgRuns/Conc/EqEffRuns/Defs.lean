module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqEff.Thms
public import Silmaril.SSA.RunCong.EqSemRunsRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqEffRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

/-- (T4) (b) at the predicate `π`: equal trees have the same predicate of effects.  If `c` and
`c'` are equal at the part `p`, for the postcondition `Q₀` with the names of the part known, and
`c'` is `π`-safe with `p` for a postcondition `Q₁` within `Q₀`, with the names of the part known,
then so is `c`.  The names known support the two trees and the part. -/
def _root_.SSA.SC.EqSemRuns.KeepsEffAt (E : EqSemRuns T) (Es : EffSem I) (π : Pred) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {Q₀ Q₁ : Set (X × Part 𝔸 W T.Fml)} {D : Finset 𝔸}
    {c c' : T.Tr X} {p : Part 𝔸 W T.Fml}, Q₁ ⊆ Q₀ → Supports (↑D : Set 𝔸) c →
    Supports (↑D : Set 𝔸) c' → supp p ⊆ D →
    E.Rel (Machine.namesPost Q₀) (fun _ => ∅) D c c' p →
    I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Q₁) (fun _ => ∅) D c' p →
    I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Q₁) (fun _ => ∅) D c p

/-- (T4) (b): equal trees have the same predicates of effects: (T4) (b) at each of the three
predicates. -/
def _root_.SSA.SC.EqSemRuns.KeepsEff (E : EqSemRuns T) (Es : EffSem I) : Prop := ∀ π, E.KeepsEffAt Es π

end SSA.Designated.Ref

namespace SSA.Designated.SC.EqSemRuns
export _root_.SSA.SC.EqSemRuns (KeepsEffAt KeepsEff)
end SSA.Designated.SC.EqSemRuns
