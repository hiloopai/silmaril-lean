module

public import Silmaril.SSA.Krishnaswami9BA.Conc.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.LePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LeTEq.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- **The first segment of `r` is below that of `r'`, with ends related by `≈_T`**, at each
part of `P`, knowing the names of the environment and of the part, or more.  It is one half of
the clause `seg` of `≈_T` (`Machine.TEqF`). -/
def _root_.SSA.Interpreted.SC.SegLeAt (L : LTyR T.parts Γ l) (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.RelHalf (fun G e e' h' => EndRel T.sem (I.Mt.TEqRev T.sem)
      (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) G e e' (h', q.1.2)) D
      (Tree.cut (r.den γ)) (Tree.cut (r'.den γ)) q.1.1

/-- Two regions that are equal at the type: the first segment of the first is below that of
the second. -/
theorem _root_.SSA.Interpreted.SC.TEqAt.segLeAt (h : TEqAt L r r' P) : SegLeAt L r r' P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).unfold.seg.left

end Ref

end SSA.Interpreted
