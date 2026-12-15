module

public import Silmaril.SSA.LabelSyntax.Ordinary.Defs

open SSA
open scoped Silmaril.SSA.LabelSyntax

namespace Silmaril.Proofs.SSA.LabelSyntax

variable {S : Sig} {Γ K : Ctx S} {A B : S.Ty}

public theorem recover_pair :
    let p : Ord.WfProg S (.prod A B :: Γ) (.prod A B :: K) :=
      wfSSA% [pairArg] [out] {
        let (x, y) := pairArg;
        where { br first(x) } [
          first(a : A) => br second((a, y)),
          second(b : .prod A B) => br out(b)
        ]
      }
    Rgn.Eqv (p.der.reg p.prog)
      (lexSSA% [pairArg] [out] {
        let (x, y) := pairArg;
        where { br first(x) } [
          first(a : A) => br second((a, y)),
          second(b : .prod A B) => br out(b)
        ]
      }) := by
  dsimp only
  rw [Ord.SRgn.reg_erase]
  apply Rgn.Eqv.letpair_congr
  apply Rgn.Eqv.wh_congr (.refl _)
  intro C label
  cases label with
  | z => exact Rgn.wh_nil _ _
  | s next =>
    cases next with
    | z => exact Rgn.wh_nil _ _
    | s empty => exact nomatch empty

end Silmaril.Proofs.SSA.LabelSyntax
