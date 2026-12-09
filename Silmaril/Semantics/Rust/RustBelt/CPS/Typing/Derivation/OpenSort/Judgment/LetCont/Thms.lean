module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.LetCont.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLetCont

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]

/-- Open F-letcont ([appendix p. 12](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=12),
[frozen `type_cont`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L28-43)).
The two open judgments supply the enclosing and recursive bodies. The
recursive continuation contract is constructed by the guarded semantic rule. -/
theorem letcont {E : Edges Γ} {L : LocalLifetimes Γ} {C : Continuations Γ} {T : Resources Γ}
    (binding : LetCont Γ) (contract : LetCont.Contract Γ binding.params.length)
    (recursive : (binding.recursiveJudgment contract E C).Valid GF)
    (enclosing : (binding.enclosingJudgment contract E L C T).Valid GF) :
    (BodyJudgment.mk E L C T binding.code).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.letcont_valid binding contract recursive enclosing

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
