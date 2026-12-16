module

public import Silmaril.SSA.ReplaceEndpoints.Defs

/-! Frame the producer and join the two written typings of §4.10. -/

public section
namespace SSA.ReplaceEndpoints.Proofs
open Nom Ref SepAlg
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {A : S.Ty} {l : S.LTy}
  {E : EffAlg I} {sg : Specs I} {L : LTyR I Γ l} {X : Assn I (A :: Γ)} {P F : Assn I Γ}
  {r : RTm I (A :: Γ) l .reg} {c : RTm I Γ (.arr A) .reg} {ε δ : E.E Γ} {η : E.E (A :: Γ)}

theorem compose {m : Mode} (producer : Der sg E (.reg m (.arr A X .one) c P ε))
    (body : Der sg E (.reg m L.wk r (X.star F.wk) η)) (budget : (E.fx η).le (E.fx δ)) :
    Der sg E (.reg m L (.slet (.lam r) c) (P.star F) (E.seq ε δ)) := by
  have d := (producer.frameReg F).thenReg δ
  refine .sletReg (.lam body) (.narrowReg d (.arr (fun _ _ h => h) ?_))
  exact ⟨fun h => budget.1 h.2,fun h => budget.2.1 h.2,fun h => budget.2.2 h.2⟩

theorem implementation (producer : Der sg E (.reg .tot (.arr A X .one) c P ε))
    (body : Der sg E (.reg .part L.wk r (X.star F.wk) η)) :
    Der sg E (.reg .part L (.slet (.lam r) c) (P.star F) (E.seq ε E.inhale)) :=
  compose producer.forgetReg body ⟨fun h => (E.not_inhale .ro h).elim,
    fun h => (E.not_inhale .det h).elim, fun h => (E.not_inhale .nb h).elim⟩

end SSA.ReplaceEndpoints.Proofs
