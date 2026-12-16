module

public import Silmaril.SSA.ReplaceEndpoints.Defs
import Silmaril.Proofs.SSA.ReplaceEndpoints.Statement

/-! New S7 results for the written replacement rule of Neel Krishnaswami.
See NOTICES/KrishnaswamiSSA and the [appendix](../../../docs/projects/compilers/ssa-v2/comparisons/replace-endpoints.md). -/

public section
namespace SSA.ReplaceEndpoints
open Nom Ref SepAlg

section General
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {A : S.Ty} {l : S.LTy}
  {E : EffAlg I} {sg : Specs I} {L : LTyR I Γ l} {X : Assn I (A :: Γ)} {P F : Assn I Γ}
  {r : RTm I (A :: Γ) l .reg} {c : RTm I Γ (.arr A) .reg} {ε δ : E.E Γ} {η : E.E (A :: Γ)}

/-- In either mode, choose any outer continuation grade that covers the predicates of the caller. -/
theorem compose {m : Mode} (producer : Der sg E (.reg m (.arr A X .one) c P ε))
    (body : Der sg E (.reg m L.wk r (X.star F.wk) η)) (budget : (E.fx η).le (E.fx δ)) :
    Der sg E (.reg m L (.slet (.lam r) c) (P.star F) (E.seq ε δ)) :=
  Proofs.compose producer body budget

/-- The written typings alone imply the implementation typing at some grade. X may hide any number of names. -/
theorem implementation (producer : Der sg E (.reg .tot (.arr A X .one) c P ε))
    (body : Der sg E (.reg .part L.wk r (X.star F.wk) η)) :
    Der sg E (.reg .part L (.slet (.lam r) c) (P.star F) (E.seq ε E.inhale)) :=
  Proofs.implementation producer body

variable {Q : Assn I (A :: .base I.loc :: Γ)}

/-- In the presence of the printed caller premise, only the specification
typing needs to be supplied to the one-name constructor. -/
theorem from_statement
    (producer : Der sg E (.reg .tot (.arr A (hidden Q) .one) c P ε)) (nb : E.pred .nb ε)
    (hp : ∀ γ, (P.sat γ).Subsingleton) (hq : NoChoice Q) (surj : Function.Surjective I.ofName)
    (body : Der sg E (.reg .part L.wk r ((hidden Q).star F.wk) η))
    (right : Der sg E (.reg .part L (statement P Q r) (P.star F) δ)) :
    Der sg E (.eqReg L (.slet (.lam r) c) (statement P Q r) (P.star F)) :=
  .replace r producer nb hp hq surj (implementation producer body) right

end General

open SSA.Std BaseStructure VectorTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {sg : Specs (model N)} {L : LTyR (model N) Γ l}
  {P F : Assn (model N) Γ} {r : RTm (model N) (A :: Γ) l .reg} {δ : Fx}

/-- Derive the one-name specification typing with arbitrary action contracts. -/
theorem one {Q : Assn (model N) (A :: .base .loc :: Γ)} (hp : HeapTypicality.Exact P)
    (b : On sg (HeapTypicality.effects N) NoReplace (.reg .part L.wk r ((hidden Q).star F.wk) δ)) :
    Der sg (HeapTypicality.effects N) (.reg .part L (statement P Q r) (P.star F) Fx.none) :=
  Proofs.one hp b

/-- The caller may use nested replacement if it omits read-only invariance. -/
theorem one_noInv {Q : Assn (model N) (A :: .base .loc :: Γ)} (hp : HeapTypicality.Exact P)
    (b : On sg (HeapTypicality.effects N) Standard.NoInv (.reg .part L.wk r ((hidden Q).star F.wk) δ)) :
    Der sg (HeapTypicality.effects N) (.reg .part L (statement P Q r) (P.star F) Fx.none) :=
  one hp (Standard.loose_reg b)

/-- Derive the vector specification typing with arbitrary action contracts. -/
theorem vector {Q : Post N Γ A} {n : ℕ} (hp : HeapTypicality.Exact P)
    (b : On sg (HeapTypicality.effects N) NoReplace (.reg .part L.wk r ((Q.hidden n).star F.wk) δ)) :
    Der sg (HeapTypicality.effects N) (.reg .part L (specThen n P Q r) (P.star F) Fx.none) :=
  Proofs.vector hp b

/-- The caller may use nested replacement if it omits read-only invariance. -/
theorem vector_noInv {Q : Post N Γ A} {n : ℕ} (hp : HeapTypicality.Exact P)
    (b : On sg (HeapTypicality.effects N) Standard.NoInv (.reg .part L.wk r ((Q.hidden n).star F.wk) δ)) :
    Der sg (HeapTypicality.effects N) (.reg .part L (specThen n P Q r) (P.star F) Fx.none) :=
  vector hp (Standard.loose_reg b)

/-- No restriction on the producer proof. The continuation can use any
base constructor except replacement. -/
theorem derive {Q : Assn (model N) (A :: .base .loc :: Γ)} {ε : Fx} {c : RTm (model N) Γ (.arr A) .reg}
    (producer : Der sg (HeapTypicality.effects N) (.reg .tot (.arr A (hidden Q) .one) c P ε))
    (nb : ε.nb) (hp : HeapTypicality.Exact P) (hq : NoChoice Q)
    (b : On sg (HeapTypicality.effects N) NoReplace (.reg .part L.wk r ((hidden Q).star F.wk) δ)) :
    Der sg (HeapTypicality.effects N) (.eqReg L (.slet (.lam r) c) (statement P Q r) (P.star F)) :=
  from_statement producer nb hp hq (fun x => ⟨x,rfl⟩) (toDer b) (one hp b)

end SSA.ReplaceEndpoints
