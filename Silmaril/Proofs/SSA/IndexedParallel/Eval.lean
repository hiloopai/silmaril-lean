module

public import Silmaril.SSA.IndexedParallel.Eval

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

open LetIter.ProofRelevant.Semantics
variable [Subtyping τ] [TypeModel.{u, v} τ] [Bot ε]

namespace Proofs
variable {p : Profile}

set_option backward.isDefEq.respectTransparency false in
theorem eval_expand (M : Model P) (a : Term p P Γ β A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    a.eval M γ ρ = M.eval a.expand γ ρ := by
  induction a with
  | fv | bv => rfl
  | op _ _ ih =>
    simp only [Term.eval, ih]
    rfl
  | let₁ _ _ ih ik | iter _ _ ih ik =>
    simp only [Term.eval, ih, ik]
    rfl
  | tuple _ X e ih =>
    simp only [Term.eval, Term.expand, ih]
    exact (eval_serial M X _ γ ρ).symm
  | letTuple _ X a b ih ik =>
    simp only [Term.eval, Term.expand, ih, ik]
    exact (eval_letTuple M X a.expand b.expand γ ρ).symm
  | tag _ X i a ih =>
    simp only [Term.eval, Term.expand, ih]
    exact (eval_tag M X i a.expand γ ρ).symm
  | switch _ X a b ih ik =>
    simp only [Term.eval, Term.expand, ih, ik]
    exact (eval_dispatch M X a.expand (fun i => (b i).expand) γ ρ).symm
  | par _ X e ih =>
    simp only [Term.eval, ih, Term.expand]
    rw [← eval_gather M X (fun i => (e i).expand), Functor.map_map]
    simp only [Equiv.symm_apply_apply]
    exact id_map _
  | bindPar _ X e b ih ik =>
    simp only [Term.eval, ih, ik, Term.expand]
    exact (eval_letPar_flat M X _ b.expand γ ρ).symm

end Proofs
end Silmaril.SSA.IndexedParallel
