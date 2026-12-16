module

public import Silmaril.SSA.IndexedParallel.Syntax
public import Silmaril.SSA.IndexedParallel.Semantics

/-! # Direct evaluation on the indexed syntax -/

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

variable {p : Profile}

/-- A tuple sequences fields from left to right. A switch dispatches once.
The fork returns a dependent tuple. A parallel expression packs that tuple
as a native value. A binder passes the fields directly to the flat body. -/
def Term.eval (M : Model P) (γ : CtxDen Γ) :
    {n : Nat} → {β : BoundCtx τ n} → {A : τ} → Term p P Γ β A → BoundDen β → M.Carrier (TyDen A)
  | _, _, _, .fv h, _ => pure (CtxDen.lookup γ _ h)
  | _, _, _, .bv i, ρ => pure (BoundDen.get ρ i)
  | _, _, _, .op f a, ρ => a.eval M γ ρ >>= M.instructions.denote f
  | _, _, _, .let₁ a b, ρ => a.eval M γ ρ >>= fun x => b.eval M γ (ρ, x)
  | _, _, _, .tuple _ X e, ρ =>
      (fields X).symm <$> IndexedProducts.sequence (fun i => (e i).eval M γ ρ)
  | _, β, _, .letTuple _ X a b, ρ =>
      a.eval M γ ρ >>= fun x => b.eval M γ (frame β X (ρ, x))
  | _, _, _, .tag _ X i a, ρ =>
      a.eval M γ ρ >>= fun v => pure ((variants X).symm ⟨i, v⟩)
  | _, _, _, .switch _ X a b, ρ =>
      a.eval M γ ρ >>= fun v =>
        let x := variants X v
        (b x.1).eval M γ (ρ, x.2)
  | _, _, _, .iter a b, ρ => Parallel.evalIter (a.eval M γ ρ) (fun x => b.eval M γ (ρ, x))
  | _, _, _, .par _ X e, ρ =>
      (fields X).symm <$> fork M.pairing (fun i => TyDen (X i)) (fun i => (e i).eval M γ ρ)
  | _, β, _, .bindPar _ X e b, ρ =>
      fork M.pairing (fun i => TyDen (X i)) (fun i => (e i).eval M γ ρ) >>=
        fun xs => b.eval M γ (slots β X (ρ, xs))
termination_by structural _ _ _ a _ => a

end Silmaril.SSA.IndexedParallel
