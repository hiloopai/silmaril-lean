module

public import Silmaril.SSA.BasePreservation.VisibleModel.Defs
import Silmaril.Proofs.SSA.BasePreservation.VisibleModel.Preservation
import Silmaril.Proofs.SSA.BasePreservation.VisibleModel.Records

/-! # The limits of the allocation counterexample

Independent proofs for Neel Krishnaswami's original *ssa-v2* heap.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.BasePreservation.VisibleModel
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape JointExits InlineModel IsolatedCell
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {Q : Assn (model N) (A :: Addr :: Γ)}

/-- At a single return, the frame can gain or lose key `z` in the same whole
heap exactly when `z` is new to the parameters and the contract allows an isolated cell. -/
theorem cross_iff (q : NoChoice Q) (γ : (model N).env Γ) (φ : Fx) (z : N) :
    Cross z emp ((LTyR.arr A (freshExit Q) φ).post γ) ((LTyR.arr A (freshExit Q) φ).post γ) ↔
      z ∉ supp γ ∧ Hidden Q γ :=
  Proofs.cross_iff q γ φ z

/-- Exact condition for the allocation model to have a clear return contract.
Only the tested key and enabled environments matter. -/
theorem clear_iff (q : NoChoice Q) (σ : Subst Γ Δ) (R : Assn (model N) Δ) (φ : Fx) (k : Keys Δ) :
    k.Clear (enabledExit σ Q R φ) ↔
      ∀ δ, (R.sat δ).Nonempty → (k.read δ).2.1 ∉ supp ((model N).substEnv σ δ) →
        ¬ Hidden Q ((model N).substEnv σ δ) :=
  Proofs.clear_iff q σ R φ k

variable {φ ε : Fx} {r : RTm (model N) Δ (.arr A) .reg} {R : Assn (model N) Δ}

/-- Retain any chosen number in the model’s record cell, even if the caller
program uses extra parameters. The original mode is total. Its grade is preserved. -/
theorem fixed (q : NoChoice Q) (σ : Subst Γ Δ) (k : Keys Δ) (n : ℕ)
    (vis : ∀ δ, (R.sat δ).Nonempty → (k.read δ).2.1 ∉ supp ((model N).substEnv σ δ) →
      ¬ Hidden Q ((model N).substEnv σ δ))
    (t : Proven (.reg .tot ((LTyR.arr A (freshExit Q) φ).substS σ) r R ε)) :
    ValidReg .tot (((LTyR.arr A (freshExit Q) φ).substS σ).star (k.cells (some n)))
      (instrument k r) (R.star (k.cells (some n))) ε :=
  Proofs.fixed q σ k n vis t

variable {p : Parameters.Code N Γ}

/-- At every visible trial the instrumented producer preserves both
reserved cells on return. This covers every syntax and every trial proof. -/
theorem preserves (t : Proven (ProtectedNames.trial p))
    (vis : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ) (k : Keys (Addr :: Γ)) (n : ℕ) :
    let L := (LTyR.arr p.A (freshExit p.Q) .one).wk (A := Addr)
    let R := (p.P.wk (A := Addr)).and .fresh
    ValidReg .tot (L.star (k.cells (some n))) (instrument k p.c.wk) (R.star (k.cells (some n))) Fx.nbOnly :=
  Proofs.preserves t vis k n

/-- The writing premise of `InlineModel.separate` fails for a visible producer,
even at another exit or on any subdomain admitting the reserved cells. -/
theorem no_writer (t : Proven (ProtectedNames.trial p))
    (vis : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (k : Keys (Addr :: Γ)) {R : Assn (model N) (Addr :: Γ)}
    (u : R.Entails (p.P.wk.and .fresh))
    {γ : (model N).env (Addr :: Γ)} (h : ((R.star (k.cells (some 0))).sat γ).Nonempty)
    (M : LTyR (model N) (Addr :: Γ) (.arr p.A)) (ε : Fx) :
    ¬ ValidReg .tot (M.star (k.cells (some 1))) (instrument k p.c.wk)
      (R.star (k.cells (some 0))) ε :=
  Proofs.no_writer t vis k u h M ε

/-! ## Record equations in the model -/

variable {l j : sig.LTy}
  {L : LTyR (model N) Γ l} {M V : LTyR (model N) Γ j} {B : LTyR (model N) (A :: Γ) j}
  {t u : RTm (model N) Γ l (.lab j)}

/-- The interpretation validates the meet equation. Use `InlineModel.sound`
on derivable premises. This gives no derivation of the conclusion. -/
theorem meet (h : Interpreted (.eqLab L t u M)) (g : Interpreted (.eqLab L t u V)) :
    Interpreted (.eqLab L t u (M.meet V)) :=
  Proofs.meet h g

/-- The interpretation validates hiding even a name-carrying witness.
Only the equation’s endpoints and stoup must be independent of it. -/
theorem ex (h : Interpreted (.eqLab L.wk t.wk u.wk B)) : Interpreted (.eqLab L t u B.ex) :=
  Proofs.ex h

end SSA.BasePreservation.VisibleModel
