module

public import Silmaril.SSA.IndexedParallel.Defs

import Silmaril.Proofs.SSA.IndexedParallel.Relabel
import Silmaril.Proofs.SSA.IndexedParallel.Equations

/-! # Exact relabelling and native LetParIter equations for finite parallel binders -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

variable {m : Nat} {δ : BoundCtx τ m}

theorem gather_zero (X : Fin 0 → τ) (e : Branches P Γ β X) :
    gather X e = ⟨_, .unit⟩ := rfl

theorem gather_one (X : Fin 1 → τ) (e : Branches P Γ β X) :
    gather X e = e 0 := rfl

theorem gather_two (X : Fin 2 → τ) (e : Branches P Γ β X) :
    gather X e = (e 0).par (e 1) := rfl

theorem letPar_zero (X : Fin 0 → τ) (e : Branches P Γ β X) (b : Expr P Γ β B) :
    letPar X e b = b := rfl

theorem letPar_one (X : Fin 1 → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (.snoc β (X 0)) B) : letPar X e b = (e 0).let₁ b := rfl

theorem letPar_two (X : Fin 2 → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (.snoc (.snoc β (X 0)) (X 1)) B) :
    letPar X e b = Expr.let₂ ((e 0).par (e 1)) b := rfl

theorem map_cast (σ : P ⟶ Q) (e : Expr P Γ β A) (h : A = B) :
    (e.cast h).map σ = (e.map σ).cast h :=
  Proofs.map_cast σ e h

theorem rename_cast (r : BoundCtx.Renaming β δ) (e : Expr P Γ β A) (h : A = B) :
    rename r (e.cast h) = (rename r e).cast h :=
  Proofs.rename_cast r e h

theorem map_rename (σ : P ⟶ Q) (r : BoundCtx.Renaming β δ) (e : Expr P Γ β A) :
    (rename r e).map σ = rename r (e.map σ) :=
  Proofs.map_rename σ r e

theorem map_gather (σ : P ⟶ Q) (X : Fin k → τ) (e : Branches P Γ β X) :
    (gather X e).map σ = gather X (fun i => (e i).map σ) :=
  Proofs.map_gather σ X e

theorem map_unpack (σ : P ⟶ Q) (X : Fin k → τ) (b : Expr P Γ (scope β X).2 B) :
    (unpack β X b).map σ = unpack β X (b.map σ) :=
  Proofs.map_unpack σ X b

theorem map_letPar (σ : P ⟶ Q) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) :
    (letPar X e b).map σ = letPar X (fun i => (e i).map σ) (b.map σ) :=
  Proofs.map_letPar σ X e b

omit [TypeFormers τ] in
theorem scope_length (β : BoundCtx τ n) (X : Fin k → τ) : (scope β X).1 = n + k :=
  Proofs.scope_length β X

theorem gather_pure (z : ε) (X : Fin k → τ) (e : Branches P Γ β X)
    (h : ∀ i, Parallel.Pure z (e i).term) : Parallel.Pure z (gather X e).term :=
  Proofs.gather_pure z X e h

variable [Subtyping τ]

theorem gather_congr (z : ε) (X : Fin k → τ) (e f : Branches P Γ β X)
    (h : ∀ i, Related z (e i) (f i)) : Related z (gather X e) (gather X f) :=
  Proofs.gather_congr z X e f h

theorem gather_serial (z : ε) (X : Fin k → τ) (e : Branches P Γ β X)
    (h : ∀ i, Parallel.Pure z (e i).term) : Related z (gather X e) (serial X e) :=
  Proofs.gather_serial z X e h

theorem unpack_congr (z : ε) (X : Fin k → τ) (b c : Expr P Γ (scope β X).2 B)
    (h : Related z b c) : Related z (unpack β X b) (unpack β X c) :=
  Proofs.unpack_congr z X b c h

theorem letPar_congr (z : ε) (X : Fin k → τ) (e f : Branches P Γ β X)
    (b c : Expr P Γ (scope β X).2 B) (h : ∀ i, Related z (e i) (f i)) (g : Related z b c) :
    Related z (letPar X e b) (letPar X f c) :=
  Proofs.letPar_congr z X e f b c h g

/-- Exchange the head and the remaining block, transporting the *returned* pair. -/
theorem gather_swap (z : ε) (X : Fin (k + 2) → τ) (e : Branches P Γ β X) :
    LetParIter.Equiv z Γ (LetParIter.Typing.swap (gather X e).typing)
      ((gather (Fin.tail X) (Fin.tail e)).par (e 0)).typing :=
  .swap _ _

/-- Flatten a left-nested fork of the first two fields by native reassociation. -/
theorem gather_assoc (z : ε) (X : Fin (k + 3) → τ) (e : Branches P Γ β X) :
    LetParIter.Equiv z Γ
      (LetParIter.Typing.assoc
        (((e 0).par (e 1)).par (gather (Fin.tail (Fin.tail X)) (Fin.tail (Fin.tail e)))).typing)
      (gather X e).typing :=
  .assoc _ _ _

theorem gather_unit_left (z : ε) (X : Fin k → τ) (e : Branches P Γ β X) :
    LetParIter.Equiv z Γ (LetParIter.Typing.dropLeft (.par .unit (gather X e).typing))
      (gather X e).typing := .unitLeft _

theorem gather_unit_right (z : ε) (X : Fin k → τ) (e : Branches P Γ β X) :
    LetParIter.Equiv z Γ (LetParIter.Typing.dropRight (.par (gather X e).typing .unit))
      (gather X e).typing := .unitRight _

end Silmaril.SSA.IndexedParallel
