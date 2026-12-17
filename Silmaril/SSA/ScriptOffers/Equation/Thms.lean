module

public import Silmaril.SSA.ScriptOffers.Plan.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Equation

/-! The five observations and the marked same-image test on the standard heap. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
variable {D : Finset A} {x y : X} {p : Owned A}
  (sq : Square (poolEqRuns A) Q J J' sc c d τ)

include sq in
/-- The marked clause of (O), for a single observer. The
replacement leaves every other thread and the whole table alone. -/
theorem Contacts.same_image (h : Contacts E sc J c d τ)
    (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D) (mx : (x, p) ∈ J) (my : (y, p) ∈ J)
    (eq : τ x = τ y) {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y} {t : A} {q : E.Q}
    (ht : σ.pool.val t = some (Tree.dagger c x, p)) (hk : Known E D σ q)
    (safe : Sound (model A).Mt (thr A).sem E (D, σ, q)) (yes : Infs (model A).Mt (thr A).sem E D σ q) :
    Infs (model A).Mt (thr A).sem E D (σ.setThr t (Tree.dagger c y) p) q :=
  Proofs.Contacts.same_image sq h base sx sy mx my eq ht hk safe yes

include sq in
/-- Sufficient source contacts in each observer yield the full
standard feedback equation with the original postcondition. -/
theorem equation (h : ∀ (E : Pool.Env A (Heap A) (thr A).Fml Y) [MulAction (FinPerm A) E.Q],
      Contacts E sc J c d τ)
    (base : sc ⊆ D) (input : supp x ⊆ D) (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns A).Rel (Machine.namesPost Q) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger d (τ x)) p :=
  Proofs.equation sq h base input mem

include sq in
/-- A source loop supported on parameters, projected input and
part suffices even when feedback forgets names. -/
theorem equation_of_support
    (hc : ∀ x p, (x, p) ∈ J → Supports (↑(sc ∪ supp (τ x) ∪ supp p) : Set A) (Tree.dagger c x))
    (base : sc ⊆ D) (input : supp x ⊆ D) (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns A).Rel (Machine.namesPost Q) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger d (τ x)) p :=
  Proofs.equation_of_support sq hc base input mem

end SSA.Designated.SC.Std.ScriptOffers
