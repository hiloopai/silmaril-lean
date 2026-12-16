module

public import Silmaril.SSA.ConcurrentMorphisms.Add.Defs
import Silmaril.Proofs.SSA.ConcurrentMorphisms.Add

/-! An implementation with two state changes, verified through the scheduler. -/

public section

namespace SSA.ConcurrentMorphisms.Add

open Nom Ref.ImplementationMaps
open scoped Pointwise Silmaril.SSA.PoolBisimCounter

theorem updates (a : sig.Act) (h : ℕ) : Updates machine a h a.arg (h + a.arg) :=
  Proofs.updates a h

theorem localAct (a : sig.Act) : machine.LocalAct a :=
  Updates.localAct fun h _ => ⟨_, _, updates a h⟩

theorem equivariant : machine.Equivariant := Proofs.equivariant

theorem noInvent : machine.NoInvent := Proofs.noInvent

theorem natural : Natural (𝔸 := ℤ) code := Proofs.natural

/-- For any input and any resource, the body returns the sum of the
receipts and owns exactly the resource specified by the atomic addition. -/
theorem path (a : sig.Act) (h : ℕ) (D : Finset ℤ) :
    Path machine D (code a) h a.arg (h + a.arg) :=
  Proofs.path a h D

/-- H4 actually reconstructs the original atomic transition. -/
theorem pull_step (a : sig.Act) (w : ℕ) : (pull machine code).step a w = machine.step a w := by
  obtain ⟨v, j, eq⟩ := (path a w ∅).pull_updates 0 w rfl
  obtain rfl := (show w + a.arg = v from j)
  exact eq

theorem agreeNom (a : sig.Act) (h : ℕ) (D : Finset ℤ) :
    machine.AgreeNom D (code a) (Tree.op a) h :=
  let r := (path a h D).atomic (updates a h)
  r.1.agreeNom r.2

variable (P : sig.Act → Set ℕ)

theorem post_support (a : sig.Act) : Supports (↑(supp (𝔸 := ℤ) a) : Set ℤ) (post P a) :=
  Proofs.post_support P a

theorem splits : Splits machine code P (post P) :=
  fun a h pre => ⟨_, _, path a h _, updates a h, rfl, h, pre, rfl⟩

/-- There are no abstract machine, locality or typing hypotheses left
on the two fillings. Clients may use any precondition on the amount. -/
theorem ctxEq :
    Pool.Fill.CtxEq machine Silmaril.SSA.PoolBisimCounter.sem (heapType P (post P)) ∅
      (filling code) (filling Tree.op) :=
  (splits P).ctxEq Silmaril.SSA.PoolBisimCounter.w1 (fun a => (localAct a).persAct)
    equivariant noInvent Silmaril.SSA.PoolBisimCounter.sem_smul natural (post_support P)

end SSA.ConcurrentMorphisms.Add
