module

public import Silmaril.SSA.RALockRegistry.Knowledge.Thms
public import Silmaril.SSA.RAModelBridge.Thms
import Silmaril.Proofs.SSA.RALockRegistry.Literal

/-! Exact names and ownership in the dynamic release/acquire table for
Neel Krishnaswami's standard pool. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockRegistry

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c d : Config A X} {B : Finset A} {σ : Parts A X} {g : Part A (Heap A) (Std.Fml A)}
  {Q : A → Finset A → Set (X × Part A (Heap A) (Std.Fml A))}

/-- Lift a certified RA prefix from the specified annotated pool
beside its unchanged frame, with literally the same bound names. -/
theorem literal_run (hc : Certified root c) (hr : Run root c B d)
    (hrel : Pool.Rel (Std.model A).Mt (Std.thr A).sem root g c.known c.pool c.mem.heap σ)
    (hs : Supports (↑c.known : Set A) σ) (hg : supp g ⊆ c.known) :
    ∃ σ', Pool.RunG (Std.model A).Mt (Std.thr A).sem g c.known σ B d.known σ' ∧
      Pool.Rel (Std.model A).Mt (Std.thr A).sem root g d.known d.pool d.mem.heap σ' ∧
      Supports (↑d.known : Set A) σ' :=
  Proofs.literal_run hc hr hrel hs hg

/-- Flush the scheduler's ended threads in the annotated pool.
The actual return and its full part satisfy the knowledge-dependent post. -/
theorem literal_exit (hc : Certified root c) {x : X} (he : Exits root c B x d)
    (hrel : Pool.Rel (Std.model A).Mt (Std.thr A).sem root g c.known c.pool c.mem.heap σ)
    (hs : Supports (↑c.known : Set A) σ) (hg : supp g ⊆ c.known)
    (hQ : ∀ t, Monotone (Q t)) (hG : Pool.GoodQ (Std.model A).Mt (Std.thr A).sem Q c.known σ g)
    (ho : ∀ a u, σ.out.val a = some u → u ∈ Q a c.known) :
    ∃ σ' p, Pool.RunG (Std.model A).Mt (Std.thr A).sem g c.known σ B d.known σ' ∧
      Pool.Rel (Std.model A).Mt (Std.thr A).sem root g d.known d.pool d.mem.heap σ' ∧
      σ'.pool.dom = ∅ ∧ σ'.out.val root = some (x, p) ∧ (x, p) ∈ Q root d.known :=
  Proofs.literal_exit hc he hrel hs hg hQ hG ho

end SSA.RALockRegistry
