module

public import Silmaril.SSA.RALockRegistry.Contracts.Defs
import Silmaril.Proofs.SSA.RALockRegistry.Contracts

/-! Transfer Neel Krishnaswami's partial safety contracts through
dynamic registration in the standard pool. See NOTICES/KrishnaswamiSSA
and the topic guide. -/

public section

namespace SSA.RALockRegistry

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c : (Std.thr A).Tr X} {h g : Heap A} {m : Memory A} {D B : Finset A}
  {Q : Finset A → Set (X × Part A (Heap A) (Std.Fml A))}

/-- A supported knowledge-independent consequence of the local
post gives a framed nominal contract, as in Threads §4.2(b). -/
theorem supported_correct (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hd : insert root (supp m.heap) ⊆ D)
    (hs : (Std.model A).Mt.SafeD (Std.thr A).sem Q (fun _ => ∅) D c (h, emp))
    {T : Set (X × Part A (Heap A) (Std.Fml A))} {s : Finset A}
    (ht : Supports (↑s : Set A) T) (hQ : ∀ E, Q E ⊆ T) :
    Correct root (startKnown c m D) g (Machine.plus T) :=
  Proofs.supported_correct hw hj hv hd hs ht hQ

/-- Names in the post need no support bound for certification or
freedom from reachable faults. -/
theorem closed_safe (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hd : insert root (supp m.heap) ⊆ D)
    (hs : (Std.model A).Mt.SafeD (Std.thr A).sem Q (fun _ => ∅) D c (h, emp)) :
    Certified root (startKnown c m D) ∧ ¬ Faults root (startKnown c m D) :=
  Proofs.closed_safe hw hj hv hd hs

/-- Threads §3 permits posts monotone in knowledge. Every RA exit from
a closed program has the very same names, main result and live heap
as a completed annotated pool run satisfying that post. -/
theorem closed_exit (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hd : insert root (supp m.heap) ⊆ D)
    (hs : (Std.model A).Mt.SafeD (Std.thr A).sem Q (fun _ => ∅) D c (h, emp)) (hQ : Monotone Q)
    {x : X} {d : Config A X} (he : Exits root (startKnown c m D) B x d) :
    d.known = D ∪ B ∧ Disjoint B D ∧ ∃ σ p,
      Pool.RunG (Std.model A).Mt (Std.thr A).sem (g, emp) D (Pool.Cfg.closed root c (h, emp)) B d.known σ ∧
      Pool.Rel (Std.model A).Mt (Std.thr A).sem root (g, emp) d.known d.pool d.mem.heap σ ∧
      σ.pool.dom = ∅ ∧ σ.out.val root = some (x, p) ∧ (x, p) ∈ Q d.known :=
  Proofs.closed_exit hw hj hv hd hs hQ he

end SSA.RALockRegistry
