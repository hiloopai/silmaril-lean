module

public import Silmaril.SSA.RALockTranslation.Alias.Thms
public import Silmaril.SSA.RALockTranslation.Partition.Thms
import Silmaril.Proofs.SSA.RALockTranslation.Execution

/-! Guarded reads in Neel Krishnaswami's local RA machine, §§8.8, 9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine LockNames Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {x l τ n : A} {v : Val A} {F : Fam A Unit (Heap A)}
  {w p q : WStore A (Val A)} {B s : Finset A}

/-- Replay an atomic memory step at the head of a supported RA thread. -/
theorem mem_head (a : (raSig A (Val A)).Act)
    {κ : (raSig A (Val A)).Ret a.kind → Tree (raLockSig A (Val A) One).R X}
    {b : (raSig A (Val A)).Ret a.kind}
    (hs : Supports (↑s : Set A) (Tree.node (R := (raLockSig A (Val A) One).R) (baseAct A _ One a) κ))
    (st : (raW A (Val A)).Step (Tree.op a) p B (Tree.ret b) q) (hd : Disjoint B s) :
    (raLockM A (Val A) One).Step (Tree.node (R := (raLockSig A (Val A) One).R) (baseAct A _ One a) κ) p B (κ b) q :=
  Proofs.mem_head a hs st hd

/-- Take an actual fork step with its bound key outside a prescribed finite set. -/
theorem fork_avoiding (D : Finset A) {U : View A} (hu : w.val.val l = some (.view U)) :
    ∃ n z, Disjoint {n} D ∧ (raW A (Val A)).Step (Tree.op ⟨.fork, l⟩) w {n} (Tree.ret n) z :=
  Proofs.fork_avoiding D hu

/-- Every particular compatible invariant heap with the addressed
cell can supply the reply. The fresh reply key avoids any finite D. -/
theorem guarded_read_exit {h k : Heap A} (hf : F.Determinate) (hk : k ∈ F.sat ())
    (hp : p ∈ scA τ h.val) (hq : q ∈ scA l k.val) (hj : Join p q w)
    (hx : (h.union k).val x = some v) (D : Finset A) :
    ∃ n z, Disjoint {n} D ∧ z ∈ scA n h.val ∧
      (raLockM A (Val A) One).Exits
        (locked (El := One) (i := ()) (resource l F) l (headRead x) τ) p {n} (v, n) z :=
  Proofs.guarded_read_exit hf hk hp hq hj hx D

/-- A missing cell in one compatible acquisition suffices for a
reachable fault, even if other acquisitions would succeed. -/
theorem guarded_read_fault {h k : Heap A} (hf : F.Determinate) (hk : k ∈ F.sat ())
    (hp : p ∈ scA τ h.val) (hq : q ∈ scA l k.val) (hj : Join p q w)
    (hx : (h.union k).val x = none) :
    (raLockM A (Val A) One).Faults (locked (El := One) (i := ()) (resource l F) l (headRead x) τ) p :=
  Proofs.guarded_read_fault hf hk hp hq hj hx

end SSA.RALockTranslation
