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
