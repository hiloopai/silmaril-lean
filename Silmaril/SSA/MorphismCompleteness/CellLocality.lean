module

public import Silmaril.SSA.MorphismCompleteness.CellExchange

import Silmaril.Proofs.SSA.MorphismCompleteness.CellLocality

/-!
# Nonfreeing, locality and nominal outcomes of reserved cells

New proofs for Neel Krishnaswami's §5.1, C1. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap

open _root_.SSA Nom SepAlg Ref Std HeapTypicality Machine
open HeapTypicality.Reserved (encode decode cell implementation)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

local notation "J" => Implementation.model (implementation N)

/-- Physical encoding preserves the names of the logical contents. -/
theorem support (v : Val N) : supp (𝔸 := N) (encode v) = supp v :=
  Proofs.support v

/-- Every outcome of a nonfresh operation is unrestricted, even away
from its specification precondition (last clause of I5). -/
theorem noPrivate (f : SEOp) (a : (J).ty (sig.esrc f)) (hf : f ≠ .alloc)
    {w : Heap N} {O : Set (Res N ((J).ty (sig.etrg f) × Heap N))}
    (h : (J).mach.step ⟨f, a⟩ w = some O) {o} (ho : o ∈ O) :
    ∃ x u, o = Res.mk ∅ (x, u) :=
  Proofs.noPrivate f a hf h ho

/-- Only free can release an address. This includes arbitrary
representatives of an allocation exit. -/
theorem domain (f : SEOp) (v : (J).ty (sig.esrc f)) (hf : f ≠ .free)
    {w u : Heap N} {B : Finset N} {x : (J).ty (sig.etrg f)}
    (ex : (J).M.Exits ((J).act f v) w B x u) :
    w.dom ⊆ u.dom :=
  Proofs.domain f v hf ex

theorem fit (f : SEOp) (v : (J).ty (sig.esrc f)) (hf : f ≠ .free) :
    ResourceLaws.ReflectsFit J ⟨.inl f, v⟩ :=
  Proofs.fit f v hf

theorem locality : LocalOutcomes.I9 (Reserved.specs N) :=
  LocalOutcomes.i9_of_localAct Reserved.equivariant Heap.w1 Reserved.spec_valid Reserved.localAct

end Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap
