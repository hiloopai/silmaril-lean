module

public import Silmaril.SSA.MorphismCompleteness.CellExchange

/-!
# Nonfreeing, locality and nominal outcomes of reserved cells

New proofs for Neel Krishnaswami's §5.1, C1. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs

open _root_.SSA Nom SepAlg Ref Std HeapTypicality Machine
open HeapTypicality.Reserved (encode decode cell implementation)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

local notation "J" => Implementation.model (implementation N)

/-- Physical encoding preserves the names of the logical contents. -/
theorem support (v : Val N) : supp (𝔸 := N) (encode v) = supp v := by
  cases v <;> simp [encode, Val.supp_num]

theorem standardNoPrivate (f : SEOp) (a : (Std.model N).ty (sig.esrc f)) (hf : f ≠ .alloc)
    {w : Heap N} {O : Set (Res N ((Std.model N).ty (sig.etrg f) × Heap N))}
    (h : (Std.mach N).step ⟨f, a⟩ w = some O) {o} (ho : o ∈ O) :
    ∃ x u, o = Res.mk ∅ (x, u) := by
  cases f with
  | alloc => exact (hf rfl).elim
  | read =>
    obtain ⟨b, rfl⟩ := Std.readOnly_read a w O h
    exact ⟨b, w, ho⟩
  | write =>
    obtain ⟨l, v⟩ := a
    rw [Std.step_write, ite_eq_left (Std.write_ne_none (h.trans_ne (Option.some_ne_none _)))] at h
    rw [← Option.some.inj h] at ho
    exact ⟨_, _, ho⟩
  | free =>
    rw [Std.step_free, ite_eq_left (Std.free_ne_none (h.trans_ne (Option.some_ne_none _)))] at h
    rw [← Option.some.inj h] at ho
    exact ⟨_, _, ho⟩
  | ch =>
    rw [Std.step_ch] at h
    rw [← Option.some.inj h] at ho
    rcases ho with h | h <;> exact ⟨_, w, h⟩

/-- Every outcome of a nonfresh operation is unrestricted, even away
from its specification precondition (last clause of I5). -/
theorem noPrivate (f : SEOp) (a : (J).ty (sig.esrc f)) (hf : f ≠ .alloc)
    {w : Heap N} {O : Set (Res N ((J).ty (sig.etrg f) × Heap N))}
    (h : (J).mach.step ⟨f, a⟩ w = some O) {o} (ho : o ∈ O) :
    ∃ x u, o = Res.mk ∅ (x, u) := by
  cases f with
  | alloc => exact (hf rfl).elim
  | read =>
    obtain ⟨b, rfl⟩ := Reserved.readOnly a w O h
    exact ⟨b, w, ho⟩
  | write =>
    obtain ⟨l, v⟩ := a
    exact standardNoPrivate .write (l, encode v) hf h ho
  | free => exact standardNoPrivate .free a hf h ho
  | ch => exact standardNoPrivate .ch a hf h ho

/-- Only free can release an address. This includes arbitrary
representatives of an allocation exit. -/
theorem domain (f : SEOp) (v : (J).ty (sig.esrc f)) (hf : f ≠ .free)
    {w u : Heap N} {B : Finset N} {x : (J).ty (sig.etrg f)}
    (ex : (J).M.Exits ((J).act f v) w B x u) :
    w.dom ⊆ u.dom := by
  obtain ⟨O, st, hm, sub, ha, hw⟩ := exits_op_iff.mp ex
  rw [ActSig.supp_act] at ha
  cases f with
  | free => exact (hf rfl).elim
  | read =>
    obtain ⟨b, eq⟩ := Reserved.readOnly v w O st
    rw [eq] at hm
    rw [Prod.mk.inj (Res.eq_of_mk_eq_mk_empty hm).1 |>.2]
  | write =>
    obtain ⟨l, y⟩ := v
    change (mach N).step ⟨SEOp.write, (l, encode y)⟩ w = _ at st
    rw [(Std.write_mem (Std.write_ne_none (st.trans_ne (Option.some_ne_none _))) st hm sub).2, Heap.set_dom]
    exact Finset.subset_insert _ _
  | alloc =>
    change (mach N).step ⟨SEOp.alloc, encode v⟩ w = _ at st
    rw [(Std.alloc_mem st hm sub (by rw [support]; exact ha) hw).2.2.2, Heap.set_dom]
    exact Finset.subset_insert _ _
  | ch =>
    change (mach N).step ⟨SEOp.ch, v⟩ w = _ at st
    rw [Std.step_ch] at st
    rw [← Option.some.inj st] at hm
    rcases hm with h | h <;> rw [Prod.mk.inj (Res.eq_of_mk_eq_mk_empty h).1 |>.2]

theorem fit (f : SEOp) (v : (J).ty (sig.esrc f)) (hf : f ≠ .free) :
    ResourceLaws.ReflectsFit J ⟨.inl f, v⟩ := by
  intro w B x u ex q t j
  exact ⟨w.union q, (Heap.join_iff.mp j).1.mono_left (domain f v hf ex), rfl⟩

end Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs
