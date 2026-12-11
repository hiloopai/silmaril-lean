module

import Silmaril.Machine.VirtualAddress.Order.Thms

/-! # Lattice computations and empty-set checks -/

open Silmaril.Machine.VirtualAddress

noncomputable example (w : Width) (p : Part) (e : Endpoints) : CompleteLattice (Address w p e) :=
  inferInstance

example : Virt57 ≃ Low57 ⊕ High57 := Address.halvesEquiv .w57 .full
example : Virt48Interior ≃ Low48Interior ⊕ High48Interior :=
  Address.halvesEquiv .w48 .interior

example : Virt64Interior ≃o Low64Interior ⊕ₗ High64Interior :=
  Address.halvesOrderIso .w64 .interior

private def lo : Virt48 := Address.join (.inl (⊤ : Low48))
private def hi : Virt48 := Address.join (.inr (⊥ : High48))

private def extrema (a b : Virt48) : UInt64 × UInt64 := ((a ⊓ b).raw, (a ⊔ b).raw)

example : extrema hi lo = (0x00007fffffffffff, 0xffff800000000000) := by decide +kernel
example : (⊤ : Virt64).raw = -1 ∧ (⊥ : Virt64).raw = 0 := by decide +kernel
example : (⊤ : Virt57Interior).raw = -2 ∧ (⊥ : Virt57Interior).raw = 1 := by decide +kernel
example : (⊤ : Low57Interior).raw = 0x00ffffffffffffff := by decide +kernel
example : (⊥ : High57Interior).raw = 0xff00000000000000 := by decide +kernel

example (s : Set Virt48) :
    (sSup s).toVirt57 = sSup (Virt48.toVirt57 '' s) :=
  Address.widen_sSup (by decide) s

example (a b : Virt64Interior) : (a ⊓ b).toFull = a.toFull ⊓ b.toFull :=
  Address.map_inf Address.interiorEmbedding a b

example (s : Set Virt57Interior) (hs : s.Nonempty) :
    (sInf s).toFull = sInf (Address.toFull '' s) :=
  Address.map_sInf_nonempty Address.interiorEmbedding hs

example : (sSup ∅ : Virt48Interior).toFull ≠ (sSup ∅ : Virt48) := by
  rw [sSup_empty, sSup_empty]
  exact Address.toFull_bot_ne

example : (sInf ∅ : Virt57Interior).toFull ≠ (sInf ∅ : Virt57) := by
  rw [sInf_empty, sInf_empty]
  exact Address.toFull_top_ne
