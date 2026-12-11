module

public import Silmaril.X86.ABI.Bridge.Defs
public import Silmaril.X86.ABI.Contract.Thms
public import Silmaril.X86.Registers

/-! # Subset reads and transport of ABI relations by independent codecs -/

public section
namespace Silmaril.X86.ABI

open Registers (RegisterSet)
open Silmaril.Machine.ArchFragment (SimplyRepresented PartialParse TotalParse PartialRepr)

variable {R : Type} {w : R → Nat}

namespace Bank

variable {pool S T : RegisterSet} (bank : Bank w pool) (s : RegRange w)

theorem bound : s.bits.stop ≤ (bank.name s).width := by
  rw [name, bank.size]
  exact s.bits.valid.2

theorem selection_subset {fine coarse : Footprint w} (h : fine.Refines coarse) :
    (bank.selection coarse).subset (bank.selection fine) := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (of_decide_eq_true hr)
  exact bank.member fine s (h.1.1 hs)

theorem slice_restrict (h : S.subset T) (rs : X86.Registers T) (hs : S (bank.name s) = true) :
    bank.slice s (Silmaril.Machine.ArchFragment.Registers.restrict h rs) hs =
      bank.slice s rs (h _ hs) := rfl

theorem slice_bit (rs : X86.Registers S) (hs : S (bank.name s) = true)
    {i : Nat} (hi : i < s.bits.size) :
    (bank.slice s rs hs).getLsbD i = (rs ⟨bank.name s, hs⟩).getLsbD (s.bits.base + i) := by
  simp [slice, hi]

theorem observe_get {F : Type} [Registers.Implements F pool] (f : F) (fp : Footprint w)
    (hs : s ∈ fp.registers.known) :
    (bank.observe fp f).get s hs =
      bank.slice s (Registers.read pool f) (bank.subset fp _ (bank.member fp s hs)) := rfl

theorem observe_gpr (s : RegRange (fun _ : Reg => 64)) (fp : Footprint (fun _ : Reg => 64))
    (hs : s ∈ fp.registers.known) (st : State) :
    (gprs.observe fp st).get s hs = s.extract st.read := rfl

end Bank

namespace Contract

variable {I B A U V : Type} (c : Contract I B A w) [B -|> U] [A -|> V]
  (i : I) (u : U) (x : c.Arguments i) (v : V) (y : c.ReturnValue i)

theorem viaCodec_iff :
    (c.viaCodec U V).Relates i u x v y ↔
      ∃ b a, SimplyRepresented.Rel b u ∧ SimplyRepresented.Rel a v ∧ c.Relates i b x a y :=
  c.via_relates _ _ i u x v y

theorem viaCodec_partialParse [PartialParse B U] [PartialParse A V] :
    (c.viaCodec U V).Relates i u x v y ↔
      ∃ b a, PartialParse.parse? u = some b ∧ PartialParse.parse? v = some a ∧
        c.Relates i b x a y := by
  simp only [viaCodec_iff, SimplyRepresented.Rel, PartialParse.parse_iff]

theorem viaCodec_partialRepr [PartialRepr B U] [PartialRepr A V] :
    (c.viaCodec U V).Relates i u x v y ↔
      ∃ b a, PartialRepr.repr? b = some u ∧ PartialRepr.repr? a = some v ∧
        c.Relates i b x a y := by
  simp only [viaCodec_iff, SimplyRepresented.Rel, PartialRepr.repr_iff]

theorem viaCodec_totalParse [TotalParse B U] [TotalParse A V] :
    (c.viaCodec U V).Relates i u x v y ↔
      c.Relates i (TotalParse.parse u) x (TotalParse.parse v) y := by
  simp [viaCodec_iff, SimplyRepresented.Rel, ← TotalParse.parse_iff]

end Contract
end Silmaril.X86.ABI
