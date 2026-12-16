module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms

/-! # Inverting instructions in the caller's full Core context -/

namespace Silmaril.Wasm.Execution.ForthEngine.Memory.Proofs

open Core Numerics Register
open SingleThreaded.Det (Head)

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {x : MemIdx} {ma : Nat} {mi : MemInst} {vs : List Val} {rest : List Admin} {z : Config H}

public theorem size (hm : s.mem? f x = some (ma, mi)) (ha : mi.type.address = .i32) :
    Forced P host ⟨s, f, vals vs ++ .plain (.memorySize x) :: rest⟩
      ⟨s, f, vals vs ++ constI32 (BitVec.ofNat 32 mi.pages) :: rest⟩ := by
  have h := MemoryStep.size (P := P) hm
  rw [ha] at h
  have hh : Head P s f [] (.plain (.memorySize x)) ⟨s, f, [constI32 (BitVec.ofNat 32 mi.pages)]⟩ :=
    .memory h
  simpa only [List.append_nil, List.append_assoc, List.singleton_append] using
    Forced.head (host := host) (vs := vs) (rest := rest) (by intro h; cases h) (by trivial) hh

public theorem growStep (hm : s.mem? f x = some (ma, mi)) (d : Cell) :
    Step P host ⟨s, f, vals (vs ++ [.i32 d]) ++ .plain (.memoryGrow x) :: rest⟩ z ↔
      (∃ out, mi.grow? d.toNat = some out ∧ P.growMaySucceed .memory ma mi.pages d.toNat ∧
        z = ⟨s.setMem ma out, f, vals vs ++ constI32 (BitVec.ofNat 32 mi.pages) :: rest⟩) ∨
      ((P.growMayFail .memory ma mi.pages d.toNat ∨ mi.grow? d.toNat = none) ∧
        z = ⟨s, f, vals vs ++ constI32 (-1) :: rest⟩) := by
  constructor
  · intro step
    have inert := Logic.Hoare.inert_of_fam (i := .memoryGrow x) (by intro h; cases h)
    obtain ⟨us, args, c, eq, head, rfl⟩ := SingleThreaded.inert_head_inv inert.1 inert.2.1 inert.2.2 step
    obtain ⟨a, n, ma', mi', rfl, hm', outcomes⟩ := Logic.Hoare.head_memoryGrow head
    obtain ⟨rfl, hn⟩ := List.append_inj' eq rfl
    obtain ⟨rfl, hv⟩ := Logic.Hoare.addr_arg_inj (a := .i32) (List.singleton_inj.mp hn).symm
    obtain rfl := eq_of_heq hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hm'.symm.trans hm))
    rcases outcomes with ⟨out, hg, hp, rfl⟩ | ⟨bad, rfl⟩
    · exact .inl ⟨out, hg, hp, by simp only [List.append_assoc, List.singleton_append]; rfl⟩
    · exact .inr ⟨bad, by simp only [List.append_assoc, List.singleton_append]; rfl⟩
  · rintro (⟨out, hg, hp, rfl⟩ | ⟨bad, rfl⟩)
    · have step := Step.memory (host := host) (.growSucceed (a := .i32) (n := d) hm hg hp)
      simpa only [vals_append, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using!
        Sim.Step.append_right (Sim.Step.vals_left step vs) rest
    · have step := Step.memory (host := host) (.growFail (a := .i32) (n := d) hm bad)
      simpa only [vals_append, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using!
        Sim.Step.append_right (Sim.Step.vals_left step vs) rest

public theorem growRun (hm : s.mem? f x = some (ma, mi)) (d : Cell)
    (quiet : ∀ y, ¬ Step P host z y) :
    Steps P host ⟨s, f, vals (vs ++ [.i32 d]) ++ .plain (.memoryGrow x) :: rest⟩ z ↔
      (∃ out, mi.grow? d.toNat = some out ∧ P.growMaySucceed .memory ma mi.pages d.toNat ∧
        Steps P host ⟨s.setMem ma out, f, vals vs ++ constI32 (BitVec.ofNat 32 mi.pages) :: rest⟩ z) ∨
      ((P.growMayFail .memory ma mi.pages d.toNat ∨ mi.grow? d.toNat = none) ∧
        Steps P host ⟨s, f, vals vs ++ constI32 (-1) :: rest⟩ z) := by
  have inv {c} := growStep (P := P) (host := host) (vs := vs) (rest := rest) (z := c) hm d
  constructor
  · intro run
    rcases run.cases_head with rfl | ⟨c, first, tail⟩
    · rcases Logic.Hoare.grow_progress P .memory ma mi.pages d.toNat (mi.grow? d.toNat) with
        ⟨out, hg, hp⟩ | bad
      · exact (quiet _ (inv.mpr (.inl ⟨out, hg, hp, rfl⟩))).elim
      · exact (quiet _ (inv.mpr (.inr ⟨bad, rfl⟩))).elim
    · rcases inv.mp first with ⟨out, hg, hp, rfl⟩ | ⟨bad, rfl⟩
      · exact .inl ⟨out, hg, hp, tail⟩
      · exact .inr ⟨bad, tail⟩
  · rintro (⟨out, hg, hp, next⟩ | ⟨bad, next⟩)
    · exact .head (inv.mpr (.inl ⟨out, hg, hp, rfl⟩)) next
    · exact .head (inv.mpr (.inr ⟨bad, rfl⟩)) next

end Silmaril.Wasm.Execution.ForthEngine.Memory.Proofs
