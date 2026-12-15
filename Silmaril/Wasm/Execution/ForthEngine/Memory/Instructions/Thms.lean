module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Memory.Instructions

/-! # Exact Wasm memory instructions under a value prefix and an arbitrary continuation -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {x : MemIdx} {ma : Nat} {mi : MemInst} {vs : List Val} {rest : List Admin} {z : Config H}

/-- The size instruction is forced in every profile. -/
theorem size_forced (hm : s.mem? f x = some (ma, mi)) (ha : mi.type.address = .i32) :
    Forced P host ⟨s, f, vals vs ++ .plain (.memorySize x) :: rest⟩
      ⟨s, f, vals vs ++ constI32 (BitVec.ofNat 32 mi.pages) :: rest⟩ :=
  Proofs.size hm ha

/-- All and only the next steps allowed by the declared limits and the profile. -/
theorem grow_step_iff (hm : s.mem? f x = some (ma, mi)) (d : Cell) :
    Step P host ⟨s, f, vals (vs ++ [.i32 d]) ++ .plain (.memoryGrow x) :: rest⟩ z ↔
      (∃ out, mi.grow? d.toNat = some out ∧ P.growMaySucceed .memory ma mi.pages d.toNat ∧
        z = ⟨s.setMem ma out, f, vals vs ++ constI32 (BitVec.ofNat 32 mi.pages) :: rest⟩) ∨
      ((P.growMayFail .memory ma mi.pages d.toNat ∨ mi.grow? d.toNat = none) ∧
        z = ⟨s, f, vals vs ++ constI32 (-1) :: rest⟩) :=
  Proofs.growStep hm d

/-- Cancel the growth instruction on the way to any irreducible endpoint. -/
theorem grow_seq_iff (hm : s.mem? f x = some (ma, mi)) (d : Cell)
    (quiet : ∀ y, ¬ Step P host z y) :
    Steps P host ⟨s, f, vals (vs ++ [.i32 d]) ++ .plain (.memoryGrow x) :: rest⟩ z ↔
      (∃ out, mi.grow? d.toNat = some out ∧ P.growMaySucceed .memory ma mi.pages d.toNat ∧
        Steps P host ⟨s.setMem ma out, f, vals vs ++ constI32 (BitVec.ofNat 32 mi.pages) :: rest⟩ z) ∨
      ((P.growMayFail .memory ma mi.pages d.toNat ∨ mi.grow? d.toNat = none) ∧
        Steps P host ⟨s, f, vals vs ++ constI32 (-1) :: rest⟩ z) :=
  Proofs.growRun hm d quiet

/-- An update at one store address leaves every other memory unchanged. -/
theorem other_memory (s : Store H) (out : MemInst) {a : Nat} (ne : ma ≠ a) :
    (s.setMem ma out).mems[a]? = s.mems[a]? := by
  simp [Store.setMem, ne]

variable {arg : MemArg} {a v : Cell} {b : ByteArray}

theorem load_forced (hm : s.mem? f x = some (ma, mi))
    (hl : Execution.Memory.load mi.bytes (effAddr a.toNat arg) 4 = some v) :
    Forced P host ⟨s, f, vals (vs ++ [.i32 a]) ++ .plain (.intLoad .i32 none x arg) :: rest⟩
      ⟨s, f, vals vs ++ [constI32 v] ++ rest⟩ := by
  apply Forced.head (by intro h; cases h) (by trivial)
  exact .memory (.loadIntVal (a := .i32) (t := .i32) (i := a) hm hl)

theorem store_forced (hm : s.mem? f x = some (ma, mi))
    (hw : Execution.Memory.store mi.bytes (effAddr a.toNat arg) (count := 4) v = some b) :
    Forced P host ⟨s, f, vals (vs ++ [.i32 a, .i32 v]) ++ .plain (.intStore .i32 none x arg) :: rest⟩
      ⟨s.setMem ma { mi with bytes := b }, f, vals vs ++ rest⟩ := by
  rw [← List.append_nil (vals vs)]
  apply Forced.head (by intro h; cases h) (by trivial)
  exact .memory (.storeIntVal (a := .i32) (t := .i32) (i := a) hm hw)

theorem load_oob_forced (hm : s.mem? f x = some (ma, mi)) (ho : mi.bytes.size < effAddr a.toNat arg + 4) :
    Forced P host ⟨s, f, vals (vs ++ [.i32 a]) ++ .plain (.intLoad .i32 none x arg) :: rest⟩
      ⟨s, f, vals vs ++ [.trap] ++ rest⟩ := by
  apply Forced.head (by intro h; cases h) (by trivial)
  exact .memory (.loadIntOob (a := .i32) (t := .i32) (i := a) hm ho)

theorem store_oob_forced (hm : s.mem? f x = some (ma, mi)) (ho : mi.bytes.size < effAddr a.toNat arg + 4) :
    Forced P host ⟨s, f, vals (vs ++ [.i32 a, .i32 v]) ++ .plain (.intStore .i32 none x arg) :: rest⟩
      ⟨s, f, vals vs ++ [.trap] ++ rest⟩ := by
  apply Forced.head (by intro h; cases h) (by trivial)
  exact .memory (.storeIntOob (a := .i32) (t := .i32) (i := a) hm ho)

variable {im : Image} {loc : Loc}

/-- Invert a represented load without requiring any particular split
of its address into an i32 base and a static memory offset. -/
theorem Rep.read_forced (h : Rep mi im) (hm : s.mem? f x = some (ma, mi))
    (addr : effAddr a.toNat arg = loc.address) (hf : loc.fits mi.pages) :
    Forced P host ⟨s, f, vals (vs ++ [.i32 a]) ++ .plain (.intLoad .i32 none x arg) :: rest⟩
      ⟨s, f, vals vs ++ [constI32 (im loc)] ++ rest⟩ :=
  load_forced hm (addr.symm ▸ h.load hf)

/-- Every in-bounds store uniquely advances to a new instance with
the same capacity and the updated image. -/
theorem Rep.write_forced (h : Rep mi im) (hm : s.mem? f x = some (ma, mi))
    (addr : effAddr a.toNat arg = loc.address) (hf : loc.fits mi.pages) (v : Cell) :
    ∃ out, Rep out (im.put loc v) ∧ out.pages = mi.pages ∧
      Forced P host ⟨s, f, vals (vs ++ [.i32 a, .i32 v]) ++ .plain (.intStore .i32 none x arg) :: rest⟩
        ⟨s.setMem ma out, f, vals vs ++ rest⟩ := by
  obtain ⟨b, hw, rep, sz⟩ := h.store hf v
  exact ⟨_, rep, by simp only [MemInst.pages, sz], store_forced hm (addr.symm ▸ hw)⟩

end Silmaril.Wasm.Execution.ForthEngine.Memory
