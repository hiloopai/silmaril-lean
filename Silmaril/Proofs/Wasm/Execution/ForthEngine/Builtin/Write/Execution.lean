module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Concrete
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.Core.Step
import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Wasm.Execution.ForthEngine.Step.Thms
import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms

/-! Consume reversed Wasm results one at a time in the returned store. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {inputs : Nat}

/-- One result can be consumed above arbitrary operands and before any suffix. -/
@[expose] def Transfer (R : Config H → Config H → Prop) (ma inputs : Nat) : Prop :=
  ∀ {s : Store H} {f : Frame} {mi : MemInst} {im : Image} {i : Nat} {y : Cell} {b : ByteArray}
    (_ : s.mem? f ⟨0⟩ = some (ma, mi)) (_ : Memory.Rep mi im)
    (_ : 0 < f.locals.length)
    (_ : (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).fits mi.pages)
    (_ : Execution.Memory.store mi.bytes
      (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).address
      (count := 4) y = some b) (vs : List Val) (rest : List Admin),
    Relation.ReflTransGen R ⟨s, f, vals vs ++ vals [.i32 y] ++ expression ([.localSet ⟨0⟩] ++
      (Step.Dest.slot .data (slot inputs i)).emit ++ [.localGet ⟨0⟩, Step.store32]) ++ rest⟩
      ⟨s.setMem ma { mi with bytes := b }, f.setLocal ⟨0⟩ (.i32 y), vals vs ++ rest⟩

theorem store32 {q : Loc} {y : Cell} {b : ByteArray}
    (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (fits : q.fits mi.pages) (hw : Execution.Memory.store mi.bytes q.address (count := 4) y = some b) :
    Core.MemoryStep P ⟨s, f, vals [.i32 (BitVec.ofNat 32 q.address), .i32 y] ++ [.plain Step.store32]⟩
      ⟨s.setMem ma { mi with bytes := b }, f, []⟩ := by
  refine .storeIntVal (t := .i32) (a := .i32) (arg := ⟨2, 0⟩)
    (i := BitVec.ofNat 32 q.address) (c := y) mem ?_
  change Execution.Memory.store mi.bytes (BitVec.ofNat 32 q.address).toNat (count := 4)
    (y.setWidth 32) = some b
  rw [BitVec.setWidth_eq, Loc.address_toNat rep.limit fits]
  exact hw

private theorem write_one : Transfer (Core.Step P host) ma inputs := by
  intro s f mi im i y b mem rep local0 fits hw vs rest
  let g := f.setLocal ⟨0⟩ (.i32 y)
  let d := Step.Dest.slot .data (slot inputs i)
  let a := BitVec.ofNat 32 (d.eval im []).address
  have lookup : g.local? ⟨0⟩ = some (some (.i32 y)) := List.getElem?_set_self local0
  have save : Steps P host ⟨s, f, [(Val.i32 y).toAdmin, .plain (.localSet ⟨0⟩)]⟩
      ⟨s, g, []⟩ := (Core.Step.variable (.localSet (x := ⟨0⟩) local0)).steps
  have addr : EvalExpr P host s g d.emit s g [.i32 a] :=
    Step.dest_eval (args := []) mem rep.positive rep.limit (fun _ h => rep.load h) rfl
      ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩, fits⟩
  have read : Steps P host ⟨s, g, [.plain (.localGet ⟨0⟩)]⟩
      ⟨s, g, [(Val.i32 y).toAdmin]⟩ := (Core.Step.variable (.localGet lookup)).steps
  have write : Steps P host
      ⟨s, g, vals [.i32 a] ++ [(Val.i32 y).toAdmin, .plain Step.store32]⟩
      ⟨s.setMem ma { mi with bytes := b }, g, []⟩ :=
    (Core.Step.memory (store32 (f := g) mem rep fits hw)).steps
  have h₁ := Steps.ctxtInstrs (vs := [])
    (rest := expression d.emit ++ [.plain (.localGet ⟨0⟩), .plain Step.store32]) save
  have h₂ := Steps.ctxtInstrs (vs := []) (rest := [.plain (.localGet ⟨0⟩), .plain Step.store32]) addr
  have h₃ := Steps.ctxtInstrs (vs := [.i32 a]) (rest := [.plain Step.store32]) read
  have run := Steps.ctxtInstrs (vs := vs) (rest := rest) (h₁.trans (h₂.trans (h₃.trans write)))
  simpa only [expression, vals, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using run

/-- Shared memory induction for both forward and forced execution. -/
theorem write_all {R : Config H → Config H → Prop} {ys : List Cell}
    (one : Transfer R ma inputs)
    (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (local0 : 0 < f.locals.length)
    (fits : ∀ i < ys.length, (Loc.slot .data
      (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).fits mi.pages) :
    ∃ mi', applyMem? (im (.hdr .sp) - BitVec.ofNat 32 inputs) mi ys = some mi' ∧
      mi'.type = mi.type ∧ mi'.pages = mi.pages ∧
      Memory.Rep mi' (apply (im (.hdr .sp) - BitVec.ofNat 32 inputs) im ys) ∧
      ∀ vs rest, Relation.ReflTransGen R
        ⟨s, f, vals vs ++ vals (Words.operands ys) ++ expression (emit inputs ys.length) ++ rest⟩
        ⟨s.setMem ma mi', applyFrame f ys, vals vs ++ rest⟩ := by
  induction ys generalizing s f mi im with
  | nil =>
    refine ⟨mi, rfl, rfl, rfl, rep, ?_⟩
    obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp (Store.mem?_spec mem).2
    rw [Store.setMem, List.set_getElem_self hm]
    intro vs rest
    simp only [applyFrame, Words.operands, List.reverse_nil, List.map_nil, List.length_nil,
      emit, vals, expression, List.append_nil]
    exact .refl
  | cons y ys ih =>
    have fit := fits ys.length (Nat.lt_succ_self _)
    obtain ⟨b, hw, rep', sz⟩ := rep.store fit y
    let q := Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 ys.length)
    let m := { mi with bytes := b }
    let g := f.setLocal ⟨0⟩ (.i32 y)
    have hp : m.pages = mi.pages := by simp [MemInst.pages, m, sz]
    have hm : (s.setMem ma m).mem? g ⟨0⟩ = some (ma, m) := by
      obtain ⟨hf, hs⟩ := Store.mem?_spec mem
      obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hs
      simp [Store.mem?, Store.setMem, g, Frame.setLocal, hf, List.getElem?_set_self h]
    have hl : 0 < g.locals.length := by simpa [g, Frame.setLocal] using local0
    have he : (im.put q y) (.hdr .sp) = im (.hdr .sp) := Image.put_other _ _ (by simp [q])
    obtain ⟨out, ho, ht, hn, hr, tail⟩ := ih (im := im.put q y) hm rep' hl (by
      rw [he, hp]; exact fun i hi => fits i (Nat.lt_succ_of_lt hi))
    rw [he] at ho hr
    rw [apply_cons]
    refine ⟨out, ?_, ht, hn.trans hp, hr, ?_⟩
    · simp only [applyMem?, writes_cons, Step.writeMem, hw]
      exact ho
    · intro vs rest
      have head := one mem rep local0 fit hw (vs ++ Words.operands ys) (expression (emit inputs ys.length) ++ rest)
      specialize tail vs rest
      simp only [vals_append, List.append_assoc] at head tail
      have run := head.trans tail
      simpa only [applyFrame, Words.operands, List.reverse_cons, List.map_append,
        List.map_singleton, List.length_cons, emit, vals_append, expression, Store.setMem,
        List.set_set, List.append_assoc] using run

theorem steps {ys : List Cell}
    (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (local0 : 0 < f.locals.length)
    (fits : ∀ i < ys.length, (Loc.slot .data
      (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).fits mi.pages) :
    ∃ mi', applyMem? (im (.hdr .sp) - BitVec.ofNat 32 inputs) mi ys = some mi' ∧
      mi'.type = mi.type ∧ mi'.pages = mi.pages ∧
      Memory.Rep mi' (apply (im (.hdr .sp) - BitVec.ofNat 32 inputs) im ys) ∧
      Steps P host ⟨s, f, vals (Words.operands ys) ++ expression (emit inputs ys.length)⟩
        ⟨s.setMem ma mi', applyFrame f ys, []⟩ := by
  obtain ⟨m, hw, ht, hp, hr, run⟩ := write_all (write_one (P := P) (host := host)) mem rep local0 fits
  exact ⟨m, hw, ht, hp, hr, by simpa [Steps, vals] using run [] []⟩

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Proofs
