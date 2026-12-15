module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Write.Execution

/-! The Core prefix is independent of any later reductions. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Proofs

open Core Numerics Register
open SingleThreaded.Det (Head)

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {inputs : Nat}

private theorem write_one_forced :
    Transfer (fun x y => Core.Step P host x y ∧ ∀ z, Core.Step P host x z → z = y) ma inputs := by
  intro s f mi im i y b mem rep local0 fits hw vs rest
  let g := f.setLocal ⟨0⟩ (.i32 y)
  let d := Step.Dest.slot .data (slot inputs i)
  let a := BitVec.ofNat 32 (d.eval im []).address
  let suffix := [.plain (.localGet ⟨0⟩), .plain Step.store32] ++ rest
  have set : Head P s f [.i32 y] (.plain (.localSet ⟨0⟩)) ⟨s, g, []⟩ :=
    .variable (.localSet (x := ⟨0⟩) local0)
  have save := Forced.head (host := host) (vs := vs)
    (rest := expression d.emit ++ suffix) (by decide) (by trivial) set
  have address := Step.Reflection.dest_forced (P := P) (host := host) (f := g)
    (t := d) (args := []) (vs := vs) (rest := suffix) mem rep.positive rep.limit
    (fun _ h => rep.load h) rfl ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩, fits⟩
  have lookup : g.local? ⟨0⟩ = some (some (.i32 y)) := List.getElem?_set_self local0
  have get : Head P s g [] (.plain (.localGet ⟨0⟩)) ⟨s, g, vals [.i32 y]⟩ :=
    .variable (.localGet lookup)
  have store : Head P s g [.i32 a, .i32 y] (.plain Step.store32)
      ⟨s.setMem ma { mi with bytes := b }, g, []⟩ :=
    .memory (store32 (f := g) mem rep fits hw)
  have read := Forced.head (host := host) (vs := vs ++ [.i32 a])
    (rest := .plain Step.store32 :: rest) (by decide) (by trivial) get
  have write := Forced.head (host := host) (vs := vs) (rest := rest) (by decide) (by trivial) store
  simp only [suffix, vals_append, List.append_nil, List.append_assoc] at save address read write
  have run := save.trans (address.trans (read.trans write))
  simpa only [Forced, expression, vals, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_assoc] using run

theorem forced {ys : List Cell} {vs : List Val} {rest : List Admin} {out : MemInst}
    (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (local0 : 0 < f.locals.length)
    (fits : ∀ i < ys.length, (Loc.slot .data
      (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).fits mi.pages)
    (hw : applyMem? (im (.hdr .sp) - BitVec.ofNat 32 inputs) mi ys = some out) :
    Forced P host ⟨s, f, vals vs ++ vals (Words.operands ys) ++ expression (emit inputs ys.length) ++ rest⟩
      ⟨s.setMem ma out, applyFrame f ys, vals vs ++ rest⟩ := by
  obtain ⟨m, hm, _, _, _, run⟩ := write_all (write_one_forced (P := P) (host := host)) mem rep local0 fits
  obtain rfl := Option.some.inj (hm.symm.trans hw)
  exact run vs rest

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Proofs
