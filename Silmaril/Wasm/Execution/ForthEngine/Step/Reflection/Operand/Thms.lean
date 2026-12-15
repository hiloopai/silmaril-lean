module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Reflection.Operand

/-! # Forced Core evaluation of resident Forth operands and writes -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Reflection

open Core Numerics
open Register (Forced)

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f : Frame}
  {vs xs ys : List Val} {rest : List Admin} {e : Expr}

/-- Lift a successful straight-line execution with operands `xs` under an
arbitrary stack prefix and continuation. No determinism of the profile or host is required. -/
theorem scalar_steps_forced (he : ∀ i ∈ e, Scalar i)
    (h : Steps P host ⟨s, f, vals xs ++ expression e⟩ ⟨t, f, vals ys⟩) :
    Forced P host ⟨s, f, vals (vs ++ xs) ++ expression e ++ rest⟩
      ⟨t, f, vals (vs ++ ys) ++ rest⟩ :=
  Proofs.scalar_steps_forced he h

/-- Successful evaluation forces exactly the same store and values in any sequence. -/
theorem scalar_forced (he : ∀ i ∈ e, Scalar i) (h : EvalExpr P host s f e t f ys) :
    Forced P host ⟨s, f, vals vs ++ expression e ++ rest⟩ ⟨t, f, vals (vs ++ ys) ++ rest⟩ := by
  simpa only [List.append_nil] using scalar_steps_forced (xs := []) (vs := vs) (rest := rest) he h

variable {ma : Nat} {mi out : MemInst} {im : Image} {args : List Cell} {ws : List Write}

/-- Safe operands can be cancelled from any execution to a non-stepping endpoint. -/
theorem term_forced {t : Term}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : t.safe im args mi.pages) :
    Forced P host ⟨s, f, vals vs ++ expression t.emit ++ rest⟩
      ⟨s, f, vals (vs ++ [.i32 (t.eval im args)]) ++ rest⟩ :=
  scalar_forced (Proofs.term_scalar t) (term_eval hm hp hmax hl ha safe)

theorem compare_forced (op : Rel) {x y : Term}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (hx : x.safe im args mi.pages) (hy : y.safe im args mi.pages) :
    Forced P host ⟨s, f, vals vs ++ expression (compare op x y) ++ rest⟩
      ⟨s, f, vals (vs ++ [.i32 (bool32 (op.test (x.eval im args) (y.eval im args)))]) ++ rest⟩ :=
  scalar_forced (Proofs.compare_scalar op x y) (compare_eval op hm hp hmax hl ha hx hy)

theorem dest_forced {t : Dest}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : t.safe im args mi.pages) :
    Forced P host ⟨s, f, vals vs ++ expression t.emit ++ rest⟩
      ⟨s, f, vals (vs ++ [.i32 (BitVec.ofNat 32 (t.eval im args).address)]) ++ rest⟩ :=
  scalar_forced (Proofs.dest_scalar t) (dest_eval hm hp hmax hl ha safe)

/-- Force the full snapshot before the first store, even when destinations alias. -/
theorem prepare_forced
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (hw : WritesSafe im args mi.pages ws) :
    Forced P host ⟨s, f, vals vs ++ expression (prepare ws) ++ rest⟩
      ⟨s, f, vals (vs ++ prepared (snapshot im args ws)) ++ rest⟩ :=
  scalar_forced (Proofs.prepare_scalar ws) (prepare_eval hm hp hmax hl ha hw)

/-- Force a successful commit to the precise output memory and status zero. -/
theorem write_forced
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (hw : WritesSafe im args mi.pages ws) (he : writeMem mi (snapshot im args ws) = some out) :
    Forced P host ⟨s, f, vals vs ++ expression (writeBody ws) ++ rest⟩
      ⟨s.setMem ma out, f, vals (vs ++ [.i32 0]) ++ rest⟩ :=
  scalar_forced (Proofs.write_scalar ws) (write_eval hm hp hmax hl ha hw he)

end Silmaril.Wasm.Execution.ForthEngine.Step.Reflection
