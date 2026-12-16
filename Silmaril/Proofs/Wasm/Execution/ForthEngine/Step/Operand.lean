module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Operand
public import Silmaril.Wasm.Execution.Core.Step
import Silmaril.Wasm.Execution.ForthEngine.Thms
import Silmaril.Wasm.Execution.Core.Properties

/-! Integer operands and checked loads in an arbitrary engine frame. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {s s' s'' : Store H} {f f' f'' : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {args : List Cell}

theorem pre {e rest : Expr} {vs : List Val} {dest : Config H}
    (h : EvalExpr P host s f e s' f' vs)
    (k : Steps P host ⟨s', f', vals vs ++ expression rest⟩ dest) :
    Steps P host ⟨s, f, expression (e ++ rest)⟩ dest := by
  apply Relation.ReflTransGen.trans _ k
  simpa [expression, vals] using (Steps.ctxtInstrs (vs := []) (rest := expression rest) h)

theorem seq {e e' : Expr} {vs vs' : List Val}
    (h : EvalExpr P host s f e s' f' vs) (k : EvalExpr P host s' f' e' s'' f'' vs') :
    EvalExpr P host s f (e ++ e') s'' f'' (vs ++ vs') := by
  apply pre h
  simpa using (Steps.ctxtInstrs (vs := vs) (rest := []) k)

private theorem const (x : Cell) : EvalExpr P host s f [.intConst .i32 x] s f [.i32 x] := .refl

private theorem bin {e e' : Expr} {x y z : Cell} {op : IntBinOp}
    (h : EvalExpr P host s f e s f [.i32 x]) (k : EvalExpr P host s f e' s f [.i32 y])
    (hop : intBinOp .i32 op x y = .ok z) :
    EvalExpr P host s f (e ++ e' ++ [.intBinOp .i32 op]) s f [.i32 z] :=
  pre (seq h k) (Core.Step.numeric (.intBinOp hop)).steps

private theorem bin_ok (op : Bin) {x y : Cell} (ok : op.allowed x y) :
    intBinOp .i32 op.op x y = .ok (op.apply x y) := by
  cases op <;> try rfl
  · change (if y = 0 then _ else if x = 0x80000000 ∧ y = -1 then _ else _) = _
    rw [ite_eq_right ok.1, ite_eq_right ok.2]; rfl
  · change (if y = 0 then _ else _) = _
    rw [ite_eq_right ok]; rfl

private theorem slot_addr (l : Lane) {i : Cell} {idx : Expr}
    (h : EvalExpr P host s f idx s f [.i32 i]) :
    EvalExpr P host s f (slotAddr l idx) s f [.i32 (BitVec.ofNat 32 (Loc.slot l i).address)] := by
  have he : (Loc.slot l i).address = i.toNat * 16 + (16 + l.offset) := by
    simp only [Loc.address]
    omega
  rw [he, BitVec.ofNat_add, BitVec.ofNat_mul]
  have mul := bin h (const 16) (op := .mul) (z := i * 16) rfl
  have add := bin mul (const (BitVec.ofNat 32 (16 + l.offset)))
    (op := .add) (z := i * 16 + BitVec.ofNat 32 (16 + l.offset)) rfl
  simp only [slotAddr, List.append_assoc, List.cons_append, List.nil_append] at add ⊢
  simp at add ⊢
  exact add

private theorem load {q : Loc} {addr : Expr}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hmax : mi.pages ≤ 65536)
    (hf : q.fits mi.pages) (hl : Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : EvalExpr P host s f addr s f [.i32 (BitVec.ofNat 32 q.address)]) :
    EvalExpr P host s f (addr ++ [load32]) s f [.i32 (im q)] := by
  apply pre ha
  have h := Loc.address_toNat hmax hf
  have hr := MemoryStep.loadIntVal (P := P) (t := .i32) (a := .i32)
    (arg := ⟨2, 0⟩) (i := BitVec.ofNat 32 q.address) (c := im q) hm (by
      change Execution.Memory.load mi.bytes (BitVec.ofNat 32 q.address).toNat 4 = some (im q)
      rw [h]; exact hl)
  change MemoryStep P _ ⟨s, f, [constI32 ((im q).setWidth 32)]⟩ at hr
  simp at hr
  exact (Core.Step.memory hr).steps

theorem term_eval {t : Term}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : t.safe im args mi.pages) :
    EvalExpr P host s f t.emit s f [.i32 (t.eval im args)] := by
  induction t with
  | const x => exact .refl
  | arg i =>
    change i.toNat < args.length at safe
    have h : f.local? i = some (some (.i32 (args[i.toNat]?.getD 0))) := by
      have key := congrArg (fun xs => xs[i.toNat]?) ha
      simpa [Frame.local?, List.getElem?_take, safe] using key
    exact (Core.Step.variable (.localGet h)).steps
  | hdr h =>
    have fit := Loc.hdr_fits h hp
    exact load hm hmax fit (hl _ fit) .refl
  | slot l i ih =>
    exact load hm hmax safe.2 (hl _ safe.2) (slot_addr l (ih safe.1))
  | bin op x y ix iy =>
    exact bin (ix safe.1) (iy safe.2.1) (bin_ok op safe.2.2)

theorem compare_eval (op : Rel) {x y : Term}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (hx : x.safe im args mi.pages) (hy : y.safe im args mi.pages) :
    EvalExpr P host s f (compare op x y) s f
      [.i32 (bool32 (op.test (x.eval im args) (y.eval im args)))] := by
  apply pre (seq (term_eval hm hp hmax hl ha hx) (term_eval hm hp hmax hl ha hy))
  cases op <;> exact (Core.Step.numeric .intRelOp).steps

theorem dest_eval {t : Dest}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : t.safe im args mi.pages) :
    EvalExpr P host s f t.emit s f [.i32 (BitVec.ofNat 32 (t.eval im args).address)] := by
  cases t with
  | hdr h => exact .refl
  | slot l i => exact slot_addr l (term_eval hm hp hmax hl ha safe.1)

end Silmaril.Wasm.Execution.ForthEngine.Step.Proofs
