module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

@[expose] public section

/-! # Sufficient conditions for lowering typed control and local instructions

`Step T Γ i Δ` and `Body T Γ is Δ` track the source names in the lowering environment,
innermost first. They inspect the typed syntax and its store, without running the dispatcher
or predicting the Wasm names chosen by the allocator. Duplicate names model shadowing.

The rules concern the lowering stage. For example, `brTable` needs a default target here,
and label resolution happens later. Reads and tees require a local binding. Assignments
can also target globals, whose existence the lowerer does not check. -/

namespace Silmaril.Wasm.Wax.Full.Lower.Structured

/-- Named parameters enter the local environment in reverse signature order. -/
def parameters (sign : Option FuncType) : List String :=
  (((sign.map (·.params)).getD []).filterMap (·.desc.1.map (·.desc))).reverse

/-- An unguarded export takes the field name or a UTF-8 string literal. Guarded exports
are processed separately by the module driver. -/
def ValidExports (attrs : List Attribute) : Prop :=
  ∀ a ∈ attrs, a.name = "export" → a.guard = none →
    match a.value with
    | none => True
    | some (.mk (.string _ bytes) _ _) => (String.fromUTF8? ⟨bytes.toArray⟩).isSome
    | _ => False

/-- Omitted results require a resolved type at every result cell. -/
def Results (T : Typing) (a : Annot) (ft : FuncType) : Prop :=
  ft.results ≠ [] ∨ (T.types a).toList.any Option.isNone = false

/-- Types with a constant instruction. -/
def numeric (ty : ValType) : Bool :=
  ty == .i32 || ty == .i64 || ty == .f32 || ty == .f64

/-- The numeric table uses the left operand, with the dead-code default. -/
def supports (op : BinOp) (ty : ValType) : Bool :=
  let int := ty == .i32 || ty == .i64
  let float := ty == .f32 || ty == .f64
  match op with
  | .add | .sub | .mul | .eq | .ne => int || float
  | .div none | .lt none | .gt none | .le none | .ge none => float
  | _ => int

mutual

/-- One instruction. Only forms that always emit code admit arbitrary hints. -/
inductive Step (T : Typing) : List String → TypedInstr → List String → Prop where
  | nop {Γ a h} : Step T Γ (.mk .nop a h) Γ
  | hole {Γ a} : Step T Γ (.mk .hole a {}) Γ
  | unreachable {Γ a h} : Step T Γ (.mk .unreachable a h) Γ
  | char {Γ a h c} : Step T Γ (.mk (.char c) a h) Γ
  | int {Γ a h s}
      (num : numeric ((T.valType? (.mk (.int s) a h)).getD .i32)) :
      Step T Γ (.mk (.int s) a h) Γ
  | float {Γ a h s}
      (num : numeric ((T.valType? (.mk (.float s) a h)).getD .i32)) :
      Step T Γ (.mk (.float s) a h) Γ
  | get {Γ a h} {x : Ident} (bound : x.desc ∈ Γ) : Step T Γ (.mk (.get x) a h) Γ
  | set {Γ Δ a h x v} (value : Step T Γ v Δ) : Step T Γ (.mk (.set x none v) a h) Δ
  | update {Γ Δ a h x v} {op : Located BinOp} (value : Step T Γ v Δ)
      (ok : supports op.desc ((T.valType? v).getD .i32)) :
      Step T Γ (.mk (.set x (some op) v) a h) Δ
  | tee {Γ Δ a h v} {x : Ident} (value : Step T Γ v Δ) (bound : x.desc ∈ Δ) :
      Step T Γ (.mk (.tee x v) a h) Δ
  | declare {Γ a x ty} :
      Step T Γ (.mk (.let_ [(some x, some ty)] none) a {}) (x.desc :: Γ)
  | bind {Γ Δ a h x ty v} (value : Step T Γ v Δ) :
      Step T Γ (.mk (.let_ [(some x, ty)] (some v)) a h) (x.desc :: Δ)
  | drop {Γ Δ a h ty v} (value : Step T Γ v Δ) :
      Step T Γ (.mk (.let_ [(none, ty)] (some v)) a h) Δ
  | bin {Γ Δ Ξ a h l r} {op : Located BinOp} (left : Step T Γ l Δ) (right : Step T Δ r Ξ)
      (ok : supports op.desc ((T.valType? l).getD .i32)) :
      Step T Γ (.mk (.binOp op l r) a h) Ξ
  | select {Γ Δ Ξ Ω a h c l r} (left : Step T Γ l Δ) (right : Step T Δ r Ξ)
      (test : Step T Ξ c Ω) : Step T Γ (.mk (.select c l r) a h) Ω
  | seq {Γ Δ a is} (body : Body T Γ is Δ) : Step T Γ (.mk (.sequence is) a {}) Δ
  | ret {Γ Δ a h} {v : Option TypedInstr} (value : Body T Γ v.toList Δ) :
      Step T Γ (.mk (.return_ v) a h) Δ
  | br {Γ Δ a h l} {v : Option TypedInstr} (value : Body T Γ v.toList Δ) :
      Step T Γ (.mk (.br l v) a h) Δ
  | brIf {Γ Δ a h l c} (test : Step T Γ c Δ) : Step T Γ (.mk (.brIf l c) a h) Δ
  | brTable {Γ Δ a h ls c} (defaultTarget : ls ≠ []) (index : Step T Γ c Δ) :
      Step T Γ (.mk (.brTable ls c) a h) Δ
  | block {Γ Δ a h l ft} {b : Located (List TypedInstr)} (res : Results T a ft)
      (body : Body T Γ b.desc Δ) : Step T Γ (.mk (.block l ft b) a h) Γ
  | loop {Γ Δ a h l ft} {b : Located (List TypedInstr)} (res : Results T a ft)
      (body : Body T Γ b.desc Δ) : Step T Γ (.mk (.loop l ft b) a h) Γ
  | ite {Γ Δ Ξ Ω a h l ft c} {b : Located (List TypedInstr)}
      {e : Option (Located (List TypedInstr))} (res : Results T a ft) (test : Step T Γ c Δ)
      (yes : Body T Δ b.desc Ξ) (no : Body T Δ ((e.map (·.desc)).getD []) Ω) :
      Step T Γ (.mk (.if_ l ft c b e) a h) Δ
  /-- With both a label and a step the body has an extra scope, closed before the step. -/
  | while_ {Γ Δ Ξ Ω a h c} {l : Option Label} {s : Option TypedInstr}
      {b : Located (List TypedInstr)} (test : Step T Γ c Δ) (body : Body T Δ b.desc Ξ)
      (next : Body T (if l.isSome then Δ else Ξ) s.toList Ω) :
      Step T Γ (.mk (.while_ l c s b) a h) Γ

/-- A list threads scope changes in evaluation order. -/
inductive Body (T : Typing) : List String → List TypedInstr → List String → Prop where
  | nil {Γ} : Body T Γ [] Γ
  | cons {Γ Δ Ξ i is} (head : Step T Γ i Δ) (tail : Body T Δ is Ξ) : Body T Γ (i :: is) Ξ

end

end Silmaril.Wasm.Wax.Full.Lower.Structured
