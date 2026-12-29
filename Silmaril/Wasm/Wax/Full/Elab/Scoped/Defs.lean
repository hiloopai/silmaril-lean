module

public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs

@[expose] public section

/-! # Named i32 locals and scoped while loops

The same judgments apply before and after annotation. Names are innermost first,
including shadowed bindings. A body has no net stack effect. Its final names describe
the point just before the enclosing scope closes. -/

namespace Silmaril.Wasm.Wax.Full.Elab.Scoped

/-- An i32 operand in an all-i32 context. -/
inductive Value {ι : Type} (Γ : List String) : Instr ι → Prop where
  | char {c a h} : Value Γ (.mk (.char c) a h)
  | get {x : Ident} {a h} (bound : x.desc ∈ Γ) : Value Γ (.mk (.get x) a h)

mutual

/-- A declaration emits no code, so it must carry empty hints. A binding checks
its initializer in the old scope. A labelled loop closes its body before the step,
whereas an unlabelled loop shares the scope between the body and step. -/
inductive Stmt {ι : Type} : List String → Instr ι → List String → Prop where
  | nop {Γ a h} : Stmt Γ (.mk .nop a h) Γ
  | declare {Γ x a} : Stmt Γ (.mk (.let_ [(some x, some .i32)] none) a {}) (x.desc :: Γ)
  | bind {Γ x v a h} (init : Value Γ v) :
      Stmt Γ (.mk (.let_ [(some x, some .i32)] (some v)) a h) (x.desc :: Γ)
  | set {Γ v a h} {x : Ident} (bound : x.desc ∈ Γ) (rhs : Value Γ v) :
      Stmt Γ (.mk (.set x none v) a h) Γ
  | loop {Γ Δ l c b bl a h} (test : Value Γ c) (body : Body Γ b Δ) :
      Stmt Γ (.mk (.while_ l c none ⟨b, bl⟩) a h) Γ
  | step {Γ Δ Ξ c b bl j a h} {l : Option Label} (test : Value Γ c) (body : Body Γ b Δ)
      (next : Stmt (if l.isSome then Γ else Δ) j Ξ) :
      Stmt Γ (.mk (.while_ l c (some j) ⟨b, bl⟩) a h) Γ

/-- Left-to-right visibility within a sequence. -/
inductive Body {ι : Type} : List String → List (Instr ι) → List String → Prop where
  | nil {Γ} : Body Γ [] Γ
  | cons {Γ Δ Ξ i is} (head : Stmt Γ i Δ) (tail : Body Δ is Ξ) : Body Γ (i :: is) Ξ

end

/-- Every local binding points to a settled, directly readable i32 cell. -/
def Context (Γ : List String) (s : State) : Prop :=
  s.locals.map Prod.fst = Γ ∧
  ∀ p ∈ s.locals, s.store.nodes[p.2.cell]? = some (.root (.valtype i32))

/-- The original inference nodes survive unchanged, and new cells hold i32. -/
def Extends (s t : Store) : Prop :=
  s.nodes.size ≤ t.nodes.size ∧
  ∀ k, t.nodes[k]? = if k < s.nodes.size then s.nodes[k]?
    else if k < t.nodes.size then some (.root (.valtype i32)) else none

/-- Named parameters are pushed in signature order, with the last binding visible first. -/
def names (ps : List (Option Ident × ValType)) : List String :=
  (ps.filterMap (fun p => p.1.map (·.desc))).reverse

end Silmaril.Wasm.Wax.Full.Elab.Scoped
