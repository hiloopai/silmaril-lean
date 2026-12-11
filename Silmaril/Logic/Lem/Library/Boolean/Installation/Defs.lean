module

public import Silmaril.Logic.Lem.Library.Boolean.Installation.Operand
public import Silmaril.Logic.Lem.Library.Numbers.Installation.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
public import Silmaril.Logic.Lem.Standard.Denotation.Defs

/-! # Whole installation evidence for selected Bool definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Boolean.Installation
open Core Elaboration Reconstruction
open Adapter (Symbol)

def parameters? (ps : List Surface.Pattern) : Option (List String) :=
  ps.reverse.mapM fun p => do
    let (x, none) ← simple p | none
    return x.val

inductive Written (t : Surface.Target) (name : Surface.Name) (ps : List Surface.Pattern)
    (body : Surface.Expr) : Surface.DeclNode → Prop where
  | plain {ts} : selected t ts → Written t name ps body (.value (.plain ts ⟨.function name ps, none, body⟩))
  | inline {ts} : selected t ts → Written t name ps body (.value (.inline ts ⟨.function name ps, none, body⟩))

variable {w v : World} {t : Surface.Target} {f : Extension w v} {s : Scope}
  {d : Surface.Decl} {p : Publication}

/-- The preceding specification, original selected RHS and exact single
definition step must agree. None of these checks evaluates the runtime. -/
structure Binding (t : Surface.Target) (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) where
  op : Op
  name : Surface.Name
  params : List Surface.Pattern
  body : Surface.Expr
  x : String
  y : String
  written : Written t name params body d.val
  formals : parameters? params = some (locals x y op)
  distinct : (locals x y op).Nodup
  key : s.key name.val = op.key
  ascii : Adapter.booleanAlias s op = op.names.2
  pending : (s.pending.lookup name.val).map Signature.scheme = some ⟨0, op.ty⟩
  publication : p = (Symbol.boolean op).publication
  operand : Operand w s.visible x y op body.val
  defines : Numbers.Installation.Defines op.key ((Symbol.booleanBody op).map w.data) f

def bind? (f : Extension w v) (s : Scope) (p : Publication) {name ps body}
    (src : Written t name ps body d.val) : Option (Binding t f s d p) := do
  let o ← ops.find? fun o => o.key == s.key name.val
  let ls ← parameters? ps
  let x := ls.getLastD ""
  let y := ls.headD ""
  if h : parameters? ps = some (locals x y o) ∧ (locals x y o).Nodup ∧
      s.key name.val = o.key ∧ Adapter.booleanAlias s o = o.names.2 ∧
      (s.pending.lookup name.val).map Signature.scheme = some ⟨0, o.ty⟩ ∧ p = (Symbol.boolean o).publication then
    let a ← operand? w s.visible x y o body.val
    let ⟨step⟩ ← Numbers.Installation.defines? o.key ((Symbol.booleanBody o).map w.data) f
    return ⟨o, name, ps, body, x, y, src, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, a, step⟩
  else none

def check? (t : Surface.Target) (f : Extension w v) (s : Scope) (p : Publication) :
    (d : Surface.Decl) → Option (Binding t f s d p)
  | ⟨_, .value (.plain ts ⟨.function _ _, none, _⟩)⟩ =>
    if h : selected t ts then bind? f s p (.plain h) else none
  | ⟨_, .value (.inline ts ⟨.function _ _, none, _⟩)⟩ =>
    if h : selected t ts then bind? f s p (.inline h) else none
  | _ => none

def Binding.plan (a : Binding t f s d p) : Whole.Plan d :=
  fun _ => .single ⟨[], locals a.x a.y a.op, ctx _, .bool, Form⟩

def contract (t : Surface.Target) : Whole.Contract := fun f s d p plan =>
  ∃ a : Binding t f s d p, a.plan = plan

theorem Binding.operands_eq (a : Binding t f s d p) : Whole.operands d.val = [a.body] := by
  have h := a.written
  generalize d.val = node at h ⊢
  cases h <;> rfl

def Binding.installation (a : Binding t f s d p) : Whole.Installation (contract t) f s d p :=
  ⟨a.plan, ⟨a, rfl⟩, fun i _ => by
    have eq : (Whole.operands d.val).get i = a.body := by
      have h := List.get_mem (Whole.operands d.val) i
      simpa only [a.operands_eq, List.mem_singleton] using h
    rw [eq]; exact a.operand.tree⟩

/-- Both the plan and the chosen tree come from this binding. -/
def law (t : Surface.Target) : Whole.Contract.Law (contract t) :=
  fun {_ _ f s d p} i => ∃ a : Binding t f s d p, a.installation = i

def reader {r : Rules} {D : TypeModel} : Whole.InstallReaderAt (law r.target) (some r) D :=
  fun {_ s d p} _ _ i => (check? r.target i.extension s p d).map fun a => ⟨a.installation, a, rfl⟩

open CrossTarget.Scheduled

/-- The actual public name, with its full value at all assignments. -/
def Exported (w : World) (N : Interpretation w.frag) (o : Op) : Prop :=
  ∃ c, w.lookup o.key = some ⟨⟨0, o.ty⟩, c⟩ ∧ N.terms _ c = @model N.types _ (.op o)

/-- Table meanings need no imported names. For xor these are the two
actual symbols from the original lexical environment. -/
def Operand.Inputs {ns x y o e} (N : Interpretation w.frag) : Operand w ns x y o e → Prop
  | .table .. => True
  | .xor a b .. => N.terms _ a.sym = @model N.types _ (.op .neg) ∧
      N.terms _ b.sym = @model N.types _ (.op (.bin .equiv))

def atInputs (D : TypeModel) (δ : TyEnv 0) (l r : Bool) : (o : Op) → @Val _ D δ o.ty → Bool
  | .neg, f => f l
  | .bin _, f => f l r

def Operand.Correct {ns x y o e} (u : Operand w ns x y o e) (N : Interpretation w.frag) : Prop :=
  letI := N.types
  ∀ (δ : TyEnv 0) l r, u.tree.denote (ps := []) N.terms δ (interpret N.types δ) (inputs N.types δ x y l r o) = o.result l r

/-- Positive witnesses for actual sites, including the two dependencies
of xor. No truth assumption on any assertion or lemma. -/
def Present (t : Surface.Target) (xs : List (Site v)) (o : Op) : Prop :=
  ∃ z ∈ xs, ∃ a : Binding t z.install.extension z.scope z.decl z.pub, a.op = o

def checked (t : Surface.Target) (xs : List (Site v)) : List Op :=
  xs.filterMap fun z => (check? t z.install.extension z.scope z.pub z.decl).map Binding.op

def Complete (t : Surface.Target) (xs : List (Site v)) : Prop := ∀ o, Present t xs o

def Justified (t : Surface.Target) (xs : List (Site v)) (N : Interpretation v.frag) : Prop :=
  (∀ o, Exported v N o) ∧
    ∀ z ∈ xs, ∀ a : Binding t z.install.extension z.scope z.decl z.pub,
      a.operand.Correct (N.reduct z.through.hom)

end Silmaril.Logic.Lem.Library.Boolean.Installation
