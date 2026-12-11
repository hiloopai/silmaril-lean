module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Subject
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded

/-! # Typed external operands in the original source tree -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
open Core Elaboration Reconstruction Expression Library

abbrev Needs (n : Nat) := List (String × Ty n)

variable {t : Surface.Target} (p : Standard.Prepared t) (w : World) (ns : Namespace) (ps : List String)

/-- An entry requests a typed operation at the selected target. No
expression rule looks up the subject as a meaning for its quotation. -/
inductive Form (needs : Needs ps.length) : Forms ps where
  | token {ls Γ text a} : (text, a) ∈ needs → Form needs ⟨ls, Γ, .backend text, a⟩ Fin.elim0
  | itself {ls Γ e l m x i} : ps.finIdxOf? x = some i →
      Form needs ⟨ls, Γ, .typed e ⟨l, .backend "itself" [⟨m, .var x⟩]⟩, Word.itself (.param i)⟩
        (fun _ : Fin 1 => ⟨ls, Γ, e.val, Word.itself (.param i)⟩)
  | restricted {ls Γ u x l range body a} : ns.constructorAt [x.val] = none → x.val ∉ ls →
      Sugar.Sets.Realizes w.types →
      Form needs ⟨ls, Γ, .quant u [.set ⟨l, .app ⟨x, []⟩ []⟩ range] body, .bool⟩
        (Fin.cons ⟨ls, Γ, range.val, Sugar.Sets.ty a⟩
          (fun _ : Fin 1 => ⟨x.val :: ls, Γ.push a, body.val, .bool⟩))
  | source {q n} {qs : Fin n → Site ps} : Read.Combined.Guarded.Form p w ns ps q qs → Form needs q qs

variable {p w ns ps} {ls : List String} {Γ : Ctx ps.length ls.length}
  {e : Surface.ExprNode} {a : Ty ps.length}

def Form.extend {ns₁ ns₂ : Needs ps.length} (h : ns₁ ⊆ ns₂) :
    Forms.Map (Form p w ns ps ns₁) (Form p w ns ps ns₂)
  | _, _, _, .token mem => .token (h mem)
  | _, _, _, .itself bound => .itself bound
  | _, _, _, .restricted free fresh sets => .restricted free fresh sets
  | _, _, _, .source x => .source x

structure Template (p : Standard.Prepared t) (w : World) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode) (a : Ty ps.length) where
  needs : Needs ps.length
  tree : Tree w.lookup ns ps (Form p w ns ps needs) ls Γ e a

namespace Template

def token (text : String) (a : Ty ps.length) : Template p w ns ps ls Γ (.backend text) a :=
  ⟨[(text, a)], .form (.token (.head [])) fun i => i.elim0⟩

def left (u : Template p w ns ps ls Γ e a) (ns₂ : Needs ps.length) :=
  u.tree.mapForms (Form.extend (ns₂ := u.needs ++ ns₂) (fun _ h => List.mem_append_left ns₂ h))

def right (u : Template p w ns ps ls Γ e a) (ns₁ : Needs ps.length) :=
  u.tree.mapForms (Form.extend (ns₂ := ns₁ ++ u.needs) (fun _ h => List.mem_append_right ns₁ h))

def app {f x : Surface.Expr} {b} (u : Template p w ns ps ls Γ f.val (.arr a b))
    (v : Template p w ns ps ls Γ x.val a) : Template p w ns ps ls Γ (.app f x) b :=
  ⟨u.needs ++ v.needs, .app (u.left v.needs) (v.right u.needs)⟩

def pair {x y : Surface.Expr} {b} (u : Template p w ns ps ls Γ x.val a)
    (v : Template p w ns ps ls Γ y.val b) : Template p w ns ps ls Γ (.tuple [x, y]) (.prod a b) :=
  ⟨u.needs ++ v.needs, .pair (u.left v.needs) (v.right u.needs)⟩

def restricted {u l} {x : Surface.Name} {range body : Surface.Expr}
    (free : ns.constructorAt [x.val] = none) (fresh : x.val ∉ ls) (sets : Sugar.Sets.Realizes w.types)
    (dom : Template p w ns ps ls Γ range.val (Sugar.Sets.ty a))
    (test : Template p w ns ps (x.val :: ls) (Γ.push a) body.val .bool) :
    Template p w ns ps ls Γ (.quant u [.set ⟨l, .app ⟨x, []⟩ []⟩ range] body) .bool :=
  ⟨dom.needs ++ test.needs, .form (.restricted free fresh sets)
    (Fin.cases (dom.left test.needs) (fun _ => test.right dom.needs))⟩

end Template

/-- A single partial signature for a whole interpretation. It cannot
distinguish sites with the same target, token and instantiated type. -/
abbrev Operations (D : TypeModel) :=
  letI := D
  Surface.Target → String → (a : Ty 0) → Option (Val Fin.elim0 a)

def environment (D : TypeModel) {n} (σ : Fin n → Ty 0) : TyEnv n :=
  fun i => @Ty.denote _ D Fin.elim0 (σ i)

def lookup {D : TypeModel} (K : Operations D) (t : Surface.Target) {n} (σ : Fin n → Ty 0)
    (text : String) (a : Ty n) : Option (@Val _ D (environment D σ) a) :=
  letI := D
  (K t text (a.subst σ)).map (cast (congrArg HOL.Pointed.carrier (a.denote_subst σ Fin.elim0)))

def Supplied {D : TypeModel} (K : Operations D) (t : Surface.Target) {n} (σ : Fin n → Ty 0)
    (needs : Needs n) : Prop := ∀ x ∈ needs, (lookup K t σ x.1 x.2).isSome

variable (K : Operations w.types) (σ : Fin ps.length → Ty 0) {needs : Needs ps.length}

open Classical in
noncomputable def meaning (h : Supplied K t σ needs) :
    Handler (Form p w ns ps needs) (@Site.Value _ w.types (environment w.types σ))
  | _, _, _, .token (text := text) (a := b) mem, _ =>
    fun _ => (lookup K t σ text b).get (h _ mem)
  | _, _, _, .itself _, children => children 0
  | _, _, _, .restricted (a := ty) (u := u) _ _ sets, children => fun ρ =>
    letI := w.types
    let δ := environment w.types σ
    let mem : Val δ ty → Bool := cast (Sugar.Sets.carrier sets δ ty) (children 0 ρ)
    if u then decide (∀ x, mem x = true → children 1 (ρ.push x) = true)
    else decide (∃ x, mem x = true ∧ children 1 (ρ.push x) = true)
  | _, _, _, .source tag, children => Read.Combined.Guarded.meaning p w ns ps _ tag children

/-- The operation equations are obligations on the syntax tree. The
source reader and the foreign signature supply distinct interpretations. -/
noncomputable def Template.value (u : Template p w ns ps ls Γ e a) (h : Supplied K t σ u.needs) :=
  letI := w.types
  u.tree.denote w.runtime (environment w.types σ) (meaning K σ h)

end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
