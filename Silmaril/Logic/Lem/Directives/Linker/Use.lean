module

public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.Directives.Linker.Defs
public import Silmaril.Logic.Lem.Elaboration.Shape.Expression

/-! # Checking inline uses with the enclosing linker's expression hooks -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Core Elaboration

variable {target : Surface.Target} {r : Rules} {w : World} {ns : Namespace}
  {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- The ordinary global is the comparison term. The stored body must
implement this very symbol at its entire scheme. -/
def unfoldRef (inc : (rules target).Included r) (hr : w.rules = some r)
    {p : Surface.Path} {key : Key} (hl : ls.finIdxOf? p.root.val = none)
    (hk : ns.Resolves (components p) key) (mark : marked target ns p key)
    (ref : Ref w.frag ps.length) (h : w.lookup key = some ⟨ref.scheme, ref.sym⟩)
    (b : Body w.frag ref.scheme)
    (eq : @Term.value _ w.types _ _ w.runtime b = w.runtime _ ref.sym) :
    Checked w ns ps ls Γ (.ident p) ref.type :=
  letI := w.types
  let v := insertBody (Γ := Γ) ref b
  let ok : Same w.frame v (.global ref) := eval_insertBody w.runtime ref b eq
  let rule := Unfold.global (w := w.frame) (ps := ps) ref v hl hk mark h ok
  Checked.adapt v hr (inc.2.1 _ _ _ _ _ _ _ _ rule)

def contract (inc : (rules target).Included r) (hr : w.rules = some r)
    {f x : Surface.Expr} {a b : Ty ps.length}
    (mark : inlineHead target ns ls f.val)
    (fn : Checked w ns ps ls Γ f.val (.arr a b)) (arg : Checked w ns ps ls Γ x.val a) :
    Checked w ns ps ls Γ (.app f x) b :=
  letI := w.types
  let v := Inline.apply fn.term arg.term
  let ok : Same w.frame v (.app fn.term arg.term) :=
    fun δ => Inline.eval_apply w.runtime δ fn.term arg.term
  let rule := Apply.app (w := w.frame) (ps := ps) (f := f) (x := x) fn.term arg.term v mark ok
  Checked.adaptStep v [fn.premise, arg.premise] hr (inc.2.2.2 _ _ _ _ _ _ _ _ _ rule)
    (by simpa [Checked.premise] using And.intro fn.lowers arg.lowers)

def hintExpr (w : World) (ns : Namespace) (ls : List String) (e : Surface.Expr) :=
  resolveExpr (ordinaryWorld w) ns (4 * e.span.stop.offset + 1) ls e

/-- Joint inference must determine every omitted type argument. Read
the arrow from the linked head before casting the whole term to the
expected result. Such a cast can hide the application from the kernel
when two nominal argument vectors agree only extensionally. -/
def applicationTypes {F : Fragment} {n d} (Γ : Ctx n d) (u : Inference.Expr F d)
    (hint : Option (Ty n)) : Option (Ty n × Ty n) := do
  let p ← Inference.infer Γ u hint
  guard p.residuals.isEmpty
  let .app fn _ := p.link Ty.param (fun _ => .bool) | none
  let ⟨.arr a b, _⟩ ← fn.infer Γ | none
  return (a, b)

/-- A unique instantiation of an application with the indicated
domain and codomain, using only declarative Core typing. -/
def DeterminedApplication {F : Fragment} {n d} (Γ : Ctx n d) (u : Inference.Expr F d)
    (hint : Option (Ty n)) (a b : Ty n) : Prop :=
  ∃ fn arg, Inference.forget (.app fn arg) = u ∧ HasType F Γ fn (.arr a b) ∧ HasType F Γ arg a ∧
    (∀ c ∈ hint, b = c) ∧
    ∀ l y, Inference.forget l = u → HasType F Γ l y → (∀ c ∈ hint, y = c) → l = .app fn arg

/-- Resolve in the ordinary world to propose types for both children.
The composed policy checks the original expressions at those types. -/
def arrowHint (w : World) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (f x : Surface.Expr) (hint : Option (Ty ps.length)) :
    Option (Ty ps.length × Ty ps.length) := do
  let u ← hintExpr w ns ls ⟨x.span, .app f x⟩
  applicationTypes Γ u.val hint

/-- Marked arguments prevent joint inference from translating the whole
application directly. Look through application spines and grouping only.
The enclosing policy still checks each child. -/
def hasInline (t : Surface.Target) (ns : Namespace) (ls : List String) : Surface.ExprNode → Bool
  | .app f x => hasInline t ns ls f.val || hasInline t ns ls x.val
  | .typed e _ | .paren e | .block e => hasInline t ns ls e.val
  | .ident p => inlineHead t ns ls (.ident p)
  | _ => false

/-- A type proposal can lose the distinction between a triple and a nested
pair. Reuse the common grouping check on the original function and operand,
even when the operand was already synthesized to infer the arrow. -/
def argument (go : RecurKeys w ns ps) (δ : Shape.Locals Γ) {a b} (f x : Surface.Expr)
    (fn : Checked w ns ps ls Γ f.val (.arr a b)) (previous : Option (Checked w ns ps ls Γ x.val a) := none) :
    Check (Checked w ns ps ls Γ x.val a) := do
  let expected := Shape.operand (4 * f.span.stop.offset + 1) δ fn
  if expected.isNone then
    if let some v := previous then return v
  requireType x.span a (← go ls Γ δ x (some a) expected)

/-- Recover hints for an ordinary function taking an inline argument
(e.g. `uncurry const`). This emits an ordinary application, without beta
contraction or a new adapter rule. -/
def ordinaryAppKeys (t : Surface.Target) (go : RecurKeys w ns ps) (ls : List String)
    (Γ : Ctx ps.length ls.length) (δ : Shape.Locals Γ) (f x : Surface.Expr) (hint : Option (Ty ps.length)) :
    Option (Check (Synth w ns ps ls Γ (.app f x))) := do
  guard (hasInline t ns ls (.app f x))
  let (a, b) ← arrowHint w ns ps ls Γ f x hint
  return do
    let fn ← requireType f.span (.arr a b) (← go ls Γ δ f (some (.arr a b)) none)
    let arg ← argument go δ f x fn
    return ⟨b, .app fn.term arg.term, .app fn.lowers arg.lowers⟩

def applicationKeys (inc : (rules target).Included r) (hr : w.rules = some r)
    (go : RecurKeys w ns ps) (ls : List String) (Γ : Ctx ps.length ls.length) (δ : Shape.Locals Γ)
    (f x : Surface.Expr) (hint : Option (Ty ps.length)) (mark : inlineHead target ns ls f.val) :
    Check (Synth w ns ps ls Γ (.app f x)) := do
  let applyAt (a b : Ty ps.length) (arg : Option (Checked w ns ps ls Γ x.val a)) :
      Check (Synth w ns ps ls Γ (.app f x)) := do
    let fn ← requireType f.span (.arr a b) (← go ls Γ δ f (some (.arr a b)) none)
    return ⟨b, contract inc hr mark fn (← argument go δ f x fn arg)⟩
  if let some (a, b) := arrowHint w ns ps ls Γ f x hint then
    return ← applyAt a b none
  if let some u := hintExpr w ns ls f then
    if let some head := Inference.infer Γ u.val then
      if !head.type.vars.isEmpty then
        let ⟨a, arg⟩ ← go ls Γ δ x none none
        let some b := appliedType Γ u.val a hint
          | reject f.span "undetermined inline application type"
        return ← applyAt a b (some arg)
  match go ls Γ δ f none none with
  | .ok ⟨.arr _ b, fn⟩ => return ⟨b, contract inc hr mark fn (← argument go δ f x fn)⟩
  | .ok _ => reject f.span "applied a non-function"
  | .error err =>
    -- A grouped partial application can contain an annotation, so it
    -- cannot be resolved jointly. Constrain it by the checked operand
    -- and expected result, without guessing any hidden type arguments.
    let some b := hint | .error err
    let ⟨a, arg⟩ ← go ls Γ δ x none none
    return ← applyAt a b (some arg)

/-- Legacy callers cannot check a nontrivial grouping. -/
def ungrouped (go : Recur w ns ps) : RecurKeys w ns ps :=
  fun ls Γ _ e hint shape =>
    if shape.isSome then reject e.span "tuple grouping requires a keyed checker" else go ls Γ e hint

def ordinaryApp (t : Surface.Target) (go : Recur w ns ps) (ls : List String)
    (Γ : Ctx ps.length ls.length) :=
  ordinaryAppKeys t (ungrouped go) ls Γ (.empty Γ)

def application (inc : (rules target).Included r) (hr : w.rules = some r)
    (go : Recur w ns ps) (ls : List String) (Γ : Ctx ps.length ls.length) :=
  applicationKeys inc hr (ungrouped go) ls Γ (.empty Γ)

end Silmaril.Logic.Lem.Directives.Linker
