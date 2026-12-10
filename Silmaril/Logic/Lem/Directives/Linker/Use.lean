module

public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.Directives.Linker.Defs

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

/-- Recover hints for an ordinary function taking an inline argument
(e.g. `uncurry const`). This emits an ordinary application, without beta
contraction or a new adapter rule. -/
def ordinaryApp (t : Surface.Target) (go : Recur w ns ps) (ls : List String)
    (Γ : Ctx ps.length ls.length) (f x : Surface.Expr) (hint : Option (Ty ps.length)) :
    Option (Check (Synth w ns ps ls Γ (.app f x))) := do
  guard (hasInline t ns ls (.app f x))
  let (a, b) ← arrowHint w ns ps ls Γ f x hint
  return do
    let fn ← requireType f.span (.arr a b) (← go ls Γ f (some (.arr a b)))
    let arg ← requireType x.span a (← go ls Γ x (some a))
    return ⟨b, .app fn.term arg.term, .app fn.lowers arg.lowers⟩

def application (inc : (rules target).Included r) (hr : w.rules = some r)
    (go : Recur w ns ps) (ls : List String) (Γ : Ctx ps.length ls.length)
    (f x : Surface.Expr) (hint : Option (Ty ps.length)) (mark : inlineHead target ns ls f.val) :
    Check (Synth w ns ps ls Γ (.app f x)) := do
  let check (e : Surface.Expr) (a : Ty ps.length) : Check (Checked w ns ps ls Γ e.val a) := do
    requireType e.span a (← go ls Γ e (some a))
  if let some (a, b) := arrowHint w ns ps ls Γ f x hint then
    return ⟨b, contract inc hr mark (← check f (.arr a b)) (← check x a)⟩
  if let some u := hintExpr w ns ls f then
    if let some head := Inference.infer Γ u.val then
      if !head.type.vars.isEmpty then
        let ⟨a, arg⟩ ← go ls Γ x none
        let some b := appliedType Γ u.val a hint
          | reject f.span "undetermined inline application type"
        return ⟨b, contract inc hr mark (← check f (.arr a b)) arg⟩
  match go ls Γ f none with
  | .ok ⟨.arr a b, fn⟩ => return ⟨b, contract inc hr mark fn (← check x a)⟩
  | .ok _ => reject f.span "applied a non-function"
  | .error err =>
    -- A grouped partial application can contain an annotation, so it
    -- cannot be resolved jointly. Constrain it by the checked operand
    -- and expected result, without guessing any hidden type arguments.
    let some b := hint | .error err
    let ⟨a, arg⟩ ← go ls Γ x none
    return ⟨b, contract inc hr mark (← check f (.arr a b)) arg⟩

end Silmaril.Logic.Lem.Directives.Linker
