module

public import Silmaril.Logic.Lem.Numeric.Source.Partial
public import Silmaril.Logic.Lem.Numeric.Expression.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Scope.Names

/-! # Total vector patterns in a size-polymorphic scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source

variable {s : Signature}

abbrev Locals (s : Signature) := List (String × s.params.Ty)

def ctx : (ls : Locals s) → Context s.params.types.length s.params.sizes.length ls.length
  | [] => fun _ => Fin.elim0
  | (_, a) :: ls => (ctx ls).push a

abbrev Width (s : Signature) := Core.NumExpr s.params.sizes.length

/-- A fixed list of binders, possibly selecting segments of varying width.
The bounds apply before any of the parameters are specialized. -/
inductive Capture (s : Signature) : s.params.Ty → Type where
  | wild {a} : Capture s a
  | bind {a} (x : String) : Capture s a
  | both {a} (p q : Capture s a) : Capture s a
  | item {a w} (i : Width s) (lt : Entails s.scheme.ranges (.le (.add i (.lit 1)) w))
      (p : Capture s a) : Capture s (.vector a w)
  | part {a w} (start count : Width s) (fits : Entails s.scheme.ranges (.le (.add start count) w))
      (p : Capture s (.vector a count)) : Capture s (.vector a w)

namespace Capture

variable {a b : s.params.Ty} {F : Core.Fragment}

def scope : {a : s.params.Ty} → Capture s a → Locals s → Locals s
  | _, .wild, ls => ls
  | a, .bind x, ls => (x, a) :: ls
  | _, .both p q, ls => q.scope (p.scope ls)
  | _, .item _ _ p, ls | _, .part _ _ _ p, ls => p.scope ls

def arrows : {a : s.params.Ty} → Capture s a → s.params.Ty → s.params.Ty
  | _, .wild, b => b
  | a, .bind _, b => .arr a b
  | _, .both p q, b => p.arrows (q.arrows b)
  | _, .item _ _ p, b | _, .part _ _ _ p, b => p.arrows b

def close : {a b : s.params.Ty} → (p : Capture s a) → (ls : Locals s) →
    Expr F s.scheme.ranges (ctx (p.scope ls)) b → Expr F s.scheme.ranges (ctx ls) (p.arrows b)
  | _, _, .wild, _, e => e
  | _, _, .bind _, _, e => .lam e
  | _, _, .both p q, ls, e => p.close ls (q.close (p.scope ls) e)
  | _, _, .item _ _ p, ls, e | _, _, .part _ _ _ p, ls, e => p.close ls e

def feed {d} {Γ : Context s.params.types.length s.params.sizes.length d} :
    {a b : s.params.Ty} → (p : Capture s a) → Expr F s.scheme.ranges Γ a →
    Expr F s.scheme.ranges Γ (p.arrows b) → Expr F s.scheme.ranges Γ b
  | _, _, .wild, _, f => f
  | _, _, .bind _, u, f => .app f u
  | _, _, .both p q, u, f => q.feed u (p.feed u f)
  | _, _, .item i lt p, u, f => p.feed (.index u i lt) f
  | _, _, .part lo k h p, u, f => p.feed (.slice u lo (.add lo k) k (fun _ _ => rfl) h) f

/-- Keep the scrutinee outside the lexical scope of the checked body.
The two temporary arguments cannot shadow a name or move a dictionary. -/
def lambda (p : Capture s a) (ls : Locals s) (e : Expr F s.scheme.ranges (ctx (p.scope ls)) b) :
    Expr F s.scheme.ranges (ctx ls) (.arr a b) :=
  .app (.lam (.lam (p.feed (.leaf fun _ _ => .var 0) (.leaf fun _ _ => .var (Fin.succ 0))))) (p.close ls e)

end Capture

/-- The common lexical reader checks linearity across *all* parameters,
including a simple parameter preceding a vector pattern. -/
def Linear (ns : Elaboration.Namespace) (ps : List Surface.Pattern) : Prop :=
  (ps.flatMap (Pattern.Linker.names ns)).Nodup

instance (ns : Elaboration.Namespace) (ps : List Surface.Pattern) : Decidable (Linear ns ps) :=
  inferInstanceAs (Decidable (List.Nodup _))

mutual

/-- Entire source pattern and order of the projections. A typed pattern
must agree on every admissible width, including zero. -/
inductive Captures (ns : Elaboration.Namespace) (s : Signature) :
    Surface.Pattern → {a : s.params.Ty} → Capture s a → Prop where
  | wild {sp a} : Captures ns s ⟨sp, .wild⟩ (a := a) .wild
  | bind {sp x a} : ns.constructorAt [x.val] = none →
      Captures ns s ⟨sp, .app ⟨x, []⟩ []⟩ (a := a) (.bind x.val)
  | paren {sp p a c} : Captures ns s p (a := a) c → Captures ns s ⟨sp, .paren p⟩ c
  | alias {sp p x a c} : Captures ns s p (a := a) c →
      Captures ns s ⟨sp, .alias p x⟩ (.both c (.bind x.val))
  | typed {sp p t a b c} : Ascribed ns s.params t b →
      (∀ ν, Satisfies s.scheme.ranges ν → b.erase ν = a.erase ν) →
      Captures ns s p (a := a) c → Captures ns s ⟨sp, .typed p t⟩ c
  | vector {sp ps a w c} : Fills ns s false a w (.lit 0) ps c →
      Captures ns s ⟨sp, .vector ps⟩ c
  | concat {sp ps a w c} : Fills ns s true a w (.lit 0) ps c →
      Captures ns s ⟨sp, .vectorConcat ps⟩ c

/-- Elements advance by one. Segments are adjacent and exhaust the input. -/
inductive Fills (ns : Elaboration.Namespace) (s : Signature) :
    Bool → (a : s.params.Ty) → (w : Width s) → Width s → List Surface.Pattern →
    Capture s (.vector a w) → Prop where
  | done {mode a w i} : Entails s.scheme.ranges (.eq i w) → Fills ns s mode a w i [] .wild
  | item {a w i p ps c cs lt} : Captures ns s p c → Fills ns s false a w (.add i (.lit 1)) ps cs →
      Fills ns s false a w i (p :: ps) (.both (.item i lt c) cs)
  | part {a w i k p ps c cs h} : Captures ns s p c → Fills ns s true a w (.add i k) ps cs →
      Fills ns s true a w i (p :: ps) (.both (.part i k h c) cs)

end

end Silmaril.Logic.Lem.Numeric.Source
