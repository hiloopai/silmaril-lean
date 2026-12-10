module

public import Silmaril.Logic.Lem.Numeric.Source.Defs
public import Silmaril.Logic.Lem.Numeric.Link.Defs
public import Silmaril.Logic.Lem.Elaboration.Expression.Defs

/-! # Declarative lowering of scoped numeric Lem expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source

variable {s : Signature} {F : Core.Fragment}

abbrev Locals (s : Signature) := List (String × s.params.Ty)

def ctx : (ls : Locals s) → Context s.params.types.length s.params.sizes.length ls.length
  | [] => fun _ => Fin.elim0
  | (_, a) :: ls => (ctx ls).push a

theorem ctx_get (ls : Locals s) (i : Fin ls.length) (ν : Assignment s.params.sizes.length) :
    ctx ls ν i = (ls.get i).2.erase ν := by
  induction ls with
  | nil => exact i.elim0
  | cons _ _ ih => exact Fin.cases rfl (fun j => ih j) i

def var (ls : Locals s) (i : Fin ls.length) : Expr F s.scheme.ranges (ctx ls) (ls.get i).2 :=
  .leaf fun ν _ => ctx_get ls i ν ▸ Core.Term.var i

/-- Resolution and selection of explicit instances belong to the caller. -/
abbrev Globals (F : Core.Fragment) (s : Signature) :=
  Surface.Path → Option (Global F s.params.types.length s.scheme.ranges)

def Domain (ps : Params) (p : Surface.Pattern) (x : String) (a : ps.Ty) : Prop :=
  ∃ n ann, Elaboration.simple p = some (n, ann) ∧ n.val = x ∧ ∀ t ∈ ann, TypeOf ps t.val a

/-- These rules contain no solver or elaboration algorithm. Conversions and
bounds must be valid under the signature's ranges. -/
inductive Lowers (gs : Globals F s) :
    (ls : Locals s) → Surface.ExprNode → {a : s.params.Ty} →
    Expr F s.scheme.ranges (ctx ls) a → Prop where
  | var {ls p i} : p.rest = [] → ls.findFinIdx? (fun x => x.1 == p.root.val) = some i →
      Lowers gs ls (.ident p) (Source.var ls i)
  | global {ls p g} : ls.findFinIdx? (fun x => x.1 == p.root.val) = none →
      gs p = some g → Lowers gs ls (.ident p) g.expr
  | bool {ls b} : Lowers gs ls (.lit (.bool b)) (.leaf (a := .bool) fun _ _ => .bool b)
  | bit {ls b} : Lowers gs ls (.lit (.bit b)) (.bit b)
  | size {ls x w} : LengthOf s.params.sizes (.var x) w → Lowers gs ls (.lengthVar x) (.size w)
  | paren {ls x a e} : Lowers gs ls x.val (a := a) e → Lowers gs ls (.paren x) e
  | block {ls x a e} : Lowers gs ls x.val (a := a) e → Lowers gs ls (.block x) e
  | typed {ls x t a e} : TypeOf s.params t.val a → Lowers gs ls x.val (a := a) e →
      Lowers gs ls (.typed x t) e
  | convert {ls x a b e same} : Lowers gs ls x (a := a) e →
      Lowers gs ls x (a := b) (.convert e same)
  | app {ls f x a b u v} : Lowers gs ls f.val (a := .arr a b) u → Lowers gs ls x.val v →
      Lowers gs ls (.app f x) (.app u v)
  | lam {ls p rest x e a b t} : Elaboration.distinct (p :: rest) → Domain s.params p x a →
      Lowers gs ((x, a) :: ls) (Elaboration.curry rest e).val (a := b) t →
      Lowers gs ls (.lambda (p :: rest) e) (.lam t)
  | literal {ls items a ts} :
      (∀ i, Lowers gs ls (items.get i).val (a := a) (ts i)) →
      Lowers gs ls (.vector items) (.literal items.length ts)
  | index {ls x first a w xs i lt} : Lowers gs ls x.val (a := .vector a w) xs →
      LengthOf s.params.sizes first.val i → Lowers gs ls (.access x first none) (.index xs i lt)
  | slice {ls x first last a w xs lo hi count eqn fits} :
      Lowers gs ls x.val (a := .vector a w) xs →
      LengthOf s.params.sizes first.val lo → LengthOf s.params.sizes last.val hi →
      Lowers gs ls (.access x first (some last)) (.slice xs lo hi count eqn fits)

structure Checked (gs : Globals F s) (ls : Locals s) (e : Surface.ExprNode) (a : s.params.Ty) where
  term : Expr F s.scheme.ranges (ctx ls) a
  lowers : Lowers gs ls e term

abbrev Synth (gs : Globals F s) (ls : Locals s) (e : Surface.ExprNode) :=
  Σ a, Checked gs ls e a

end Silmaril.Logic.Lem.Numeric.Source
