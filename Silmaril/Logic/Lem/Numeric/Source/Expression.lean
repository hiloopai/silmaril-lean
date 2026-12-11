module

public import Silmaril.Logic.Lem.Numeric.Source.Quantifiers.Defs
public import Silmaril.Logic.Lem.Numeric.Link.Defs
public import Silmaril.Logic.Lem.Elaboration.Expression.Defs

/-! # Declarative lowering of scoped numeric Lem expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source

variable {s : Signature} {F : Core.Fragment}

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

/-- The relation checks canonical global references independently of the
candidate search. A single spelling can have several admitted instances. -/
structure Resolution (F : Core.Fragment) (s : Signature) where
  ns : Elaboration.Namespace
  valid : Surface.Path → (g : Global F s.params.types.length s.scheme.ranges) → (key : s.params.Ty := g.type) → Prop
  numeral : (ls : Locals s) → String → Nat → (a : s.params.Ty) →
    Expr F s.scheme.ranges (ctx ls) a → Prop := fun _ _ _ _ _ => False
  /-- Some references need arguments from the lexical context, such as a dictionary. -/
  inserted : (ls : Locals s) → Surface.Path → (a : s.params.Ty) →
    Expr F s.scheme.ranges (ctx ls) a → Prop := fun _ _ _ _ => False

  /-- Logical primitives are opt-in, independently of lexical names. -/
  full : Quantifiers.FullMap F → Prop := fun _ => False

def Globals.resolution (gs : Globals F s) : Resolution F s :=
  { ns := initial, valid := fun p g k => gs p = some g ∧ k = g.type }

def DomainIn (ns : Elaboration.Namespace) (ps : Params) (p : Surface.Pattern)
    (x : String) (a : ps.Ty) : Prop :=
  ns.constructorAt [x] = none ∧
    ∃ n ann, Elaboration.simple p = some (n, ann) ∧ n.val = x ∧ ∀ t ∈ ann, TypeIn ns ps t.val a

abbrev Domain := DomainIn initial

/-- These rules contain no solver or elaboration algorithm. Conversions and
bounds must be valid under the signature's ranges. Within applications a
key keeps the original tuple boundaries. The unmarked case uses binary
products throughout. -/
inductive LowersIn (gs : Resolution F s) :
    (ls : Locals s) → Surface.ExprNode → {a : s.params.Ty} →
    Expr F s.scheme.ranges (ctx ls) a → (key : s.params.Ty := a) → Prop where
  | var {ls p i} : p.rest = [] → ls.findFinIdx? (fun x => x.1 == p.root.val) = some i →
      LowersIn gs ls (.ident p) (Source.var ls i)
  | global {ls p g k} : ls.findFinIdx? (fun x => x.1 == p.root.val) = none →
      gs.valid p g k → LowersIn gs ls (.ident p) g.expr k
  | inserted {ls p a t} : ls.findFinIdx? (fun x => x.1 == p.root.val) = none →
      gs.inserted ls p a t → LowersIn gs ls (.ident p) t
  | quant {ls all x bs body a u} (q : Quantifiers.FullMap F) :
      gs.full q → gs.ns.constructorAt [x.val] = none → bs.all (Quantifiers.fresh x.val) →
      LowersIn gs ((x.val, a) :: ls) (Quantifiers.rest all bs body).val (a := .bool) u →
      LowersIn gs ls (.quant all (.name x :: bs) body) (Quantifiers.bind q all a u)
  | bool {ls b} : LowersIn gs ls (.lit (.bool b)) (.leaf (a := .bool) fun _ _ => .bool b)
  | bit {ls b} : LowersIn gs ls (.lit (.bit b)) (.bit b)
  | numeral {ls raw k a t} : gs.numeral ls raw k a t → LowersIn gs ls (.lit (.num raw k)) t
  | size {ls x w} : LengthOf s.params.sizes (.var x) w → LowersIn gs ls (.lengthVar x) (.size w)
  | paren {ls x a e k} : LowersIn gs ls x.val (a := a) e k → LowersIn gs ls (.paren x) e k
  | block {ls x a e k} : LowersIn gs ls x.val (a := a) e k → LowersIn gs ls (.block x) e k
  | typed {ls x t a e} : TypeIn gs.ns s.params t.val a → LowersIn gs ls x.val (a := a) e →
      LowersIn gs ls (.typed x t) e
  | convert {ls x a b e same} : LowersIn gs ls x (a := a) e →
      LowersIn gs ls x (a := b) (.convert e same)
  | keyedConvert {ls x a b e same k j} : LowersIn gs ls x (a := a) e k →
      (∀ ν, Satisfies s.scheme.ranges ν → k.erase ν = j.erase ν) →
      LowersIn gs ls x (a := b) (.convert e same) j
  | app {ls f x a b u v d r} : LowersIn gs ls f.val (a := .arr a b) u (.arr d r) →
      LowersIn gs ls x.val v d → LowersIn gs ls (.app f x) (.app u v) r
  | lam {ls p rest x e a b t} : Linear gs.ns (p :: rest) → DomainIn gs.ns s.params p x a →
      LowersIn gs ((x, a) :: ls) (Elaboration.curry rest e).val (a := b) t →
      LowersIn gs ls (.lambda (p :: rest) e) (.lam t)
  | patternLam {ls p rest e a b} {c : Capture s a} {t} :
      Linear gs.ns (p :: rest) → Captures gs.ns s p c →
      LowersIn gs (c.scope ls) (Elaboration.curry rest e).val (a := b) t →
      LowersIn gs ls (.lambda (p :: rest) e) (c.lambda ls t)
  | patternLet {ls binding p body a b u} {c : Capture s a} {v} :
      binding.head = .value p → Linear gs.ns [p] → Captures gs.ns s p c →
      LowersIn gs ls (Elaboration.annotate binding.annotation binding.body).val u →
      LowersIn gs (c.scope ls) body.val (a := b) v →
      LowersIn gs ls (.letIn binding body) (.app (c.lambda ls v) u)
  | matchOne {ls x p e a b u} {c : Capture s a} {v} :
      Linear gs.ns [p] → Captures gs.ns s p c → LowersIn gs ls x.val u →
      LowersIn gs (c.scope ls) e.val (a := b) v →
      LowersIn gs ls (.cases (some x) [(p, e)]) (.app (c.lambda ls v) u)
  | functionOne {ls p e a t} : LowersIn gs ls (.lambda [p] e) (a := a) t →
      LowersIn gs ls (.cases none [(p, e)]) t
  | letIn {ls b x rhs body a t u v} :
      Elaboration.bindingRhs b = some (x, rhs) → gs.ns.constructorAt [x.val] = none →
      LowersIn gs ls rhs.val (a := a) u → LowersIn gs ((x.val, a) :: ls) body.val (a := t) v →
      LowersIn gs ls (.letIn b body) (.app (.lam v) u)
  | ite {ls x y z a c t f} : LowersIn gs ls x.val (a := .bool) c →
      LowersIn gs ls y.val (a := a) t → LowersIn gs ls z.val (a := a) f →
      LowersIn gs ls (.ite x y z) (.app (.app (.app (.cond a) c) t) f)
  | pair {ls x y a b u v k l} : LowersIn gs ls x.val (a := a) u k → LowersIn gs ls y.val (a := b) v l →
      LowersIn gs ls (.tuple [x, y]) (.app (.app (.pair a b) u) v) (.prod k l)
  | tuple {ls x y z xs a b u v k ks} : LowersIn gs ls x.val (a := a) u k →
      LowersIn gs ls (.tuple (y :: z :: xs)) (a := b) v (TupleShape.Symbolic.tuple ks) →
      ks.length = xs.length + 2 →
      LowersIn gs ls (.tuple (x :: y :: z :: xs)) (.app (.app (.pair a b) u) v)
        (TupleShape.Symbolic.tuple (k :: ks))
  | binop {ls x op y a t} : LowersIn gs ls (Elaboration.operatorApp x op y) (a := a) t →
      LowersIn gs ls (.binop x op y) t
  | literal {ls items a ts} :
      (∀ i, LowersIn gs ls (items.get i).val (a := a) (ts i)) →
      LowersIn gs ls (.vector items) (.literal items.length ts)
  | index {ls x first a w xs i lt} : LowersIn gs ls x.val (a := .vector a w) xs →
      LengthOf s.params.sizes first.val i → LowersIn gs ls (.access x first none) (.index xs i lt)
  | slice {ls x first last a w xs lo hi count eqn fits} :
      LowersIn gs ls x.val (a := .vector a w) xs →
      LengthOf s.params.sizes first.val lo → LengthOf s.params.sizes last.val hi →
      LowersIn gs ls (.access x first (some last)) (.slice xs lo hi count eqn fits)

structure CheckedIn (gs : Resolution F s) (ls : Locals s) (e : Surface.ExprNode) (a : s.params.Ty)
    (key : s.params.Ty := a) where
  term : Expr F s.scheme.ranges (ctx ls) a
  lowers : LowersIn gs ls e term key

abbrev SynthIn (gs : Resolution F s) (ls : Locals s) (e : Surface.ExprNode) :=
  Σ a, CheckedIn gs ls e a

abbrev Lowers (gs : Globals F s) := @LowersIn _ _ gs.resolution
abbrev Checked (gs : Globals F s) := CheckedIn gs.resolution
abbrev Synth (gs : Globals F s) := SynthIn gs.resolution

end Silmaril.Logic.Lem.Numeric.Source
