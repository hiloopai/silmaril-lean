module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Catalogue

/-! # Relation heads and kernel let-binders at measured word widths -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields)
open Assertions (isa)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)

def orderName (i : Bool) : Compare → Key
  | .signedLess => if i then ["Word", "word_sless"] else ["words", "word_lt"]
  | .signedLessEq => if i then ["Word", "word_sle"] else ["words", "word_le"]
  | .unsignedLess => if i then ["Orderings", "ord_class.less"] else ["words", "word_lo"]
  | .unsignedLessEq => if i then ["Orderings", "ord_class.less_eq"] else ["words", "word_ls"]

inductive Rel : Ty 0 → Type where
  | eq (a : Ty 0) (i : DecidableEq (val d a)) : Rel a
  | order (o : Compare) (w : Width d)
    (u : Export (world d) (Symbol.compare o).key (Symbol.compare o).scheme)
    (job : Agreement.supplied d (.compare o)) : Rel (ty w.n)

variable {a : Ty 0}
def Rel.name : Rel d a → Key
  | .eq .. => Printed.name (isa t) .eq
  | .order o .. => orderName (isa t) o

/-- The nominal dimension gives a computational reading of the installed order. -/
def Width.comparison (w : Width d) (o : Compare) : Instance d (.compare o) (fun _ => ind w.n) :=
  let e := Word.Symbol.compare o
  let δ := env d (fun _ : Fin 1 => ind w.n)
  have h : (P d).width (δ 0) = w.n := by
    change (P d).width (@Ty.denote _ (D d) Fin.elim0 (indexTy _)) = _
    rw [(P d).index_denote _ w.found, (P d).index_width w.found]
  have pos : 0 < w.n := h ▸ (P d).positive _
  recover (e.meaning d.prepared.backend (Word.fixed w.n pos) d.prepared.types δ)
    (uniform e (P d) _ _ _ rfl w.n pos h)

def Rel.template (c : Linked.Certificate d) : (p : Rel d a) → Linked.T0 d (Basic.cmpTy a)
  | .eq x i => @Linked.cmpNat _ _ d _ _ c.exports x i
  | .order o w u job =>
    let σ := fun _ : Fin 1 => ind w.n
    let x := w.comparison d o
    Linked.inst d u.val σ rfl x.val
      (heq_of_eq ((congrFun (Observations.word d (.compare o) job u.property) (env d σ)).trans x.property.symm))

def sizes := [4, 5, 7, 8, 11, 13, 16].filterMap (width? d)
def operations : List (Op d) :=
  let ws := sizes d
  basic d ++ ws.flatMap fun w => single d w ++ ws.flatMap fun v =>
    multiple d w v ++ ((ws.find? (fun u => u.n == w.n + v.n)).toList.map (cat d w v))

def letTy (i : Bool) (a : Ty 0) : Ty 0 :=
  if i then a.arr ((a.arr .bool).arr .bool) else (a.arr .bool).arr (a.arr .bool)

inductive Symbol : Scheme → Type where
  | op (x : Op d) (known : x ∈ operations d) : Symbol x.scheme
  | rel {a : Ty 0} (p : Rel d a) : Symbol ⟨0, Basic.cmpTy a⟩
  | neg : Symbol ⟨0, .arr .bool .bool⟩
  | bind (a : Ty 0) : Symbol ⟨0, letTy (isa t) a⟩

abbrev F := Fragment.mk (Symbol d)
def key : {s : Scheme} → Symbol d s → Key
  | _, .op e _ => e.key
  | _, .rel p => p.name d
  | _, .neg => if isa t then ["HOL", "Not"] else ["bool", "~"]
  | _, .bind _ => if isa t then ["HOL", "Let"] else ["bool", "LET"]

def binding (a : Ty 0) (i : Bool) : Closed (F d) (letTy i a) :=
  match i with
  | true => .lam (.lam (.app (.var 0) (.var 1)))
  | false => .lam (.lam (.app (.var 1) (.var 0)))

variable (c : Linked.Certificate d)

def letValue (i : Bool) (a : Ty 0) (δ : TyEnv 0) : @Val _ (D d) δ (letTy i a) :=
  match i with
  | true => fun x f => f x
  | false => fun f x => f x

def model : @Model (D d) (F d)
  | _, .op e _, δ => e.run δ
  | _, .rel p, δ => Numbers.atEnv (p.template d c).closed δ
  | _, .neg, _ => Bool.not
  | _, .bind a, δ => letValue d (isa t) a δ

abbrev value (p : Closed (F d) a) := @Term.value _ (D d) _ _ (model d c) p Fin.elim0
def rules : Directives.Inline.Rules (F d)
  | _, .bind a => some (binding d a (isa t))
  | _, _ => none

theorem binding_eq (i : Bool) (b : Ty 0) :
    @Term.value _ (D d) _ _ (model d c) (binding d b i) = letValue d i b := by
  cases i <;> rfl

theorem agrees : @Directives.Inline.Rules.Agrees _ (D d) (rules d) (model d c) := by
  intro s sym body h
  cases sym <;> cases h
  exact binding_eq d c _ _

def reduced (u : Closed (F d) a) :=
  Directives.Linker.beta (Directives.Inline.expand (rules d).templates u)

theorem reduced_eq (u : Closed (F d) a) : value d c (reduced d u) = value d c u := by
  let _ := D d
  unfold reduced value Term.value
  rw [Directives.Linker.eval_beta, Directives.Inline.eval_rules _ _ _ (agrees d c)]

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
