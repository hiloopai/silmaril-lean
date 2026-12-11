module

public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Client.Thms
public import Silmaril.Logic.Lem.Classes.Dictionary.Thms

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Word.Signed.Ordinary
open Lem Lem.Library Lem.Library.Numbers Lem.Elaboration
open Lem.Core (Fragment Ctx)
open Lem.Standard.VerifiedTargets
open Classes.Dictionary

/-! # Inspect the actual typed Ord, Numeral and NumNegate calls in Num

The scalar basis leaves primitive comparisons opaque. Supply a positive
test for two constructors of its typed syntax. The other symbols still
use the world's comparison. Neither test inspects semantic values.
-/

def scalarTag {a b : Core.Scheme} (x : Scalar.Sym a) (y : Scalar.Sym b) :
    Option (PLift (HEq x y)) :=
  match x, y with
  | .external u, .external v => if h : u = v then some ⟨by cases h; rfl⟩ else none
  | .numeral u, .numeral v => if h : u = v then some ⟨by cases h; rfl⟩ else none
  | _, _ => none

def scalarCmp : Scalar.fragment.SymbolEq :=
  fun _ x y => (scalarTag x y).map fun h => ⟨eq_of_heq h.down⟩

def startCmp (p : Lem.Standard.Prepared .hol) : (World.start p.rules p.types).frag.SymbolEq :=
  let lib := (Basis.onWith (Lem.Library.Adapter.model p.types) (scalarCmp.sum .unknown) p.types).symbolEq
  let core : (p.coreRules.basis p.types).frag.SymbolEq := lib.sum .unknown
  let src : (p.sourceRules.basis p.types).frag.SymbolEq := (core.sum .unknown).sum .unknown
  Fragment.SymbolEq.sum .unknown (Fragment.SymbolEq.sum .unknown src)

/-- Follow the original summands through every later definition or installation. -/
def liftCmp {a b : World} : Extension a b → a.frag.SymbolEq → b.frag.SymbolEq
  | .id .., cmp | .note .., cmp | .replace .., cmp => cmp
  | .comp e f, cmp => liftCmp f (liftCmp e cmp)
  | .add .., cmp => cmp.sum .unknown
  | .install .., cmp => cmp.sum .unknown

variable {ss : Sources} (d : Lem.Standard.Linked .hol ss)

abbrev world := d.development.world

/-- Use the catalogue carriers so word and scalar values reduce at their concrete types. -/
abbrev base := FixedTypes.extend (Rational.extend d.prepared.types)
abbrev types := Scalar.types (base d)

def extraSymbols : (world d).frag.SymbolEq := liftCmp d.development.files.extension (startCmp d.prepared)
theorem types_eq : (world d).types = types d :=
  d.development.files.extension.types_eq.trans d.prepared.rationals.eq_types.symm
theorem rules_eq : (world d).rules = some d.prepared.rules := d.development.files.extension.rules_eq
abbrev runtime := (world d).runtimeAt (types_eq d)

theorem rational_eq : Rational.extend d.prepared.types = d.prepared.types :=
  congrArg Core.TypeModel.mk (funext fun c =>
    if h : Rational.head = c then by subst c; exact d.prepared.rationals.2.symm
    else Core.TypeModel.bind_other _ h _)

theorem base_eq : d.prepared.types = base d :=
  ((congrArg FixedTypes.extend (rational_eq d)).trans d.prepared.words.eq_extend).symm

def scalar : @Pattern.Includes (types d) _ _ (runtime d) (Scalar.model (base d)) :=
  letI := types d
  let p := d.prepared
  let i : @Pattern.Includes (types d) _ _ (p.rules.basis (types d)).reference
      ((Lem.Library.Adapter.rules .hol p.types).basis (types d)).reference :=
    ⟨fun _ x => .inr (.inl (.inl (.inl x))), rfl⟩
  let j : @Pattern.Includes (types d) _ _ ((Lem.Library.Adapter.rules .hol p.types).basis (types d)).reference
      (Scalar.model (base d)) := by
    rw [show p.types = base d from base_eq d]
    exact includeThrough (Lem.Library.Adapter.ownBasis .hol _) ⟨.left, rfl⟩
  includeThrough ((world d).includes (rules_eq d) (types_eq d)) (includeThrough i j)

/-- Parent pair and conditional operations admitted by this development. -/
def data : @Pattern.Includes (types d) _ _ (runtime d) (@Core.Data.model (types d)) := (world d).dataIncludes (rules_eq d) (types_eq d)

/-! ## Operations selected from the numeric catalogue -/

def magnitude : Numbers.Op (types d) :=
  ⟨"Num", "naturalFromInteger", .arr Scalar.integer Scalar.natural, Int.natAbs⟩

def readInt (w : Width) : Numbers.Op (types d) :=
  let f : @Core.Val _ (types d) Fin.elim0 (w.ty.arr Scalar.integer) :=
    match w with | .w32 => BitVec.toInt | .w64 => BitVec.toInt
  ⟨"Num", if w = .w32 then "integerFromInt32" else "integerFromInt64", _, f⟩

def writeNat (w : Width) : Numbers.Op (types d) :=
  let f : @Core.Val _ (types d) Fin.elim0 (Core.Ty.arr Scalar.natural w.ty) :=
    match w with | .w32 => BitVec.ofNat 32 | .w64 => BitVec.ofNat 64
  ⟨"Num", w.name ++ "FromNatural", _, f⟩

def negate (w : Width) : Numbers.Op (types d) :=
  let f : @Core.Val _ (types d) Fin.elim0 (w.ty.arr w.ty) :=
    match w with | .w32 => fun (x : BitVec 32) => -x | .w64 => fun (x : BitVec 64) => -x
  ⟨"Num", w.name ++ "Negate", _, f⟩

def hasSite (op : Numbers.Op (types d)) : Job → Bool
  | .install s ⟨_, .spec x none _⟩ p => decide (s.key x.val = op.key ∧ p = op.publication)
  | _ => false

/-- Resolution alone is insufficient. Require a val installation at the same key. -/
structure Slot (op : Numbers.Op (types d)) where
  ref : Shallow.Value d.development op.key op.scheme
  key : ref.key = op.key
  site : d.development.files.jobs.any (hasSite d op)

def slot? (op : Numbers.Op (types d)) : Option (Slot d op) := do
  let ref ← Shallow.value? d.development op.key op.scheme
  if h : ref.key = op.key ∧ d.development.files.jobs.any (hasSite d op) then
    return ⟨ref, h.1, h.2⟩
  else none

variable {d}

def Slot.term {op : Numbers.Op (types d)} {n : Nat} {Γ : Core.Ctx 0 n} (c : Slot d op) :
    Core.Term (world d).frag Γ op.ty := Indreln.Binders.global c.ref.symbol

/-! ## Reconstructing the dictionary projections -/

variable (d) (w : Width)

/-- This selection only controls expansion. A key does not imply a method law. -/
def retain : Selection
  | ["Num", x] => !(x == Client.source w || x == w.name ++ "FromInteger" ||
      x.startsWith "#instance:" || x == "integerLess" || x == "integerFromNumeral")
  | _ => true

def expanded (c : (world d).frag.Const (Client.scheme w)) : Body (world d).frag (Client.scheme w) :=
  unfoldTerm d.development.files.extension (retain w) (Indreln.Binders.global c)

abbrev ctx := Ctx.push Fin.elim0 (input w).ty
abbrev Arg := Core.Term (world d).frag (ctx w)
def order : Core.Ty 0 :=
  .arr Scalar.integer (.arr Scalar.integer (Scalar.atom ["Basic_classes"] "ordering"))
abbrev rel : Core.Ty 0 := .arr Scalar.integer (.arr Scalar.integer .bool)
def ordTypes : Fin 5 → Core.Ty 0 := Fin.cases order (fun _ => rel)

structure Parts where
  read : Slot d (readInt d (input w))
  abs : Slot d (magnitude d)
  write : Slot d (writeNat d w)
  neg : Slot d (negate d w)
  compare : Arg d w order
  other : Fin 3 → Arg d w rel

/-- Recover the four methods whose values are irrelevant to this call. The complete
typed body, including every projection and its operand, is checked afterwards. -/
def parts? (t : Body (world d).frag (Client.scheme w)) : Option (Parts d w) := do
  let .lam _ (.app (.app (.app _ test) _) _) := t.erase | none
  let .app (.app (.app _ (.app _ dict)) _) _ := test | none
  let .app (.app _ comp) (.app (.app _ _) tail) := dict | none
  let .app (.app _ le) (.app (.app _ gt) (.app (.app _ ge) _)) := tail | none
  let cmp ← comp.check (ctx w) order
  let x ← le.check (ctx w) rel
  let y ← gt.check (ctx w) rel
  let z ← ge.check (ctx w) rel
  return ⟨← slot? d _, ← slot? d _, ← slot? d _, ← slot? d _, cmp, ![x, y, z]⟩

variable {d w}

def Parts.methods (u : Parts d w) : (i : Fin 5) → Arg d w (ordTypes i) :=
  letI := types d
  Fin.cases u.compare (Fin.cases ((Scalar.External.comparison .integer .lt).term.map (scalar d).hom) u.other)

def Parts.less (u : Parts d w) : Arg d w rel :=
  letI := types d
  project (data d).hom (ts := ordTypes) (pack (data d).hom u.methods) 1

def single {a : Core.Ty 0} (t : Arg d w a) : Arg d w a :=
  letI := types d
  project (data d).hom (ts := fun _ : Fin 1 => a) (pack (data d).hom fun _ : Fin 1 => t) 0

def zero (d : Lem.Standard.Linked .hol ss) (w : Width) : Arg d w Scalar.integer :=
  letI := types d
  let coerce := (Scalar.External.fromNumeral .integer).term.map (scalar d).hom
  .app (single (.lam (.app coerce (.var 0)))) ((Scalar.payload 0).map (scalar d).hom)

def Parts.body (u : Parts d w) : Body (world d).frag (Client.scheme w) :=
  letI := types d
  let i := Core.Term.app u.read.term (.var 0 : Arg d w (input w).ty)
  let mag := Core.Term.app u.write.term (.app u.abs.term i)
  let test := Core.Term.app (.app u.less i) (zero d w)
  .lam (.app (.app (.app ((Core.Data.cond w.ty).map (data d).hom) test) (.app (single u.neg.term) mag)) mag)

variable (d w) (c : (world d).frag.Const (Client.scheme w))

structure Checked where
  parts : Parts d w
  agrees : ∀ (T : Core.TypeModel) (m : @Core.Model T (world d).frag),
    (expanded d w c).value m = parts.body.value m

/-- Certify the full ordinary definition, independently of any printer. -/
def check : Option (Checked d w c) := do
  let t := expanded d w c
  let u ← parts? d w t
  let extra := extraSymbols d
  let test : (world d).frag.SymbolEq := fun s x y => (world d).symbolEq s x y <|> extra s x y
  let ⟨eq⟩ ← Directives.Linker.compareBodiesWith (s := Client.scheme w) test t u.body
  return ⟨u, eq⟩

/-- The ordinary Num conversion and the generated client have separate checks. -/
structure Cast where
  client : Client.Checked d w ["Casts", (clientKey w).name] (clientKey w)
  original : Checked d w client.original.symbol

def cast? : Option (Cast d w) := do
  let u ← Client.check d w ["Casts", (clientKey w).name] (clientKey w)
  return ⟨u, ← check d w u.original.symbol⟩

structure Batch where
  comparisons : Basic.Lowering.Domains.Accepted d
  casts : ∀ v, Cast d v

def batch? : Option (Batch d) := do
  let cs ← Basic.Lowering.Domains.check d
  let x ← cast? d .w32
  let y ← cast? d .w64
  return ⟨cs, fun v => match v with | .w32 => x | .w64 => y⟩

end Silmaril.Logic.HOL4.FromLem.Word.Signed.Ordinary
