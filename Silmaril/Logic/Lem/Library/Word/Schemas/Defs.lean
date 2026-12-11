module

public import Silmaril.Logic.Lem.Library.Word.Observations.Thms

/-! # Typed matrices for the five quantified Word lemmas -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas
open Elaboration Core CrossTarget
open scoped Core

inductive Law where
  | length | nothing | integer | trim | unbounded
  deriving DecidableEq, Repr

def Law.name : Law → String
  | .length => "boolListFrombitSeq_len"
  | .nothing => "bitSeqFromBoolList_nothing"
  | .integer => "boolListFromInteger_inverse_1"
  | .trim => "boolListFromInteger_inverse_2"
  | .unbounded => "integerFromBitSeq_inv"

abbrev bits {n} : Ty n := .list .bool
abbrev signed {n} : Ty n := .prod .bool bits
abbrev seq := Representation.bitSequence
abbrev opt {n} (a : Ty n) := Structural.Maybe.ty a
abbrev int {n} : Ty n := Scalar.integer
abbrev α : Ty 1 := .param 0

variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
abbrev Export (w : World) (k : Key) (s : Scheme) :=
  {u : w.frag.Const s // w.lookup k = some ⟨s,u⟩}

structure Exports (w : World) where
  eq : Numbers.Emitted.Source.Structural w
  Q : @Sugar.Full w.types _ w.runtime
  on : w.rules.isSome
  pad : Export w ["Word","boolListFrombitSeq"] ⟨0, .arr .nat (seq.arr bits)⟩
  pack : Export w ["Word","bitSeqFromBoolList"] ⟨0, bits.arr (opt seq)⟩
  read : Export w ["Word","integerFromBoolList"] ⟨0, signed.arr int⟩
  write : Export w ["Word","boolListFromInteger"] ⟨0, int.arr signed⟩
  decode : Export w ["Word","integerFromBitSeq"] ⟨0, seq.arr int⟩
  encode : Export w ["Word","bitSeqFromInteger"] ⟨0, (opt .nat).arr (int.arr seq)⟩
  len : Export w ["List","length"] ⟨1, α.list.arr .nat⟩
  null : Export w ["List","null"] ⟨1, α.list.arr .bool⟩
  rev : Export w ["List","reverse"] ⟨1, α.list.arr α.list⟩
  skip : Export w ["List","dropWhile"] ⟨1, (α.arr .bool).arr (α.list.arr α.list)⟩
  empty : Export w ["Maybe","isNothing"] ⟨1, (opt α).arr .bool⟩
  none : Export w ["Maybe","Nothing"] ⟨1, opt α⟩

def lookup (k : Key) (s : Scheme) : Option (Export (world d) k s) := do
  let u ← Shallow.value? d.development k s
  if e : u.key = k then return ⟨u.symbol, (congrArg (world d).lookup e.symm).trans u.found⟩ else none

variable {w : World} {n m : Nat} {Γ : Ctx n m}
open Indreln.Compile

/-- Recover the full quantifier only from an observed law on every predicate. -/
def universal? (r : Ref w.frag n) : Option (@Sugar.Full w.types _ w.runtime) :=
  if h : r.scheme = ⟨1, .arr (.arr α .bool) .bool⟩ then
    letI := w.types
    let c : w.frag.Const ⟨1, .arr (.arr α .bool) .bool⟩ := h ▸ r.sym
    match w.observe _ c with
    | .universal e =>
      let f : Hom ⟨Quantifier⟩ w.frag := fun _ x => match x with | .all => c
      some ⟨f, by funext s x; cases x; exact eq_of_heq e⟩
    | _ => none
  else none

def exports? : Option (Exports (world d)) := do
  let some u := d.development.obligation? ["Word",Law.integer.name] | none
  let q ← (ToHOL.refs u.sentence.body).findSome? universal?
  return {
    eq := ← ToIsabelle.Basic.structural? d
    Q := q
    on := by rw [d.development.files.extension.rules_eq]; rfl
    pad := ← lookup d _ _
    pack := ← lookup d _ _
    read := ← lookup d _ _
    write := ← lookup d _ _
    decode := ← lookup d _ _
    encode := ← lookup d _ _
    len := ← lookup d _ _
    null := ← lookup d _ _
    rev := ← lookup d _ _
    skip := ← lookup d _ _
    empty := ← lookup d _ _
    none := ← lookup d _ _ }

variable (e : Exports w)
abbrev operators : @Sugar.Library w.types _ w.runtime :=
  letI := w.types
  ⟨⟨w.data,w.dataLaw e.on⟩, ⟨w.lists,w.listsLaw e.on⟩⟩

def cmp (a : Ty n) : Term w.frag Γ (Basic.cmpTy a) :=
  Indreln.Binders.rename (fun i => i.elim0)
    (HOL4.FromLem.Basic.Lowering.Comparator.candidate a w e.eq.val false true)

/-- Keep the variable-pattern test that the source compiler places under a quantifier. -/
def every (a : Ty n) (body : Term w.frag (Γ.push a) .bool) : Term w.frag Γ .bool :=
  letI := w.types
  let test : Term w.frag Γ (.arr .bool (.arr (a.arr .bool) (a.arr .bool))) :=
    .lam (.lam (.lam (lem_app% ((Data.cond .bool).map w.data) [.bool true, .app (.var 1) (.var 0), .var 2])))
  .app (e.Q.all a) (lem_app% test [.bool true, .lam body])

def mono {k a} (u : Export w k ⟨0,a⟩) {m} {Δ : Ctx 0 m} : Term w.frag Δ a :=
  (Ref.mk _ u.val Ty.param).term a.subst_id

abbrev poly {k a} (u : Export w k ⟨1,a⟩) (b : Ty n) : Term w.frag Γ (a.subst (fun _ => b)) :=
  .global ⟨_, u.val, fun _ => b⟩

abbrev γ : Ctx 1 3 := ![.bool,bits,α]

def boolEq : Term w.frag Γ (Basic.cmpTy .bool) :=
  letI := w.types
  let both : (i : Fin 2) → Term w.frag Γ (Basic.cmpTy .bool) := fun i =>
    if i = 0 then (operators e).binary .equiv
    else .lam (.lam ((operators e).neg (lem_app% ((operators e).binary .equiv) [.var 1, .var 0])))
  Classes.Dictionary.project w.data (Classes.Dictionary.pack w.data both) 0

/-- The third binder and the type parameter occur only in the context. -/
def trimmed : Term w.frag γ .bool :=
  let rd : Term w.frag γ (signed.arr int) := .global ⟨_,e.read.val, Fin.elim0⟩
  let wr : Term w.frag γ (int.arr signed) := .global ⟨_,e.write.val, Fin.elim0⟩
  let pair : Term w.frag γ (bits.arr signed) := ((Data.pair .bool bits).map w.data).app (.var 0)
  let rev := poly (Γ := γ) e.rev .bool
  let pred := (boolEq (Γ := γ) e).app (.var 0)
  let zs := rev.app (((poly e.skip .bool).app pred).app (rev.app (.var 1)))
  lem_app% (cmp e signed) [wr.app (rd.app (pair.app (.var 1))), pair.app zs]

abbrev Closed := Numbers.Emitted.Closed

def padded : Closed w.frag .bool :=
  every e .nat (every e seq (lem_app% (cmp e .nat)
    [(poly e.len .bool).app (lem_app% (mono e.pad) [.var 1, .var 0]), .var 1]))

def packed : Closed w.frag .bool :=
  letI := w.types
  every e bits (lem_app% ((operators e).binary .equiv)
    [(poly e.empty seq).app ((mono e.pack).app (.var 0)), (poly e.null .bool).app (.var 0)])

def integer : Closed w.frag .bool :=
  every e int (lem_app% (cmp e int) [(mono e.read).app ((mono e.write).app (.var 0)), .var 0])

def unbounded : Closed w.frag .bool :=
  every e int (lem_app% (cmp e int)
    [(mono e.decode).app (lem_app% (mono e.encode) [poly e.none .nat, .var 0]), .var 0])

def matrix : Law → Sentence w.frag
  | .length => (padded e).close
  | .nothing => (packed e).close
  | .integer => (integer e).close
  | .trim => (trimmed e).close
  | .unbounded => (unbounded e).close

open Standard.VerifiedTargets Directives

def retain (k : Key) : Bool :=
  k.head? == some "Word" || k.head? == some "Maybe" ||
  (k.head? == some "List" && ["length","reverse","dropWhile","null"].contains (k.getLast?.getD ""))

open Agreement.Selected (nullOnly)

def form (s : Sentence (world d).frag) :=
  let body := Inline.expand (nullOnly (world d)).templates s.body
  (Linker.beta (unfoldTerm d.development.files.extension retain body)).close

def laws := [Law.length, .nothing, .integer, .trim, .unbounded]

abbrev Den (D : TypeModel) (a : Ty 0) := @Val 0 D Fin.elim0 a

/-- Carry exactly the list and optional-value operations used by the
printed propositions, as well as the six Word functions. -/
structure Functions (I S O N : Type) where
  pad : Nat → S → List Bool
  pack : List Bool → O
  read : Bool × List Bool → I
  write : I → Bool × List Bool
  decode : S → I
  encode : N → I → S
  length : List Bool → Nat
  null : List Bool → Bool
  rev : List Bool → List Bool
  skip : (Bool → Bool) → List Bool → List Bool
  empty : O → Bool
  nothing : N

abbrev At (D : TypeModel) := Functions (Den D int) (Den D seq) (Den D (opt seq)) (Den D (opt .nat))
abbrev Native := Functions Int BitSeq (Option BitSeq) (Option Nat)

def Functions.law {I S O N} (f : Functions I S O N) : Law → Prop
  | .length => ∀ n x, f.length (f.pad n x) = n
  | .nothing => ∀ xs, f.empty (f.pack xs) = f.null xs
  | .integer => ∀ i, f.read (f.write i) = i
  | .trim => ∀ s xs, f.write (f.read (s,xs)) = (s, f.rev (f.skip (· == s) (f.rev xs)))
  | .unbounded => ∀ i, f.decode (f.encode f.nothing i) = i

def project {D : TypeModel} (M : @Model D w.frag) : At D :=
  letI := D
  ⟨M _ e.pad.val Fin.elim0, M _ e.pack.val Fin.elim0,
   M _ e.read.val Fin.elim0, M _ e.write.val Fin.elim0,
   M _ e.decode.val Fin.elim0, M _ e.encode.val Fin.elim0,
   M _ e.len.val (fun _ => ⟨Bool,false⟩), M _ e.null.val (fun _ => ⟨Bool,false⟩),
   M _ e.rev.val (fun _ => ⟨Bool,false⟩), M _ e.skip.val (fun _ => ⟨Bool,false⟩),
   M _ e.empty.val (fun _ => seq.denote Fin.elim0), M _ e.none.val (fun _ => ⟨Nat,0⟩)⟩

abbrev functions : At w.types := project e w.runtime

def signature : List Key :=
  [["Word","boolListFrombitSeq"], ["Word","bitSeqFromBoolList"], ["Word","integerFromBoolList"],
   ["Word","boolListFromInteger"], ["Word","integerFromBitSeq"], ["Word","bitSeqFromInteger"],
   ["List","length"], ["List","null"], ["List","reverse"], ["List","dropWhile"],
   ["Maybe","isNothing"], ["Maybe","Nothing"]]

abbrev Common (l r : World) (k : Key) :=
  ∀ {s} (x : Export l k s) (y : Export r k s), HEq (l.runtime _ x.val) (r.runtime _ y.val)

end Silmaril.Logic.Lem.Library.Word.Schemas
