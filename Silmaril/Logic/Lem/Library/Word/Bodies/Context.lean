module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Library.Word.Representation
public import Silmaril.Logic.Lem.Library.Word.Bodies.Symbols
public import Silmaril.Logic.Lem.Library.Structural.Maybe.Thms
public import Silmaril.Logic.Lem.Recursion.Spine.Elaborate
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # Monomorphic import context for the pinned Word bodies

The list element is bool. Use the actual datatype operators and the
class library's Numeral selector, instance search and scalar payload.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Representation
open Silmaril.Logic.Lem.Datatype.Adapter (anchor)
open scoped Shallow

abbrev seqHead := (header []).head (0 : Fin 1)
abbrev seq : Ty 0 := .named seqHead anchor (fun _ => .bool)
abbrev opt (a : Ty 0) : Ty 0 := .named maybeHead anchor (fun _ => a)
abbrev bits : Ty 0 := .list .bool
abbrev parts := bits.prod .bool
abbrev pred : Ty 0 := .arr .bool .bool
abbrev empty : TyEnv 0 := fun _ => ⟨Bool, false⟩

variable {base : TypeModel} (s : Shapes (Scalar.types base))

abbrev sg := group s.old s.mem
abbrev mg := maybeGroup s.prior

def table : Datatype.Adapter.Coverage.Table (Scalar.types base) where
  lookup c :=
    if h : seqHead = c then some ⟨⟨_,sg s⟩,s.sequenceLaw,(0 : Fin 1),h⟩
    else if h : maybeHead = c then some ⟨⟨_,mg s⟩,s.maybeLaw,(0 : Fin 1),h⟩ else none

abbrev operators := @Model.sum (Scalar.types base) _ _ s.sequenceLaw.model s.maybeLaw.model

/-- Supply the coverage table's two known entries by proof. No equality
test on the surrounding ledger of earlier type declarations is needed. -/
def patterns : Pattern.Linker.Profile :=
  letI := Scalar.types base
  let T := table s
  letI := Datatype.Adapter.Coverage.observations T
  .on (operators s) (Datatype.Adapter.Coverage.observations T) fun f ns _ r =>
    let word : Pattern.Includes _ s.sequenceLaw.model := includeThrough f ⟨Hom.left, rfl⟩
    let maybe : Pattern.Includes _ s.maybeLaw.model := includeThrough f ⟨Hom.right, rfl⟩
    { r with head? := fun p => match ns.constructorAt (components p) with
      | some ["Word","BitSeq"] => some ⟨3, fun a => do
          let inst ← (header s.old).instance? (0 : Fin 1) a
          let b := {header := header s.old, group := sg s, law := s.sequenceLaw,
                    index := (0 : Fin 1), tag := (0 : Fin 1), sizes := inst.sizes, args := inst.args
                    : Datatype.Adapter.Branch _ _}
          return inst.eq ▸ Datatype.Adapter.Coverage.constructor T b rfl word⟩
      | some ["Maybe", name] =>
        if name == "Nothing" || name == "Just" then
          let c : Fin 2 := if name == "Just" then 1 else 0
          some ⟨c.val, fun a => do
            let inst ← (Structural.Maybe.header s.prior).instance? (0 : Fin 1) a
            let b := {header := Structural.Maybe.header s.prior, group := mg s, law := s.maybeLaw,
                      index := (0 : Fin 1), tag := c, sizes := inst.sizes, args := inst.args
                      : Datatype.Adapter.Branch _ _}
            return inst.eq ▸ Datatype.Adapter.Coverage.constructor T b rfl maybe⟩
        else none
      | _ => r.head? p }

variable (t : Surface.Target)

def prim := (Library.Adapter.rules t base).union (Classes.Adapter.rules t) rfl
def policy := (prim (base := base) t).union
  (Pattern.Linker.rulesWith (patterns s) t (Scalar.types base)) rfl

def lib : Component (Library.Adapter.rules t base) (policy s t) (Scalar.types base) :=
  (Component.left (a := Library.Adapter.rules t base) (b := Classes.Adapter.rules t) rfl).trans
    (Component.left (a := prim t) (b := Pattern.Linker.rulesWith (patterns s) t (Scalar.types base)) rfl)

def cls : Component (Classes.Adapter.rules t) (policy s t) (Scalar.types base) :=
  (Component.right (a := Library.Adapter.rules t base) (b := Classes.Adapter.rules t) rfl).trans
    (Component.left (a := prim t) (b := Pattern.Linker.rulesWith (patterns s) t (Scalar.types base)) rfl)

def root := World.start (policy s t) (Scalar.types base)

def primitives := includeThrough ((lib s t).includes (w := root s t) rfl rfl)
    (Library.Adapter.ownBasis t base)

def scalar (e : Scalar.External) : Entry (root s t).frag :=
  letI := Scalar.types base
  (Scalar.External.entry e).map (Hom.left.comp (primitives s t).hom)

def boolean (e : Boolean.Op) : Entry (root s t).frag :=
  letI := Scalar.types base
  (Boolean.entry e).map (Hom.right.comp (primitives s t).hom)

open Classes.Adapter (numeralClass conversion conversionKey)

def numFile := lem_files% ["num.lem" =>
"class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end
instance (Numeral integer)
  let fromNumeral n = integerFromNumeral n
end"]

abbrev kind (signed : Bool) : Scalar.Number := if signed then .integer else .nat
def numDecls := (numFile.val.head (by decide +kernel)).decls
def numeralDecl := numDecls[0]'(by decide +kernel)
def instanceDecl (signed : Bool) :=
  if signed then numDecls[2]'(by decide +kernel) else numDecls[1]'(by decide +kernel)
def factory (signed : Bool) := ["Num", Classes.Adapter.factoryName (instanceDecl signed).span]

def profile (signed : Bool) : Classes.Profile :=
  ⟨numeralClass, ⟨⟨0, (kind signed).ty⟩, []⟩, false⟩

def number (signed : Bool) : Body (root s t).frag (profile signed).builder.lower :=
  letI := Scalar.types base
  let cv := ((Scalar.External.fromNumeral (kind signed)).term (Γ := Fin.elim0)).map
    (Hom.left.comp (primitives s t).hom)
  .app (.app ((Data.pair _ _).map (root s t).data) cv) (.bool true)

def rootIds : (root s t).frag.SymbolEq :=
  let D := Scalar.types base
  let prim := Basis.onWith (Library.Adapter.model base) (scalarIds.sum boolIds) D
  let classes := (Classes.Adapter.rules t).basis D
  let patterns := (Pattern.Linker.rulesWith (patterns s) t D).basis D
  World.initial.symbolEq.sum ((prim.symbolEq.sum classes.symbolEq).sum patterns.symbolEq)

def imports (signed : Bool) : World :=
  let r := root s t
  let w := { r with symbolEq := rootIds s t, bodyAt := fun _ => none, inlineAt := fun _ => none, lookup := fun k =>
    match k with
    | ["Bool", "not"] => some (boolean s t .neg)
    | ["Bool", "<->"] => some (boolean s t (.bin .equiv))
    | ["Num", "natMinus"] => some (scalar s t (.arithmetic .nat .minus))
    | ["Num", "natAdd"] => some (scalar s t (.arithmetic .nat .add))
    | ["Num", "natLess"] => some (scalar s t (.comparison .nat .lt))
    | ["Num", "natLessEqual"] => some (scalar s t (.comparison .nat .le))
    | ["Num", "integerMult"] => some (scalar s t (.arithmetic .integer .mult))
    | ["Num", "integerAdd"] => some (scalar s t (.arithmetic .integer .add))
    | ["Num", "integerNegate"] => some (scalar s t .integerNegate)
    | _ => none }
  let v := w.extend (factory signed) _ (number s t signed)
  let z := v.extend conversionKey _ (numeralClass.selector conversion v.data)
  { z with notes := [(cls s t).note (w := z) rfl (.factory (factory signed) (profile signed) none),
                     (cls s t).note (w := z) rfl (.cls numeralClass [conversion])] }

structure Site where
  world : World
  enabled : world.rules = some (policy s t)
  types : world.types = Scalar.types base
  ops : @Pattern.Includes (Scalar.types base) _ _ (world.runtimeAt types) (operators s)

def start (signed : Bool) : Site s t :=
  letI := Scalar.types base
  let w := (imports s t signed).batch (fun _ => none) (operators s)
    (fun [_] a _ δ => (a.body.denote δ).point)
    (symbolEq := (groupIds (sg s)).sum (groupIds (mg s)))
  ⟨w, rfl, rfl, ⟨Hom.right, rfl⟩⟩

def listNames := ["::","++","reverseAppend","reverse","length","map_tr","count_map","map","reverseMap",
  "dest_init_aux","dest_init","splitAtAcc","splitAt","take","drop","splitWhile_tr","splitWhile","dropWhile"]
def listKeys := listNames.map fun x => (x, ["List", x])
def wordNames := ["BitSeq","cleanBitSeq","resizeBitSeq","integerFromBoolListAux","integerFromBoolList"]

def visible (signed := false) : Namespace :=
  .table ["Word"] (listKeys ++ wordNames.map (fun x => (x, ["Word",x])) ++
    [("fst",["Tuple","fst"]), ("snd",["Tuple","snd"]), ("Just",["Maybe","Just"]), ("Nothing",["Maybe","Nothing"]),
     ("not",["Bool","not"]), ("isEqual",["Bool","<->"]), ("-",["Num","natMinus"]), ("<",["Num","natLess"]),
     ("<=",["Num","natLessEqual"]), ("+",["Num", if signed then "integerAdd" else "natAdd"]),
     ("*",["Num","integerMult"]), ("~",["Num","integerNegate"])])
    [("List", .mk ["List"] listKeys [])]
    {constructors := [["Word","BitSeq"], ["Maybe","Nothing"], ["Maybe","Just"]],
     types := [("bitSequence",seqHead), ("maybe",maybeHead), ("integer",Scalar.head ["Num"] "integer")],
     sources := [(numeralClass.path,numeralDecl.val), (factory signed,(instanceDecl signed).val)]}

namespace Site
variable {s t} (v : Site s t)

abbrev runtime := v.world.runtimeAt v.types

def add (key : Key) {a : Scheme} (u : Body v.world.frag a) : Site s t :=
  letI := Scalar.types base
  ⟨v.world.extend key a u, v.enabled, v.types,
   includeThrough ⟨Hom.left, by cases v with | mk w hr hd _ => cases w; cases hd; rfl⟩ v.ops⟩

def hook : ExpressionHook v.world :=
  let n := Classes.Adapter.numerals (cls s t) (lib s t) rfl
  let p : Component (Pattern.Linker.rulesWith (patterns s) t (Scalar.types base)) (policy s t)
      (Scalar.types base) := Component.right (a := prim t) (b := Pattern.Linker.rulesWith _ _ _) rfl
  let e := Pattern.Linker.expressionHook p v.enabled v.types ⟨v.types,v.ops⟩
  fun ns ps go ls Γ x h => n.expression _ v.enabled v.types ns ps go ls Γ x h <|> e ns ps go ls Γ x h

def booleanLists : Site s t :=
  let a := v.add ["List","::"] (a := ⟨0,Ty.arr .bool (bits.arr bits)⟩) ((Core.Lists.cons .bool).map v.world.lists)
  let b := a.add ["Tuple","fst"] (a := ⟨0,(bits.prod bits).arr bits⟩) ((Data.fst bits bits).map a.world.data)
  b.add ["Tuple","snd"] (a := ⟨0,(bits.prod bits).arr bits⟩) ((Data.snd bits bits).map b.world.data)

def constructors : Site s t :=
  letI := Scalar.types base
  let op : Datatype.Group.Op (sg s) anchor (0 : Fin 1) (0 : Fin 1) _ := .ctor
  let b := v.add ["Word","BitSeq"] (a := ⟨0,(opt .nat).arr (.arr .bool (bits.arr seq))⟩)
    ((op.term (fun _ => .bool)).map (Hom.left.comp v.ops.hom))
  let no : Datatype.Group.Op (mg s) anchor (0 : Fin 1) (0 : Fin 2) _ := .ctor
  let yes : Datatype.Group.Op (mg s) anchor (0 : Fin 1) (1 : Fin 2) _ := .ctor
  let c := b.add ["Maybe","Nothing"] (a := ⟨1,.named maybeHead anchor (fun _ => .param 0)⟩)
    ((no.term (fun _ => .param 0)).map (Hom.right.comp b.ops.hom))
  c.add ["Maybe","Just"] (a := ⟨1,.arr (.param 0) (.named maybeHead anchor (fun _ => .param 0))⟩) ((yes.term (fun _ => .param 0)).map (Hom.right.comp c.ops.hom))

end Site
end Silmaril.Logic.Lem.Library.Word.Bodies
