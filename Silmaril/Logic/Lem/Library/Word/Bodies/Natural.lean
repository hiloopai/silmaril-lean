module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Integer
public import Silmaril.Logic.Lem.Library.Numbers.Defs
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # Imports and checked recursion equation for binary digit extraction -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow

set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

abbrev natural : Ty 0 := Scalar.natural
abbrev digitsTy := bits.arr (natural.arr bits)

/-- These three imports agree in both prover profiles, regardless of the
HOL4 choices at integer division and remainder by zero. -/
def used (base : TypeModel) (p : Numbers.Profile) :=
  (Numbers.integral p base).filter fun e =>
    ["naturalDiv", "naturalMod", "naturalFromInteger"].contains e.name

theorem used_eq (p : Numbers.Profile) : used base p = used base .isabelle := by lem_rfl

def arithmetic (base : TypeModel) (t : Surface.Target) : Numbers.Catalogue (Scalar.types base) :=
  ⟨t, [], used base .isabelle⟩

def arithmeticName (base : TypeModel) (t : Surface.Target) (k : Key) :
    Option (Entry (arithmetic base t).fragment) :=
  (arithmetic base t).operations.attach.findSome? fun e =>
    if e.val.key == k then some ⟨_, .op e.val e.property⟩ else none

/-- Comparing imported names is sufficient only because the selected
catalogue has no repeated keys. -/
theorem arithmetic_distinct :
    ((arithmetic base t).operations.map Numbers.Op.key).Nodup := by
  change [["Num","naturalDiv"],["Num","naturalMod"],["Num","naturalFromInteger"]].Nodup
  decide

def arithmeticIdsAt (base : TypeModel) (t : Surface.Target) :
    {a b : Scheme} → (x : Numbers.Symbol (arithmetic base t) a) →
    (y : Numbers.Symbol (arithmetic base t) b) → Option (PLift (HEq x y))
  | _, _, .op x hx, .op y hy =>
    if h : x.key = y.key then
      some ⟨by cases List.inj_on_of_nodup_map (arithmetic_distinct t) hx hy h; rfl⟩
    else none

def arithmeticIds (base : TypeModel) (t : Surface.Target) : (arithmetic base t).fragment.SymbolEq :=
  fun _ x y => (arithmeticIdsAt base t x y).map fun e => ⟨eq_of_heq e.down⟩

def Site.batch {s : Representation.Shapes (Scalar.types base)} {t}
    (d : Site s t) {F : Fragment} (names : Key → Option (Entry F))
    (N : @Model (Scalar.types base) F) (cmp : F.SymbolEq := .unknown) : Site s t :=
  let w := d.world.batch names (d.types.symm ▸ N) (fun [_] a _ δ => (a.body.denote δ).point) (symbolEq := cmp)
  letI := Scalar.types base
  ⟨w,d.enabled,d.types,includeThrough ⟨Hom.left, by cases d with | mk v _ hd _ => cases v; cases hd; rfl⟩ d.ops⟩

def numbers :=
  (Compiled.withResizeBitSeq s t).batch (arithmeticName base t) (arithmetic base t).model (arithmeticIds base t)

/-- Compute equality on a scalar carrier using the two Num comparisons. -/
def Site.orderEq {s : Representation.Shapes (Scalar.types base)} {t}
    (v : Site s t) (k : Scalar.Number) : Body v.world.frag ⟨0,k.ty.arr (k.ty.arr .bool)⟩ :=
  .lam (.lam (.app (.app (.app ((Data.cond .bool).map v.world.data)
    (.app (.app (v.scalarTerm (.comparison k .lt)) (.var 1)) (.var 0)))
    (.bool false)) (.app (.app (v.scalarTerm (.comparison k .le)) (.var 1)) (.var 0))))

@[inline] def naturalEq : Body (numbers s t).world.frag ⟨0,natural.arr (natural.arr .bool)⟩ :=
  (numbers s t).orderEq .natural

def eqNatural : Nat → Nat → Bool := (numbers s t).eval (naturalEq s t)
def naturalDecl := (Text.naturalNumerals.val.head (by decide +kernel)).decls.head (by decide +kernel)
def naturalFactory := ["Num",Classes.Adapter.factoryName naturalDecl.span]

def naturalSite :=
  let v := (numbers s t).publish ["Num","naturalEq"] (naturalEq s t)
  let w := v.add ["Num","naturalGreater"] (a := ⟨0,natural.arr (natural.arr .bool)⟩)
    (v.scalarTerm (.comparison .natural .gt))
  w.numeral .natural naturalFactory

def writeNames (signed : Bool) : Namespace :=
  (visible signed).overlay (.table ["Word"]
    [("=", ["Num","naturalEq"]), (">",["Num","naturalGreater"]), ("<", ["Num","integerLess"]),
     ("/",["Num","naturalDiv"]), ("mod", ["Num","naturalMod"]), ("naturalFromInteger", ["Num","naturalFromInteger"]),
     ("boolListFromNatural", ["Word","boolListFromNatural"]), ("boolListFromInteger", ["Word","boolListFromInteger"])] []
    {types := [("natural",Scalar.head ["Num"] "natural")], sources := [(naturalFactory,naturalDecl.val)]})

def digitBinding :=
  (binding? Text.boolListFromNatural "boolListFromNatural").get (by lem_rfl)

@[inline] def digitTerm :=
  (success (functional (naturalSite s t) (writeNames false) digitBinding digitsTy) (by lem_rfl)).val

abbrev Digits := List Bool → Nat → List Bool
def digitStep : Digits → Digits := (naturalSite s t).eval (digitTerm s t)

/-- Run the checked right-hand side with access only to smaller remainders.
The clause proof shows its value is independent of the out-of-domain case. -/
def runDigits (next : Digits → Digits) (xs : List Bool) (n : Nat) : List Bool :=
  next (fun ys m => if m < n then runDigits next ys m else []) xs n
termination_by n

/-- Capture the compiled functional once before descending. -/
def extract : Digits := runDigits ((naturalSite s t).eval (digitTerm s t))

end Silmaril.Logic.Lem.Library.Word.Bodies
