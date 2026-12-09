module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision

open Silmaril.Logic.Smt

/-- Encode symbol bytes in the existing v1 wire, without interpreting a
symbol's spelling. The symbols below are matched against the exact terms. -/
def wireName (s : String) : String :=
  let digits := "0123456789abcdef".toList.toArray
  "h" ++ String.ofList (s.toUTF8.data.toList.flatMap fun b =>
    [digits[b.toNat / 16]!, digits[b.toNat % 16]!])

def dt (s : String) : SE := .list [.atom "datatype", .atom (wireName s)]
def app (op : String) (es : List SE) : SE := .list (.atom op :: es)
def const (n : String) (s : SE) : SE := app "const" [.atom (wireName n), s]
def iv (n : String) : SE := const n (.atom "int")
def bv (n : String) : SE := const n (.atom "bool")
def lv (n : String) : SE := const n (dt "Loaded_Int")
def lit (z : Int) : SE := app "numeral" [.atom (toString z)]
def iteTerm (c a b : SE) : SE := app "ite" [c, a, b]
def ctor (n ty : String) (xs : List SE) : SE := app "ctor" (.atom (wireName n) :: dt ty :: xs)
def spec (z : Int) : SE := ctor "specified_Int" "Loaded_Int" [lit z]
def unspec : SE := ctor "unspecified_Int" "Loaded_Int" [ctor "basic_ty" "Ctype"
  [ctor "integer_bty" "BasicType" [ctor "signed_ity" "IntegerType" [ctor "int_ibty" "IntegerBaseType" []]]]]
def isSpec (x : SE) : SE := app "is" [.atom (wireName "specified_Int"), x]
def getInt (x : SE) : SE := app "field" [.atom (wireName "get_Int"), .atom "int", x]
def le (a b : SE) : SE := app "le" [a,b]

-- The names are the declarations used by the pinned terms, not source keys.
def minName := "ivmin(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!8"
def maxName := "ivmax(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!24"
def unsignedName := "is_unsigned(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!56"
def primitive := "load__501_518!139"
def condition := "_488_545!106"
def tested := "_489_543!104"
def testedValue := "_490_544!105"
def eqLiteral := "_491_531!92"
def zeroArg := "_492_532!93"
def eqLiteralValue := "_493_533!94"
def zeroValue := "_494_534!95"
def loadArg := "_496_519!80"
def literalArg := "_497_520!81"
def loadValue := "_498_521!82"
def literalValue := "_499_522!83"

def narrow (z ru du rs ds : String) : SE :=
  let x := iv z
  let hi := iv maxName
  let adjusted (r d : String) :=
    iteTerm (le (iv r) hi) (iv r) (app "add" [iv r, app "mul" [lit (-1),iv d]])
  iteTerm (conj (le (iv minName) x) (le x hi)) x
    (iteTerm (bv unsignedName) (adjusted ru du) (adjusted rs ds))

def compareLoaded (x y : String) (a b : SE) : SE :=
  iteTerm (conj (isSpec (lv x)) (isSpec (lv y))) (iteTerm (eq a b) (spec 1) (spec 0)) unspec

def destruct2 (x y a b : String) : SE :=
  app "or" [neg (conj (isSpec (lv x)) (isSpec (lv y))),
    app "and" [isSpec (lv x), eq (iv a) (getInt (lv x)), isSpec (lv y), eq (iv b) (getInt (lv y))]]

def q41 : SE := app "or" [neg (isSpec (lv tested)),
  conj (isSpec (lv tested)) (eq (iv testedValue) (getInt (lv tested)))]
def q42 : SE := eq (bv condition) (iteTerm (isSpec (lv tested))
  (neg (eq (iv testedValue) (lit 1))) (neg (bv "seq_1!141")))
def q52 : SE := destruct2 eqLiteral zeroArg eqLiteralValue zeroValue
def q62 : SE := destruct2 loadArg literalArg loadValue literalValue
def q64 (cmp : Int) : SE := conj (eq (lv loadArg) (lv primitive)) (eq (lv literalArg) (spec cmp))
def q65 : SE := conj (eq (lv eqLiteral) (compareLoaded loadArg literalArg
    (narrow loadValue "r_396_524!85" "dlt_395_523!84" "r_396_526!87" "dlt_395_525!86")
    (narrow literalValue "r_396_528!89" "dlt_395_527!88" "r_396_530!91" "dlt_395_529!90")))
  (eq (lv zeroArg) (spec 0))
def q66 : SE := eq (lv tested) (compareLoaded eqLiteral zeroArg
  (narrow eqLiteralValue "r_396_536!97" "dlt_395_535!96" "r_396_538!99" "dlt_395_537!98")
  (narrow zeroValue "r_396_540!101" "dlt_395_539!100" "r_396_542!103" "dlt_395_541!102"))

def queuedAt (g : Capture) (slot : Nat) : Option SE :=
  ((g.support.find? (fun c => c.slot == slot)).map Clause.queued)

/-- A deliberately pinned recognition profile: identities and scope of each
used queued term must match. Other support clauses remain in `Holds`. -/
def Matches (g : Capture) (cmp : Int) (read : SE) : Prop :=
  read = lv primitive ∧ g.positive = bv condition ∧ g.decision.queued = q42 ∧
  queuedAt g 41 = some q41 ∧ queuedAt g 52 = some q52 ∧ queuedAt g 62 = some q62 ∧
  queuedAt g 64 = some (q64 cmp) ∧ queuedAt g 65 = some q65 ∧ queuedAt g 66 = some q66

instance (g : Capture) (cmp : Int) (read : SE) : Decidable (Matches g cmp read) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The two target constants are in `ImplFunctions.all_asserts`, not in the
captured BindLet slice. They are explicit assumptions here. -/
def Bounds (v : Valuation) (lo hi : Int) : Prop :=
  v.int (wireName minName) = lo ∧ v.int (wireName maxName) = hi

instance (v : Valuation) (lo hi : Int) : Decidable (Bounds v lo hi) :=
  inferInstanceAs (Decidable (_ ∧ _))

def InRange (lo hi z : Int) : Prop := lo ≤ z ∧ z ≤ hi

instance (lo hi z : Int) : Decidable (InRange lo hi z) := inferInstanceAs (Decidable (_ ∧ _))

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision
