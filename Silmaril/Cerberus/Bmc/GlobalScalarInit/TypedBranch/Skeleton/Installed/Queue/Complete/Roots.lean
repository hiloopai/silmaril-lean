module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Display

/-! Original pre-substitution trees. The SSA numbers and local naming
below encode printer order for this packet only. No candidate evaluation
or removal of unselected operands during transcription. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete
open Silmaril.Logic.Smt Packet Event Relations

def prelude := atSlots 0 ((limits.map fun (_,n,v) => eqn (.atom n) v) ++
  (List.range 33).map fun k => eqn (un powerName (number k)) (number (2^k)))

def varAt (k : Nat) := SE.atom ("a!" ++ decimal 3 k)
def lets (xs : List (Nat × SE)) (body : SE) :=
  bin "let" (.list (xs.map fun (k,v) => .list [varAt k,v])) body
def test (ctor : String) (x : SE) := SE.list [bin "_" (.atom "is") (.atom ctor),x]
def specified := test "specified_Int"
def unspecified := test "unspecified_Int"

def lo := SE.atom "|ivmin(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!8|"
def hi := SE.atom "|ivmax(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!24|"
def unsigned := SE.atom "|is_unsigned(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!56|"
def inBounds (n : SE) := conj [bin "<=" lo n,bin "<=" n hi]
def signedRange := app "+" [.atom "1",hi,bin "*" (neg "1") lo]
def flag := SE.atom "_488_545!106"

def ssa (stem : String) (k : Nat) :=
  SE.atom (stem ++ "_" ++ decimal 3 k ++ "!" ++ decimal 3 (k-439))
def delta := ssa "dlt_395"
def remVar := ssa "r_396"
def nVar := ssa "n_457"
def fetch (n v : SE) := eqn n (un "get_Int" v)

/-- Two remainder/width pairs. Preserve the position of the guard
and the alternating order of the last two disjuncts. -/
def bounds (n valid : SE) (d : Nat) (before after : List SE) (swap lastSwap : Bool) :=
  let pair := fun (i : Nat) (u : SE) (reverse : Bool) =>
    let xs := before ++ [u,inBounds n] ++ after
    let r := eqn (remVar (i+1)) (bin "mod" n (delta i))
    let width := eqn (delta i) signedRange
    [disj (xs ++ [r,deny valid]),
     disj (xs ++ if reverse then [deny valid,width] else [width,deny valid])]
  pair (d+2) unsigned swap ++ pair d (deny unsigned) lastSwap

def validTest (v : SE) := deny (conj [deny (specified v),unspecified v])

def conversion (v : SE) (k : Nat) (arm : Option Bool) (swap : Bool) :=
  let n := nVar k
  let before := if arm == some false then [flag] else []
  let after := if arm == some true then [deny flag] else []
  let testRow := bind1 (validTest v) (disj (before ++ [unspecified v] ++ after ++ [a1]))
  let get := conj [specified v,fetch n v]
  let no := deny (specified v)
  bounds n (specified v) (k+1) before after swap (arm == some false || swap) ++
    [testRow,disj (if arm.isSome then before ++ after ++ [get,no] else [no,get])]

def adjust (d : Nat) :=
  let step := fun i =>
    let r := remVar (i+1)
    choose (bin "<=" r hi) r (bin "+" r (bin "*" (neg "1") (delta i)))
  choose unsigned (step d) (step (d+2))

def narrow (n fallback : SE) := choose (inBounds n) n fallback

def converted (v : SE) (k : Nat) (body : SE → SE) :=
  lets [(1,adjust (k+1)),(3,unspec)] <|
  lets [(2,un "specified_Int" (narrow (nVar k) a1))] <|
  body (choose (specified v) a2 (varAt 3))

structure Comparison where
  x : SE
  y : SE
  a : SE
  b : SE
  d : Nat

def Comparison.both (c : Comparison) := conj [specified c.x,specified c.y]

def Comparison.conditions (c : Comparison) :=
  bounds c.b c.both (c.d+4) [] [] false true ++
  bounds c.a c.both c.d [] [] true true ++
  [bit true,disj [deny c.both,conj [specified c.x,fetch c.a c.x,specified c.y,fetch c.b c.y]]]

def Comparison.result (c : Comparison) (target : SE) (body : SE → SE) :=
  lets [(1,adjust c.d),(2,adjust (c.d+4)),(4,unspec)] <|
  lets [(3,eqn (narrow c.a a1) (narrow c.b a2))] <|
  body (eqn target (choose c.both (choose (varAt 3) (spec "1") (spec "0")) (varAt 4)))

def inner : Comparison := ⟨.atom "_496_519!80",.atom "_497_520!81",
  .atom "_498_521!82",.atom "_499_522!83",523⟩
def outer : Comparison := ⟨.atom "_491_531!92",.atom "_492_532!93",
  .atom "_493_533!94",.atom "_494_534!95",535⟩

def initArg := SE.atom "_510_512!73"
def yesArg := SE.atom "_503_547!108"
def noArg := SE.atom "_505_559!120"
def finalArg := SE.atom "_507_571!132"
def resultArg := SE.atom "_489_543!104"
def resultName := "|ret_read_g_484{104}!144|"
def firstLoad := SE.atom "load__501_518!139"
def lastLoad := SE.atom "load__506_570!142"

def branches := atSlots 93 (
  conversion finalArg 572 none true ++
  [eqn (pointer e6) (pointer e2),eqn finalArg lastLoad,bit true] ++
  conversion noArg 565 (some false) false ++ conversion noArg 560 (some false) false ++
  [bit true,disj [flag,conj [eqn (pointer e5) (pointer e2),eqn noArg (spec "31")]],bit true] ++
  conversion yesArg 553 (some true) false ++ conversion yesArg 548 (some true) false ++
  [bit true,disj [deny flag,conj [eqn (pointer e4) (pointer e2),eqn yesArg (spec "23")]],bit true])

def comparisons :=
  let v := resultArg
  let z := SE.atom "_490_544!105"
  let seq := SE.atom "seq_1!141"
  atSlots 132 (
    [bind1 (validTest v) (disj [deny (eqn (.atom "seq_0!140") seq),a1]),
     bind1 (validTest v) (disj [unspecified v,a1]),
     disj [deny (specified v),conj [specified v,fetch z v]],
     eqn flag (choose (specified v) (deny (eqn z (.atom "1"))) (deny seq))] ++
    outer.conditions ++ inner.conditions ++
    [eqn (pointer e3) (pointer e2),conj [eqn inner.x firstLoad,eqn inner.y (spec "17")],
     inner.result outer.x (fun r => lets [(5,r)] (conj [varAt 5,eqn outer.y (spec "0")])),
     outer.result v id,bit true,bit true,bit true])

def allocation :=
  let i := index (.atom "base_addr_1!138")
  atSlots 163 (conversion initArg 513 none false ++
    [bit true,eqn initArg (spec "17"),
     eqn (un "__alloc_max!2" (.atom "1")) (bin "+" (.atom "4") i),
     eqn (un "__alloc_min!1" (.atom "1")) i,eqn (pointer e1) (pointer e0),
     eqn (pointer e2) (pointer e1),bit true,
     converted finalArg 572 (eqn (.atom resultName)),
     bind1 (un "is_atomic!3" (un "addr_pnvi" (bin "+" i (.atom "0")))) (eqn a1 (bit false)),
     eqn (un "is_dynamic_alloc!5" (.atom "1")) (bit false)])

def scalar := prelude ++ branches ++ comparisons ++ allocation

def writesAt (i : Event) (v : SE) (k : Nat) :=
  converted v k fun t => lets [(4,wrap t)] (eqn (un "wval!156" (ev i)) (varAt 4))

def payloads := atSlots 507 [
  eqn (un "rval!157" (ev e3)) (wrap firstLoad),eqn (un "rval!157" (ev e6)) (wrap lastLoad),
  bind1 unspec (eqn (un "wval!156" (ev e0)) (wrap a1)),
  writesAt e1 initArg 513,eqn (un "wval!156" (ev e2)) (wrap (spec "18")),
  writesAt e4 yesArg 548,writesAt e5 noArg 560]

def baseTest := test "loaded_ty_base"
def basePart := un "_loaded_ty_base"
def arrPart := un "_loaded_ty_array"
def intPart (x : SE) := un "_base_loaded_int" (basePart x)
def ptrPart (x : SE) := un "_base_loaded_ptr" (basePart x)
def integerTest (x : SE) := test "base_loaded_int" (basePart x)
def pointerTest (x : SE) := test "base_loaded_ptr" (basePart x)
def hasInt (x : SE) := conj [baseTest x,integerTest x]
def hasPtr (x : SE) := conj [baseTest x,pointerTest x]
def unspecArr (x : SE) := test "|unspecified_(Array Int _base_Loaded_ty)|" (arrPart x)
def unspecPtr := test "unspecified_Ptr_PNVI"

/-- The two well-formed-RF roots, before eliminating even the
unselected array and unspecified-writer paths. -/
def wellFormed (i : Event) (ptr : SE) :=
  let r := ev i
  let w := un "rf_inv!155" r
  let v := un "wval!156" w
  let u := un "rval!157" r
  let t := varAt
  lets [(1,role "Store" w),(2,un "|get_(Array Int _base_Loaded_ty)|" (arrPart v)),
    (3,bin "-" (index (un "get_addr" ptr)) (index (base w))),
    (7,integerTest v),(9,intPart v),(10,pointerTest v),(12,ptrPart v),(13,unspecArr v),
    (15,hasInt u),(16,specified (intPart u)),(17,hasPtr u),
    (18,test "specified_Ptr_PNVI" (ptrPart u)),(20,un "get_Int" (intPart u))] <|
  lets [(4,choose (baseTest v) v (un "loaded_ty_base" (bin "select" a2 (t 3)))),
    (8,conj [baseTest v,t 7]),(11,conj [baseTest v,t 10]),
    (19,choose (t 17) (t 18) (test "|specified_(Array Int _base_Loaded_ty)|" (arrPart u)))] <|
  lets [(5,choose (hasPtr (t 4)) (unspecPtr (ptrPart (t 4))) (unspecArr (t 4)))] <|
  lets [(6,choose (hasInt (t 4)) (unspecified (intPart (t 4))) (t 5))] <|
  lets [(14,disj [t 6,choose (t 8) (unspecified (t 9))
    (choose (t 11) (unspecPtr (t 12)) (t 13))])] <|
  lets [(21,conj [a1,loc r w,choose (t 14)
    (conj [choose (t 15) (t 16) (t 19),bin ">=" (t 20) lo,bin "<=" (t 20) hi])
    (eqn u (t 4)),active w])] <|
  bin "=>" (active r) (t 21)

def inverse := atSlots 424 [wellFormed e3 (pointer e3),wellFormed e6 (pointer e6)]

def allRows := scalar ++ combined.take 245 ++ inverse ++ (combined.drop 245).take 81 ++
  payloads ++ (combined.drop 245).drop 81

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete
