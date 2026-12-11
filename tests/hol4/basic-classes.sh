#!/usr/bin/env bash
# Optional replay with pinned, built checkouts of Lem and HOL4.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
HOL=$(cd "${HOL:?set HOL to the HOL4 checkout}" && pwd)
LEM=$(cd "${LEM:?set LEM to the Lem checkout}" && pwd)
test "$(git -C "$HOL" rev-parse HEAD)" = b92a6db59ff2b41870fb3481adec0323bdb8803f
test "$(git -C "$LEM" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
git -C "$LEM" diff --quiet HEAD -- library/bool.lem library/basic_classes.lem
export LEMLIB="$LEM/library"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
cat >observe.lem <<'LEM'
open import Basic_classes
let equal (x : bool * bool) (y : bool * bool) = x = y
let unequal (x : bool * bool) (y : bool * bool) = x <> y
let samePair (x : bool * bool) (y : bool * bool) = pairEqual x y
val sameFunction : forall 'a 'b. ('a -> 'b) -> ('a -> 'b) -> bool
let sameFunction f g = unsafe_structural_equality f g
assert yes : unsafe_structural_equality ((fun (x : bool) -> x), true) ((fun b -> (fun z -> z) b), true)
assert no : unsafe_structural_equality ((fun (x : bool) -> x), false) ((fun b -> (fun z -> z) b), true)
LEM
cat >dispatch.lem <<'LEM'
open import Basic_classes
val agrees : forall 'a. Eq 'a => 'a -> 'a -> bool
let agrees x y = x = y
val disagrees : forall 'a. Eq 'a => 'a -> 'a -> bool
let disagrees x y = x <> y
LEM
cat >client.lem <<'LEM'
open import Basic_classes Observe
assert composed : sameFunction (fun (b : bool) -> unsafe_structural_equality (b, true) (true, true)) (fun b -> b)
assert different : sameFunction (fun (b : bool) -> unsafe_structural_equality (b, false) (true, true)) (fun b -> b)
LEM
"$LEM/bin/lem" -hol observe.lem dispatch.lem client.lem
(cd "$LEMLIB" && "$LEM/bin/lem" -hol -outdir "$dir" -auxiliary_level none bool.lem basic_classes.lem)
sha256sum -c - <<'HASH'
8da6a70f6b685d7bf70b5a2738edc263e78a5af81ca469b603e143e9ecd76640  lem_boolScript.sml
b6b304d843aaeb4817d883470aa0c56498790db2757729ecebcb9604dc0eb95a  lem_basic_classesScript.sml
d86045ba8245a2991246c3394046ef1968a4f149e9fac721b9bd7a20d70fca6a  observeScript.sml
2df2388f29e4c96246a6bb25cdf5579c6617fc7108b9536c24d776cf9b3cac72  observeAuxiliaryScript.sml
99a23a385139a2b84eccd396af97f489bca2b867438510dc2516cc3511d9d868  dispatchScript.sml
ee55ca3a86e4fe202f75669208ff47fd408046da712ffb39842e49bb4171ce63  clientScript.sml
469ae4c8fc06fb50fd44c3030cd62b522cf18aba90bcee4c2b94b880459db6eb  clientAuxiliaryScript.sml
HASH

cat >verifyScript.sml <<'HOL'
open HolKernel Parse boolLib bossLib observeTheory dispatchTheory
val _ = new_theory "verify"
val {Thy,Tyop,Args} = Type.dest_thy_type ``:bool # bool``
val _ = if (Thy,Tyop,length Args) = ("pair","prod",2) then () else raise Fail "type"
fun check (thy,name,expected) =
  let val stored = type_of (prim_mk_const {Thy=thy,Name=name})
  in ignore (Type.match_type stored expected);
     ignore (Type.match_type expected stored) end
val _ = List.app check
  [("observe","equal", ``:bool # bool -> bool # bool -> bool``),
   ("observe","unequal", ``:bool # bool -> bool # bool -> bool``),
   ("observe","samePair", ``:bool # bool -> bool # bool -> bool``),
   ("observe","sameFunction", ``:('a -> 'b) -> ('a -> 'b) -> bool``),
   ("dispatch","agrees", ``:'a -> 'a -> bool``),
   ("dispatch","disagrees", ``:'a -> 'a -> bool``),
   ("bool","~", ``:bool -> bool``),
   ("min","=", ``:'a -> 'a -> bool``), ("pair",",", ``:'a -> 'b -> 'a # 'b``),
   ("pair","FST", ``:'a # 'b -> 'a``), ("pair","SND", ``:'a # 'b -> 'b``)]
fun exactGoal (tm,tac) =
  let val th = prove (tm,tac)
  in if aconv tm (concl th) then th else raise Fail "unexpected theorem conclusion" end
val law = exactGoal (``(!x y a b. observe$equal (x,y) (a,b) <=> x = a /\ y = b) /\
    (!p q. observe$samePair p q <=> FST p = FST q /\ SND p = SND q) /\
    (!p q. observe$unequal p q <=> ~observe$equal p q) /\
    (!(f:'a -> 'b) g. observe$sameFunction f g <=> !x. f x = g x)``,
  REWRITE_TAC [equal_def,samePair_def,unequal_def,sameFunction_def,
               pairTheory.PAIR_FST_SND_EQ, pairTheory.FST, pairTheory.SND, FUN_EQ_THM])
HOL
# Read the emitted quotations without running the assertion driver.
sed -nE 's/^val _ = lem_assertion "(yes|no|composed|different)" (.*);$/val \1 = \2;/p' \
  observeAuxiliaryScript.sml clientAuxiliaryScript.sml >>verifyScript.sml
cat >>verifyScript.sml <<'HOL'
fun head tm =
  let val {Thy,Name,Ty} = Term.dest_thy_const (fst (strip_comb tm))
  in (Thy,Name) end
fun shape tm =
  if head tm = ("min","=") andalso head (lhs tm) = ("pair",",") andalso
     head (rhs tm) = ("pair",",") andalso type_of (lhs tm) = ``:(bool -> bool) # bool``
  then () else raise Fail "assertion"
val _ = List.app shape [yes,no]
fun mixed (tm, v) =
  let val (f, [g,_]) = strip_comb tm
      val (_,cmp) = dest_abs g
      val expanded = ``observe$sameFunction
        (\(b:bool). (\p q. p = q) (b,^v) (T,T)) (\b. b)``
      val beta = DEPTH_CONV BETA_CONV expanded
  in if head f = ("observe","sameFunction") andalso head cmp = ("min","=")
        andalso head (lhs cmp) = ("pair",",") andalso head (rhs cmp) = ("pair",",")
        andalso aconv tm (rhs (concl beta)) then beta else raise Fail "linked call" end
val reductions = List.map mixed [(composed,``T``),(different,``F``)]
fun inspect (expected,neg,th) =
  let val (_,eq) = strip_forall (concl th)
      val (name,[x,y]) = strip_comb (lhs eq)
      val both = mk_eq (x,y)
      val body = if neg then mk_neg both else both
  in if head name = expected andalso is_var x andalso is_var y andalso not (aconv x y)
        andalso head both = ("min","=") andalso (not neg orelse head body = ("bool","~"))
        andalso aconv (rhs eq) body then () else raise Fail "comparison definition" end
val _ = List.app inspect
  [(("observe","equal"),false,equal_def), (("observe","unequal"),true,unequal_def),
   (("observe","samePair"),false,samePair_def), (("observe","sameFunction"),false,sameFunction_def),
   (("dispatch","agrees"),false,agrees_def), (("dispatch","disagrees"),true,disagrees_def)]
val expansion = exactGoal (``(dispatch$agrees = (\(x:'a) y. x = y)) /\
                           (dispatch$disagrees = (\(x:'a) y. (x = y) = F))``,
  simp [FUN_EQ_THM, agrees_def, disagrees_def])
fun checked th =
  if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
  then () else raise Fail "hypotheses or tags"
val _ = List.app checked reductions
val _ = List.app checked [pairTheory.FST, pairTheory.SND, pairTheory.PAIR, sameFunction_def, law,
  boolTheory.NOT_DEF, equal_def, unequal_def, samePair_def, agrees_def, disagrees_def, expansion,
  exactGoal (yes, simp []), exactGoal (mk_neg no, simp []),
  exactGoal (composed, simp [sameFunction_def, FUN_EQ_THM]),
  exactGoal (mk_neg different, simp [sameFunction_def, FUN_EQ_THM])]
val _ = export_theory()
HOL
"$HOL/bin/Holmake" -I "$HOL/src/sort" verifyTheory.uo

# Reuse the native reader functions before the driver opens its output or runs tests.
sed '/^val /,$d' "$repo/tests/lem/emitted/observe.sml" > reader.sml
cat >>reader.sml <<'HOL'
fun lem_assertion name tm =
  let val thy = current_theory ()
      val out = TextIO.openAppend (thy ^ ".fields")
  in TextIO.output (out, row (["hol", "claim", thy, name] @ typ (type_of tm) @ expr [] tm));
     TextIO.closeOut out end
HOL
for module in observe client; do
  f=${module}AuxiliaryScript.sml
  sed -i -e '/^open lemLib;$/r reader.sml' -e '/^open lemLib;$/d' "$f"
done
"$HOL/bin/Holmake" -I "$HOL/src/sort" observeAuxiliaryTheory.uo clientAuxiliaryTheory.uo
(
  cd "$repo"
  lake build --wfail Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Tests \
    Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Examples
  logical=tests/lem/library/numbers
  mkdir -p "$dir/$logical"
  lake env lean -DwarningAsError=true -o "$dir/$logical/Logical.olean" "$logical/Logical.lean"
  LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true \
    --run tests/hol4/Readback.lean "$dir" "$LEMLIB"
)

reject() {
  printf 'open import Basic_classes\nlet test (x : bool) = %s\n' "$1" >reject.lem
  if "$LEM/bin/lem" -hol reject.lem >reject.log 2>&1; then
    echo "unexpected HOL acceptance of $1" >&2
    exit 1
  fi
  grep -Fq "$2" reject.log
}
for fn in defaultCompare defaultLess defaultLessEq defaultGreater defaultGreaterEq; do
  reject "$fn x x" "'Basic_classes.$fn' is explicitly declared undefined for target hol"
done
reject "pairEqualBy unsafe_structural_equality unsafe_structural_equality (x,x) (x,x)" \
       "unbound variable for targets {hol}: pairEqualBy"
echo 'Verified class dispatch, the function wrapper and four native claims. Rejected five undefined operations and one unavailable operation.'
