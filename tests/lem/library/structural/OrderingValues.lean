module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Thms

/-! # Evaluation of the two ordering clients by constructor equations

Kernel conversion must establish both the list of calls and the seven
scalar results for the selected source. In particular it checks the
standalone Boolean assertion at position six and the function arguments.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient
open Core Elaboration
open Comparison (V O)
variable {w : World} (T : Order.Inputs w) (root : String)

def name : Ordering → String
  | .lt => "lt"
  | .eq => "eq"
  | .gt => "gt"

abbrev probeSig : Scheme := ⟨0, .arr orderingType .bool⟩
def body (o : Ordering) : Body w.frag probeSig :=
  .lam (Order.branch T o (.var 0) (.bool true) (.bool false))
abbrev Probe (o : Ordering) := Comparison.Match [root, name o] (body T o)
def probe {o} (p : Probe T root o) : O w → Bool := w.runtime _ p.sym Fin.elim0

theorem detects {o} (p : Probe T root o) (ok : w.rules.isSome) (q : Ordering) :
    probe T root p (OptionCompare.token T q) = (o == q) := by
  let _ := w.types
  unfold probe; rw [p.agrees]
  simp only [body, Order.branch, Order.cond, Order.hit, Datatype.Group.useOp, Term.value, Term.eval, Term.eval_map,
    w.dataLaw ok]
  repeat' erw [Term.eval_map]
  erw [T.ops.agrees]
  let h := T.exported.layout
  let tags := ToIsabelle.Basic.Order.tags
  let δ : TyEnv 0 := fun _ => ⟨Bool, false⟩
  have ctor : OptionCompare.token T q =
      h.make Datatype.Adapter.anchor δ (0 : Fin 1) (tags.symm q) (fun i : Fin 0 => i.elim0) :=
    T.exported.atSymbol (i := (0 : Fin 1)) (c := tags.symm q) rfl (by cases q <;> rfl)
      (T.ctor q).property δ (fun i : Fin 0 => i.elim0)
  change (if (if h.test Datatype.Adapter.anchor δ (0 : Fin 1) (tags.symm o) (OptionCompare.token T q)
    then true else false) then true else false) = _
  erw [ctor, h.test_make]; cases o <;> cases q <;> rfl

abbrev fn : Ty 0 := .arr .bool .bool
structure Client (w : World) (root : String) where
  L : Sums.Inputs w
  z : Sums.Saved L
  M : OptionCompare.Inputs w
  u : OptionCompare.Saved M L.order
  p : (o : Ordering) → Probe L.order root o
  bb : Bool → Bool → O w
  ff : (Bool → Bool) → (Bool → Bool) → O w
  fb : (Bool → Bool) → Bool → O w
  bf : Bool → (Bool → Bool) → O w

def client? {t ss} (d : Standard.Linked t ss) (m : String) : Option (Client d.development.world m) := do
  let L ← Sums.inputs? d
  let z ← Sums.saved? L
  let M ← OptionCompare.inputs? d
  let u ← OptionCompare.saved? M L.order
  let get := fun o => Comparison.match? [m, name o] (body L.order o)
  let l ← get .lt
  let e ← get .eq
  let g ← get .gt
  let method := fun k (a b : Ty 0) =>
    (Shallow.value? d.development k ⟨0, Comparison.comp a b⟩).map
      fun v => d.development.world.runtime _ v.symbol Fin.elim0
  return ⟨L, z, M, u, (fun o => match o with | .lt => l | .eq => e | .gt => g),
    ← method ["Basic_classes", "boolCompare"] .bool .bool, ← method [m, "compareAt"] fn fn,
    ← method [m, "fb"] fn .bool, ← method [m, "bf"] .bool fn⟩

variable {root} (C : Client w root)
abbrev yes (_ : Bool) := true
abbrev no (_ : Bool) := false
def values (bad : Bool) : List Bool :=
  let test := fun o => probe C.L.order root (C.p o)
  let m := OptionCompare.maybeAt C.M C.L.order C.u fn fn C.ff
  let n := OptionCompare.packAt C.M fn none
  let j := fun a => OptionCompare.packAt C.M fn (some a)
  let s := Sums.sumAt C.L C.z fn fn .bool .bool C.ff C.bb
  let l := Sums.packAt C.L fn .bool
  let r := Sums.packAt C.L .bool fn
  let t := Sums.packAt C.L (optionType fn) .bool
  let h := Sums.sumAt C.L C.z fn .bool .bool fn C.fb C.bf
  [test .eq (m n n), test .lt (m n (j no)), test .gt (m (j yes) n), test .lt (m (j no) (j yes)),
   test .eq (m (j id) (j no)), true,
   test .gt (s (l (.inl yes)) (l (.inl no))), test .lt (s (l (.inr false)) (l (.inr true))),
   test (if bad then .gt else .lt) (s (l (.inl yes)) (l (.inr false))), test .gt (s (l (.inr false)) (l (.inl yes))),
   test .lt (Sums.sumAt C.L C.z (optionType fn) (optionType fn) .bool .bool m C.bb (t (.inl n)) (t (.inl (j id)))),
   test .lt (OptionCompare.maybeAt C.M C.L.order C.u fn .bool C.fb (j no) (OptionCompare.packAt C.M .bool (some true))),
   test .gt (h (l (.inl yes)) (r (.inl false))), test .lt (h (l (.inr false)) (r (.inr id)))]

def payloads := [C.ff no yes, C.ff id no, C.ff yes no, C.bb false true, C.fb no true, C.fb yes false, C.bf false id]
def tokens (bad : Bool) := [Ordering.lt, if bad then .gt else .eq, .gt, .lt, .lt, .gt, if bad then .eq else .lt]
def expected (bad : Bool) :=
  [true, true, true, true, !bad, true, true, true, !bad, true, true, true, true, !bad]

theorem checked (bad : Bool) (ok : w.rules.isSome)
    (h : payloads C = (tokens bad).map (OptionCompare.token C.L.order)) : values C bad = expected bad := by
  simp only [payloads, tokens, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  unfold values
  dsimp only
  repeat' erw [Sums.ground _ _ ok]
  simp only [Sums.compareSum]
  repeat' erw [OptionCompare.ground _ _ _ _ _ ok]
  simp only [OptionCompare.compareOption]
  erw [a, b, c, d, e, f, g]
  repeat' erw [detects _ _ _ ok]
  cases bad <;> rfl
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient
