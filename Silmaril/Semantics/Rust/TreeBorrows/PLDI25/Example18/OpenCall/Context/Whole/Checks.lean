module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole

open OpenCall (Program Function seq)

private def identity : Function := ⟨"arg", .var "arg"⟩
private def administrative : Function := ⟨"arg", seq (.val []) (.var "arg")⟩

private def table (isTarget : Bool) : Program := fun name =>
  if name = "f" then some (if isTarget then identity else administrative)
  else if name = "g" then some (if isTarget then administrative else identity)
  else none

private def noWrites (_ : Sparse.Place) : Prop := False

private theorem identity_apply (v : Source.Result) : identity.apply v = v.toExpr := by
  simp [identity, Function.apply, Expr.subst.eq_1]

private theorem administrative_apply (v : Source.Result) :
    administrative.apply v = seq (.val []) v.toExpr := by
  simp [administrative, Function.apply, seq, Expr.subst.eq_13, Expr.subst.eq_17, Expr.subst.eq_1]

private theorem tables : Tables (table true) (table false) noWrites Eq Eq := by
  refine ⟨?_, ⟨administrative, rfl⟩, ⟨identity, rfl⟩⟩
  intro name fnS lookup
  by_cases first : name = "f"
  · subst name
    cases Option.some.inj (show some administrative = some fnS from lookup)
    refine ⟨identity, rfl, ?_⟩
    intro value _ rel
    subst_vars
    rw [identity_apply, administrative_apply]
    exact .sourceLet (r := .val []) (.ret rfl)
  by_cases second : name = "g"
  · subst name
    cases Option.some.inj (show some identity = some fnS from lookup)
    refine ⟨administrative, rfl, ?_⟩
    intro value _ rel
    subst_vars
    rw [identity_apply, administrative_apply]
    exact .targetLet (r := .val []) (.ret rfl)
  · simp [table, first, second] at lookup

private def fArg : Source.Result := .val [.integer 7]
private def gArg : Source.Result := .val [.integer 9]

private def bindings (loc : Location) (old : Sparse.NumericTag) : Environment :=
  [("c", .val [.poison], .val [.poison]), ("x", .val [.poison], .val [.poison]),
    ("p", .val [.poison], .val [.poison]),
    ("i", .val [.pointer loc old], .val [.pointer loc old]),
    ("f_closure_arg", fArg, fArg), ("g_closure_arg", gArg, gArg)]

/-- The closed harness uses distinct installed bodies at both call sites.
It exercises source completion at f and a target-only let at g.
Extraneous assignments to all three local binders are shadowed. -/
private theorem closed_whole_example18 {view : HeapletView} {owners : CallMap} {loc : Location}
    {old : Sparse.NumericTag} {t s : Sparse.State}
    (entry : Initial noWrites Eq Eq view owners loc old (bindings loc old) t s) :
    ∃ countT countS finalT finalS,
      Source.Steps (Entry.Scheduled.Head (table true)) countT
        (Entry.Allocation.entryExpr (.pointer loc old) fArg gArg true) t (.val []) finalT ∧
      Source.Steps (Entry.Scheduled.Head (table false)) countS
        (Entry.Allocation.entryExpr (.pointer loc old) fArg gArg false) s (.val []) finalS ∧
      CallerWorld (table true) (table false) Eq finalT finalS := by
  have closes : RelatedEnv Eq (freeNames (expression true) ++ freeNames (expression false)) (bindings loc old) := by
    constructor
    · intro entry member
      simp only [bindings, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro name member
      simp [expression, withOperands, Entry.Allocation.retagPlace, suffixWith, seq, freeNames] at member
      simp [bindings]
      grind
  have sim := open_example18 tables (fun _ h => h.elim) rfl rfl (bindings loc old) closes t s entry
  have closedT : close (side Prod.fst (bindings loc old)) (expression true) =
      Entry.Allocation.entryExpr (.pointer loc old) fArg gArg true := close_expression entry rfl rfl true
  have closedS : close (side Prod.snd (bindings loc old)) (expression false) =
      Entry.Allocation.entryExpr (.pointer loc old) fArg gArg false := close_expression entry rfl rfl false
  rw [closedT, closedS] at sim
  obtain ⟨countT, finalT, target⟩ :=
    closed_terminates tables (fun _ absent => absent.elim) rfl entry
      (argFT := fArg) (argGT := gArg) rfl rfl
  obtain ⟨v, countS, finalS, source, held, same⟩ := finite_returns sim target (v := .val []) rfl
  cases same
  exact ⟨countT, countS, finalT, finalS, target, source, held⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
