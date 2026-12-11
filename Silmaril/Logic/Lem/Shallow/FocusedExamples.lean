module

public import Silmaril.Logic.Lem.Shallow.Focused
public import Silmaril.Logic.Lem.Shallow.Manual
import all Silmaril.Logic.Lem.Shallow.Replay

/-! # Reusing the imported list equations and a handwritten proof -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.FocusedExamples
open Core

lem_file left "left.lem" => "open import Basic_classes List
theorem empty: forall l. [] ++ l = l"

lem_file right "right.lem" => "open import Basic_classes List
theorem empty: forall l. l ++ [] = l"

noncomputable section
def linked := lem_after% Manual.imports (left.append right) Manual.hooks
def first := lem_goal% linked.development ["Left", "empty"]
def second := lem_goal% linked.development ["Right", "empty"]

theorem prepend_nil (δ : TyEnv 1) (ρ : Fin 1 → List (δ 0).carrier) :
    Manual.cmp ⟨List (δ 0).carrier, []⟩ (Manual.append δ [] (ρ 0)) (ρ 0) = true := by
  rw [Manual.cmp_iff, Manual.append_nil]

theorem left_empty : first.Holds := by lem_apply prepend_nil

/-- A single conversion for lookup and statement, including type instantiation.
The imported theorem is used at the other module's qualified key. -/
theorem same : proposition? linked.development ["Right", "empty"] = some Manual.goal.Holds := by
  lem_rfl

theorem right_empty : second.Holds := by lem_apply Manual.append_empty via same

/-- An independent proof using Lean's list operation. -/
def join (δ : TyEnv 1) (xs ys : List (δ 0).carrier) := xs ++ ys

theorem join_eq (δ : TyEnv 1) (xs ys : List (δ 0).carrier) :
    join δ xs ys = Manual.append δ xs ys := (Manual.append_eq δ xs ys).symm

theorem join_nil (δ : TyEnv 1) (ρ : Fin 1 → List (δ 0).carrier) :
    Manual.cmp ⟨List (δ 0).carrier, []⟩ (join δ (ρ 0) []) (ρ 0) = true := by
  rw [Manual.cmp_iff, join, List.append_nil]

theorem via_lists : second.Holds := by lem_apply join_nil using [join_eq]

-- Substituting an unqualified name or a refuted body cannot justify the transfer.
example : proposition? linked.development ["empty"] = none := by lem_rfl
example : proposition? linked.development ["Right", "empty"] ≠ some Manual.bad.Holds :=
  fun h => Manual.constant_false ((second.holds_eq h).mp right_empty)

end

open Elaboration

lem_file funcs "func.lem" => "val id : forall 'a. 'a -> 'a
let id x = x"
def lib := lem_link% funcs
def typ : Scheme := ⟨1, .arr (.param 0) (.param 0)⟩
def v := lem_export% lib.development ["Func", "id"] typ
def term : Body lib.development.world.frag typ := .lam (.var 0)
theorem selected : ((lib.development.world.inlineAt v.key).map SavedBody.expansion) =
    some ⟨typ, term⟩ := by lem_rfl

theorem identity (δ : TyEnv 1) : v.apply δ = id := by
  obtain ⟨a, _, eq⟩ := Option.map_eq_some_iff.mp selected
  exact v.apply_saved a term eq δ

def expected := lem_ast% "tiny.lem" "(* Unicode λ *) let x = true"
lem_file sample "tiny.lem" => "(* Unicode λ *) let x = true" using expected

example : Surface.parseFileNamed "tiny.lem" "(* Unicode λ *) let x = true" ≠
    .ok (lem_ast% "tiny.lem" "let x = true") := by
  rw [sample.parse]; intro e
  have bad := congrArg (fun f : Surface.File => (f.decls.head?.map (·.span.start.offset))) (Except.ok.inj e)
  exact absurd bad (by decide +kernel)

end Silmaril.Logic.Lem.Shallow.FocusedExamples
