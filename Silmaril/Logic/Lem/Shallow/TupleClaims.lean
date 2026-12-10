module

public import Silmaril.Logic.Lem.Shallow.Manual
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

/-! # A parenthesized Lem claim with a target-selected inline comparator

Source declarations from library/basic_classes.lem (55, 77) and
library/tuple.lem (15–16, 30–31, 38) at rems-project/lem revision
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
Only the import list is local to this excerpt.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.TupleClaims
open Core Elaboration

def sources := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
let inline {hol;isabelle} (=)  = unsafe_structural_equality",
  "tuple.lem" => "open import Basic_classes
val fst : forall 'a 'b. 'a * 'b -> 'a
let fst (v1, v2) = v1
val snd : forall 'a 'b. 'a * 'b -> 'b
let snd (v1, v2) = v2
lemma fst_snd: (forall v. v = (fst v, snd v))"]

noncomputable section
def adapter := (Manual.basic.combine (Pattern.Linker.adapter .hol .unit) rfl).combine
  (Directives.Linker.adapter .hol .unit) rfl
def linked := lem_link% sources with _ .unit adapter.hooks
def goal := lem_goal% linked.development ["Tuple", "fst_snd"]

theorem fst_snd : goal.Holds := by
  lem_show ∀ (δ : TyEnv 2) (ρ : Fin 1 → (δ 0).carrier × (δ 1).carrier),
    Manual.cmp ⟨_, ((δ 0).point, (δ 1).point)⟩ (ρ 0) ((ρ 0).1, (ρ 0).2) = true
  intro δ ρ
  exact (Manual.cmp_iff _ _ _).mpr rfl

end
end Silmaril.Logic.Lem.Shallow.TupleClaims
