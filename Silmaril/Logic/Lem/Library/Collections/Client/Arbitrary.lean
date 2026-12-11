module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Thms
meta import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # The pinned Set_extra ordered-list specification and its two printers

Source at rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
(NOTICES/Lem/LICENSE). The client re-exports the actual import.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Arbitrary
open Core Elaboration
open scoped Shallow

def files := lem_files% [
  "set_extra.lem" => "val toOrderedListBy : forall 'a. ('a -> 'a -> bool) -> set 'a -> list 'a
declare isabelle target_rep function toOrderedListBy = `ordered_list_of_set`
declare hol      target_rep function toOrderedListBy = `ARB`",
  "client.lem" => "include import Set_extra"]

noncomputable section

def prepared := (Shallow.success (Standard.prepare .hol files.val (profile := Standard.mathematical .hol))
  (by lem_rfl)).val

variable (arb : Ordered.Arbitrary)

def linked := files.link _ _ (Ordered.adapter prepared arb).hooks (by lem_rfl)

theorem linked_ok : linkSourcesWith _ _ (Ordered.adapter prepared arb).hooks _ = .ok (linked arb) :=
  files.link_ok _

theorem no_default : (Standard.linkFiles .hol files.val (profile := Standard.mathematical .hol)).isOk = false := by
  lem_rfl

theorem isabelle : (Standard.linkFiles .isabelle files.val (profile := Standard.mathematical .isabelle)).isOk = true := by
  lem_rfl

def ref :=
  (Shallow.value? (linked arb).development ["Client", "toOrderedListBy"] Op.ordered.profile.lower).get
    (by lem_rfl)

def run (δ : TyEnv 1) : Ordered.FunctionAt (δ 0) :=
  fun cmp s => (ref arb).apply δ cmp ((prepared.carriers.pred δ (.param 0)).symm s)

theorem run_eq (δ : TyEnv 1) : run arb δ = arb (δ 0) := by
  funext cmp s
  exact (Ordered.agrees_iff prepared arb _ (ref arb)
    (Ordered.imported prepared arb _ (by lem_rfl)) (by lem_rfl) δ _).mpr rfl cmp s

/-- A possible ARB loses even the only member of a finite singleton. -/
theorem loses_singleton : true ∉ run (fun _ _ _ => []) (fun _ => ⟨Bool, false⟩) (· == ·) id := by
  rw [run_eq]
  exact List.not_mem_nil

end

private def sources {ss} (_ : Shallow.Parsed ss) := ss

private def accepts (ss : Sources) : Bool :=
  match parseSources ss with
  | .error _ => false
  | .ok fs => match Standard.prepare .hol fs with
    | .error _ => false
    | .ok p => (linkFilesWith _ _ (Ordered.adapter p (fun _ _ _ => [])).hooks fs).isOk

private def rejects (old new : String) : Bool :=
  let ss := sources files
  let bad := ss.map fun (f, s) => (f, s.replace old new)
  bad != ss && (parseSources bad).isOk && !accepts bad

#guard accepts (sources files)
#guard rejects "'a -> 'a -> bool" "'a -> bool"
#guard rejects "-> list 'a" "-> list bool"
#guard rejects "toOrderedListBy :" "toOrderedListBy [`alias`] :"
#guard rejects "`ARB`" "`SORT`"
#guard rejects "toOrderedListBy = `ARB`" "toOrderedListBy x = `ARB`"

end Silmaril.Logic.Lem.Library.Collections.Client.Arbitrary
