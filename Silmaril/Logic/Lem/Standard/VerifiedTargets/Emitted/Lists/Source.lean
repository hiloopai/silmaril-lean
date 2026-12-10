module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Kernel checks on both source links and the native term readbacks -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists

open Core
open scoped Shallow
variable (isa : Bool)

theorem linked : linkSources (Examples.target isa) _ = .ok (project isa) :=
  files.standard_ok (by cases isa <;> decide +kernel)

def span : Surface.Span :=
  if isa then ⟨⟨"library/list.lem", 1598, 39, 1⟩, ⟨"library/list.lem", 1651, 39, 54⟩⟩
  else ⟨⟨"library/list.lem", 1488, 37, 1⟩, ⟨"library/list.lem", 1542, 37, 55⟩⟩

def site (j : Elaboration.Job) :=
  (termKey? j, Examples.printer j, match j with | .install _ d _ => d.span | _ => default)

theorem located : (project isa).foreignSites.map site =
    [(some ["List", "::"], some (if isa then "#" else "::"), span isa)] := by cases isa <;> lem_rfl

/-- Zero-based declaration index in the projected file. The scope's
original block and remaining suffix are certified by `Build.install_site`. -/
def index? : Elaboration.Job → Option (String × Elaboration.Key × Nat)
  | .install s _ _ => s.sourceFile.map fun f => (f.filename, s.path, s.block.length - s.remaining.length)
  | _ => none

theorem occurrence : (project isa).foreignSites.map index? =
    [some ("library/list.lem", ["List"], if isa then 5 else 3)] := by cases isa <;> lem_rfl

def addCert := (check isa (added isa) (retain isa) (addFields isa)).get (by cases isa <;> decide +kernel)
def firstCert := (check isa (kept isa) (retain isa) (firstFields isa)).get (by cases isa <;> decide +kernel)
def claimCert := (check isa (claim isa) (select isa) (claimFields isa)).get (by cases isa <;> decide +kernel)

/-- A well-typed permutation fails even though the names, instances,
number of uses and types of all binders are unchanged. -/
theorem swap_rejected : ((added isa).decode (table isa) (addFields isa true)).isSome ∧
    (check isa (added isa) (retain isa) (addFields isa true)).isNone := by
  cases isa <;> decide +kernel

theorem cons_key : (cons isa).key = ["List", "::"] := by cases isa <;> lem_rfl
theorem first_key : (keepbit isa).key = ["Client", "keepbit"] := by cases isa <;> lem_rfl

theorem cons_value (δ : TyEnv 1) : (world isa).runtime _ (cons isa).symbol δ = List.cons := by
  cases isa <;> lem_rfl

theorem first_value : (world isa).runtime _ (keepbit isa).symbol Fin.elim0 = (fun (x _ : Bool) => x) := by
  cases isa <;> lem_rfl

theorem add_value : @Term.value _ (world isa).types _ _ (world isa).runtime (added isa).term Fin.elim0 =
    (fun (x y : Bool) xs => x :: y :: xs) := by cases isa <;> lem_rfl

theorem keep_true : (keep isa).claim.run = true := by cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists
