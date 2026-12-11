module

public import Silmaril.Logic.Lem.CrossTarget.Scope
public import Silmaril.Logic.Lem.CrossTarget.Signature
public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Defs

/-! # Primary names, ASCII spellings and definition jobs -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

abbrev Aliases := List (Key × Key)

/-- A val need not produce an installation job. Its secondary name
belongs to the primary in exactly the same lexical block. -/
def specAliases (fs : List Surface.File) : Aliases :=
  (declarations fs).filterMap fun (k, d) => match d.val with
    | .spec n (some y) _ => some (k ++ [y], k ++ [n.val])
    | _ => none

/-- Use the actual publications, not a fresh resolution against the final
exports. Printer-only spellings do not publish source aliases. -/
def jobAliases : Job → Aliases
  | .install s _ p => (p.aliases ++ p.unavailableAliases).map (fun (y, k) => (s.key y, k)) ++
      p.pendingAliases.map (fun (y, x) => (s.key y, s.key x))
  | _ => []

def primary (as : Aliases) (k : Key) : Key := (as.lookup k).getD k

def Site.atPrimary (as : Aliases) (s : Site) : Site := {s with key := primary as s.key}

/-- Both chains must assign each secondary spelling to a single primary.
Alias-to-alias directives are already resolved by the publishing scope. -/
def Unambiguous (as : Aliases) : Prop :=
  ∀ p ∈ as, primary as p.1 = p.2 ∧ primary as p.2 = p.2

instance (as : Aliases) : Decidable (Unambiguous as) := by
  unfold Unambiguous
  infer_instance

/-- An ordinary definition job always installs its own key. If a plain
let is handled by an adapter, check the key in the actual publication.
When it uses a secondary spelling check the frozen scope too. -/
def owns (as : Aliases) : Job → Bool
  | .definition k .. => decide (primary as k = k)
  | .install s ⟨_, .value (.plain ts b)⟩ p =>
    match Pattern.Linker.lhs? s.visible (.value (.plain ts b)) with
    | some (pat, _) =>
      decide (p = {values := Pattern.Linker.names s.visible pat} ∧
        ∀ x ∈ p.values, primary as (s.key x) = s.key x)
    | none =>
      match bindingRhs b with
      | none => false
      | some (x, _) =>
        let k := primary as (s.key x.val)
        decide (k ∈ (p.values ++ p.families).map s.key) &&
          decide (k = s.key x.val ∨ s.visible.values.lookup x.val = some k)
  | _ => true

def checkOwner (as : Aliases) (j : Job) : Check (PLift (owns as j)) :=
  if h : owns as j then .ok ⟨h⟩
  else reject (location j) "definition job does not publish its canonical source key"

end Silmaril.Logic.Lem.CrossTarget
