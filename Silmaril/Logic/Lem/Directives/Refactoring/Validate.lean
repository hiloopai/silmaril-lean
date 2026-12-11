module

public import Silmaril.Logic.Lem.Directives.Refactoring.Families.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Output.Defs

/-! # Coverage of canonical value and claim observations after refactoring -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring
open Elaboration Linker.Output

/-- A proposal for local renames selected by the Lem printer. In
particular a HOL-only rename is not applied to the re-linked source.
The validator independently resolves both ends of every proposed pair. -/
def renames (fs : List Surface.File) : History :=
  (CrossTarget.declarations fs).reverse.filterMap fun (owner, d) =>
    match d.val with
    | .directive (.rename ts kind path name) =>
      if raw .lem ts then some (⟨kind, owner ++ components path⟩, .rename name.val) else none
    | .directive (.renameModule ts name) =>
      if raw .lem ts then some (⟨.mod, owner⟩, .rename name.val) else none
    | _ => none

def valueName (h : History) (k : Key) : Key :=
  ((identifier h .lem ⟨.function, k⟩ false).map Identifier.path).getD k

/-- A function rename cannot rename a claim with the same label. -/
def claimName (h : History) (k : Key) : Key :=
  modules h .lem [] k.dropLast ++ k.getLast?.toList

section
variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
    (b : Build t reg w fs)

/-- Include every numerical key in the final table, even if an installer
did not advertise it among the ordinary publications. -/
def families := b.world.families.map Prod.fst

def values :=
  let ks := (b.files.jobs.flatMap CrossTarget.published).eraseDups
  match families b with
  | [] => ks
  | fs => ks.filter fun k => !fs.contains k

def claims := b.obligations.map (·.key)

/-- Partitioning the two tables cannot hide an advertised identity. -/
theorem observed {k : Key} (h : k ∈ b.files.jobs.flatMap CrossTarget.published) :
    k ∈ values b ∨ k ∈ families b := by
  by_cases e : k ∈ families b
  · exact .inr e
  · left; unfold values; split <;> simp_all

/-- Refuse to advertise whole-batch coverage when the observation
interface cannot express an active site. -/
def supported : Bool :=
  b.exports.unavailable.isEmpty && !b.files.jobs.any Standard.foreignSite

end

namespace Relinked
variable {t : Surface.Target} {ss ps : Sources} (b : Relinked t ss ps) (names : History)

/-- Both lookups must be the specified primary. An alias of a different
definition cannot stand in for a missing output. -/
def Matched (p q : Key) : Prop :=
  ∃ s, ∃ c : b.Values p q s, c.left.key = p ∧ c.right.key = q

/-- Exact coverage in both directions, including the kinds and truth
values of all universally closed claims. The observation interface
excludes namespace metadata and printer behavior. -/
structure Validated : Prop where
  source : supported b.before
  output : supported b.after
  nonempty : values b.before ≠ [] ∨ claims b.before ≠ [] ∨ families b.before ≠ []
  familyKeys : ((families b.before).map (valueName names)).Perm (families b.after)
  uniqueFamilies : (families b.after).Nodup
  atFamilies : ∀ p ∈ families b.before, b.FamilyMatched p (valueName names p)
  valueKeys : ((values b.before).map (valueName names)).Perm (values b.after)
  claimKeys : ((claims b.before).map (claimName names)).Perm (claims b.after)
  uniqueClaims : (claims b.after).Nodup
  meanings : ∀ p ∈ values b.before, b.Matched p (valueName names p)
  assertions : ∀ p ∈ claims b.before, Nonempty (b.Claims p (claimName names p))

def matchValue (p q : Key) (u : Option b.Common) : Check (PLift (b.Matched p q)) :=
  match b.before.world.lookup p with
  | none => reject default s!"missing source value {repr p}"
  | some ⟨s, _⟩ =>
    match b.value? p q s u with
    | none => reject default s!"cannot certify value {repr p} at {repr q}"
    | some c =>
      if h : c.left.key = p ∧ c.right.key = q then .ok ⟨s, c, h⟩
      else reject default s!"noncanonical value {repr p} or {repr q}"

def matchClaim (p q : Key) (u : Option b.Common) : Check (PLift (Nonempty (b.Claims p q))) :=
  match b.claim? p q u with
  | some c => .ok ⟨⟨c⟩⟩
  | none => reject default s!"cannot certify claim {repr p} at {repr q}"

/-- Supply a different history for a manual edit or a nonlocal rename.
The coverage and semantic obligations are identical for every history. -/
def validate (keys : List Key := []) : Check (PLift (b.Validated names)) :=
  if ok : supported b.before ∧ supported b.after then
    if nonempty : values b.before ≠ [] ∨ claims b.before ≠ [] ∨ families b.before ≠ [] then
      if vs : ((values b.before).map (valueName names)).Perm (values b.after) then
        if cs : ((claims b.before).map (claimName names)).Perm (claims b.after) ∧ (claims b.after).Nodup then do
          let u := if keys.isEmpty then none else b.shared? keys
          let v ← CrossTarget.checkAll (fun k => b.matchValue k (valueName names k) u) (values b.before)
          let c ← CrossTarget.checkAll (fun k => b.matchClaim k (claimName names k) u) (claims b.before)
          if f : ((families b.before).map (valueName names)).Perm (families b.after) ∧ (families b.after).Nodup then
            let laws ← CrossTarget.checkAll (fun k => b.matchFamily k (valueName names k)) (families b.before)
            return ⟨ok.1, ok.2, nonempty, f.1, f.2, laws.down, vs, cs.1, cs.2, v.down, c.down⟩
          else reject default "numerical family keys differ or repeat"
        else reject default "claim keys differ or repeat"
      else reject default "published value keys differ"
    else reject default "no published values, families or claims to compare"
  else reject default "unavailable declaration or foreign site"

end Relinked

/-- Check both input texts and all observations in the supported fragment.
Return the parsed, linked developments alongside their correspondence. -/
def check (t : Surface.Target) (ss ps : Sources) (keys : List Key := []) (profile : Standard.Profile t := {}) :
    Check {b : Relinked t ss ps // b.Validated (renames b.original.source.inputs)} :=
  (link t ss ps profile).bind fun b =>
    (b.validate (renames b.original.source.inputs) keys).map fun h => ⟨b, h.down⟩

end Silmaril.Logic.Lem.Directives.Refactoring
