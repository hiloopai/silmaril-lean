module

public import Silmaril.Logic.Lem.Directives.Refactoring.Families.Defs
public import Silmaril.Logic.Lem.Directives.Refactoring.Check
import Silmaril.Proofs.Logic.Lem.Directives.Refactoring.Families

/-! # Comparing actual sized constructor families in independent links -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring
open Core Elaboration
open Standard.Variant (Exported)
open Datatype.Adapter (Schema)

namespace Families
variable {l r : World} {n m : Nat} {a : Numeric.Scheme n m}

variable {g : Schema} {i : g.header.Index} {c : g.group.Tag i} {name : String}

/-- Both canonical tables restrict to the same interpretation of
the allocated variant at every size and ordinary type assignment. -/
theorem constructors (eq : l.types = r.types) (x : Exported l g) (y : Exported r g)
    (size : g.header.lengths ≠ 0) (tag : (g.group.body i).constructorName c = some name)
    (plain : CrossTarget.ambiguous (g.group.ctorScheme i c).body = false) :
    Agrees l r (g.header.modulePath ++ [name]) (g.header.modulePath ++ [name]) :=
  Proofs.constructors eq x y size tag plain

variable {p q : Key} {x : Hom a.fragment l.frag} {y : Hom a.fragment r.frag}

theorem Agrees.reduct (h : Agrees l r p q) (hx : At l p x) (hy : At r q y) :
    (Development.runtime l).reduct x = (Development.runtime r).reduct y :=
  Proofs.reduct h hx hy

theorem Agrees.profile (h : Agrees l r p q) :
    (l.familyAt p).map Numeric.Family.profile = (r.familyAt q).map Numeric.Family.profile := by
  obtain ⟨_, _, _, _, _, hx, hy, _⟩ := h
  exact (congrArg (Option.map Numeric.Family.profile) hx).trans (congrArg (Option.map Numeric.Family.profile) hy).symm

theorem Agrees.admits (h : Agrees l r p q) (hx : At l p x) (ν : Numeric.Assignment m) :
    Numeric.Satisfies a.ranges ν := by
  obtain ⟨_, _, _, _, _, found, _, ranges, _⟩ := h
  cases Option.some.inj (found.symm.trans hx)
  simp [Numeric.Satisfies, ranges]

/-- Use the actual specializations, even if varying the size leaves the
erased Core type unchanged. The pair is usable in compound comparisons. -/
def Agrees.specialize (h : Agrees l r p q) (hx : At l p x) (hy : At r q y)
    (ν : Numeric.Assignment m) : CrossTarget.Compound.Pair l r :=
  .ofReduct x y (h.reduct hx hy) (.mk ν (h.admits hx ν))

end Families

namespace Relinked
variable {t : Surface.Target} {ss ps : Sources} (b : Relinked t ss ps)

/-- Match only primary names with no ordinary value at either end. -/
structure FamilyMatched (p q : Key) : Prop where
  left : (publicNames b.before.exports).Resolves p p
  right : (publicNames b.after.exports).Resolves q q
  noLeft : b.before.world.lookup p = none
  noRight : b.after.world.lookup q = none
  meaning : Families.Agrees b.before.world b.after.world p q

def sizedConstructor? (k : Key) (g : Schema) :
    Option (PLift (Families.Agrees b.before.world b.after.world k k)) := do
  if size : g.header.lengths ≠ 0 then
    let left ← Variants.layout? b.original g
    let right ← Variants.layout? ⟨b.original.prepared, b.processed⟩ g
    let types := b.before.files.extension.types_eq.trans b.after.files.extension.types_eq.symm
    (List.finRange g.header.names.length).findSome? fun i =>
      (List.finRange (g.group.body i).count).findSome? fun c => do
        let name ← ((g.group.body i).constructorName c).attach
        if site : g.header.modulePath ++ [name.val] = k ∧ CrossTarget.ambiguous (g.group.ctorScheme i c).body = false
        then return ⟨site.1 ▸ Families.constructors types left.down right.down size name.property site.2⟩
        else none
  else none

/-- Every admitted size is covered by the same constructor inclusion.
No ordinary function or printer can justify agreement of a family. -/
def matchFamily (p q : Key) : Check (PLift (b.FamilyMatched p q)) := do
  let ⟨x, hx⟩ ← (publicNames b.before.exports).resolve default p
  let ⟨y, hy⟩ ← (publicNames b.after.exports).resolve default q
  if h : x = p ∧ y = q ∧ p = q ∧ (b.before.world.lookup p).isNone ∧ (b.after.world.lookup q).isNone then
    let some law := b.original.prepared.groups.families.findSome? fun group => b.sizedConstructor? p group.schema
      | reject default s!"cannot certify numerical family {repr p}"
    return ⟨h.1 ▸ hx, h.2.1 ▸ hy, Option.isNone_iff_eq_none.mp h.2.2.2.1,
      Option.isNone_iff_eq_none.mp h.2.2.2.2, h.2.2.1 ▸ law.down⟩
  else reject default s!"changed or noncanonical numerical family {repr p} at {repr q}"

end Relinked
end Silmaril.Logic.Lem.Directives.Refactoring
