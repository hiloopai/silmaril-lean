module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Methods
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Conversions

/-! # The two saved definitions of ordinary ordered conversion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
open Core Elaboration Equations Literals
variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (imports : Imports p b) (h : Carriers b.world.types)

include imports in
theorem enumerates (u : Symbol b.world .toList) (job : b.files.jobs.any (installs .toList))
    (δ : TyEnv 1) (z : Bool) (x : @Val 1 b.world.types δ Pred) (fin : (h.elts δ Var x).Finite) :
    Sets.Enumerates (h.elts δ Var x) (b.world.runtime _ u.sym δ z x) :=
  Proofs.enumerates h p.carriers u (Proofs.lists imports job) δ z x fin

include imports in
theorem size_length (u : Symbol b.world .size) (job : b.files.jobs.any (installs .size))
    (z : Closed b.world .bool) (x : SetTerm b.world) {ns : List Nat}
    (en : Sets.Enumerates (h.elts nums Var (value x)) ns) : value (size u z x) = ns.length :=
  Proofs.size_length h p.carriers u (Proofs.sizes imports job) z x en

/-- Check insertion, foldl, both sorting aliases and the actual toList
reference. There is no use of toOrderedListBy on this path. -/
def hol? : Option (Conversion h) := do
  let w := b.world
  have on : w.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let i ← symbol? w .toList
  let u ← Lists.Inline.Check.resolve w toOrd ordinaryTy
  let s ← Lists.Inline.Check.resolve w ["Sorting", "sort"] sortTy
  let insert ← Lists.Sorting.Check.insertion? w on
  let fold ← Lists.Fold.check? w on .left
  let (f, _) ← Lists.Sorting.Check.sort? w on fold insert
  let ⟨m⟩ ← s.check w.symbolEq (sort f)
  let ⟨e⟩ ← u.check w.symbolEq (holBody s i)
  if job : b.files.jobs.any (installs .toList) then
    return ⟨u, by exact Proofs.hol4 h p.carriers on u i (Proofs.lists imports job) s f e m⟩
  else none

/-- Recover the selected Isabelle import with arbitrary off-domain behavior. -/
def isabelle? {ss} (d : Standard.Linked .isabelle ss) (h : Carriers d.development.world.types) :
    Option (Conversion h) := do
  let w := d.development.world
  have on : w.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  let i ← symbol? w .ordered
  let u ← Lists.Inline.Check.resolve w toOrd ordinaryTy
  let ⟨e⟩ ← u.check w.symbolEq (isaBody i)
  if job : d.development.files.jobs.any (installs .ordered) then
    return ⟨u, by exact Proofs.isabelle h d.prepared.carriers on u i (Ordered.isabelle_import d job) e⟩
  else none

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
