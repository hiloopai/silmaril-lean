module

public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Transform
public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Link
public import Silmaril.Logic.Lem.CrossTarget.Signature
public import Silmaril.Logic.Lem.Library.Transform.Specifications.Defs
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms

/-! # Checking all Transform exports against the preceding file imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Imports.Transform
open Core Elaboration

variable {w : World} {reg : Registry} {t : Surface.Target} {fs : List Surface.File}
    (b : Build t reg w fs)

/-- The public spelling resolves to the new canonical symbol. Its whole
runtime agrees with an independently typed expression over the imports. -/
structure Certificate (k : Key) (r : Rule) where
  resolves : (publicNames b.exports).Resolves k k
  rhs : Expansion w.frag
  meaning : Meaning w r rhs
  equation : Equation (s := rhs.1) b.files.extension k rhs.2

def certify (k : Key) (r : Rule) : Check (Certificate b k r) := do
  let ⟨q, found⟩ ← (publicNames b.exports).resolve default k
  if h : q = k then
    let some ⟨rhs, ok⟩ := expected? w r | reject default s!"missing or ill-typed imports for {repr k}"
    let some eq := equation? (s := rhs.1) b.files.extension k rhs.2
      | reject default s!"unable to establish {repr k} = {repr r}"
    return ⟨h ▸ found, rhs, ok, eq⟩
  else reject default s!"shadowed migration {repr k}"

def unavailable := b.exports.unavailable.filter fun x => x.1.head? == some "Transform"

def typeUse (x : String) (args : List Surface.Ty) : Surface.Ty :=
  ⟨default, .app ⟨⟨default, "Transform"⟩, [⟨default, x⟩]⟩ args⟩

/-- Resolve both aliases through the public namespace. These are the
source types before either Lem-only printer is consulted. -/
structure Types : Prop where
  num : TypeIn (publicNames b.exports) [] (typeUse "num" []).val .nat
  option : TypeIn (publicNames b.exports) ["a"] (typeUse "option" [⟨default, .var "a"⟩]).val
    (Indreln.Source.Adapter.maybeTy (.param 0))

def checkTypes : Check (PLift (Types b)) := do
  let ns := publicNames b.exports
  let x ← lowerTypeIn ns [] 1 (typeUse "num" [])
  let y ← lowerTypeIn ns ["a"] 2 (typeUse "option" [⟨default, .var "a"⟩])
  if h : x.val = .nat ∧ y.val = Indreln.Source.Adapter.maybeTy (.param 0) then
    return ⟨h.1 ▸ x.property, h.2 ▸ y.property⟩
  else reject default "changed num or option type"

/-- Exact coverage of published values and of type-only migration names.
Old declarations inherited through includes are not fresh definitions. -/
structure Checked : Prop where
  keys : (b.files.jobs.flatMap CrossTarget.published).Perm (migrations.map Prod.fst)
  absent : (unavailable b).Perm Library.Transform.Specifications.signatures
  separated : b.separated
  noClaims : b.obligations.isEmpty
  noForeign : b.files.jobs.any Standard.foreignSite = false
  types : Types b
  meanings : ∀ p ∈ migrations, Nonempty (Certificate b p.1 p.2)

def check : Check (PLift (Checked b)) :=
  if h : (b.files.jobs.flatMap CrossTarget.published).Perm (migrations.map Prod.fst) then
    if a : (unavailable b).Perm Library.Transform.Specifications.signatures ∧ b.separated then
      if other : b.obligations.isEmpty ∧ b.files.jobs.any Standard.foreignSite = false then do
        let ts ← checkTypes b
        let eqs ← CrossTarget.checkAll (P := fun p => Nonempty (Certificate b p.1 p.2))
          (fun p => (certify b p.1 p.2).map fun eq => ⟨⟨eq⟩⟩) migrations
        return ⟨h, a.1, a.2, other.1, other.2, ts.down, eqs.down⟩
      else reject default "unexpected claim or foreign site in Transform"
    else reject default "missing, changed or implemented type-only specification"
  else reject default "Transform value inventory differs"

theorem Checked.vacant {b : Build t reg w fs} (h : Checked b) {v k sig}
    (spec : (k, sig) ∈ Library.Transform.Specifications.signatures) (e : Extension v b.world) :
    v.lookup k = none ∧ v.familyAt k = none :=
  b.noImplementation h.separated (List.mem_filter.mp (h.absent.mem_iff.mpr spec)).1 e

end Silmaril.Logic.Lem.Directives.Refactoring.Imports.Transform
