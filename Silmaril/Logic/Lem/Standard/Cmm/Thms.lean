module

public import Silmaril.Logic.Lem.Standard.Cmm.Laws
public import Silmaril.Logic.Lem.Standard.Cmm.Printer
import Silmaril.Proofs.Logic.Lem.Standard.Cmm.Imports
import Silmaril.Proofs.Logic.Lem.Standard.Cmm.Orders
import Silmaril.Proofs.Logic.Lem.Standard.Cmm.Prefixes

/-! # Certified Cmm denotations and the limits of the native order printer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm
open Core Elaboration Directives.Cmm
open Library.Collections.Client

variable {α : Type} {w : World} {D : TypeModel} {v : Library.Collections.Carriers D}

theorem source_linear (s : α → Bool) (r : α × α → Bool) : SourceOrder s r ↔ Linear r s :=
  Proofs.linear s r

theorem strict_part {s : α → Bool} {r : α × α → Bool} (h : SourceOrder s r) :
    StrictLinear (offDiagonal r) s := Proofs.strict_part s r h

theorem both_iff_empty (s : α → Bool) (r : α × α → Bool) :
    SourceOrder s r ∧ StrictLinear r s ↔ (∀ x, s x = false) ∧ (∀ p, r p = false) :=
  Proofs.both_iff_empty s r

variable (c : Certified w) (ok : Operations w v) (δ : TyEnv 1) (b : Bool) (q : @Val _ w.types δ eqDict)
  (s : Pred δ) (r : Edges δ)

include ok in
theorem Certified.laws : Laws c δ b q s r := Proofs.laws δ b q c ok s r

/-- Compare an explicitly swapped application. Simultaneous rejection
also gives agreement. This law does not validate the raw printer. -/
theorem Laws.swapped_iff (h : Laws c δ b q s r) :
    (c.applied δ b q s r = true ↔ StrictLinear r s) ↔
      ((∀ x, s x = false) ∧ (∀ p, r p = false)) ∨ (¬ Linear r s ∧ ¬ StrictLinear r s) := by
  rw [h.source, ← both_iff_empty, ← source_linear]
  tauto

abbrev bits : TyEnv 1 := fun _ => ⟨Bool, false⟩
def singleton : Bool → Bool := id
def loop : Bool × Bool → Bool := fun p => p.1 && p.2

include ok in
theorem Certified.loop_differs (e : @Val _ w.types bits eqDict) :
    c.applied bits b e singleton loop = true ∧ ¬ StrictLinear loop singleton := by
  rw [(c.laws ok bits b e singleton loop).source]
  simp [SourceOrder, StrictLinear, Over, TotalOn, bits, singleton, loop, Bool.forall_bool]

include ok in
theorem Certified.empty_differs (e : @Val _ w.types bits eqDict) :
    c.applied bits b e singleton (fun _ => false) = false ∧ StrictLinear (fun _ => false) singleton := by
  erw [Bool.eq_false_iff, ne_eq, (c.laws ok bits b e singleton (fun _ => false)).source]
  simp [SourceOrder, StrictLinear, Over, TotalOn, bits, singleton, Bool.forall_bool]

theorem Prefixes.law (f : Prefixes w)
    (mem : Library.Collections.Realized .member (Schemas.member v) w.frame)
    (fin : Library.Collections.Realized .finite v.finite w.frame) :
    f.fn.value δ b q ((members f.inputs.sets.realizes δ pair).symm r)
      ((members f.inputs.sets.realizes δ elt).symm s) = true ↔ FinitePrefixes r s :=
  Proofs.prefixes δ f mem fin b q s r

variable (p : Prepared .hol) {fs : List Surface.File}

/-- Expression-only extensions retain the library equations. -/
theorem importsOfDeclarations {r : Rules} (dev : DevelopmentWith r p.types fs)
    (decl : r.declaration = (policy p).declaration)
    (step : r.declarationStep = (policy p).declarationStep) : Schemas.Imports p dev :=
  Proofs.imports p dev decl step

theorem imports (dev : DevelopmentWith (policy p) p.types fs) : Schemas.Imports p dev :=
  importsOfDeclarations p dev rfl rfl

variable {R : Rules} (dev : DevelopmentWith R p.types fs)

/-- Recovery from a completed link also checks public resolution at
each canonical name. No assumptions about later replacements are needed. -/
structure Verified where
  order : InstalledPrinter dev .order
  prefixes : InstalledPrinter dev .prefixes
  source : Certified dev.world
  predSet : Prefixes dev.world
  orderPublic : (publicNames dev.exports).Resolves key key
  prefixesPublic : (publicNames dev.exports).Resolves prefixesKey prefixesKey
  operations : Operations dev.world p.carriers
  finite : Library.Collections.Realized .finite p.carriers.finite dev.world.frame

def verifyWith? (std : Component p.rules R p.types) (model : Schemas.Imports p dev) :
    Option (Verified p dev) := do
  let a ← orderPrinter? dev
  let z ← printer? dev .prefixes
  let ns := publicNames dev.exports
  let x ← (ns.resolve default key).toOption
  let y ← (ns.resolve default prefixesKey).toOption
  if hit : x.val = key ∧ y.val = prefixesKey ∧ p.collections?.isSome ∧
      dev.files.jobs.any (installs .member) ∧ dev.files.jobs.any (installs .union) ∧
      dev.files.jobs.any (installs .subset) ∧ dev.files.jobs.any (installs .finite) then
    let i ← Directives.Cmm.inputs? p std dev.world dev.files.extension.rules_eq dev.files.extension.types_eq
    let src ← (certify i).toOption
    let f ← prefixes? i
    return ⟨a, z, src, f, (congrArg (ns.Resolves key) hit.1).mp x.property,
      (congrArg (ns.Resolves prefixesKey) hit.2.1).mp y.property,
      by exact Proofs.ops model hit.2.2.1 hit.2.2.2.1 hit.2.2.2.2.1 hit.2.2.2.2.2.1,
      by exact Proofs.finite model hit.2.2.1 hit.2.2.2.2.2.2⟩
  else none

def verify? (b : DevelopmentWith (policy p) p.types fs) :=
  verifyWith? p b (standardPart p) (imports p b)

end Silmaril.Logic.Lem.Standard.Cmm
