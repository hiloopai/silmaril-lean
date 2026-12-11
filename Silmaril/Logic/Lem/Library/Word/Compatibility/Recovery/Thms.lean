module

public import Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery.Defs
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Shallow.Targets
public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs

import Silmaril.Proofs.Logic.Lem.Library.Word.Compatibility.Recovery

/-! # Coherence of installed PPC operations in independent links -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery
open Core Elaboration
variable (p : Standard.Prepared .hol) {r : Rules} {op : BitOp}

/-- The HOL4 printer catalogue never selects these symbols. -/
theorem absent : find? .hol (Symbol.compat32 op).key = none :=
  Proofs.absent

/-- Standard cannot install the value at the disabled specification. -/
theorem excludes {w v s l x ty}
    (key : s.key x.val = (Symbol.compat32 op).key)
    (h : p.rules.declaration w s ⟨l, .spec x none ty⟩ (Symbol.compat32 op).publication v ∨
      ∃ cs, p.rules.declarationStep w s ⟨l, .spec x none ty⟩ (Symbol.compat32 op).publication v cs) : False :=
  Proofs.excludes p key h

variable {fs : List Surface.File} {ops : List BitOp} {same : (rules ops p).target = r.target}
  (b : DevelopmentWith ((rules ops p).union r same) p.types fs)

/-- The original job determines the allowed operation, its source site and
its semantics in the final world. No value premise is required. -/
theorem installed {s l x ty} (only : Delegates p r)
    (job : Job.install s ⟨l, .spec x none ty⟩ (Symbol.compat32 op).publication ∈ b.files.jobs)
    (found : find? .isabelle (s.key x.val) = some (.compat32 op)) :
    op ∈ ops ∧ s.block.all allowed ∧ Origin .isabelle s (.compat32 op) (.spec x none ty) ∧
      (Symbol.compat32 op).Realized p.backend (Standard.wordProfile p.size) p.types b.world.frame :=
  Proofs.installed p b only job found

/-- Here `declares .isabelle` tests a job against the Isabelle catalogue.
The actual linked target is HOL4. -/
theorem supplied (only : Delegates p r)
    (h : b.files.jobs.any (Agreement.declares .isabelle (.compat32 op))) :
    op ∈ ops ∧ (Symbol.compat32 op).Realized p.backend (Standard.wordProfile p.size) p.types b.world.frame :=
  Proofs.supplied p b only h

/-- The same job test recovers the selected Isabelle primitive. -/
theorem isa {q : Standard.Prepared .isabelle} {k fs} (d : DevelopmentWith k q.types fs)
    (only : Delegates q k) (h : d.files.jobs.any (Agreement.declares .isabelle (.compat32 op))) :
    (Symbol.compat32 op).Realized q.backend (Standard.wordProfile q.size) q.types d.world.frame :=
  Proofs.isa d only h

/-- Observe an installed operation without requiring the ambient datatype
table to be definitionally identical to a standard carrier table. -/
theorem native {u P D A r fs path} {e : Symbol} {d : DevelopmentWith r A fs}
    (v : Shallow.Value d path e.scheme) (k : v.key = e.key)
    (h : Symbol.Realized u P D e d.world.frame) (δ : TyEnv e.scheme.arity) :
    HEq (v.apply δ) (e.meaning u P D δ) :=
  Proofs.native v k h δ

theorem coherent (o : BitOp) (u v : Backend) (P Q : Profile) (D E : TypeModel)
    (δ : TyEnv (Symbol.compat32 o).scheme.arity) :
    HEq ((Symbol.compat32 o).meaning u P D δ) ((Symbol.compat32 o).meaning v Q E δ) := by
  cases o <;> rfl

/-- Equal functions at every argument in two independently linked worlds.
No equality of the prepared environments or widths is needed. -/
theorem agree {q : Standard.Prepared .isabelle} {k gs} (d : DevelopmentWith k q.types gs)
    (hol : Delegates p r) (isabelle : Delegates q k)
    (h : b.files.jobs.any (Agreement.declares .isabelle (.compat32 op)))
    (i : d.files.jobs.any (Agreement.declares .isabelle (.compat32 op)))
    {path₁ path₂} (u : Shallow.Value b path₁ (Symbol.compat32 op).scheme)
    (v : Shallow.Value d path₂ (Symbol.compat32 op).scheme)
    (hu : u.key = (Symbol.compat32 op).key) (hv : v.key = (Symbol.compat32 op).key)
    (δ : TyEnv (Symbol.compat32 op).scheme.arity) : HEq (u.apply δ) (v.apply δ) :=
  (native u hu (supplied p b hol h).2 δ).trans
    ((coherent op _ _ _ _ _ _ δ).trans (native v hv (isa d isabelle i) δ).symm)

/-- In particular this is the interpretation of HOL4's Word.int32Lxor
(`word_xor`). It applies to every pair of 32-bit words. -/
theorem lxor (only : Delegates p r)
    (h : b.files.jobs.any (Agreement.declares .isabelle (.compat32 (.logic .lxor))))
    {path} (v : Shallow.Value b path (Symbol.compat32 (.logic .lxor)).scheme)
    (key : v.key = ["BitwiseCompatibility", "lxor"]) :
    HEq (v.apply Fin.elim0) ((Symbol.int32 (.logic .lxor)).meaning p.backend
      (Standard.wordProfile p.size) p.types Fin.elim0) ∧
    HEq (v.apply Fin.elim0) (fun x y : BitVec 32 => x ^^^ y) :=
  let value := native v key (supplied p b only h).2 Fin.elim0
  ⟨value, value⟩

/-- A public saved binding and its entire meaning. The right side uses
one fixed comparison table, independent of either link's datatypes. -/
def Certified {a D inputs} (dev : DevelopmentWith a D inputs) (o : BitOp) : Prop :=
  let e := Symbol.compat32 o
  ∃ v : Shallow.Value dev e.key e.scheme, v.key = e.key ∧ (dev.world.bodyAt v.key).isSome ∧
    ∀ δ, HEq (v.apply δ) (e.meaning .isabelle (Standard.wordProfile ⟨none, none⟩) .unit δ)

/-- Read the saved definitions through the two induced translations.
This compares Lem interpretations, independently of native emission. -/
theorem Certified.targets {a D fs k E gs} {left : DevelopmentWith a D fs} {right : DevelopmentWith k E gs}
    (h : Certified left op) (i : Certified right op) :
    let e := Symbol.compat32 op
    ∃ (u : Shallow.Value left e.key e.scheme) (v : Shallow.Value right e.key e.scheme)
      (hu : (left.world.bodyAt u.key).isSome) (hv : (right.world.bodyAt v.key).isSome),
      u.key = e.key ∧ v.key = e.key ∧ ∀ V stem δ, HEq (u.readHOL4 hu V stem δ) (v.readIsabelle hv δ) := by
  obtain ⟨u, ku, hu, f⟩ := h
  obtain ⟨v, kv, hv, g⟩ := i
  exact ⟨u, v, hu, hv, ku, kv, fun V n δ => by rw [u.readHOL4_eq, v.readIsabelle_eq]; exact (f δ).trans (g δ).symm⟩

/-- No runtime value evaluation. Demand the spec job, public resolution,
installed scheme and saved body. Use the policy inversion for the equation. -/
def certify? {a D inputs u P E} (dev : DevelopmentWith a D inputs) (o : BitOp)
    (law : dev.files.jobs.any (Agreement.declares .isabelle (.compat32 o)) →
      (Symbol.compat32 o).Realized u P E dev.world.frame) : Option (PLift (Certified dev o)) := do
  let e := Symbol.compat32 o
  let v ← Shallow.value? dev e.key e.scheme
  if ok : dev.files.jobs.any (Agreement.declares .isabelle e) ∧ v.key = e.key ∧
      (dev.world.bodyAt v.key).isSome then
    return ⟨v, ok.2.1, ok.2.2, fun δ =>
      (native v ok.2.1 (law ok.1) δ).trans (coherent o _ _ _ _ _ _ δ)⟩
  else none

end Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery
