module

public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Indreln.Transport.Thms
public import Silmaril.Logic.Lem.Development.Primitives.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Coverage.Inputs.Installation

/-! # Input laws and unique predicate expansions for Lem relations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs
open Core Development
open Elaboration (World Extension Entry)
open Standard.Denotation (HasData)
open Standard.Denotation.Whole (inputLaw ReferenceAt withInputLaw)

variable {w v : World} {s d p} (a : Evidence w v s d p) (f : Extension w v)

include a in
/-- The fresh name of at least one predicate has no saved definition.
The extension must therefore introduce a primitive batch. -/
theorem batch : installs f = true := Proofs.batch a f

theorem designated : realizes a f (runtime v) := by
  unfold realizes
  rw [Proofs.runtime_eq]
  exact (admitted_primitives (specification a) (runtime a.prev) a.assignment).mpr (Proofs.designated a f)

/-- For an aligned installation the pinned input law is automatic.
The converse tests alignment at the designated input. -/
theorem pinned_iff (x : Reconstruction.Whole.Installation contract f s d p) :
    inputLaw pinned meaning x ↔ law x := by
  obtain ⟨b, _⟩ := x.authorized
  rw [Standard.Denotation.Whole.pinned_input_iff x (batch b f)]
  exact ⟨And.left, fun h => ⟨h, fun c _ => designated c f⟩⟩

open CrossTarget.Scheduled (sites)

/-- A selected source in an importing development has one aligned
installation in the actual schedule, valid in every admitted final
model. Other jobs need no coverage certificates. -/
theorem source_admitted {r D fs path ts ms rs} (own : Adapter.OwnsRelations r)
    (b : Elaboration.DevelopmentWith r D fs)
    (src : Elaboration.InSources fs path (.relations ts ms rs)) (sel : Elaboration.selected r.target ts) :
    ∃ z ∈ sites b.files, z.scope.path = path ∧ z.decl.val = .relations ts ms rs ∧
      ∃ x : Reconstruction.Whole.Installation contract z.install.extension z.scope z.decl z.pub, law x ∧
        ∀ C (N : (Development.linked b pinned C).Model), meaning x (N.val.reduct z.suffix.hom) := by
  obtain ⟨z, hz, pathEq, hd, x, hx⟩ := Proofs.source_site own b src sel
  exact ⟨z, hz, pathEq, hd, x, hx, Standard.Denotation.Whole.site_admitted z hz x ((pinned_iff _ x).mpr hx)⟩

/-- Reuse the syntax reader at every world, without a carrier or
additional caller-supplied batch certificate. -/
def reader {r} (own : Adapter.OwnsRelations r) :
    Reconstruction.Whole.Reader (withInputLaw alignment meaning pinned) (some r) where
  expression := (Coverage.reader own).expression
  install hr i := (install? own hr i).map fun h =>
    ⟨h.down.elim fun x hx => ⟨x, hx, (pinned_iff _ x).mpr hx⟩⟩

/-- The names of the entire batch are fresh and have no saved bodies. -/
theorem opaqueKey (x : Entry (Adapter.fragment a.group.linked)) :
    let k := s.key (Adapter.spelling a.group.linked x)
    w.lookup k = none ∧ v.bodyAt k = none :=
  Proofs.opaqueKey a x

/-- Pinning only these names fixes all the new values and their
carriers. No assumption here fixes the values of earlier terms. -/
theorem reference {P : InstallPolicy} (ref : ∀ x : Entry (Adapter.fragment a.group.linked),
    ReferenceAt P (s.key (Adapter.spelling a.group.linked x)))
    (C : Development.Contract w.frag) (N : Interpretation v.frag) (ok : N ∈ (follow P f C).admitted) :
    N.reduct (Hom.right.comp (a.embed f)) = ⟨a.prev.types, a.assignment⟩ :=
  Proofs.reference a f ref C N ok

section
variable (M : Interpretation a.prev.frag)
  (data : HasData a.prev M) (lists : @Model.reduct M.types _ _ a.prev.lists M.terms = @Lists.model M.types)
include data lists

/-- Least membership agrees with the original rules for varying old
imports and carriers. Only literals and list operations are fixed. -/
theorem facts_eq (δ : TyEnv a.group.linked.ps.length) :
    letI := M.types
    facts a M.terms δ = a.group.linked.block.denotes M.terms δ :=
  Proofs.facts_eq a M data lists δ

/-- The existing nonrecursive Core compilation gives the unique table
for a predicate-only block. No finiteness hypothesis. -/
theorem predicate_only (plain : ¬ generates a.group.members) (Y : @Model M.types (Adapter.fragment a.group.linked)) :
    specification a M Y ↔ Y = Adapter.logicalModel a.group.linked plain M.terms :=
  Proofs.predicate_only a plain M Y data lists

theorem unique_table (plain : ¬ generates a.group.members) : ∃! Y, specification a M Y :=
  ⟨_, (predicate_only a M data lists plain _).mpr rfl, fun Y h => (predicate_only a M data lists plain Y).mp h⟩

/-- Existence and uniqueness in the semantic primitive contract,
including the preceding model and all its original equations. -/
theorem expansion (plain : ¬ generates a.group.members) (C : Development.Contract a.prev.frag)
    (ok : M ∈ C.admitted) :
    ∃! N ∈ (C.extend Hom.left (primitives (specification a))).admitted, N.reduct Hom.left = M :=
  primitives_unique C (specification a) M ok (unique_table a M data lists plain)

/-- With generated symbols, uniqueness is relative to the specified
witness and result encodings. Check the existing mode gates in the
candidate's earlier model, including pure singleton success. -/
theorem generated_table (hg : generates a.group.members = true) (C : Adapter.Carriers a.group.linked M.types)
    (eqs : ∀ δ, Generation.EqualArgs M.types a.group.linked.sig δ)
    (level : Fin a.group.members.length → Nat) (ready : Adapter.ModesReady a.group.linked)
    (total : ∀ δ, Adapter.Totality.Checked a.group.linked (T := M.types) M.terms level δ (eqs δ)) :
    letI := M.types
    ∃! Y, specification a M Y ∧
      ∀ x δ, Adapter.Meaning a.group.linked C M.terms δ x (Y _ (.extra hg x) δ) :=
  Proofs.generated_table a M data lists hg C eqs level ready total

end

variable (plain : ¬ generates a.group.members) (M : @Model a.prev.types a.prev.frag)
  (data : HasData a.prev ⟨_, M⟩) (lists : @Model.reduct a.prev.types _ _ a.prev.lists M = @Lists.model a.prev.types)
include plain data lists

/-- Exact obstruction to freezing the reference table under a change
of preceding terms. A different least family at even one type assignment
invalidates the batch. -/
theorem frozen_iff :
    letI := a.prev.types
    specification a ⟨_, M⟩ a.assignment ↔
      ∀ δ, a.group.linked.block.denotes M δ = a.group.linked.block.denotes a.prev.runtime δ :=
  Proofs.frozen_iff a plain M data lists

/-- In a fresh-reference model this tests the actual canonical symbols.
Only the preceding reduct must be identified to use the criterion. -/
theorem fresh_iff (C : Development.Contract w.frag) (N : Interpretation v.frag)
    (ok : N ∈ (follow freshReference f C).admitted) (old : N.reduct (Hom.left.comp (a.embed f)) = ⟨_, M⟩) :
    letI := a.prev.types
    realizes a f N ↔ ∀ δ, a.group.linked.block.denotes M δ = a.group.linked.block.denotes a.prev.runtime δ := by
  have new := reference a f (fun _ => Standard.Denotation.Whole.fresh_at _) C N ok
  rw [realizes, Proofs.candidate_eq a f N M old new]
  exact (admitted_primitives _ ⟨_, M⟩ a.assignment).trans (frozen_iff a plain M data lists)

/-- It suffices for the linked clauses to factor through a fragment
on which the two input models agree. -/
theorem frozen_of_map {F} (g : Hom F a.prev.frag) (B : Block F a.group.linked.sig)
    (code : a.group.linked.block = B.map g)
    (agree : @Model.reduct a.prev.types _ _ g M = @Model.reduct a.prev.types _ _ g a.prev.runtime) :
    specification a ⟨_, M⟩ a.assignment := by
  apply (frozen_iff a plain M data lists).mpr
  intro δ
  rw [code, Block.denotes_map, Block.denotes_map, agree]

end Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs
