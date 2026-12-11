module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Sites.Thms
public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.Inputs
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.History

/-! # Indexed operations in an admissible HOL4 history -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination

open Lem
open Lem.Datatype (Header Group)
open Lem.Datatype.Indexed (Labels)
open Lem.Development (Contract InstallPolicy follow canExtend join)
open Lem.Development.Target (hol4 permitted permitted_iff)
open Lem.Standard.VerifiedTargets (Imports includeImports restore restore_free)

variable {H : Header} {G : Group H} {heads : H.Index → Core.TypeCtor} {L : Labels G heads}
  {w z : Elaboration.World} (V : Family.Supply)
  (e : Elaboration.Extension w z) (P : InstallPolicy) (C : Contract w.frag)

/-- The route may include definitions. Restoration expands each operation
into the primitive inputs using its original body. No installed method
or constructor is assumed correct merely because it has been linked. -/
theorem history_iff (f : Core.Hom L.fragment z.frag) :
    (∀ X : Core.Interpretation z.frag, (hol4 V).Solves e X →
      permitted P e C (X.reduct (includeImports e)) →
      ∃ h : L.Realizes X.types, Builds f X h ∧ Laws f V X) ↔
    ∀ I, permitted P e C I →
      ∃ h : L.Realizes I.types, Builds f (restore e I) h ∧ Matches f (restore e I) h :=
  Proofs.history_iff V e P C f

/-- Expand any permitted table that implements just this indexed basis.
No condition on ordinary client definitions or unrelated primitives
beyond the requested installation policy is needed. -/
theorem expand (I : Core.Interpretation (Imports e)) (allow : permitted P e C I)
    (f : Core.Hom L.fragment (Imports e)) (h : L.Realizes I.types)
    (basis : (I.reduct f).terms = h.model) :
    let X := restore e I
    let g := f.comp (includeImports e)
    X ∈ (follow P e C).admitted ∧ (hol4 V).Solves e X ∧ X.reduct (includeImports e) = I ∧
      (X.reduct g).terms = h.model ∧ Builds g X h ∧ Laws g V X :=
  Proofs.expand V e P C I allow f h basis

/-- At a primitive installation the obligation can be tested locally on
the previous model and fresh table. Count only prefixes that can finish
the history. The route may use both old and fresh symbols. -/
theorem installation_iff {u : Elaboration.World} {p : Elaboration.Primitives u}
    {enabled : u.rules.isSome} {pre : Elaboration.Extension w u} {post : Elaboration.Extension (u.install p) z}
    (cut : Lem.Standard.Denotation.Cut e pre ((Elaboration.Extension.install u p enabled).comp post))
    (f : Core.Hom L.fragment (u.install p).frag) :
    (∀ X : Core.Interpretation z.frag, (hol4 V).Solves e X →
      permitted P e C (X.reduct (includeImports e)) →
      ∃ h : L.Realizes X.types, Builds (f.comp post.hom) X h ∧ Laws (f.comp post.hom) V X) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P p).admitted →
      join M a ∈ canExtend P post Set.univ →
      ∃ h : L.Realizes M.types, Builds f (join M a) h ∧ Matches f (join M a) h :=
  Proofs.installation_iff V e P C cut f

/-- Solve the ordinary definitions and constrain only the primitive
occurrences reached from the anonymous datatype slots. -/
theorem linked_basis {ss} (d : Lem.Standard.Linked .hol ss)
    (h : L.Realizes d.development.world.types)
    (X : @Core.Model d.development.world.types d.development.world.frag)
    (solves : (hol4 V).Solves d.development.files.extension ⟨_, X⟩)
    (inputs : ∀ s c δ, Inputs d.development.files.extension X d.development.world.runtime (link d h s c) δ) :
    letI := d.development.world.types
    X.reduct (link d h) = h.model := by
  let _ := d.development.world.types; rw [← (imports d h).agrees]
  exact funext fun s => funext fun c => funext fun δ => Inputs.runtime V d solves _ _ (inputs s c δ)

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination
