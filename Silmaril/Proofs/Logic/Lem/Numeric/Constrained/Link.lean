module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Import
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Proofs
open Elaboration (World Frame Job Publication InSources bindingRhs)

variable {t : Surface.Target} {T : Core.TypeModel} {s : Elaboration.Scope}
  {d : Surface.Decl} {p : Publication} {a v : Frame} {fs : List Surface.File}

private theorem ordinary (h : Classes.Adapter.DeclarationRule t a s d p v) :
    p.families = [] ∧ p.pendingFamily = none := by
  cases h with | mk _ _ _ _ inst => cases inst <;> exact ⟨rfl, rfl⟩

private theorem step {cs} (h : Classes.Adapter.StepRule a s d p v cs) :
    p.families = [] ∧ p.pendingFamily = none := by
  cases h with
  | mk _ _ _ _ inst =>
    cases inst with
    | factory | inactive => exact ⟨rfl, rfl⟩
    | value _ dest _ _ _ => cases dest <;> exact ⟨rfl, rfl⟩

private theorem noClasses {ns ty sig} (h : Source.SpecifiesIn ns ty sig) :
    Classes.Source.predicates ty = [] := by
  obtain ⟨h, _⟩ := h
  cases ty with | mk q _ => cases q <;> exact h

variable (dev : Elaboration.DevelopmentWith (combined t T) (Vector.types T) fs)

private theorem direct (job : Job.install s d p ∈ dev.files.jobs)
    (family : ¬ (p.families = [] ∧ p.pendingFamily = none)) :
    ∃ (a v : World) (_ : Elaboration.Extension v dev.world),
      Adapter.Declaration t T a.frame s d.val p v.frame ∨ Declaration t T a.frame s d.val p v.frame := by
  obtain ⟨w, i, after, _⟩ := dev.installed job
  have hr := i.extension.rules_eq.symm.trans (after.rules_eq.symm.trans dev.files.extension.rules_eq)
  have rule := i.direct (r := combined t T) hr (fun _ h => by
    rcases h with (bad | h) | bad
    · exact bad
    · exact family (step h)
    · exact bad)
  refine ⟨w, i.world, after, ?_⟩
  rcases rule with (base | cls) | mix
  · exact .inl base
  · exact (family (ordinary cls)).elim
  · exact .inr mix

private theorem spec_inv {n ascii ty sig}
    (h : Adapter.Declaration t T a s (.spec n ascii ty) p v ∨ Declaration t T a s (.spec n ascii ty) p v)
    (nonempty : Classes.Source.predicates ty ≠ []) (pending : p.pendingFamily = some (n.val, ascii, sig)) :
    ∃ (w : World) (i : Site w) (q : Signature), q.Specifies s.visible (i.lookup s.visible) ty ∧ sig = q.lower := by
  rcases h with h | h
  · cases h with | spec hs => cases hs with | family ht => exact (nonempty (noClasses ht)).elim
  · cases h with | spec w i _ formed => cases pending; exact ⟨w, i, _, formed, rfl⟩

theorem linked_spec {k ns ty} (h : dev.familySpec k = some (ns, ty)) (nonempty : Classes.Source.predicates ty ≠ []) :
    ∃ (w : World) (i : Site w) (q : Signature) (f : Family dev.world.frag),
      q.Specifies ns (i.lookup ns) ty ∧ dev.world.familyAt k = some f ∧ q.lower.profile = f.profile := by
  obtain ⟨s, _, _, _, _, _, f, _, job, rfl, _, pending, found, eq⟩ := dev.familySpec_origin h
  obtain ⟨_, _, _, rule⟩ := direct dev job (by simp [pending])
  obtain ⟨w, i, q, hq, rfl⟩ := spec_inv rule nonempty pending
  exact ⟨w, i, q, f, hq, found, eq⟩

theorem binding_inv {ts b x rhs ns ty}
    (h : Adapter.Declaration t T a s (.value (.plain ts b)) p v ∨
      Declaration t T a s (.value (.plain ts b)) p v)
    (hb : bindingRhs b = some (x, rhs)) (hs : s.familySpecs.lookup x.val = some (ns, ty))
    (nonempty : Classes.Source.predicates ty ≠ []) :
    ∃ (w : World) (i : Site w), Defines T i s x.val rhs v := by
  rcases h with h | h
  · cases h with
    | spec h => cases h
    | binding _ form meaning =>
      cases Option.some.inj (hb.symm.trans form)
      obtain ⟨_, _, _, body, _⟩ := meaning
      have formed := body.profile
      simp only [hs, Profile] at formed
      exact (nonempty (noClasses formed)).elim
  · cases h with
    | binding w i _ form meaning =>
      cases Option.some.inj (hb.symm.trans form)
      exact ⟨w, i, meaning⟩

theorem linked_definition {sp ts b x rhs ns ty}
    (job : Job.install s ⟨sp, .value (.plain ts b)⟩ p ∈ dev.files.jobs)
    (family : p.families ≠ []) (hb : bindingRhs b = some (x, rhs))
    (hs : s.familySpecs.lookup x.val = some (ns, ty)) (nonempty : Classes.Source.predicates ty ≠ []) :
    InSources fs s.path (.value (.plain ts b)) ∧
      ∃ (w : World) (i : Site w), Defines T i s x.val rhs dev.world.frame := by
  obtain ⟨_, _, after, rule⟩ := direct dev job (fun bad => family bad.1)
  obtain ⟨w, i, nc, fresh, unused, body, hw, hv, m, found⟩ := binding_inv rule hb hs nonempty
  exact ⟨(dev.install_origin job).1, w, i, nc, fresh, unused, body, hw, after.types_eq.trans hv,
    after.includes hv m, after.family found⟩

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Proofs
