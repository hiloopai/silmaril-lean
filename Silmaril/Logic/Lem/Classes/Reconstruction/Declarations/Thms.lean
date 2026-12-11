module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Meaning
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Read
import Silmaril.Proofs.Logic.Lem.Classes.Reconstruction.Declarations.Meaning

/-! # Coverage, source interpretation and unique expansion of class jobs -/

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Lem.Reconstruction
open Elaboration (World Namespace Extension Component Rules Scope Publication)
open Development (InstallPolicy follow)

variable {w v : World} {ctx : Adapter.Context} {ns : Namespace} {d : Surface.Decl}
    {a : Source.ParsedInstance} {i : Index d} {m : Written d a i}
    {L : Language w} {xs : Adapter.Fields w (retained ctx a)}

theorem Field.slot_none (x : Field L ctx ns d a xs i) : x.slot = none ↔ Omitted ctx a x.written.field :=
  Proofs.slot_none x

/-- Even a private body has its own derivation and selected prerequisites.
Its value can depend on the private interpretation, which is never installed. -/
theorem Inactive.denotes (x : Inactive w ctx ns m) {T : TypeModel} (M : @Model T w.frag)
    (hd : M.reduct w.data = Data.model) (extra : Model Adapter.privateNames)
    (δ : TyEnv a.profile.spec.plain.arity) (ds : Env δ (a.profile.spec.domains Ty.param)) :
    ∃! z, Denotes (M.sum extra) (x.backend.instances.map (Entry.map Hom.left)) δ
      (a.profile.spec.arguments ds) x.term (fun j => j.elim0) z :=
  Proofs.inactive x M hd extra δ ds

variable {t : Surface.Target} {D : TypeModel} {r : Rules} {inc : Component (Adapter.rules t) r D}
    {on : w.rules = some r} {f : Extension w v} {s : Scope} {p : Publication}

theorem Factory.written_once (g : Factory inc on f s d p) (j : g.original.profile.cls.Field) :
    ∃! i, (g.rows i).written.field = j := by
  obtain ⟨i, hi⟩ := g.complete.1 j
  exact ⟨i, hi, fun k hk => g.complete.2.1 k i (hk.trans hi.symm)⟩

/-- Every runtime field has exactly one active source operand. -/
theorem Factory.active_once (g : Factory inc on f s d p) (j : g.profile.cls.Field) :
    ∃! i, ∃ x : Active g.language (prior inc on s).context s.visible (g.rows i).written g.fields,
      (g.rows i).status = .inl x ∧ x.slot = j :=
  Proofs.slot g j

theorem Evidence.no_primitives (g : Evidence inc on f s d p) : Development.installs f = false :=
  Proofs.pure g

variable (P : InstallPolicy) (C : Development.Contract w.frag) {N : Interpretation v.frag}

/-- The complete dictionary equation also fixes the empty Boolean tail. -/
theorem Factory.equation (g : Factory inc on f s d p) (ok : N ∈ (follow P f C).admitted) :
    letI := N.types
    ∃ c : v.frag.Const g.profile.builder.lower, v.lookup (key s d) = some ⟨_, c⟩ ∧
      N.terms _ c = (packed w g.profile g.fields).value (N.terms.reduct f.hom) :=
  Proofs.equation P C g.added ok

theorem Registration.agrees (g : Registration inc on f s d p) (ok : N ∈ (follow P f C).admitted)
    (data : Standard.Denotation.HasData v N) : g.Agrees N :=
  Proofs.registration P C g ok data

theorem Factory.agrees (g : Factory inc on f s d p) (ok : N ∈ (follow P f C).admitted)
    (basis : g.language.Basis s.visible (N.reduct f.hom)) (ops : Builtins w (N.reduct f.hom)) : g.Agrees N :=
  Proofs.factory P C g ok basis ops

theorem Evidence.agrees (g : Evidence inc on f s d p) (ok : N ∈ (follow P f C).admitted)
    (basis : g.language.Basis s.visible (N.reduct f.hom)) (ops : Builtins w (N.reduct f.hom)) : g.Agrees N :=
  Proofs.agrees P C g ok basis ops

/-- No obligations on the input model or the policy are needed for
unique expansion. In particular no private primitive assignment is made. -/
theorem bijective (h : Whole.Covered (contract inc) f s d p) :
    Function.Bijective (Development.inclusion P f C).reduct := by
  obtain ⟨_, ⟨_, g, _⟩, _⟩ := h
  exact Development.no_install_bijective P f C g.no_primitives

theorem Evidence.equations (g : Evidence inc on f s d p) (ok : N ∈ (follow P f C).admitted) :
    g.Equations N :=
  Proofs.equations P C g ok

theorem interprets {x : Whole.Installation (contract inc) f s d p} (h : law inc x)
    (ok : N ∈ (follow P f C).admitted) : interpretation inc x N := by
  obtain ⟨hr, g, eq⟩ := h
  exact ⟨hr, g, eq, g.equations P C ok, g.agrees P C ok⟩

/-- One certificate for the exact chosen trees works in every model.
The declaration rule, body and dictionary evidence cannot vary with N. -/
theorem source_equations {x : Whole.Installation (contract inc) f s d p} (h : law inc x) :
    ∃ on, ∃ g : Evidence inc on f s d p, x = g.installation ∧
      ∀ N ∈ (follow P f C).admitted, g.language.Basis s.visible (N.reduct f.hom) →
        Builtins w (N.reduct f.hom) → g.Agrees N := by
  obtain ⟨hr, g, eq⟩ := h
  exact ⟨hr, g, eq, fun _ ok basis ops => g.agrees P C ok basis ops⟩

/-- Fix the entire preceding model, including primitive assignments.
There is exactly one admitted extension satisfying the source equations. -/
theorem Evidence.unique (g : Evidence inc on f s d p)
    (M : (Development.Signature.mk w C).Model) (basis : g.language.Basis s.visible M.val)
    (ops : Builtins w M.val) :
    ∃! N : (Development.Signature.mk v (follow P f C)).Model,
      N.val.reduct f.hom = M.val ∧ g.Agrees N.val :=
  Proofs.unique P C g M basis ops

/-- All primitive hypotheses hold in the designated interpretation. -/
theorem Evidence.designated (g : Evidence inc on f s d p) : g.Agrees (Development.runtime v) :=
  Proofs.designated g

/-- Observe the same equations after later files and instance registrations. -/
theorem scheduled {ss} (b : CrossTarget.Spine t ss) (a : CrossTarget.Scheduled.Site b.world)
    (job : a ∈ CrossTarget.Scheduled.sites b.development.files)
    (g : Evidence b.classes a.rules a.install.extension a.scope a.decl a.pub)
    (P : InstallPolicy) (C : Development.Contract (World.start b.policy b.types).frag)
    (M : (Development.linked b.development P C).Model)
    (basis : g.language.Basis a.scope.visible (M.val.reduct a.through.hom))
    (ops : Builtins a.before (M.val.reduct a.through.hom)) :
    g.Agrees (M.val.reduct a.suffix.hom) :=
  Proofs.scheduled b a job g P C M basis ops

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
