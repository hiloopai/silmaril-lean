module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Thms
public import Silmaril.Logic.Lem.Development.Source.Thms

/-! # Numeric operand trees determine all fresh primitive assignments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Core (TypeModel Model Interpretation Hom)
open Elaboration (Frame World Scope Extension)
open Reconstruction.Whole (Contract Installation)
variable {T : TypeModel} {s : Scope} {w v : Frame}
  {x : String} {rhs : Surface.Expr} {b : Surface.Binding Surface.Expr}

namespace Binding
variable (g : Binding T s x b rhs v w) (ys : g.Forest)

/-- Extract a complete primitive table from the chosen source trees.
No data or vector implementation is used to evaluate positions. -/
noncomputable def assignment (M : @Model w.types w.frag) :
    @Model (Vector.types T) g.signature.scheme.fragment :=
  (g.signature.scheme.valuesEquiv _).symm (g.value ys M)

/-- Necessary and sufficient even if unrelated symbols in the output
have changed. The reduct is taken at the actual published key. -/
theorem computes_iff (M : @Model w.types w.frag) (N : @Model v.types v.frag) :
    g.Computes ys M N ↔
      @Model.reduct (Vector.types T) _ _ g.output.hom (g.output.types ▸ N) = g.assignment ys M :=
  (g.signature.scheme.valuesEquiv _).eq_symm_apply.symm

theorem reference (h : g.Matches ys) :
    @Model.reduct (Vector.types T) _ _ g.output.hom (v.runtimeAt g.output.types) = g.assignment ys w.runtime :=
  (g.computes_iff ys _ _).mp h

/-- Admit a single-family batch exactly when its native values are
the direct RHS at the incoming table. Type operators remain fixed. -/
def supplies : Development.PrimitiveRelation w.frag g.signature.scheme.fragment :=
  fun M fresh => ∃ h : M.types = w.types,
    g.signature.scheme.valuesEquiv _ ((h.trans g.types) ▸ fresh) = g.value ys (h ▸ M.terms)

private theorem table {sig : Signature} {D E : TypeModel} (e : D = E) (v : sig.scheme.Values E) :
    ∃! (z : @Model D sig.scheme.fragment), sig.scheme.valuesEquiv E (e ▸ z) = v := by
  cases e
  exact (sig.scheme.valuesEquiv D).bijective.existsUnique v

theorem unique (M : Interpretation w.frag) (h : M.types = w.types) :
    ∃! fresh, Development.join M fresh ∈ (Development.primitives (g.supplies ys)).admitted := by
  simp only [Development.admitted_primitives, supplies]
  obtain ⟨z, eq, only⟩ := table (h.trans g.types) (g.value ys (h ▸ M.terms))
  exact ⟨z, ⟨h, eq⟩, fun a ⟨_, ha⟩ => only a ha⟩

end Binding

section
open Elaboration (bindingRhs)
open Reconstruction.Whole (Plan)
variable {t : Surface.Target} {p : Elaboration.Publication}
variable {l : Surface.Span} {ts : Surface.Targets} {binder : Surface.Binding Surface.Expr} {name : Surface.Name}
  {expr : Surface.Expr} {plan : Plan ⟨l, .value (.plain ts binder)⟩}
  {eqn : Equation w v s plan} {ys : Forest w s plan}

/-- Invert an authorized equation without replacing its operand trees.
One source reading determines the law for all incoming and outgoing models. -/
theorem Clause.equation (src : Clause t T w v s ⟨l, .value (.plain ts binder)⟩ p plan eqn)
    (shape : bindingRhs binder = some (name, expr)) :
    ∃ (g : Binding T s name.val binder expr v w)
      (e : plan (0 : Fin 1) = g.family), ∀ M N,
      eqn ys M N ↔ g.Computes (Eq.ndrec (motive := Trees w s.visible binder.body.val) (ys (0 : Fin 1)) e) M N := by
  cases src with | binding g _ eq _ _ _ =>
    cases Option.some.inj (eq.symm.trans shape)
    exact ⟨g, rfl, fun _ _ => Iff.rfl⟩

end

variable {t : Surface.Target} {u z : World} {f : Extension u z} {d p} {C : Contract}

/-- The same installation law evaluated at a candidate interpretation.
The input is its reduct along the issued extension. -/
def Models (t : Surface.Target) (T : TypeModel) {C : Contract}
    {u z : World} {f : Extension u z} {s d p} (a : Installation C f s d p)
    (N : Interpretation z.frag) : Prop :=
  ∃ (h : N.types = z.types) (law : Equation u.frame z.frame s a.plan),
    Clause t T u.frame z.frame s d p a.plan law ∧
      law a.trees (@Model.reduct u.types _ _ f.hom ((h.trans f.types_eq) ▸ N.terms)) (h ▸ N.terms : @Model z.types z.frag)

theorem Matches.models {a : Installation C f s d p} (h : Matches t T a) :
    Models t T a (Development.runtime z) := by
  obtain ⟨old, law, src, eq⟩ := h
  exact ⟨rfl, law, src, by change law _ _ z.runtime; exact old.symm ▸ eq⟩

/-- Under pinned primitive assignments with fixed initial imports, the
model class is nonempty and the very same trees work after any suffix. -/
theorem Matches.pinned {a : Installation C f s d p} (h : Matches t T a) {final : World}
    (tail : Extension z final) (N : Interpretation final.frag)
    (ok : N ∈ (Development.follow Development.pinned (f.comp tail) (Development.fixed u)).admitted) :
    Models t T a (N.reduct tail.hom) := by
  rw [Development.pinned_models (f.comp tail) (Development.fixed u) (Development.no_laws _)] at ok
  rw [Set.mem_singleton_iff.mp ok, Development.runtime_reduct]
  exact h.models

end Silmaril.Logic.Lem.Numeric.Source.Whole
