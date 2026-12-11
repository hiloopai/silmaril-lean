module

public import Silmaril.Logic.HOL4.FromLem.Mapping.Check
public import Silmaril.Logic.HOL4.FromLem.Family.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Mapping

@[expose] public section

/-! # Semantic obligations at the used instances of named HOL4 constants -/

namespace Silmaril.Logic.HOL4.FromLem.Mapping

open Lem
open Elaboration (World)

variable {O : TypeOps} {p : Plan} {w : World} {B : Library O} {S : Signature O}
variable {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n} {T : Core.TypeModel}

/-- Only imported names can belong to the supplied parent inventory. -/
theorem Planned.origin {thy occupied fixed pending} (ok : Planned thy occupied fixed pending p)
    {r : Route} (hr : r ∈ p.val) :
    (r.origin = .imported ∧ r.target ∈ occupied) ∨
      (r.origin ≠ .imported ∧ r.target.thy = thy ∧ r.target ∉ occupied) :=
  Proofs.Logic.HOL4.FromLem.planned_origin ok hr

theorem link_injective (p : Plan) (w : World) (B : Library O) (S : Signature O) :
    Function.Injective (link p w B S).name :=
  Proofs.Logic.HOL4.FromLem.link_injective p w B S

/-- The structural obligations range over exactly the occurrence table. -/
theorem onUses_iff {F : Core.Fragment} (P : Core.Ref F n → Prop) (t : Core.Term F Γ a) :
    OnUses P t ↔ ∀ r ∈ Lem.ToHOL.refs t, P r := by
  induction t <;> simp [OnUses, Lem.ToHOL.refs, *, or_imp, forall_and]

variable (M : Core.Model w.frag) (N : Model S) (σ : Fin n → Ty O 0)

/-- Only the primitive references actually used by the annotation,
at their composed type arguments. The plan supplies no semantic axiom. -/
def Compatible {t : Core.Term w.frag Γ a} (u : Annotated p B S t) : Prop :=
  OnUses (AgreesAt (link p w B S) (M.reduct (forget p w B S)) N σ) u.val

theorem value {t : Core.Term w.frag Fin.elim0 a} (u : Annotated p B S t)
    (std : Standard B N.families) (ok : Compatible M N σ u) :
    HEq (((closed (link p w B S) u.val).subst σ).closed N) (t.value M (params N.families σ)) := by
  apply (eval_uses std σ u.val ok _ (fun i => i.elim0) _ (fun i => i.elim0)).trans
  exact heq_of_eq ((Core.Term.eval_map _ M _ u.val _).symm.trans
    (congrArg (fun v => v.value M (params N.families σ)) u.property))

theorem sat {t : Core.Term w.frag Γ .bool} (u : Annotated p B S t)
    (std : Standard B N.families) (ok : Compatible M N σ u) :
    (room S).Sat (.mk N) (assertion (link p w B S) u.val.close σ) ↔
      ∀ ρ, t.eval M (params N.families σ) ρ = true :=
  (assertion_uses std u.val.close σ ok).trans (forall_congr' fun ρ =>
    iff_of_eq (congrArg (· = true) ((Core.Term.eval_map _ M _ u.val ρ).symm.trans
      (congrArg (fun v => v.eval M _ ρ) u.property))))

/-- Compare the named term with the generated component for the original
linker term at the same assignment. No agreement on unused symbols. -/
theorem family_iff {t : Core.Term w.frag Γ .bool} (u : Annotated p B S t)
    (std : Standard B N.families) (ok : Compatible M N σ u) (V : Family.Vocabulary n) :
    let l := Family.automatic V t
    (room S).Sat (.mk N) (assertion (link p w B S) u.val.close σ) ↔
      (room l.sig).Sat (.mk (Family.model (l := l) (Lem.ToHOL.binding t) M (params N.families σ)))
        (Family.sentenceAt l 0 t (Family.Segment.whole _)) :=
  (sat M N σ u std ok).trans (Family.sat_at (l := Family.automatic V t)
    (Lem.ToHOL.binding t) M _ t 0 (Family.Segment.whole _)
    (fun i r h => by simpa [Lem.ToHOL.binding] using h)).symm

/-- The local symbol has the source body's value in any expansion
satisfying its defining equation at this instance. -/
theorem Fresh.value {s : Core.Scheme} (f : Fresh p w B S s) {t : Elaboration.Body w.frag s}
    (u : Annotated p B S t) (τ : Fin s.arity → Ty O 0) :
    let D := f.define u
    ∀ X : Model D.target, Standard B X.families → Compatible M (X.reduct D.inclusion) τ u →
      (D.equation τ).closed X = true → HEq ((D.ref τ).closed X) (t.value M (params X.families τ)) :=
  fun X std ok eq => (heq_of_eq (((f.define u).equation_iff X τ).1 eq)).trans
    (Mapping.value M (X.reduct (f.define u).inclusion) τ u std ok)

/-- Discharge an occurrence in a later body using the local equation and
the earlier body's obligations at the composed instance. -/
theorem Fresh.installed_agrees {s : Core.Scheme} (f : Fresh p w B S s)
    {t : Elaboration.Body w.frag s} (u : Annotated p B S t) (σ : Fin n → Ty O 0) (args : Fin s.arity → Core.Ty n) :
    let v := w.extend f.route.source s t
    let D := f.define u
    let τ := fun i => (ty B (args i)).subst σ
    ∀ X : Model D.target, Standard B X.families →
      Compatible (@w.model T) (X.reduct D.inclusion) τ u → (D.equation τ).closed X = true →
        AgreesAt (link p v B D.target) ((@v.model T).reduct (forget p v B D.target)) X σ
          ⟨s, f.installed u, args⟩ :=
  fun X std ok eq => Fresh.value (@w.model T) f u _ X std ok eq

/-- The corresponding rule for adapter implementations in the designated runtime. -/
theorem Fresh.installed_runtime {s : Core.Scheme} (f : Fresh p w B S s)
    {t : Elaboration.Body w.frag s} (u : Annotated p B S t) (σ : Fin n → Ty O 0) (args : Fin s.arity → Core.Ty n) :
    letI := w.types
    let v := w.extend f.route.source s t
    let D := f.define u
    let τ := fun i => (ty B (args i)).subst σ
    ∀ X : Model D.target, @Standard O w.types B X.families →
      Compatible w.runtime (X.reduct D.inclusion) τ u → (D.equation τ).closed X = true →
        AgreesAt (link p v B D.target) (v.runtime.reduct (forget p v B D.target)) X σ
          ⟨s, f.installed u, args⟩ :=
  fun X std ok eq => Fresh.value w.runtime f u _ X std ok eq

/-- Every source interpretation can supply these primitive values.
Imported library laws still require separate evidence. -/
theorem realizable {H : Families O} (std : Standard B H) {t : Core.Term w.frag Γ a}
    (u : Annotated p B S t) :
    ∃ X : Model S, X.families = H ∧ ∀ τ, Compatible M X τ u := by
  obtain ⟨X, h, agree⟩ := realize std (link_injective p w B S) (M.reduct (forget p w B S))
  exact ⟨X, h, fun τ => agree.uses τ u.val⟩

end Silmaril.Logic.HOL4.FromLem.Mapping
