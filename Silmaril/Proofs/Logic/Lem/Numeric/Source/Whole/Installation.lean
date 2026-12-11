module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Defs
import Silmaril.Logic.Lem.Directives.Linker.Sized.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Whole.Binding

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
open Elaboration (Frame World Scope Publication Extension bindingRhs selected)
open Reconstruction.Whole (Plan)
variable {t : Surface.Target} {T : Core.TypeModel} {s : Scope}
  {w v : Frame} {d : Surface.Decl} {p : Publication}

private def Witness (t : Surface.Target) (T : Core.TypeModel) (w v : Frame)
    (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  ∃ plan law, Clause t T w v s d p plan law ∧ ∃ ys, law ys w.runtime v.runtime

private theorem promise {l x ascii ty} (rule : Rule t T w s ⟨l, .spec x ascii ty⟩ p v) :
    Witness t T w v s ⟨l, .spec x ascii ty⟩ p := by
  refine ⟨_, _, .spec rule, fun j => j.elim0, ?_⟩
  rcases rule with h | h
  · cases h with
    | spec h => cases h with | family h => exact ⟨_, rfl, Meaning.admits_iff h⟩
  · cases h with
    | spec _ _ _ h => exact ⟨_, rfl, Meaning.qualified_admits_iff h⟩

private theorem binding {l ts b x rhs} (yes : selected t ts = true) (eq : bindingRhs b = some (x, rhs))
    (ctor : s.visible.constructorAt [x.val] = none) (fresh : w.lookup (s.key x.val) = none)
    (absent : w.familyAt (s.key x.val) = none)
    (h : ∃ (g : Binding T s x.val b rhs v w) (ys : g.Forest), g.Matches ys) :
    Witness t T w v s ⟨l, .value (.plain ts b)⟩ {families := [x.val]} := by
  obtain ⟨g, ys, val⟩ := h
  let one : (j : Fin 1) → Trees w s.visible ([b.body].get j).val g.family :=
    Fin.cases ys (fun j => j.elim0)
  exact ⟨_, _, .binding g yes eq ctor fresh absent, one, val⟩

private theorem witness (rule : Rule t T w s d p v) : Witness t T w v s d p := by
  cases d
  have orig := rule
  rcases rule with h | h
  · cases h with
    | spec h => cases h; exact promise orig
    | @representation dst path xs e x _ a =>
      let one : (j : Fin 1) → Trees w s.visible ([e].get j).val a.family :=
        Fin.cases a.trees (fun j => j.elim0)
      exact ⟨_, _, .representation a, one, a.computes⟩
    | binding yes eq defn => exact binding yes eq defn.1 defn.2.1 defn.2.2.1 (plain eq defn)
  · cases h with
    | spec => exact promise orig
    | binding _ _ yes eq defn => exact binding yes eq defn.1 defn.2.1 defn.2.2.1 (qualified eq defn)

theorem ready {u z : World} (f : Extension u z) (h : Rule t T u.frame s d p z.frame) :
    Ready t T f s d p := by
  obtain ⟨plan, law, rule, ys, val⟩ := witness h
  exact ⟨⟨plan, ⟨law, rule⟩, ys⟩, f.runtime_reduct, law, rule, val⟩

theorem standard (a : Standard.Prepared t)
    (h : a.rules.declaration w s d p v ∨ ∃ cs, a.rules.declarationStep w s d p v cs)
    (numeric : site d p) : Rule t a.types w s d p v := by
  cases d with
  | mk l node =>
    cases node <;> try contradiction
    case spec => exact a.familySpec h numeric
    case directive rep =>
      cases rep <;> try contradiction
      case termRep dst kind path xs rhs =>
        cases kind <;> cases rhs <;> try contradiction
        have hsite : p.metadata = [] ∧ p.families ≠ [] := by simpa [site] using numeric
        exact .inl (a.familyRepresentation h hsite.1 hsite.2)
    case value defn =>
      cases defn <;> try contradiction
      exact a.familyBinding h (by simpa [site] using numeric)

theorem domain {l ts b x rhs sig} {plan : Plan ⟨l, .value (.plain ts b)⟩} {law}
    (clause : Clause t T w v s ⟨l, .value (.plain ts b)⟩ p plan law)
    (shape : bindingRhs b = some (x, rhs)) (pending : s.pendingFamilies.lookup x.val = some sig) :
    Populated sig ∧ (plan (0 : Fin 1)).Index = {ν // Satisfies sig.scheme.ranges ν} := by
  cases clause with
  | binding g _ eq _ _ _ =>
    cases Option.some.inj (eq.symm.trans shape)
    have h := g.agrees
    rw [Adapter.agreesWithSpec, pending] at h
    cases he : s.familySpecs.lookup x.val with
    | none => simp [he] at h
    | some _ =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      cases h
      exact ⟨g.populated, g.domain⟩

end Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
