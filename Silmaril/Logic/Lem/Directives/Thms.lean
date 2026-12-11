module

public import Silmaril.Logic.Lem.Directives.Elaborate
import Silmaril.Proofs.Logic.Lem.Directives.Processing

/-! # Selection, operand validation and expansion of checked Lem directives -/

public section
namespace Silmaril.Logic.Lem.Directives
open Surface
open Elaboration (Key components)

/-- Selection and display agree for the four non-documentation backends. -/
theorem displayed_eq_selected (t : Target) (ts : Targets)
    (backend : t = .hol ∨ t = .isabelle ∨ t = .coq ∨ t = .ocaml) :
    displayed t ts = Elaboration.selected t ts := by
  rcases backend with rfl | rfl | rfl | rfl <;> cases ts <;> rfl

theorem mem_destinations (t : Target) (d : Directive) :
    t ∈ targets.filter (installs · d) ↔ installs t d := by
  have ht : t ∈ targets := by cases t <;> simp [targets]
  simp [ht]

theorem mem_backendImports_iff (t : Target) (file : File) (x : String) :
    x ∈ backendImports t file ↔ ∃ d ∈ file.decls, ∃ ts xs, displayed t ts ∧ x ∈ xs ∧
      (d.val = .backendModules .importOnly ts xs ∨ d.val = .backendModules .openImport ts xs ∨
       d.val = .backendModules .includeImport ts xs) :=
  Proofs.mem_backendImports_iff t file x

theorem termRep_ok_iff (env : Resolver) (current : Key) (l : Span)
    (t : Target) (k : Component) (p : Path) (xs : List Name) (r : TermRep) (u : Update) :
    directive env current l (.termRep t k p xs r) = .ok (some u) ↔
      ∃ i, env k (components p) = some i ∧ operandsOK k i.arity xs r ∧
        u = ⟨l, ⟨k, i.key⟩, [t], .inr (.term ⟨.targetRep, false, xs.map variablePattern, r⟩)⟩ :=
  Proofs.termRep_ok_iff env current l t k p xs r u

theorem install_inactive (old : Slot) {t : Target} {s : Subject} {u : Update}
    (h : u.applies t s = false) : Slot.install t s old u = .ok old := by
  simp [Slot.install, h]

theorem install_admin {old out : Slot} {t : Target} {s : Subject} {u : Update} {a : Admin}
    (ha : u.effect = .inl a) (h : Slot.install t s old u = .ok out) :
    out.obligations = old.obligations :=
  Proofs.install_admin ha h

/-- No elaboration certificate can be constructed for a standalone
foreign printer, operator, special format or undefined representation. -/
theorem Template.no_source {r : Template} (h : r.source? = none)
    (w : Elaboration.World) (ns : Elaboration.Namespace) (sig : Elaboration.Signature) :
    IsEmpty (r.Checked w ns sig) :=
  ⟨fun b => by simpa [h] using b.source⟩

/-- Add the checked body as a fresh symbol. Inline use agrees at all
instances with keeping the symbol in the definition extension. -/
theorem Template.Checked.eval {r : Template} {w : Elaboration.World} {ns : Elaboration.Namespace}
    {sig : Elaboration.Signature} (b : r.Checked w ns sig) {T : Core.TypeModel}
    {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n} (M : Core.Model w.frag) (δ : Core.TyEnv n)
    (t : Core.Term (w.frag.sum (Elaboration.single sig.scheme)) Γ a) (ρ : Core.Env δ Γ) :
    (Inline.expand (Inline.definitions b.definitions) t).eval M δ ρ =
      t.eval (b.definitions.extend M) δ ρ :=
  Inline.eval_definitions M δ b.definitions t ρ

end Silmaril.Logic.Lem.Directives
