module

public import Silmaril.Logic.Lem.Directives.Process

public section
namespace Silmaril.Logic.Lem.Directives.Proofs
open Surface
open Elaboration (Key components)

theorem mem_backendImports_iff (t : Target) (file : File) (x : String) :
    x ∈ backendImports t file ↔ ∃ d ∈ file.decls, ∃ ts xs, displayed t ts ∧ x ∈ xs ∧
      (d.val = .backendModules .importOnly ts xs ∨ d.val = .backendModules .openImport ts xs ∨
       d.val = .backendModules .includeImport ts xs) := by
  simp only [backendImports, List.mem_flatMap]
  apply exists_congr fun d => and_congr_right fun _ => ?_
  cases d.val <;> simp
  rename_i a ts xs
  cases a <;> cases h : displayed t ts <;> simp [h]

theorem termRep_ok_iff (env : Resolver) (current : Key) (l : Span)
    (t : Target) (k : Component) (p : Path) (xs : List Name) (r : TermRep) (u : Update) :
    directive env current l (.termRep t k p xs r) = .ok (some u) ↔
      ∃ i, env k (components p) = some i ∧ operandsOK k i.arity xs r ∧
        u = ⟨l, ⟨k, i.key⟩, [t], .inr (.term ⟨.targetRep, false, xs.map variablePattern, r⟩)⟩ := by
  cases h : env k (components p) with
  | none => simp [directive, resolve, h, bind, Except.bind, Elaboration.reject]
  | some i =>
    have dst : targets.filter (installs · (.termRep t k p xs r)) = [t] := by cases t <;> rfl
    by_cases ok : operandsOK k i.arity xs r <;>
      simp [directive, resolve, h, bind, Except.bind, pure, Except.pure, ok, dst, eq_comm, Elaboration.reject]

theorem install_admin {old out : Slot} {t : Target} {s : Subject} {u : Update} {a : Admin}
    (ha : u.effect = .inl a) (h : Slot.install t s old u = .ok out) :
    out.obligations = old.obligations := by
  unfold Slot.install at h
  split at h
  · rw [ha] at h
    cases hp : old.presentation.update u.span s.kind a <;> simp [hp, Functor.map, Except.map] at h
    cases h; rfl
  · cases h; rfl

end Silmaril.Logic.Lem.Directives.Proofs
