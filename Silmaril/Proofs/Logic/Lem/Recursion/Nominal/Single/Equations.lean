module

public import Silmaril.Logic.Lem.Recursion.Nominal.Single.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Single.Proofs
open Core Elaboration

private theorem cases_iff {α β ι : Type} {X : ι → Type} (out : α ≃ Sigma X)
    (f : α → β) (arm : (c : ι) → X c → β) :
    f = (fun x => arm (out x).1 (out x).2) ↔ ∀ c xs, f (out.symm ⟨c, xs⟩) = arm c xs := by
  constructor
  · rintro rfl c xs; dsimp only; rw [out.apply_symm_apply]
  · intro h; funext x
    obtain ⟨⟨c, xs⟩, rfl⟩ := out.symm.surjective x
    rw [out.apply_symm_apply, h]

open Traversal.Tree in
private theorem traverse {I : TypeModel} (δ : TyEnv 0) (a : Traversal.Tree) (h : a.group.Realizes I)
    (all : Val δ (Traversal.All.ty a.edge)) (f : Val δ a.type) :
    f = traversal δ a h all f ↔ a.Equations h δ all f := by
  let view := h.out Fin.elim0 δ root
  refine (cases_iff view f (branch (I := I) δ a all f)).trans ?_
  constructor
  · intro eq
    exact ⟨fun p y => congrFun (eq tip (fun _ => p)) y, fun xs y => congrFun (eq fork (fun _ => xs)) y⟩
  · intro eq c xs
    have hc : c = tip ∨ c = fork := (by decide : ∀ i : Fin 2, i = tip ∨ i = fork) c
    rcases hc with rfl | rfl
    · have same : xs = fun _ => xs (0 : Fin 1) := funext fun j => by rw [Fin.eq_zero j]
      rw [same]
      exact funext (eq.1 _)
    · have same : xs = fun _ => xs (0 : Fin 1) := funext fun j => by rw [Fin.eq_zero j]
      rw [same]
      exact funext (eq.2 _)

variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {w : World} {s : Scope} {d : Surface.DeclNode}

theorem equations (m : Matrix P t w s d) (M : @Model w.types w.frag)
    (law : m.laws M) (δ : TyEnv 0) (f : m.Fn δ) :
    m.Satisfies M δ f ↔ f = m.fold M δ := by
  let _ := w.types
  rw [m.satisfies_iff]
  cases m with
  | collect u _ _ h _ l =>
    let a := u.program
    change lists M l.val = Collect.standard at law
    change f = collect δ a h (lists M l.val) f ↔ f = a.run δ h
    rw [law]
    refine (cases_iff (h.out Fin.elim0 δ Collect.Variant.root) f
      (fun c xs => (a.clauses c).eval δ xs Collect.standard f)).trans ?_
    exact ⟨a.unique δ h f, fun e => e.symm ▸ a.equations δ h⟩
  | predicate u _ _ h _ l prior =>
    let a := u.program
    let g := earlier M δ prior
    change tests M l.val = Predicate.standard at law
    change f = predicate δ a h (tests M l.val) g f ↔ f = a.run δ h g
    rw [law]
    refine (cases_iff (h.out Fin.elim0 δ a.subject.root) f
      (fun c xs => (a.clauses c).eval δ xs Predicate.standard g f)).trans ?_
    exact ⟨a.unique δ h g f, fun e => e.symm ▸ a.equations δ h g⟩
  | traversal u _ _ _ h _ l =>
    let a := u.tree
    let all := M _ l.val.sym (fun _ => a.edge.denote δ)
    have ok : ∀ p xs, all p xs = List.all xs p := law _
    exact (traverse δ a h all f).trans ⟨a.unique h δ all ok f, fun e => e.symm ▸ a.equations h δ all ok⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Single.Proofs
