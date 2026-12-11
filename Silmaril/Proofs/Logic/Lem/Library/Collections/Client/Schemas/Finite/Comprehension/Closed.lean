module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Closed.Defs

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Proofs
open Core Elaboration Literals Equations Enumeration
variable {w : World} {a : Ty 0} (h : Carriers w.types) (L : LogicLib w) (k : Codec w)

theorem box_spec {d} {Γ : Ctx 0 d} (ρ : @Env 0 d w.types Fin.elim0 Γ) (test : Test w a) (xs : Terms w Γ a) :
    letI := w.types
    h.elts Fin.elim0 a ((box L k test xs).eval w.runtime Fin.elim0 ρ) =
      {x | x ∈ xs.map fun t => t.eval w.runtime Fin.elim0 ρ} := by
  let _ := w.types
  ext y
  change h.pred Fin.elim0 a _ y = true ↔ _
  unfold box
  simp only [Term.eval]
  erw [k.write_eq, Equiv.apply_symm_apply]
  cases xs
  · simp [Term.eval]
  · erw [ite_eq_right Bool.false_ne_true, Sugar.eval_setLiteral]
    exact List.mem_map.symm

theorem unions_cons {x : SetTerm w} {xs : List (SetTerm w)} {ys zs : List Nat}
    (X : Contents h x ys) (U : Unions h xs zs) : Unions h (x :: xs) (ys ++ zs) := by
  intro n
  simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left]
  erw [X, U n]; rfl

variable {L k} {Q : Full w} (z v : Closed w .bool)

theorem big_members (u : Big L k Q) (xs : List (SetTerm w)) (ys : List Nat) (U : Unions h xs ys) :
    Members h (bigApp u z (box L k (.full Q) xs)) ys := by
  let _ := w.types
  change h.elts nums Var (w.runtime _ u.sym nums (value z) (value (box L k (.full Q) xs))) = _
  erw [big_spec]
  have a := box_spec h L k (Recursion.emptyEnv Fin.elim0) (.full Q) xs
  change h.elts nums Pred _ = {s | s ∈ xs.map value} at a
  erw [a]
  ext n
  change (∃ s ∈ xs.map value, n ∈ h.elts nums Var s) ↔ n ∈ ys
  erw [← U n]
  simp only [List.mem_map, exists_exists_and_eq_and]
  rfl

abbrev naturals : TyEnv 2 := fun _ => ⟨Nat,0⟩
variable {s : SetTerm w} {xs : List Nat} (X : Contents h s xs)

include X in
theorem map_members (u : Image L k Q) (f : Closed w unary) (F : Nat → Nat) (ok : value f = F) :
    Members h (mapApp u z v f s) (xs.map F) := by
  change h.elts naturals right (w.runtime _ u.sym naturals (value z) (value v) (value f) (value s)) = _
  erw [image_spec, X, ok]
  exact Set.ext fun _ => List.mem_map.symm

private theorem mem_outputs {α : Type} (F : Nat → List α) (p : Nat × α) :
    p ∈ outputs xs F ↔ p.1 ∈ xs ∧ p.2 ∈ F p.1 := by
  simp only [outputs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩; exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩; exact ⟨p.1,hx,p.2,hy,rfl⟩

include X in
theorem cross_members (u : Cross L k Q) (t : Closed w (set a)) (ys : List (Ground w a)) (Y : Members h t ys) :
    Members h (crossApp u z v s t) (outputs xs fun _ => ys) := by
  let _ := w.types
  let θ : TyEnv 2 := fun i => (args₂ .nat a i).denote Fin.elim0
  change h.elts θ both (w.runtime _ u.sym θ (value z) (value v) (value s) (value t)) = _
  erw [cross_spec, X, Y]
  exact Set.ext fun p => (mem_outputs (fun _ => ys) p).symm

variable {f : Closed w setFn} {F : Nat → List Nat} (Y : Fibers h f F)
include X Y

theorem bind_members {u : Big L k Q} {m : Image L k Q} {arg : Term w.frag bindCtx .bool}
    (r : Bind L k Q u m arg) : Members h (bindApp r z v f s) (xs.flatMap F) := by
  change h.elts naturals right (w.runtime _ r.sym naturals (value z) (value v) (value f) (value s)) = _
  erw [flattened_spec, X]
  ext y
  change (∃ x ∈ xs, y ∈ h.elts nums Var (value f x)) ↔ y ∈ xs.flatMap F
  erw [List.mem_flatMap]
  refine exists_congr fun x => and_congr Iff.rfl ?_
  erw [Y x]; rfl

theorem sigma_members (u : Sigma L k Q) : Members h (sigmaApp u z v s f) (outputs xs F) := by
  change h.elts naturals both (w.runtime _ u.sym naturals (value z) (value v) (value s) (value f)) = _
  erw [sigma_spec, X]
  ext p
  change p.1 ∈ xs ∧ p.2 ∈ h.elts nums Var (value f p.1) ↔ p ∈ outputs xs F
  erw [Y, mem_outputs]; rfl

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Proofs
