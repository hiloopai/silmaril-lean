module

public import Silmaril.Logic.HOL4.TypeDefinition.Old.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4

open Silmaril.Logic Silmaril.Logic.HOL4

variable {U : Set QName} {O : TypeOps} {q : QName} {S : Signature O} {M N : Model S}
variable {H J : Families O} {A : Ty O 0} {Γ : List (Ty O 0)}

private theorem both {f g : QName → Bool}
    (h : ∀ q ∈ U, (f q && g q)) : (∀ q ∈ U, f q) ∧ (∀ q ∈ U, g q) :=
  ⟨fun q m => (Bool.and_eq_true_iff.mp (h q m)).1, fun q m => (Bool.and_eq_true_iff.mp (h q m)).2⟩

private theorem pointed_eq (h : H.AgreeOff U J) {k} (a : Fam O 0 k) (safe : ∀ q ∈ U, a.avoids q) :
    @HOL.DenoteFam _ H.toHOL _ a.lower = @HOL.DenoteFam _ J.toHOL _ a.lower := by
  induction a with
  | var i => exact i.elim0
  | bool | ind => rfl
  | op r l vis ext =>
      simp only [Fam.lower]
      erw [@HOL.DenoteFam.eq_1 _ H.toHOL, @HOL.DenoteFam.eq_1 _ J.toHOL]
      exact h r l vis ext (by intro mem; simpa [Fam.avoids] using safe _ mem)
  | arr a b ha hb =>
      have ⟨sa, sb⟩ := both safe
      simp only [Fam.lower]
      erw [@HOL.DenoteFam.eq_3 _ H.toHOL, @HOL.DenoteFam.eq_3 _ J.toHOL]
      exact congrArg₂ (fun X Y : HOL.Pointed => HOL.Pointed.mk (X.carrier → Y.carrier) (fun _ => Y.point)) (ha sa) (hb sb)
  | arg f a hf ha =>
      have ⟨sf, sa⟩ := both safe
      simp only [Fam.lower]
      erw [@HOL.DenoteFam.eq_4 _ H.toHOL, @HOL.DenoteFam.eq_4 _ J.toHOL]
      exact congr (hf sf) (ha sa)

theorem value_eq (h : H.AgreeOff U J) (A : Ty O 0) (safe : ∀ q ∈ U, A.avoids q) :
    Value H A = Value J A := by
  cases A with
  | var i => exact i.elim0
  | arr a b =>
      have ⟨sa, sb⟩ := both safe
      exact congrArg₂ (fun (X Y : Type) => X → Y) (value_eq h a sa) (value_eq h b sb)
  | bool | ind => rfl
  | op | arg => exact congrArg HOL.Pointed.carrier (pointed_eq h _ safe)

private theorem point_heq {X Y : HOL.Pointed} (e : X = Y) : HEq X.point Y.point := by cases e; rfl

private theorem default_heq (h : H.AgreeOff U J) (A : Ty O 0) (safe : ∀ q ∈ U, A.avoids q) :
    HEq (@HOL.defaultValue _ H.toHOL A.lower) (@HOL.defaultValue _ J.toHOL A.lower) := by
  cases A with
  | var i => exact i.elim0
  | arr a b =>
      have ⟨sa, sb⟩ := both safe
      simp only [Fam.lower]
      erw [@HOL.defaultValue.eq_3 _ H.toHOL, @HOL.defaultValue.eq_3 _ J.toHOL]
      have helper {X Y Z W : Type} {x : X} {y : Y} (e : Z = W) (ee : HEq x y) :
          HEq (fun _ : Z => x) (fun _ : W => y) := by cases e; cases ee; rfl
      exact helper (value_eq h a sa) (default_heq h b sb)
  | bool =>
      simp only [Fam.lower]
      erw [@HOL.defaultValue.eq_2 _ H.toHOL, @HOL.defaultValue.eq_2 _ J.toHOL]
  | ind =>
      simp only [Fam.lower]
      erw [@HOL.defaultValue.eq_1 _ H.toHOL, @HOL.defaultValue.eq_1 _ J.toHOL]
      rfl
  | op =>
      simp only [Fam.lower]
      erw [@HOL.defaultValue.eq_1 _ H.toHOL, @HOL.defaultValue.eq_1 _ J.toHOL]
      exact point_heq (h _ _ _ _ (by intro mem; simpa [Fam.avoids] using safe _ mem))
  | arg =>
      simp only [Fam.lower]
      erw [@HOL.defaultValue.eq_4 _ H.toHOL, @HOL.defaultValue.eq_4 _ J.toHOL]
      exact point_heq (pointed_eq h _ safe)

theorem avoids_type (t : Term S Γ A) (safe : t.avoids q) : A.avoids q := by
  induction t with
  | bool | eq => rfl
  | var | const => exact safe
  | app _ _ ih _ => exact (Bool.and_eq_true_iff.mp (ih (Bool.and_eq_true_iff.mp safe).1)).2
  | lam _ _ ih =>
      have ⟨sa, sb⟩ := Bool.and_eq_true_iff.mp safe
      exact Bool.and_eq_true_iff.mpr ⟨sa, ih sb⟩
  | choice _ ih => exact (Bool.and_eq_true_iff.mp (ih safe)).1

private theorem avoids_all (t : Term S Γ A) (safe : ∀ q ∈ U, t.avoids q) : ∀ q ∈ U, A.avoids q :=
  fun q h => avoids_type t (safe q h)

open Classical in
private noncomputable def pick {X : Type} (d : X) (p : X → Bool) : X :=
  if h : ∃ x, p x = true then Classical.choose h else d

private theorem pick_heq {X Y : Type} {d : X} {e : Y} {f : X → Bool} {g : Y → Bool}
    (de : HEq d e) (fg : HEq f g) : HEq (pick d f) (pick e g) := by
  cases de; cases fg; rfl

private theorem app_heq {A B C D : Type} {f : A → B} {g : C → D} {x : A} {y : C}
    (cod : B = D) (hf : HEq f g) (hx : HEq x y) : HEq (f x) (g y) := by
  cases cod; cases hx; cases hf; rfl

private theorem lam_heq {A B C D : Type} (dom : A = C) (cod : B = D)
    {f : A → B} {g : C → D} (h : ∀ x y, HEq x y → HEq (f x) (g y)) : HEq f g := by
  cases dom; cases cod; exact heq_of_eq (funext fun x => eq_of_heq (h x x (.refl _)))

private theorem eq_heq {X Y : Type} {a b : X} {c d : Y} (ac : HEq a c) (bd : HEq b d) :
    HEq (@decide (a = b) (Classical.propDecidable _)) (@decide (c = d) (Classical.propDecidable _)) := by
  cases ac; cases bd; rfl

theorem denote_old (h : M.AgreeOff U N) (t : Term S Γ A) (safe : ∀ q ∈ U, t.avoids q)
    (ρ : Env M.families Γ) (η : Env N.families Γ)
    (vars : ∀ a (i : Var Γ a), HEq ((Term.var i).denote M ρ) ((Term.var i).denote N η)) :
    HEq (t.denote M ρ) (t.denote N η) := by
  induction t with
  | bool => rfl
  | var i => exact vars _ i
  | const c hc => exact h.2 c hc safe
  | app f x hf hx =>
      have ⟨sf, sx⟩ := both safe
      have e := app_heq (value_eq h.1 _ (avoids_all (.app f x) safe)) (hf sf ρ η vars) (hx sx ρ η vars)
      exact e
  | lam a t ih =>
      have ⟨sa, st⟩ := both safe
      apply lam_heq (value_eq h.1 _ sa) (value_eq h.1 _ (avoids_all t st))
      intro x y e
      apply ih st
      intro b i
      cases i with
      | here => exact e
      | there j => exact vars _ j
  | eq x y hx hy =>
      have ⟨sx, sy⟩ := both safe
      exact eq_heq (hx sx ρ η vars) (hy sy ρ η vars)
  | choice p ih =>
      exact pick_heq (default_heq h.1 _ (avoids_all (.choice p) safe)) (ih safe ρ η vars)

end Silmaril.Proofs.Logic.HOL4
