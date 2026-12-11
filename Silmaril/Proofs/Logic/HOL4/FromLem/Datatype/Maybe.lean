module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Case

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Maybe

open Silmaril.Logic Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Datatype Silmaril.Logic.HOL4.FromLem.Datatype.Maybe
open Lem

variable {O : TypeOps} {B : Library O} {fresh : O head = none}
  (M : Model (ctors B fresh)) (A : Ty (pin B fresh).ops 0)

variable {T : Core.TypeModel} (h : group.Realizes T) (δ : Core.TyEnv 1)

private abbrev nu : Fin 0 → Nat := Fin.elim0
private abbrev Src := Core.Val δ (decl.self Core.Ty.param)
private def sn : @Src T δ := h.model (ctorScheme group nu root no) (.op nu root no .ctor) δ
private def sj : (δ 0).carrier → @Src T δ := h.model (ctorScheme group nu root yes) (.op nu root yes .ctor) δ

private theorem sj_inj : Function.Injective (sj h δ) := by
  intro x y e
  have hxy := h.make_injective nu δ root yes e
  exact congrFun hxy 0

private theorem sj_ne (x) : sj h δ x ≠ sn h δ := by
  exact h.make_disjoint nu δ root yes _ no (by decide) _

private theorem both {α β γ η : Type} (eq : α = γ) {a : β} {b : η}
    {f : α → β} {g : γ → η} (no : HEq a b) (yes : HEq f g)
    (inj : Function.Injective g) (dis : ∀ x, g x ≠ b) :
    Function.Injective f ∧ ∀ x, f x ≠ a := by
  cases eq; cases no; cases yes; exact ⟨inj, dis⟩

theorem distinct (std : Standard (pin B fresh).library M.families)
    (agree : Implements (bindings B fresh) h M (fun _ => A)) : Distinct M A := by
  let δ := params M.families (fun _ : Fin 1 => A)
  have hn : HEq (absent M A) (sn h δ) := agree root no
  have hj : HEq (present M A) (sj h δ) := agree root yes
  exact both (value_ty std (fun _ => A) (.param (0 : Fin 1))) hn hj (sj_inj h δ) (sj_ne h δ)

private theorem absent_eq (ok : Distinct M A) {R : Type} (d : R) (f : Value M.families A → R) :
    eliminate (present M A) (absent M A) d f = d :=
  dite_eq_right (fun ⟨x,e⟩ => ok.2 x e)

private theorem present_eq (ok : Distinct M A) {R : Type} (d : R) (f : Value M.families A → R) x :
    eliminate (present M A) (present M A x) d f = f x := by
  have e : ∃ z, present M A z = present M A x := ⟨x, rfl⟩
  unfold eliminate; rw [dite_eq_left e, ok.1 e.choose_spec]

variable (C : Ty (pin B fresh).ops 0)

theorem model_none (ok : Distinct M A) : (absentLaw B fresh A C).closed (install M) = true := by
  apply (Term.denote_all_iff _ _ _).2; intro d
  apply (Term.denote_all_iff _ _ _).2; intro f
  exact (Term.denote_eq_iff _ _ _ _).2 (absent_eq M A ok d f)

theorem model_some (ok : Distinct M A) : (presentLaw B fresh A C).closed (install M) = true := by
  apply (Term.denote_all_iff _ _ _).2; intro d
  apply (Term.denote_all_iff _ _ _).2; intro f
  apply (Term.denote_all_iff _ _ _).2; intro x
  exact (Term.denote_eq_iff _ _ _ _).2 (present_eq M A ok d f x)

private theorem source_arms (R : Type) (d : R) (f : (δ 0).carrier → R) :
    (pattern h δ R d f (sn h δ) = d) ∧
    (∀ x, pattern h δ R d f (sj h δ x) = f x) := by
  constructor
  · change pattern h δ R d f (h.make nu δ root no _) = d
    unfold pattern; erw [h.test_make nu δ root no _ yes]; rfl
  · intro x
    change pattern h δ R d f (h.make nu δ root yes _) = f x
    unfold pattern; erw [h.test_make nu δ root yes _ yes, h.select_make nu δ root yes _]; rfl

private theorem cover (x : @Src T δ) : x = sn h δ ∨ ∃ y, x = sj h δ y := by
  obtain ⟨⟨_ | _ | k, hk⟩, xs, eq⟩ := h.exhaustive nu δ root x
  · exact Or.inl (eq.trans (h.ctor_eq nu root no δ xs).symm)
  · exact Or.inr ⟨xs (0 : Fin 1), eq.trans (h.ctor_eq nu root yes δ xs).symm⟩
  · change k + 2 < 2 at hk; omega

private theorem equal_cases {α β γ η R : Type} (eq : α = γ) {a : β} {b : η}
    {j : α → β} {k : γ → η} (hn : HEq a b) (hj : HEq j k)
    (covers : ∀ x, x = b ∨ ∃ y, x = k y)
    {p : R → (α → R) → β → R} {q : R → (γ → R) → η → R}
    (left : ∀ d f, p d f a = d ∧ ∀ y, p d f (j y) = f y)
    (right : ∀ d f, q d f b = d ∧ ∀ y, q d f (k y) = f y) : HEq p q := by
  cases eq; cases hn; cases hj
  apply heq_of_eq
  funext d f x
  rcases covers x with rfl | ⟨y, rfl⟩
  · exact (left d f).1.trans (right d f).1.symm
  · exact ((left d f).2 y).trans ((right d f).2 y).symm

theorem case_agrees (X : Model (sig B fresh)) (std : Standard (pin B fresh).library X.families)
    (agree : Implements (bindings B fresh) h (X.reduct (inclusion B fresh)) (fun _ => A))
    (hn : (absentLaw B fresh A C).closed X = true)
    (hj : (presentLaw B fresh A C).closed X = true) :
    HEq ((maybeT B fresh A C).closed X)
      (pattern h (params X.families (fun _ => A)) (Value X.families C)) := by
  let δ := params X.families (fun _ : Fin 1 => A)
  have n : HEq ((noneT B fresh A).closed X) (sn h δ) := agree root no
  have j : HEq ((someT B fresh A).closed X) (sj h δ) := agree root yes
  apply equal_cases (value_ty std (fun _ => A) (.param (0 : Fin 1))) n j (cover h δ) _ (source_arms h δ _)
  intro d f
  have e := (Term.denote_all_iff _ _ _).1 ((Term.denote_all_iff _ _ _).1 hn d) f
  have g := (Term.denote_all_iff _ _ _).1 ((Term.denote_all_iff _ _ _).1 hj d) f
  exact ⟨(Term.denote_eq_iff _ _ _ _).1 e,
    fun y => (Term.denote_eq_iff _ _ _ _).1 ((Term.denote_all_iff _ _ _).1 g y)⟩

variable (B fresh)

theorem missing_entails : (room (sig B fresh)).Entails {absentLaw B fresh .bool .bool} (missing B fresh) := by
  rintro ⟨X⟩ hx
  have h := (Term.denote_all_iff _ _ _).1 (hx _ rfl) false
  exact (Term.denote_all_iff _ _ _).1 h id

theorem observed_entails : (room (sig B fresh)).Entails {presentLaw B fresh .bool .bool} (observed B fresh) := by
  rintro ⟨X⟩ hx
  have h := (Term.denote_all_iff _ _ _).1 (hx _ rfl) false
  have k := (Term.denote_all_iff _ _ _).1 h id
  exact (Term.denote_all_iff _ _ _).2 fun b => (Term.denote_all_iff _ _ _).1 k b

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Maybe
