module

public import Silmaril.SSA.RestrictiveExits.Precise

/-! A finite correspondence from machine names to names in the backwards
precondition. It can identify names. Standard pure instructions preserve it. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Proofs.Allocation

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}

structure World (α : Type) where
  dom : Finset α
  image : α → α

namespace World

def link (w : World 𝔸) (a b : 𝔸) := a ∈ w.dom ∧ w.image a = b

instance : LE (World 𝔸) := ⟨fun w u => ∀ {a b}, w.link a b → u.link a b⟩

def initial (D : Finset 𝔸) : World 𝔸 := ⟨D, id⟩

variable {w u z : World 𝔸}

omit [Infinite 𝔸] [DecidableEq 𝔸] in
theorem refl (w : World 𝔸) : w ≤ w := fun h => h

omit [Infinite 𝔸] [DecidableEq 𝔸] in
theorem trans (h : w ≤ u) (k : u ≤ z) : w ≤ z := fun a => k (h a)

omit [Infinite 𝔸] [DecidableEq 𝔸] in
theorem initial_le {D E : Finset 𝔸} (h : D ⊆ E) : initial D ≤ initial E :=
  fun a => ⟨h a.1, a.2⟩

omit [Infinite 𝔸] in
theorem extend (w : World 𝔸) {a : 𝔸} (ha : a ∉ w.dom) (b : 𝔸) :
    ∃ u, w ≤ u ∧ u.link a b := by
  refine ⟨⟨insert a w.dom, fun x => if x = a then b else w.image x⟩, ?_, by simp [link]⟩
  rintro x y ⟨hx, he⟩
  have ne : x ≠ a := fun h => ha (h ▸ hx)
  exact ⟨Finset.mem_insert_of_mem hx, by simpa [ne] using he⟩

def value (w : World 𝔸) : Val 𝔸 → Val 𝔸 → Prop
  | .num n, .num m => n = m
  | .name a, .name b => w.link a b
  | _, _ => False

omit [Infinite 𝔸] [DecidableEq 𝔸] in
theorem value_mono (h : w ≤ u) {a b} (r : w.value a b) : u.value a b := by
  cases a <;> cases b <;> first | exact r | exact h r

omit [Infinite 𝔸] [DecidableEq 𝔸] in
theorem value_unique {a b c} (h : w.value a b) (k : w.value a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp only [value, link] at * <;> grind

def either {X Y} (R : X → X → Prop) (S : Y → Y → Prop) : X ⊕ Y → X ⊕ Y → Prop
  | .inl a, .inl b => R a b
  | .inr a, .inr b => S a b
  | _, _ => False

def ty (w : World 𝔸) : (A : sig.Ty) → (model 𝔸).ty A → (model 𝔸).ty A → Prop
  | .base .loc | .base .tid | .base .lck => w.link
  | .base .val => w.value
  | .unit | .zero => fun _ _ => True
  | .prod A B => fun a b => ty w A a.1 b.1 ∧ ty w B a.2 b.2
  | .sum A B => either (ty w A) (ty w B)

def env (w : World 𝔸) : (Γ : Ctx sig) → (model 𝔸).env Γ → (model 𝔸).env Γ → Prop
  | [] => fun _ _ => True
  | A :: Γ => fun γ δ => env w Γ γ.1 δ.1 ∧ w.ty A γ.2 δ.2

def lab (w : World 𝔸) : (l : sig.LTy) → (model 𝔸).lab l → (model 𝔸).lab l → Prop
  | .arr A => w.ty A
  | .top => fun _ _ => True
  | .prod l k => either (lab w l) (lab w k)

theorem ty_mono (h : w ≤ u) {a b} (r : w.ty A a b) : u.ty A a b := by
  induction A with
  | base t => cases t <;> first | exact h r | exact value_mono h r
  | unit | zero => exact trivial
  | prod _ _ ih ik => exact ⟨ih r.1, ik r.2⟩
  | sum _ _ ih ik => cases a <;> cases b <;> first | exact ih r | exact ik r | exact r

theorem env_mono (h : w ≤ u) {γ δ} (r : w.env Γ γ δ) : u.env Γ γ δ := by
  induction Γ with
  | nil => exact trivial
  | cons _ _ ih => exact ⟨ih r.1, ty_mono h r.2⟩

theorem value_self (v : Val 𝔸) {D : Finset 𝔸} (hs : supp v ⊆ D) : (initial D).value v v := by
  cases v with
  | num => rfl
  | name a => rw [Val.supp_name] at hs; exact ⟨hs (Finset.mem_singleton_self a), rfl⟩

theorem ty_self (A : sig.Ty) (a : (model 𝔸).ty A) : ∃ D, (initial D).ty A a a := by
  induction A with
  | base t =>
    cases t
    case val => exact ⟨_, value_self a Finset.Subset.rfl⟩
    all_goals exact ⟨{a}, Finset.mem_singleton_self _, rfl⟩
  | unit | zero => exact ⟨∅, trivial⟩
  | prod _ _ ih ik =>
    obtain ⟨D, h⟩ := ih a.1
    obtain ⟨E, k⟩ := ik a.2
    exact ⟨D ∪ E, ty_mono (initial_le Finset.subset_union_left) h,
      ty_mono (initial_le Finset.subset_union_right) k⟩
  | sum _ _ ih ik =>
    cases a with
    | inl x => exact ih x
    | inr y => exact ik y

theorem env_self (Γ : Ctx sig) (γ : (model 𝔸).env Γ) : ∃ D, (initial D).env Γ γ γ := by
  induction Γ with
  | nil => exact ⟨∅, trivial⟩
  | cons A _ ih =>
    obtain ⟨D, h⟩ := ih γ.1
    obtain ⟨E, k⟩ := ty_self A γ.2
    exact ⟨D ∪ E, env_mono (initial_le Finset.subset_union_left) h,
      ty_mono (initial_le Finset.subset_union_right) k⟩

variable {γ δ : (model 𝔸).env Γ}

theorem variable_rel (v : Var Γ A) (h : w.env Γ γ δ) :
    w.ty A ((model 𝔸).var v γ) ((model 𝔸).var v δ) := by
  induction v with
  | z => exact h.2
  | s _ ih => exact ih h.1

private theorem pure_aux {e : Eff} (v : Tm sig e Γ A) (he : e = .pure) (h : w.env Γ γ δ) :
    w.ty A ((model 𝔸).val (he ▸ v) γ) ((model 𝔸).val (he ▸ v) δ) := by
  induction v <;> cases he <;> simp only [Model.val]
  case var x => exact variable_rel x h
  case unit => exact trivial
  case pop f a ih => cases f <;> first | rfl | exact ih rfl h
  case let_ _ _ ih ik => exact ik rfl ⟨h, ih rfl h⟩
  case pair _ _ ih ik => exact ⟨ih rfl h, ik rfl h⟩
  case letpair _ _ ih ik => exact ik rfl ⟨⟨h, (ih rfl h).1⟩, (ih rfl h).2⟩
  case inl _ ih | inr _ ih => exact ih rfl h
  case case a _ _ ih il ir =>
    have hv := ih rfl h
    cases e : (model 𝔸).val a γ <;> cases f : (model 𝔸).val a δ <;>
      rw [e, f] at hv <;> first | exact il rfl ⟨h, hv⟩ | exact ir rfl ⟨h, hv⟩ | exact hv.elim
  case abort a _ => exact ((model 𝔸).val a γ).elim

theorem pure_rel (v : Tm sig .pure Γ A) (h : w.env Γ γ δ) :
    w.ty A ((model 𝔸).val v γ) ((model 𝔸).val v δ) := pure_aux v rfl h

end World
end Silmaril.SSA.RestrictiveExits.Proofs.Allocation
