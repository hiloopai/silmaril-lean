module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Syntax
import Silmaril.Logic.Lem.Numeric.Vector.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church.Proofs

open Core (TypeModel TyEnv Term Ctx Fragment Hom)
open Indreln.Binders (Ren rename under)
variable {n d k : Nat} {a b : Core.Ty n} {F G : Fragment} {Γ : Ctx n d}

private theorem plain_selector (ha : Plain a) (w : Nat) : Plain (selector a w) := by
  induction w with
  | zero => exact ha
  | succ w ih => exact ⟨ha, ih⟩

private theorem plain_code (ha : Plain a) (w : Nat) : Plain (code a w) := ⟨plain_selector ha w, ha⟩

theorem translate_plain (a : Core.Ty n) : Plain (translate a) := by
  induction a with
  | param | bool | nat => trivial
  | list _ ih => exact ih
  | prod _ _ h j | arr _ _ h j => exact ⟨h, j⟩
  | named c ws ts ih =>
    by_cases h : vectorHead = c
    · subst c; exact plain_code (ih 0) (ws 0)
    by_cases b : bitHead = c
    · subst c; trivial
    simp only [translate, named, dite_eq_right h, ite_eq_right b, Plain]
    exact ⟨h, b, ih⟩

private theorem plain_carrier (T : TypeModel) (δ : TyEnv n) (a : Core.Ty n) (ha : Plain a) :
    @Core.Ty.denote _ (types T) δ a = @Core.Ty.denote _ T δ (translate a) := by
  induction a with
  | param | bool | nat => rfl
  | list _ ih => exact congrArg _ (ih ha)
  | prod _ _ h j | arr _ _ h j => exact congrArg₂ _ (h ha.1) (j ha.2)
  | named c ws ts ih =>
    obtain ⟨hv, hb, hs⟩ := ha
    simp only [translate, named, dite_eq_right hv, ite_eq_right hb, Core.Ty.denote, types_other T c hv hb]
    exact congrArg _ (funext fun i => ih i (hs i))

theorem readable (T : TypeModel) (δ : TyEnv n) (a : Core.Ty n) (ha : Stable a) :
    (relation T T δ a).readable := by
  induction a with
  | param | bool | nat => trivial
  | list _ ih => exact ih ha
  | prod _ _ h j | arr _ _ h j => exact ⟨h ha.1, j ha.2⟩
  | named c ws ts ih =>
    by_cases h : vectorHead = c
    · subst c; exact ih 0 (ha 0)
    by_cases b : bitHead = c
    · subst c; trivial
    simp only [Stable, ite_eq_right h] at ha
    simp only [relation, namedRelation, dite_eq_right h, dite_eq_right b, Relation.foreign]
    exact congrArg HOL.Pointed.carrier (plain_carrier T δ (.named c ws ts) ⟨h, b, ha⟩)

private theorem cast_free (t : Term F Γ a) (eq : a = b) (h : SlotFree t) :
    SlotFree (eq ▸ t : Term F Γ b) := by cases eq; exact h

private theorem rename_free {Δ : Ctx n k} (t : Term F Γ a) (r : Ren Γ Δ) (h : SlotFree t) :
    SlotFree (rename r t) := by
  induction t generalizing k with
  | var i => exact cast_free _ (r i).2 trivial
  | bool | global => exact h
  | lam _ ih => exact ⟨h.1, ih _ h.2⟩
  | app _ _ u v => exact ⟨u _ h.1, v _ h.2⟩

theorem map_free (t : Term F Γ a) (g : Hom F G) (h : SlotFree t) : SlotFree (t.map g) := by
  induction t with
  | var | bool | global => exact h
  | lam _ ih => exact ⟨h.1, ih h.2⟩
  | app _ _ u v => exact ⟨u h.1, v h.2⟩

theorem onTerm_free {Δ : Ctx n d} (h : Aligned Γ Δ) (t : Term F Γ a)
    (code : Inline.On G (Lem.ToHOL.refs t)) (clean : ∀ r hr, SlotFree (code r hr)) :
    SlotFree (Inline.onTerm h t code) := by
  induction t with
  | var i => exact cast_free _ (h i) trivial
  | global r => exact rename_free _ _ (clean r _)
  | bool => trivial
  | lam _ ih => exact ⟨translate_plain _, ih _ code clean⟩
  | app _ _ u v =>
    exact ⟨u h _ (fun r hr => clean r (List.mem_append_left _ hr)),
      v h _ (fun r hr => clean r (List.mem_append_right _ hr))⟩

private theorem abstract_free (ts : Ctx n k) (t : Term F (under Γ ts) a)
    (hs : ∀ i, Plain (ts i)) (ht : SlotFree t) : SlotFree (Classes.abstractArgs ts t) := by
  induction k generalizing d with
  | zero => exact ht
  | succ k ih => exact ⟨hs 0, ih _ t (fun i => hs i.succ) ht⟩

private theorem apps_free {ts : Ctx n k} (f : Term F Γ (Core.Ty.arrows ts a))
    (xs : ∀ i, Term F Γ (ts i)) (hf : SlotFree f) (hx : ∀ i, SlotFree (xs i)) :
    SlotFree (f.apps xs) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih (.app f (xs 0)) _ ⟨hf, hx 0⟩ (fun i => hx i.succ)

private theorem project_free (ha : Plain a) (i : Fin k) : SlotFree (project (Γ := Γ) a k i) :=
  abstract_free _ _ (fun _ => ha) (cast_free _ _ trivial)

theorem vectors_clean : vectors.Clean := by
  rintro n ⟨s, c, ts⟩
  cases c with
  | bitLit => trivial
  | empty => exact ⟨translate_plain _, trivial⟩
  | cons w =>
    have h := translate_plain (ts 0)
    exact ⟨h, plain_code h w, plain_selector h (w+1), trivial, trivial, trivial⟩
  | get w i => exact ⟨plain_code (translate_plain _) w, trivial, project_free (translate_plain _) i⟩
  | sub w lo k fits =>
    have h := translate_plain (ts 0)
    refine ⟨plain_code h w, plain_selector h k, apps_free _ _ trivial ?_⟩
    exact fun i => rename_free _ _ ⟨trivial, project_free h (Pattern.sliceIndex lo k fits i)⟩

theorem data_clean : data.Clean := by
  rintro n ⟨s, c, ts⟩
  cases c <;> constructor
  all_goals first
    | exact fun i => i.elim0
    | exact fun _ => translate_plain _
    | exact Fin.cases (translate_plain _) (Fin.cases (translate_plain _) (fun i => i.elim0))
    | simp [Plain]

end Silmaril.Logic.Lem.Numeric.Vector.Church.Proofs
