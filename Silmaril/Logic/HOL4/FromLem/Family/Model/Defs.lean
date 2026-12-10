module

public import Silmaril.Logic.HOL4.FromLem.Family.Defs

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Family

open Lem

variable {n : Nat} {F : Core.Fragment} {T : Core.TypeModel} {l : Layout n}

theorem Vocabulary.realizes (V : Vocabulary n) (δ : Core.TyEnv n) :
    ∃ H : Families V.ops, @Standard _ T V.lib H ∧ params H V.parameters.args = δ := by
  obtain ⟨_, h⟩ := realize_types V.separated T
  exact V.parameters.assign h δ

/-- Choose families before interpreting any term. They depend only on
the type model and the pointed assignment. -/
noncomputable def Vocabulary.model (V : Vocabulary n) (T : Core.TypeModel) (δ : Core.TyEnv n) :=
  (V.realizes (T := T) δ).choose

theorem Vocabulary.standard (V : Vocabulary n) (δ : Core.TyEnv n) :
    @Standard _ T V.lib (V.model T δ) ∧ params (V.model T δ) V.parameters.args = δ :=
  (V.realizes (T := T) δ).choose_spec

theorem Vocabulary.val (V : Vocabulary n) (δ : Core.TyEnv n) (a : Core.Ty n) :
    Value (V.model T δ) (V.ground a) = Core.Val δ a :=
  (value_ty (V.standard δ).1 _ a).trans (congrArg (fun e => Core.Val e a) (V.standard δ).2)

theorem bound (b : Binding F l) (i : Fin l.table.slots.length) : i.val < b.refs.length := by
  simpa only [← b.types, List.length_map] using i.isLt

def source (b : Binding F l) (i : Fin l.table.slots.length) : Core.Ref F n :=
  b.refs[i.val]'(bound b i)

theorem source_type (b : Binding F l) (i : Fin l.table.slots.length) :
    (source b i).type = l.table.slots.get i := by
  have e := congrArg (fun xs : List (Core.Ty n) => xs[i.val]?) b.types
  simpa [List.getElem?_eq_getElem (bound b i), source] using e

noncomputable def meaning (b : Binding F l) (M : Core.Model F) (δ : Core.TyEnv n)
    (i : Fin l.table.slots.length) : (l.scheme i).Meaning (l.vocab.model T δ) :=
  fun (τ : Fin 0 → Ty l.vocab.ops 0) => cast (by
    change Core.Val δ (source b i).type = Value _ ((l.vocab.ground _).subst τ)
    rw [source_type, Fam.subst_ground, Vocabulary.val]) ((source b i).eval M δ)

def Layout.values (l : Layout n) (H : Families l.vocab.ops)
    (v : ∀ i, (l.scheme i).Meaning H) : Model l.sig where
  families := H
  value q s h :=
    let found := Option.map_eq_some_iff.mp h
    let i := (l.names.index q).get (by obtain ⟨j, hj, _⟩ := found; simp [hj])
    have eq : l.scheme i = s := by obtain ⟨j, hj, eq⟩ := found; simpa [i, hj] using eq
    eq ▸ v i

noncomputable def model (b : Binding F l) (M : Core.Model F) (δ : Core.TyEnv n) : Model l.sig :=
  l.values (l.vocab.model T δ) (meaning b M δ)

end Silmaril.Logic.HOL4.FromLem.Family
