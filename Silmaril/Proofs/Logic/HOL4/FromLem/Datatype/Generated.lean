module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Defs
public import Silmaril.Logic.HOL4.TypeDefinition.Old.Thms

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Generated

open Silmaril.Logic Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Datatype

open Silmaril.Logic.HOL4.FromLem.Datatype.Generated (localCtor)

theorem localCtor_spec {thy us r} (h : localCtor thy us r) :
    r.target.thy = thy ∧
      ((r.origin = .generated ∧ Mapping.Requested thy us r.source none) ∨
      (r.origin = .renamed ∧ Mapping.Requested thy us r.source (some r))) := by
  obtain ⟨thyEq, ok⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨eq_of_beq thyEq, ?_⟩
  split at ok
  · exact .inl ⟨eq_of_beq ok, by assumption⟩
  · obtain ⟨mode, same⟩ := Bool.and_eq_true_iff.mp ok
    cases eq_of_beq same
    exact .inr ⟨eq_of_beq mode, by assumption⟩
  · cases ok

variable {O : TypeOps} {B : Library O} {S U : Signature O} {T : Lem.Core.TypeModel}

/-- Overwrite just the parent keys with their original meanings. -/
theorem expand {F} (L : Link B F U) (inc : S ≤ U)
    (free : ∀ s c, S.lookup (L.key s c) = none) (inj : Function.Injective L.name)
    (M : Model S) (std : Standard B M.families) (D : @Lem.Core.Model T F) :
    ∃ X : Model U, X.reduct inc = M ∧ Agrees L D X := by
  obtain ⟨⟨fam, v⟩, e, a⟩ := realize std inj D
  change fam = M.families at e
  subst fam
  let X : Model U := ⟨M.families, fun q s h =>
    if old : S.lookup q = some s then M.value q s old else v q s h⟩
  refine ⟨X, ?_, ?_⟩
  · unfold X Model.reduct
    congr 1
    funext q s h
    exact dite_eq_left h
  · intro s c σ
    simpa only [X, free, reduceCtorEq, dite_false] using a s c σ

/-- Replace one reserved operator, keeping all models of the old language. -/
theorem changeSlot {I : Lem.Core.TypeModel} (x : Nominal) (sep : B.Separated)
    (same : ∀ y : Nominal, y ≠ x → I.interpret y.1 y.2 = T.interpret y.1 y.2)
    (M : Model S) (std : @Standard O T B M.families) :
    ∃ N : Model S, M.AgreeOutside (B.name x) N ∧ @Standard O I B N.families := by
  let op := Lem.Core.ToHOL.curry x.1.arity (I.interpret x.1 x.2)
  let J := M.families.install (B.name x) (B.arity x) op
  have outside : M.families.AgreeOutside (B.name x) J := M.families.install_agrees _ _ _
  refine ⟨M.reassign J outside, M.reassign_agrees J outside, ?_⟩
  rcases std with ⟨num, list, prod, named⟩
  change @Standard O I B J
  refine ⟨(outside _ _ _ _ (sep.num x)).symm.trans num,
    (outside _ _ _ _ (sep.list x)).symm.trans list,
    (outside _ _ _ _ (sep.prod x)).symm.trans prod, ?_⟩
  intro y
  by_cases e : y = x
  · subst y; exact M.families.installed _ _ _ _
  · rw [← outside _ _ _ _ (fun h => e (sep.inj h.symm)), named y, same y e]

open Lem.Datatype (Header Group Sizes)
open Silmaril.Logic.HOL4.FromLem.Datatype.Generated (Introduction)

variable {H : Header} {G : Group H} {ν : Sizes H.lengths} {thy us old p}
  (g : Introduction G ν B thy us old p S)

theorem expands (M : Model S) (std : Standard B M.families) (h : G.Realizes T) :
    ∃ X : Model g.target, X.reduct g.inclusion = M ∧
      Agrees g.bindings.link (h.model.reduct (includeCtors G ν)) X := by
  refine expand g.bindings.link g.inclusion ?_ g.bindings.injective M std _
  rintro _ ⟨i, c⟩
  exact (g.permitted.2.2 _ (g.bindings i c).listed).2

theorem single (i : H.Index) (one : ∀ j, j = i) (noLengths : H.lengths = 0)
    (M : Model S) (std : @Standard O T B M.families) (sep : B.Separated) :
    ∃ X : Model g.target, M.AgreeOutside (B.name ⟨H.head i, ν⟩) (X.reduct g.inclusion) ∧
      @Standard O (g.checked.install T) B X.families ∧
      Agrees g.bindings.link
        (@Lem.Core.Model.reduct (g.checked.install T) _ _ (includeCtors G ν) (g.checked.realizes T).model) X := by
  let I := g.checked.install T
  have same : ∀ y : Nominal, y ≠ ⟨H.head i, ν⟩ → I.interpret y.1 y.2 = T.interpret y.1 y.2 := by
    rintro ⟨c, μ⟩ ne
    apply congrFun (g.checked.install_other T c ?_) μ
    intro j eq
    rw [one j] at eq
    subst c
    apply ne
    exact congrArg (Sigma.mk _) (funext fun k => (k.cast noLengths).elim0)
  obtain ⟨N, keep, h⟩ := changeSlot _ sep same M std
  obtain ⟨X, red, agrees⟩ := expands g N h (g.checked.realizes T)
  have fam : X.families = N.families := congrArg Model.families red
  exact ⟨X, red.symm ▸ keep, fam.symm ▸ h, agrees⟩

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Generated
