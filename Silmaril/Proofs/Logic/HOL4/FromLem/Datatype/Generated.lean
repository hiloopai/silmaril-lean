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

open Lem.Datatype (Header Group Sizes)
open Silmaril.Logic.HOL4.FromLem.Datatype.Generated (Introduction region slots)

variable {H : Header} {G : Group H} {ν : Sizes H.lengths} {thy us old p}
  (g : Introduction G ν B thy us old p S)

theorem expands (M : Model S) (std : Standard B M.families) (h : G.Realizes T) :
    ∃ X : Model g.target, X.reduct g.inclusion = M ∧
      Agrees g.bindings.link (h.model.reduct (includeCtors G ν)) X := by
  refine expand g.bindings.link g.inclusion ?_ g.bindings.injective M std _
  rintro _ ⟨i, c⟩
  exact (g.permitted.2.2 _ (g.bindings i c).listed).2

theorem region_eq_slots (noLengths : H.lengths = 0) :
    region H B = {q | q ∈ slots ν B} := by
  ext q
  constructor
  · rintro ⟨i, μ, rfl⟩
    have eq : μ = ν := funext fun j => (j.cast noLengths).elim0
    subst μ; exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · intro m
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp m
    exact ⟨i, ν, rfl⟩

private theorem changeSlots (g : G.Checked) (M : Model S) (std : @Standard O T B M.families) (sep : B.Separated) :
    ∃ N : Model S, M.AgreeOff (region H B) N ∧ @Standard O (g.install T) B N.families := by
  classical
  obtain ⟨F, all⟩ := realize_types sep (g.install T)
  let J : Families O := ⟨fun q k h e =>
    if q ∈ region H B then F.op q k h e else M.families.op q k h e⟩
  have outside : M.families.AgreeOff (region H B) J := fun _ _ _ _ h => (ite_eq_right h).symm
  refine ⟨M.reassignMany J outside, M.reassignMany_agrees J outside, ?_⟩
  change @Standard O (g.install T) B J
  rcases std with ⟨num, list, prod, named⟩
  rcases all with ⟨_, _, _, ops⟩
  have old {q : QName} (h : ∀ x, B.name x ≠ q) : q ∉ region H B := by
    rintro ⟨i, μ, eq⟩; exact h _ eq
  refine @FromLem.Standard.mk O (g.install T) B J ?_ ?_ ?_ ?_
  · exact (outside _ _ _ _ (old sep.num)).symm.trans num
  · exact (outside _ _ _ _ (old sep.list)).symm.trans list
  · exact (outside _ _ _ _ (old sep.prod)).symm.trans prod
  intro x
  by_cases m : B.name x ∈ region H B
  · exact (ite_eq_left m).trans (ops x)
  · rw [← outside _ _ _ _ m, named x, g.install_other T x.1]
    rcases x with ⟨c, μ⟩
    intro i eq
    change H.head i = c at eq
    subst c
    exact m ⟨i, μ, rfl⟩

theorem simultaneous (M : Model S) (std : @Standard O T B M.families) (sep : B.Separated) :
    ∃ X : Model g.target, M.AgreeOff (region H B) (X.reduct g.inclusion) ∧
      @Standard O (g.checked.install T) B X.families ∧
      Agrees g.bindings.link
        (@Lem.Core.Model.reduct (g.checked.install T) _ _ (includeCtors G ν) (g.checked.realizes T).model) X := by
  obtain ⟨N, keep, h⟩ := changeSlots g.checked M std sep
  obtain ⟨X, red, agrees⟩ := expands g N h (g.checked.realizes T)
  have fam : X.families = N.families := congrArg Model.families red
  exact ⟨X, red.symm ▸ keep, fam.symm ▸ h, agrees⟩

theorem single (i : H.Index) (one : ∀ j, j = i) (noLengths : H.lengths = 0)
    (M : Model S) (std : @Standard O T B M.families) (sep : B.Separated) :
    ∃ X : Model g.target, M.AgreeOutside (B.name ⟨H.head i, ν⟩) (X.reduct g.inclusion) ∧
      @Standard O (g.checked.install T) B X.families ∧
      Agrees g.bindings.link
        (@Lem.Core.Model.reduct (g.checked.install T) _ _ (includeCtors G ν) (g.checked.realizes T).model) X := by
  have e : region H B = {B.name ⟨H.head i, ν⟩} := by
    rw [region_eq_slots (ν := ν) noLengths]
    ext q
    simp only [slots, Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, h⟩ => (one j ▸ h).symm, fun h => ⟨i, h.symm⟩⟩
  simpa only [e, Model.agreeOff_singleton] using simultaneous g M std sep

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Generated
