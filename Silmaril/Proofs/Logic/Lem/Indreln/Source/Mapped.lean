module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Chain.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Proofs

open Core

variable {w : Elaboration.World} {m : Nat} {σ : Signature 0 m}
  {c : Context w [] σ} {ls : List String} {Γ : Ctx 0 ls.length} {e : Surface.ExprNode}

private theorem mapped {α β : Type} (ys : List α) (f : α → β) (test : β → Bool) :
    (ys.map (fun y => test (f y))).all id = (ys.map f).all test := by
  rw [List.all_map, List.all_map]
  rfl

theorem each (u : Each c ls Γ e) (L : Library w c.visible) (ρ : @Env 0 _ w.types Fin.elim0 Γ)
    (test : Fact w.types σ Fin.elim0 → Bool) :
    u.run ρ L test = ((Body.each u).demands ρ).all test := by
  unfold Each.run
  simp only [L.map.property, Body.demands]
  exact (L.all.property _ _ _).trans (mapped _ (u.fact ρ) test)

theorem conjunctive (p : Body c ls Γ e) : Generation.conjunctive p.direct = true := by
  induction p with
  | ordinary _ h => exact h.positive.2
  | each => rfl
  | both _ _ _ _ a b => exact Bool.and_eq_true_iff.mpr ⟨a, b⟩
  | paren _ h | block _ h => exact h

theorem split (p : Body c ls Γ e) (L : Library w c.visible) (ρ : @Env 0 _ w.types Fin.elim0 Γ)
    (X : Relations w.types σ Fin.elim0) :
    p.holds ρ L X ↔ p.direct.holds w.runtime Fin.elim0 X ρ ∧ ∀ f ∈ p.demands ρ, f.holds X := by
  induction p with
  | ordinary p _ => simp [Body.holds, Body.direct, Body.demands]
  | each u =>
    rw [Body.holds, each, List.all_eq_true]
    simp [truth, Body.direct, Premise.holds, Term.eval]; exact fun _ => rfl
  | both _ _ _ _ a b =>
    simp only [Body.holds, Body.direct, Body.demands, Premise.holds, List.forall_mem_append, a, b]
    exact and_and_and_comm
  | paren _ h | block _ h => exact h

private theorem clause {types r} (v : Clause c types r) (L : Library w c.visible)
    (X : Relations w.types σ Fin.elim0) {u : Rule w.frag σ} (eq : u = v.direct) :
    (∀ ρ, v.body.holds ρ L X → (v.head.fact w.runtime Fin.elim0 ρ).holds X) ↔
      (∀ ρ, u.premise.holds w.runtime Fin.elim0 X ρ →
        (∀ f ∈ (show @Env 0 _ w.types Fin.elim0 u.locals.types → List (Fact w.types σ Fin.elim0) from eq.symm ▸ v.body.demands) ρ, f.holds X) →
        (u.head.fact w.runtime Fin.elim0 ρ).holds X) := by
  subst u
  exact forall_congr' fun ρ => by rw [split]; exact and_imp

variable {E : Environment} {s : Elaboration.Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (g : Group E w s rs rules)

theorem closed_iff (X : Relations w.types g.sig Fin.elim0) :
    g.Closed X ↔ Generation.Mapped.Closed w.runtime g.demands X := by
  have atSlot := fun k => clause (g.clauses (g.index k)) g.lib X (g.clause_eq k)
  constructor
  · exact fun h k => (atSlot k).mp (h _)
  · intro h k
    let i : Generation.Slot g.block := k.cast List.length_ofFn.symm
    have eq : g.index i = k := rfl
    rw [← eq]
    exact (atSlot i).mpr (h i)

private theorem ordinary {X Y : Relations w.types σ Fin.elim0}
    (p : Premise w.frag σ Γ) (ρ : @Env 0 _ w.types Fin.elim0 Γ)
    (hc : Generation.conjunctive p = true)
    (he : ∀ i ∈ (Generation.calls p).map (·.rel), X i = Y i) :
    p.holds w.runtime Fin.elim0 X ρ ↔ p.holds w.runtime Fin.elim0 Y ρ := by
  induction p with
  | test => rfl
  | call a =>
    change (a.fact w.runtime _ ρ).2 ∈ X a.rel ↔ (a.fact w.runtime _ ρ).2 ∈ Y a.rel
    rw [he _ (by simp [Generation.calls])]
  | both _ _ a b =>
    simp only [Generation.conjunctive, Bool.and_eq_true] at hc
    simp only [Generation.calls, List.map_append, List.forall_mem_append] at he
    exact and_congr (a hc.1 he.1) (b hc.2 he.2)
  | either => contradiction

private theorem agree (p : Body c ls Γ e) (L : Library w c.visible) (ρ : @Env 0 _ w.types Fin.elim0 Γ)
    {X Y : Relations w.types σ Fin.elim0} (he : ∀ i ∈ p.uses, X i = Y i) :
    p.holds ρ L X ↔ p.holds ρ L Y := by
  induction p with
  | ordinary p h => exact ordinary p ρ h.positive.2 he
  | each u =>
    have eq := he u.rel (by simp [Body.uses])
    have applyEq : ∀ y, truth X (u.fact ρ y) = truth Y (u.fact ρ y) := by
      intro y
      classical
      exact congrArg (fun S : Set (Args w.types σ Fin.elim0 u.rel) => decide ((u.fact ρ y).2 ∈ S)) eq
    simp only [Body.holds, Each.run, applyEq]
  | both _ _ _ _ a b =>
    simp only [Body.uses, List.forall_mem_append] at he
    exact and_congr (a he.1) (b he.2)
  | paren _ h | block _ h => exact h he

theorem sequential_iff (level : Fin rs.length → Nat) (ord : g.Ordered level)
    {X : Relations w.types g.sig Fin.elim0} (leastX : IsLeast {Z | g.Closed Z} X)
    (Y : Relations w.types g.sig Fin.elim0) : g.Sequential level Y ↔ Y = X := by
  let C := fun i Z => ∀ k, level (g.clauses k).head.rel = i → ∀ ρ,
    (g.clauses k).body.holds ρ g.lib Z → ((g.clauses k).head.fact w.runtime Fin.elim0 ρ).holds Z
  have h : Chain.Layered level C X := by
    apply Chain.layered
    · exact ⟨fun _ k _ => leastX.1 k, fun _ a => leastX.2 fun k => a _ k rfl⟩
    · intro i A B same prev k eq ρ hp
      change ((g.clauses k).head.fact w.runtime _ ρ).2 ∈ B (g.clauses k).head.rel
      rw [← same _ eq.le]
      exact prev k eq ρ ((agree _ g.lib ρ (fun j m => same j ((ord k j m).trans eq.le))).mpr hp)
    · intro i Z above k eq ρ _
      change ((g.clauses k).head.fact w.runtime _ ρ).2 ∈ Z (g.clauses k).head.rel
      rw [above _ eq]; exact Set.mem_univ _
  exact ⟨fun q => Chain.layered_unique level C q h, fun eq => eq.symm ▸ h⟩

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Proofs
