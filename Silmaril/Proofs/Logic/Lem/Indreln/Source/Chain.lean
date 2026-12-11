module

public import Silmaril.Logic.Lem.Indreln.Source.Chain.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Chain.Proofs

open Core Generation

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel}
  (B : Block F σ) (level : Fin m → Nat) (M : Model F) (δ : TyEnv n)

variable {δ} (C : Nat → Relations T σ δ → Prop)

theorem layered {X : Relations T σ δ} (least : IsLeast {Z | ∀ k, C k Z} X)
    (locality : ∀ k Y Z, (∀ j, level j ≤ k → Y j = Z j) → C k Y → C k Z)
    (top : ∀ k Z, (∀ j, level j = k → Z j = Set.univ) → C k Z) : Layered level C X := by
  intro i xs
  refine ⟨?_, fun h => h X (fun _ _ => rfl) (least.1 _)⟩
  intro hx Y prev step
  let Z : Relations T σ δ := fun j => if level j ≤ level i then Y j else Set.univ
  have closed : ∀ k, C k Z := by
    intro k
    rcases lt_trichotomy k (level i) with lt | rfl | gt
    · exact locality k X Z (fun j h => (prev j (lt_of_le_of_lt h lt)).symm.trans
        (ite_eq_left (le_trans h lt.le)).symm) (least.1 _)
    · exact locality _ Y Z (fun _ h => (ite_eq_left h).symm) step
    · exact top k Z fun j eq => ite_eq_right (by rw [eq]; exact gt.not_ge)
  simpa [Z] using least.2 closed i hx

theorem layered_unique {X Y : Relations T σ δ}
    (x : Layered level C X) (y : Layered level C Y) : X = Y := by
  have eq : ∀ k i, level i = k → X i = Y i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      have e j (hj : level j < level i) := ih _ (hi ▸ hj) j rfl
      ext xs
      rw [x i xs, y i xs]
      exact ⟨fun h Z prev => h Z fun j hj => (prev j hj).trans (e j hj).symm,
        fun h Z prev => h Z fun j hj => (prev j hj).trans (e j hj)⟩
  exact funext fun i => eq _ i rfl

variable (δ)

theorem sequential (ord : Ordered B level) (hc : ∀ r ∈ B.rules, conjunctive r.premise = true) :
    Sequential B level M δ (B.denotes M δ) := by
  let C := fun k X => ∀ r ∈ B.rules, level r.head.rel = k → r.closed M δ X
  apply layered level C
  · exact ⟨fun _ r hr _ => B.closed_denotes M δ r hr, fun _ h => B.induction M δ fun r hr => h _ r hr rfl⟩
  · intro k Y Z same ok r hr h ρ hp
    change (r.head.fact M δ ρ).2 ∈ Z r.head.rel
    rw [← same _ h.le]
    apply ok r hr h ρ
    obtain ⟨gu, sub⟩ := (rule_iff M δ r ρ Z).mpr ⟨hc r hr, hp⟩
    refine ((rule_iff M δ r ρ Y).mp ⟨gu, fun j => ?_⟩).2
    change ((child r j).fact M δ ρ).2 ∈ Y (child r j).rel
    rw [same _ ((ord r hr _ (List.get_mem _ j)).trans h.le)]
    exact sub j
  · intro k Z above r _ h ρ _
    change (r.head.fact M δ ρ).2 ∈ Z r.head.rel
    rw [above _ h]; exact Set.mem_univ _

theorem unique {X Y : Relations T σ δ}
    (x : Sequential B level M δ X) (y : Sequential B level M δ Y) : X = Y :=
  layered_unique level (fun k Z => ∀ r ∈ B.rules, level r.head.rel = k → r.closed M δ Z) x y

private theorem unused {e x xs ban} (sp : Spine e x xs) (h : Ordinary ban e) : x ∉ ban := by
  induction sp with
  | ident _ => cases h; assumption
  | app _ ih => cases h; apply ih; assumption
  | paren _ ih => cases h; apply ih; assumption
  | block _ ih => cases h; apply ih; assumption

private theorem allowed {w ps ls m} {σ : Signature ps.length m}
    {ctx : Context w ps σ} {Γ : Ctx ps.length ls.length}
    {e p ban} (links : PremiseLinks ctx ls Γ e p) (h : Ordinary ban e) :
    ∀ a ∈ calls p, ctx.names a.rel ∉ ban := by
  induction links with
  | test _ => simp [calls]
  | call sp edge => simpa [calls, edge.1] using unused sp h
  | both _ _ _ _ l r =>
    cases h with
    | binop op =>
      cases op with
      | app left right =>
        cases left with
        | app _ arg =>
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact l arg a ha
          · exact r right a ha
  | block _ ih => cases h; apply ih; assumption
  | paren _ ih => cases h; apply ih; assumption

theorem ordered {f E w s} (c : Run f) (b : Linked E w s c.relations c.clauses) :
    Ordered b.block c.rank := by
  intro r hr
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
  have one {u v} (link : RuleLinks (context E w s c.relations b.ps b.sig) E.types u v)
      (past : Ordinary (later c.groups u.relation.val) u.premise.val) :
      ∀ a ∈ calls v.premise, c.rank a.rel ≤ c.rank v.head.rel := by
    cases link with
    | mk _ _ _ premise head =>
      intro a ha
      have no := allowed premise past a ha
      apply Nat.le_of_not_gt
      intro gt
      apply no
      apply List.mem_filter.mpr
      exact ⟨List.mem_ofFn.mpr ⟨a.rel, rfl⟩, decide_eq_true (head.1.symm ▸ gt)⟩
  exact one (b.links k) (c.backwards _ (List.get_mem _ k))

end Silmaril.Logic.Lem.Indreln.Source.Chain.Proofs
