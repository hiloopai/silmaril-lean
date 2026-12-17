module

public import Silmaril.SSA.PoolTraces.Thms

/-!
# Renaming one observer letter with a fixed pool

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.PoolTraces.MarkBudget

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A]

namespace Proofs

private def pattern (D I : Finset A) (π : FinPerm A) (a : I) : Option D :=
  if h : π a.val ∈ D then some ⟨π a.val, h⟩ else none

private theorem align {D I : Finset A} {π ρ : FinPerm A} (eq : pattern D I π = pattern D I ρ) :
    ∃ ν : FinPerm A, (∀ a ∈ D, ν a = a) ∧ ∀ a ∈ I, (ν * π) a = ρ a := by
  have matchOn : ∀ a ∈ I, π a ∈ D ∨ ρ a ∈ D → π a = ρ a := by
    intro a h both
    have e := congrFun eq ⟨a, h⟩
    by_cases p : π a ∈ D <;> by_cases r : ρ a ∈ D
    · simpa [pattern, p, r] using e
    · simp [pattern, p, r] at e
    · simp [pattern, p, r] at e
    · exact (both.elim p r).elim
  obtain ⟨ν, inside, outside⟩ := exists_perm_extend (I.map π.toEmbedding) (ρ * π⁻¹)
    (ρ * π⁻¹).injective.injOn
  have acts : ∀ a ∈ I, (ν * π) a = ρ a := by
    intro a h
    rw [FinPerm.mul_apply, inside (π a) (Finset.mem_map.mpr ⟨a, h, rfl⟩)]
    simp
  refine ⟨ν, ?_, acts⟩
  intro x hx
  by_cases h : x ∈ I.map π.toEmbedding
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact (acts a ha).trans (matchOn a ha (.inl hx)).symm
  · apply outside x h
    intro y hy e
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
    change (ρ * π⁻¹) (π a) = x at e
    simp only [FinPerm.mul_apply, FinPerm.inv_apply_self] at e
    exact h (Finset.mem_map.mpr ⟨a, ha, (matchOn a ha (.inr (e ▸ hx))).trans e⟩)

theorem finite_renamings (D I : Finset A) :
    ∃ R : Finset (FinPerm A), ∀ π : FinPerm A, ∃ ρ ∈ R, ∃ ν : FinPerm A,
      (∀ a ∈ D, ν a = a) ∧ ∀ a ∈ I, (ν * π) a = ρ a := by
  classical
  let keys := Set.range (pattern D I)
  have pick : ∀ x : keys, ∃ ρ, pattern D I ρ = x.val := fun x => x.property
  choose rep key using pick
  refine ⟨Finset.univ.image rep, fun π => ?_⟩
  let x : keys := ⟨pattern D I π, π, rfl⟩
  exact ⟨rep x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, align (key x).symm⟩

variable [Infinite A] {S : ActSig.{u}} {W F X : Type u} [NomSepAlg A W] [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F X}
  [MulAction (FinPerm A) E.Q] {D G : Finset A} {σ : Cfg A S W F X} {q : E.Q}

/-- On a legal node the new table is determined by the old table
and the label, independently of the decomposition of parts. -/
private def table (T : Tbl A W F) : Lbl A W F → Tbl A W F
  | .fork i Q => T.thIns i (Q, .running)
  | .stop i p => match T.th.val i with
    | none => T
    | some (Q, _) => T.thIns i (Q, .stopped p)
  | .join i _ | .detach i => T.thDel i
  | .newlock i Q p => T.lkIns i (Q, .free p)
  | .acquire i _ => match T.lk.val i with
    | none => T
    | some (Q, _) => T.lkIns i (Q, .held)
  | .release i p => match T.lk.val i with
    | none => T
    | some (Q, _) => T.lkIns i (Q, .free p)
  | .destroy i _ => T.lkDel i

private theorem table_act {T T' : Tbl A W F} {g g' l} (h : TAct sem T g l T' g') :
    T' = table T l := by
  cases h <;> simp [table, *]

private theorem table_env {T T' : Tbl A W F} {g g' l} (h : EAct sem T g l T' g') :
    T' = table T l := by
  cases h with
  | fork _ _ h _ => exact table_act h
  | stop _ _ _ _ _ h => exact table_act h
  | gone _ _ _ _ hn _ => simp [table, hn]
  | node _ h => exact table_act h

def afterMove (σ : Cfg A S W F X) : MvLbl A W F X → Cfg A S W F X
  | .quiet => σ
  | .node l => σ.withTbl (table σ.toTbl l)
  | .cont t _ _ _ => (σ.dropOut t).dropTok t

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem after_move {σ' : Cfg A S W F X} {g g' l} (h : Move sem σ g l σ' g') :
    σ' = afterMove σ l := by
  cases h with
  | quiet => rfl
  | node e _ => exact congrArg _ (table_env e)
  | cont => rfl

private abbrev Data (E : Env A W F X) := Finset A × MvLbl A W F X × Cursor E

private def rename (π : FinPerm A) (z : Data E) : Data E :=
  (z.1.map π.toEmbedding, π • z.2.1, π • z.2.2)

omit [DecidableEq A] [Infinite A] in
private theorem rename_one (z : Data E) : rename 1 z = z := by
  unfold rename
  rw [one_smul, one_smul, FinPerm.map_eq_of_fixes (fun _ _ => rfl)]

omit [DecidableEq A] [Infinite A] in
private theorem rename_mul (π ρ : FinPerm A) (z : Data E) :
    rename (π * ρ) z = rename π (rename ρ z) := by
  simp only [rename, mul_smul, Finset.map_map]
  rfl

private def template (more : Tail E) (q : Cursor E) : Option (Data E) :=
  match q.pending with
  | e :: w => some (e.learnt, e.label, ⟨e.dst, w, q.block⟩)
  | [] => more.map fun f =>
    let e := (f q.block).1.val
    (e.learnt, e.label, ⟨e.dst, (f q.block).2, q.block + 1⟩)

variable {more : Tail E} {v v' : Cursor E}

omit [DecidableEq A] [Infinite A] in
private theorem read_template {B N l b} (h : Read G more v B N l b v') :
    ∃ z π, template more v = some z ∧ rename π z = (N, l, v') := by
  induction h with
  | letter => exact ⟨_, 1, rfl, rename_one _⟩
  | block _ e _ => subst more; exact ⟨_, 1, rfl, rename_one _⟩
  | rename π _ _ ih =>
    obtain ⟨z, ρ, hz, e⟩ := ih
    exact ⟨z, π * ρ, hz, by rw [rename_mul, e]; rfl⟩

omit [DecidableEq A] [Infinite A] in
private theorem related {B N l b B' N' l' b' u}
    (h : Read G more v B N l b v') (h' : Read G more v B' N' l' b' u) :
    ∃ π : FinPerm A, rename π (N, l, v') = (N', l', u) := by
  obtain ⟨z, π, hz, e⟩ := read_template h
  obtain ⟨z', ρ, hz', e'⟩ := read_template h'
  cases Option.some.inj (hz'.symm.trans hz)
  exact ⟨ρ * π⁻¹, by rw [← e, ← rename_mul, inv_mul_cancel_right, e']⟩

theorem read_finite (hn : (along G more).Named D) (hv : Supports (↑D : Set A) v) :
    ∃ R : Finset (Finset A × MvLbl A W F X × Cursor E),
      ∀ B N l b u, Read G more v B N l b u →
        ∃ π : FinPerm A, (∀ x ∈ D, π x = x) ∧ (N.map π.toEmbedding, π • l, π • u) ∈ R := by
  classical
  by_cases h : ∃ B N l b u, Read G more v B N l b u
  swap
  · exact ⟨∅, fun B N l b u e => (h ⟨B, N, l, b, u, e⟩).elim⟩
  obtain ⟨B, N, l, b, u, edge⟩ := h
  let I := D ∪ B ∪ l.given ∪ N
  obtain ⟨hu, hl⟩ := hn.made D v B N l b u (Finset.Subset.refl _) hv edge
  have sup : Supports (↑I : Set A) (u : Cursor E) :=
    hu.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have label : Supports (↑I : Set A) l := hl.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  obtain ⟨F, reps⟩ := finite_renamings D I
  refine ⟨F.image (fun ρ => rename ρ (N, l, u)), fun B' N' l' b' u' move => ?_⟩
  obtain ⟨π, e⟩ := related edge move
  obtain ⟨ρ, hr, ν, fixed, agree⟩ := reps π
  refine ⟨ν, fixed, Finset.mem_image.mpr ⟨ρ, hr, ?_⟩⟩
  change rename ρ (N, l, u) = rename ν (N', l', u')
  rw [← e, ← rename_mul]
  have nm : N.map (ν * π).toEmbedding = N.map ρ.toEmbedding := by
    simp only [Finset.map_eq_image]
    apply Finset.image_congr
    intro a ha
    exact agree a (Finset.mem_union_right _ ha)
  exact (Prod.ext nm (Prod.ext (label.smul_eq_of_eqOn agree) (sup.smul_eq_of_eqOn agree))).symm

end Proofs

end SSA.Pool.PoolTraces.MarkBudget
