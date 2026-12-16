module

public import Silmaril.Proofs.SSA.BasePreservation.StagedObservation.Retain
public import Silmaril.Proofs.SSA.BasePreservation.StagedObservation.Probe

/-! On a real execution the release reduces the heap size. The second
allocation plus release changes the key. Neither can use a read-only
invariant around the active observation, even via an effect donor. -/

public section
namespace SSA.BasePreservation.StagedObservation.Proofs.Retain
open Nom Ref SSA.Std BaseStructure Standard Escape SepAlg StagedObservation.Retain

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : ℕ}
  {r : RTm (model N) Γ (.arr .unit) .reg} {L : LTyR (model N) Γ (.arr .unit)}
  {P : Assn (model N) Γ} {γ : (model N).env Γ} {p f w : Heap N} {x y : N}

private theorem returns (d : Plain (.reg .tot L r P Fx.detNb)) (hp : p ∈ P.sat γ) (j : Join p f w)
    (S : Finset N) :
    ∃ B u q, (model N).M.Exits (r.den γ) w B () u ∧ Disjoint B S ∧ Join q f u ∧ q ∈ L.at γ () := by
  have ht := sound (toDer d) γ
  have hb := (ht.2 .nb trivial).1 p hp f w j
  rcases hb.2.1 with hd | ⟨_, _, _, _, hx, _⟩
  · exact ((ht.1.2 p hp f w j).1 hd).elim
  obtain ⟨B, a, u, he, _, hf⟩ := hx.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
    (S ∪ (supp f ∪ supp γ))
  obtain ⟨q, hj, hq⟩ := ht.triple.exits (L.supports_post γ) hp j he (hf.mono_right Finset.subset_union_right)
  exact ⟨B, u, q, he, hf.mono_right Finset.subset_union_left, hj, hq⟩

private theorem changes (d : Plain (.reg .tot L r P Fx.detNb)) (hp : w ∈ P.sat γ) (hn : w ∉ L.at γ ()) :
    ¬ (model N).M.RoOut (r.den γ) w := by
  obtain ⟨B, u, q, he, _, j, hq⟩ := returns d hp (join_emp w) ∅
  rw [join_func j (join_emp q)] at he
  intro hr
  rcases hr.2 with a | ⟨_, _, _, h⟩
  · exact a.2 _ ⟨B, (), q, he, rfl⟩
  have eq := Res.eq_of_mk_eq_mk_empty (h _ ⟨B, (), q, he, rfl⟩)
  exact hn ((Prod.mk.inj eq.1).2 ▸ hq)

omit [Infinite N] in
theorem pair_size (j : Join (Cell k x) (Cell k y) w) : w.dom.card = 2 := by
  rw [card j, Heap.single_dom, Heap.single_dom, Finset.card_singleton, Finset.card_singleton]

theorem disposed (γ : (model N).env Γ) (j : Join (Cell k x) (Cell k y) w) (S : Finset N) :
    ∃ B, (model N).M.Exits ((dispose Γ).den (γ, x)) w B () (Cell k y) ∧ Disjoint B S := by
  have hp : Cell k x ∈ (ptAny (Γ := Addr :: Γ) (.var .z)).sat (γ, x) := by
    rw [mem_ptAny, Std.val_var_z]; exact ⟨_, rfl⟩
  obtain ⟨B, u, _, he, hf, t, rfl⟩ := returns freeCell hp j S
  rw [join_func (join_comm t) (join_emp _)] at he
  exact ⟨B, he, hf⟩

private def numbered (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) (Γ : Ctx sig) :
    Assn (model N) (.unit :: Γ) where
  sat _ := {w | ∃ y : N, w = Cell k y}
  smul_mem := by
    rintro π _ _ ⟨y, rfl⟩
    exact ⟨π y, Heap.smul_single _ _ _⟩

private def different (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) (Γ : Ctx sig) :
    Assn (model N) (.unit :: Addr :: Γ) where
  sat δ := {w | ∃ y : N, y ≠ δ.1.2 ∧ w = Cell k y}
  smul_mem := by
    rintro π ⟨⟨γ, x⟩, a⟩ _ ⟨y, h, rfl⟩
    exact ⟨π y, fun e => h (π.toPerm.injective e), Heap.smul_single _ _ _⟩

theorem program_active (γ : (model N).env Γ) : ¬ (model N).M.RoOut ((program N k Γ).den γ) emp := by
  refine changes (program_type (X := numbered N k Γ) (fun _ y => ⟨y, rfl⟩)) rfl ?_
  rintro ⟨y, h⟩
  have t : (Cell k y).dom.card = 0 := by rw [← h]; rfl
  rw [Heap.single_dom, Finset.card_singleton] at t
  cases t

theorem second_active (γ : (model N).env Γ) : ¬ (model N).M.RoOut ((second N k Γ).den (γ, x)) (Cell k x) := by
  refine changes (second_type (U := different N k Γ) (fun _ _ y h => ⟨y, h, rfl⟩)) ?_ ?_
  · rw [mem_pt, Std.val_var_z, val_numT]
  · rintro ⟨y, hy, eq⟩
    have d := congrArg Heap.dom eq
    rw [Heap.single_dom, Heap.single_dom, Finset.singleton_inj] at d
    exact hy d.symm

theorem release_active (γ : (model N).env Γ) (j : Join (Cell k x) (Cell k y) w) :
    ¬ (model N).M.RoOut ((release N k Γ).den ((γ, x), y)) w := by
  refine changes (release_type (U := numbered N k (Addr :: Γ)) (fun _ _ a _ => ⟨a, rfl⟩)) ?_ ?_
  · change w ∈ (footprint N k Γ).sat (((γ, x), y), (model N).val (Γ := Addr :: Addr :: Γ) (.var (.s .z)) ((γ, x), y))
    rw [Std.val_var_s, Std.val_var_z]
    exact ⟨rfl, y, j⟩
  · rintro ⟨a, rfl⟩
    have h := pair_size j
    rw [Heap.single_dom, Finset.card_singleton] at h
    cases h

end SSA.BasePreservation.StagedObservation.Proofs.Retain
