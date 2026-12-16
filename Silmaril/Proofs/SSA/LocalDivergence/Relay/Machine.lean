module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Nominal.Thms

/-! Relay machine proofs in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for the source revision and attribution. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs

open Nom SepAlg
variable {w w' : World} {B : Finset ℤ}

theorem pick_infinite (w : World) : (pickChoices w).Infinite := by
  obtain ⟨x, hx⟩ := (supp (𝔸 := ℤ) w).exists_notMem
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => Res.mk {x} ((x, k), w))
    ?_ (fun k => ⟨x, k, hx, rfl⟩)
  intro k k' h
  obtain ⟨π, hp, _⟩ := Res.mk_eq_mk.mp h
  exact congrArg (fun p => p.1.2) hp

theorem actStep_pick {b : ℤ × ℕ} :
    engine.ActStep ⟨.pick, ()⟩ w B b w' ↔ B = {b.1} ∧ b.1 ∉ supp w ∧ w' = w := by
  rcases b with ⟨y, n⟩
  constructor
  · rintro ⟨O, he, ho, hs, hd⟩
    change some (pickChoices w) = some O at he
    rw [← Option.some.inj he] at ho
    obtain ⟨x, k, hx, h⟩ := ho
    -- Compare representatives with a permutation fixing all the old names.
    obtain ⟨π, hp, hfix, _, hb⟩ := Res.exists_perm_of_mk_eq h.symm (supp w)
      (Finset.disjoint_singleton_left.mpr hx) hd
    have hw : w' = w := (congrArg Prod.snd hp).symm.trans (smul_eq_of_fixes_supp hfix)
    have hy : π x = y := congrArg (fun p => p.1.1) hp
    have hmem : y ∈ B := by
      rw [← hy]
      exact (hb x (by rw [supp_prod, supp_pick]; simp)).mp (Finset.mem_singleton_self _)
    refine ⟨Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hmem),
      Finset.disjoint_left.mp hd hmem, hw⟩
    intro z hz
    change B ⊆ supp ((y, n), w') at hs
    rw [hw, supp_prod, supp_pick] at hs
    exact (Finset.mem_union.mp (hs hz)).resolve_right (Finset.disjoint_left.mp hd hz)
  · rintro ⟨rfl, hy, rfl⟩
    refine ⟨_, rfl, ⟨y, n, hy, rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hy⟩
    change {y} ⊆ supp ((y, n), w')
    rw [supp_prod, supp_pick]
    exact Finset.subset_union_left

private theorem singleton_step {a : sig.Act} {b d : sig.Ret a.kind} {v : World}
    (hs : engine.step a w = some {Res.mk ∅ (d, v)}) :
    engine.ActStep a w B b w' ↔ B = ∅ ∧ b = d ∧ w' = v := by
  constructor
  · rintro ⟨O, he, ho, hB, _⟩
    rw [hs] at he
    rw [← Option.some.inj he] at ho
    obtain ⟨hp, hd⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.mp ho)
    exact ⟨disjoint_self.mp (hd.mono_right hB), congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨_, hs, rfl, Finset.empty_subset _, disjoint_bot_left⟩

theorem actStep_read {b : Msg} :
    engine.ActStep ⟨.read, ()⟩ w B b w' ↔ B = ∅ ∧ w = some (Excl.mk b) ∧ w' = w := by
  cases w with
  | none => simp [Machine.ActStep, engine]
  | some c =>
    rcases c with ⟨m⟩
    refine (singleton_step (a := ⟨.read, ()⟩) (w := some (Excl.mk m)) (d := m)
      (v := some (Excl.mk m)) rfl).trans ?_
    change (B = ∅ ∧ b = m ∧ w' = some (Excl.mk m)) ↔ _
    simp [eq_comm]

theorem actStep_write {m : Msg} :
    engine.ActStep ⟨.write, m⟩ w B () w' ↔ B = ∅ ∧ w ≠ none ∧ w' = some (Excl.mk m) := by
  cases w with
  | none => simp [Machine.ActStep, engine]
  | some c =>
    refine (singleton_step (a := ⟨.write, m⟩) (w := some c) (d := ())
      (v := some (Excl.mk m)) rfl).trans ?_
    change (B = ∅ ∧ () = () ∧ w' = some (Excl.mk m)) ↔ _
    simp

private theorem smul_mem_pickChoices (π : FinPerm ℤ) {o : Res ℤ ((ℤ × ℕ) × World)}
    (h : o ∈ pickChoices w) : π • o ∈ pickChoices (π • w) := by
  obtain ⟨x, k, hx, rfl⟩ := h
  refine ⟨π x, k, ?_, ?_⟩
  · rw [mem_supp_smul]
    simpa using hx
  · rw [Res.smul_mk, Finset.map_singleton]
    rfl

private theorem smul_pickChoices (π : FinPerm ℤ) (w : World) :
    pickChoices (π • w) = (π • ·) '' pickChoices w := by
  ext o
  constructor
  · intro ho
    refine ⟨π⁻¹ • o, ?_, smul_inv_smul π o⟩
    simpa using smul_mem_pickChoices π⁻¹ ho
  · rintro ⟨p, hp, rfl⟩
    exact smul_mem_pickChoices π hp

private theorem smul_singleton {X : Type} [Nominal ℤ X] (π : FinPerm ℤ) (p : X) :
    ({Res.mk ∅ (π • p)} : Set (Res ℤ X)) = (π • ·) '' {Res.mk ∅ p} := by
  rw [Set.image_singleton, Res.smul_mk, Finset.map_empty]

theorem equivariant : engine.Equivariant := by
  rintro π ⟨op, v⟩ w
  cases op with
  | pick => exact congrArg some (smul_pickChoices π w)
  | read =>
    cases w with
    | none => rfl
    | some c => exact congrArg some (smul_singleton π (c.val, some c))
  | write =>
    cases w with
    | none => rfl
    | some c => exact congrArg some (smul_singleton π ((), some (Excl.mk (show Msg from v))))
  | wait => exact congrArg some (Set.image_empty _).symm

theorem noInvent : engine.NoInvent := by
  rintro ⟨op, v⟩ w O h o ho
  rw [ActSig.supp_act]
  cases op with
  | pick =>
    change some (pickChoices w) = some O at h
    rw [← Option.some.inj h] at ho
    obtain ⟨x, k, _, rfl⟩ := ho
    have hs : supp (𝔸 := ℤ) (Res.mk {x} ((x, k), w)) ⊆ supp w := by
      rw [Res.supp_mk, supp_prod, supp_pick]
      intro z hz
      obtain ⟨hmem, hout⟩ := Finset.mem_sdiff.mp hz
      exact (Finset.mem_union.mp hmem).resolve_left hout
    exact hs.trans Finset.subset_union_right
  | read =>
    cases w with
    | none => cases h
    | some c =>
      rcases c with ⟨m⟩
      cases h
      obtain rfl := Set.mem_singleton_iff.mp ho
      have hs : supp (𝔸 := ℤ) (Res.mk (∅ : Finset ℤ) (m, some (Excl.mk m))) ⊆
          supp (some (Excl.mk m)) := by simp [Res.supp_mk, supp_prod]
      exact hs.trans Finset.subset_union_right
  | write =>
    cases w with
    | none => cases h
    | some c =>
      cases h
      obtain rfl := Set.mem_singleton_iff.mp ho
      change Msg at v
      have hs : supp (𝔸 := ℤ) (Res.mk (∅ : Finset ℤ) ((), some (Excl.mk v))) ⊆ supp v := by
        simp [Res.supp_mk, supp_prod]
      exact hs.trans Finset.subset_union_left
  | wait =>
    cases h
    exact ho.elim

/-- An instruction that requires ownership of the register can only have an empty frame. -/
private theorem local_of_fault {a : sig.Act} (hf : engine.step a none = none) :
    engine.LocalAct a := by
  have empty_frame {h g v : World} (hs : engine.step a h ≠ none) (hj : Join h g v) :
      g = none ∧ v = h := by
    cases h with
    | none => exact (hs hf).elim
    | some c => exact join_register.mp hj
  constructor
  · intro h g v hs hj
    rw [(empty_frame hs hj).2]
    exact hs
  · intro h g v O B b v' hs hj _ _ _ _ _
    rw [(empty_frame hs hj).1]
    exact ⟨v', join_emp v'⟩
  · intro h g v O B b v' h' g₂ v₂ hs hj he ho _ _ _ hj' hj₂ _
    obtain ⟨rfl, rfl⟩ := empty_frame hs hj
    obtain ⟨rfl, rfl⟩ := empty_frame hs hj₂
    exact ⟨v', O, hj', he, ho⟩

private theorem local_pick : engine.LocalAct ⟨.pick, ()⟩ := by
  constructor
  · intro h g v _ _
    simp [engine]
  · intro h g v O B b v' _ hj he ho hs _ hd
    obtain ⟨_, _, rfl⟩ := actStep_pick.mp ⟨O, he, ho, hs, hd⟩
    exact ⟨h, hj⟩
  · intro h g v O B b v' h' g₂ v₂ _ hj he ho hs _ hd hj' hj₂ hd₂
    obtain ⟨hB, _, hv⟩ := actStep_pick.mp ⟨O, he, ho, hs, hd⟩
    rw [hv] at hj'
    rw [join_cancel hj' hj]
    have hd' : Disjoint B (supp v₂) := by
      rw [w1 _ _ _ hj₂, Finset.disjoint_union_right]
      rw [w1 _ _ _ hj, Finset.disjoint_union_right] at hd
      exact ⟨hd.1, hd₂⟩
    rw [hB, Finset.disjoint_singleton_left] at hd'
    obtain ⟨O₂, he₂, ho₂, _⟩ := (actStep_pick (b := b)).mpr ⟨hB, hd', rfl⟩
    exact ⟨v₂, O₂, hj₂, he₂, ho₂⟩

theorem localAct (a : sig.Act) : engine.LocalAct a := by
  rcases a with ⟨op, v⟩
  cases op with
  | pick => exact local_pick
  | read => exact local_of_fault rfl
  | write => exact local_of_fault rfl
  | wait =>
    constructor
    · intro h g w _ _
      simp [engine]
    · intro h g w O B b
      exact PEmpty.elim b
    · intro h g w O B b
      exact PEmpty.elim b

end SSA.LocalDivergence.Relay.Proofs
