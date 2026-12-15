module

public import Silmaril.SSA.Krishnaswami.Run.BehaveIter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Op.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Tree

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_node_eq_bind (a : S.Act) (κ : S.R a → Tree S.R X) : node a κ = bind (op a) κ := by
  rw [op, bind_node]
  congr 1
  funext r
  rw [ret_bind]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_supports_op {s : Set 𝔸} {a : S.Act} (h : Supports s a) :
    Supports s (op a : Tree S.R (S.R a)) := by
  intro π hπ
  have ha := h π hπ
  rw [op, smul_node]
  obtain ⟨k, v⟩ := a
  have hv : π • v = v := by
    have h' : (⟨k, π • v⟩ : S.Act) = ⟨k, v⟩ := ha
    simpa using h'
  have key : ∀ v', v' = v → node (R := S.R) (X := S.Ret k) (ActSig.Act.mk k v')
      (fun r : S.Ret k => ret r) = node (ActSig.Act.mk k v) ret := by
    rintro _ rfl
    rfl
  have e : (fun r : S.Ret k => π • (ret (π⁻¹ • r) : Tree S.R (S.Ret k))) = fun r => ret r := by
    funext r
    rw [smul_ret, smul_inv_smul]
  show node (R := S.R) (ActSig.Act.mk k (π • v)) (fun r : S.Ret k => π • (ret (π⁻¹ • r) : Tree S.R (S.Ret k))) = _
  rw [e]
  exact key _ hv

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_smul_op (π : FinPerm 𝔸) (a : S.Act) :
    π • (op a : Tree S.R (S.R a)) = (op (π • a) : Tree S.R (S.R a)) := by
  rw [op, smul_node]
  have e : (fun r : S.Ret a.kind => π • (ret (π⁻¹ • r) : Tree S.R (S.Ret a.kind))) =
      fun r => ret r := by
    funext r
    rw [smul_ret, smul_inv_smul]
  show node (π • a) (fun r : S.Ret a.kind => π • (ret (π⁻¹ • r) : Tree S.R (S.Ret a.kind))) = _
  rw [e]
  rfl

end Tree

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

theorem proof_avoids_op_iff {a : S.Act} {B : Finset 𝔸} :
    Avoids B (Tree.op a : Tree S.R (S.R a)) ↔ Disjoint B (supp a) := by
  constructor
  · rintro ⟨s, hs, hd⟩
    exact hd.mono_right (supp_subset (Tree.supports_node_act hs))
  · intro h
    exact ⟨supp a, Tree.proof_supports_op (supp_supports a), h⟩

theorem proof_step_op_iff {a : S.Act} {w w' : W} {B : Finset 𝔸} {c' : Tree S.R (S.R a)} :
    M.Step (Tree.op a) w B c' w' ↔ ∃ O b, M.step a w = some O ∧ Res.mk B (b, w') ∈ O ∧
      B ⊆ supp (b, w') ∧ Disjoint B (supp a) ∧ Disjoint B (supp w) ∧ c' = Tree.ret b := by
  constructor
  · rintro ⟨a', κ, O, b, hc, hstep, hmem, hsub, hav, hdw, rfl⟩
    have ha : a = a' := Tree.node_act_inj hc
    subst ha
    have hκ : Tree.ret = κ := Tree.node_inj hc
    subst hκ
    exact ⟨O, b, hstep, hmem, hsub, proof_avoids_op_iff.1 hav, hdw, rfl⟩
  · rintro ⟨O, b, hstep, hmem, hsub, hda, hdw, rfl⟩
    exact ⟨a, Tree.ret, O, b, rfl, hstep, hmem, hsub, proof_avoids_op_iff.2 hda, hdw, rfl⟩

theorem proof_exits_op_iff {a : S.Act} {w w' : W} {B : Finset 𝔸} {x : S.R a} :
    M.Exits (Tree.op a) w B x w' ↔ ∃ O, M.step a w = some O ∧ Res.mk B (x, w') ∈ O ∧
      B ⊆ supp (x, w') ∧ Disjoint B (supp a) ∧ Disjoint B (supp w) := by
  constructor
  · intro h
    generalize hc : (Tree.op a : Tree S.R (S.R a)) = c at h
    cases h with
    | ret x' w => exact (Tree.ret_ne_node _ _ _ hc.symm).elim
    | step hs he =>
      subst hc
      obtain ⟨O, b, hstep, hmem, hsub, hda, hdw, rfl⟩ := proof_step_op_iff.1 hs
      obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 he
      rw [Finset.union_empty]
      exact ⟨O, hstep, hmem, hsub, hda, hdw⟩
  · rintro ⟨O, hstep, hmem, hsub, hda, hdw⟩
    have := Exits.step (proof_step_op_iff.2 ⟨O, x, hstep, hmem, hsub, hda, hdw, rfl⟩) (Exits.ret x w')
    rwa [Finset.union_empty] at this

theorem proof_exitsTo_op_iff {a : S.Act} {w : W} {o : Res 𝔸 (S.R a × W)} :
    M.ExitsTo (Tree.op a) w o ↔ ∃ O, M.step a w = some O ∧ o ∈ O := by
  constructor
  · rintro ⟨B, x, w', h, rfl⟩
    obtain ⟨O, hstep, hmem, -⟩ := proof_exits_op_iff.1 h
    exact ⟨O, hstep, hmem⟩
  · rintro ⟨O, hstep, hmem⟩
    obtain ⟨B, ⟨x, w'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (supp a ∪ supp w)
    rw [← Res.mk_inter_supp] at hmem ⊢
    refine ⟨B ∩ supp (x, w'), x, w', proof_exits_op_iff.2 ⟨O, hstep, hmem, Finset.inter_subset_right,
      ?_, ?_⟩, rfl⟩
    · exact (hd.mono_right Finset.subset_union_left).mono_left Finset.inter_subset_left
    · exact (hd.mono_right Finset.subset_union_right).mono_left Finset.inter_subset_left

theorem proof_reaches_op {a : S.Act} {w w' : W} {c' : Tree S.R (S.R a)}
    (h : M.Reaches (Tree.op a) w c' w') : (c' = Tree.op a ∧ w' = w) ∨ ∃ b, c' = Tree.ret b := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step hs hr =>
    obtain ⟨O, b, -, -, -, -, -, rfl⟩ := proof_step_op_iff.1 hs
    obtain ⟨rfl, -⟩ := M.reaches_eq_of_no_step (fun _ _ _ => M.not_step_ret) hr
    exact Or.inr ⟨b, rfl⟩

theorem proof_faults_op_iff {a : S.Act} {w : W} : M.Faults (Tree.op a) w ↔ M.step a w = none := by
  constructor
  · rintro ⟨c', w', a', κ, hr, hc, hstep⟩
    rcases proof_reaches_op hr with ⟨rfl, rfl⟩ | ⟨b, rfl⟩
    · obtain rfl : a = a' := Tree.node_act_inj hc
      exact hstep
    · exact (Tree.ret_ne_node _ _ _ hc).elim
  · intro h
    exact ⟨_, w, a, Tree.ret, Reaches.refl _ _, rfl, h⟩

theorem proof_blocked_op_iff {a : S.Act} {w : W} : M.Blocked (Tree.op a) w ↔ M.step a w = some ∅ := by
  constructor
  · rintro ⟨c', w', a', κ, hr, hc, hstep⟩
    rcases proof_reaches_op hr with ⟨rfl, rfl⟩ | ⟨b, rfl⟩
    · obtain rfl : a = a' := Tree.node_act_inj hc
      exact hstep
    · exact (Tree.ret_ne_node _ _ _ hc).elim
  · intro h
    exact ⟨_, w, a, Tree.ret, Reaches.refl _ _, rfl, h⟩

theorem proof_not_diverges_op {a : S.Act} {w : W} : ¬ M.Diverges (Tree.op a) w := by
  rintro ⟨D, h0, hD⟩
  rcases hD _ _ h0 with h | ⟨B, c', w', hs, h1⟩
  · exact Tree.bot_ne_node _ _ h.symm
  · obtain ⟨O, b, -, -, -, -, -, rfl⟩ := proof_step_op_iff.1 hs
    rcases hD _ _ h1 with h | ⟨B, c', w', hs, -⟩
    · exact Tree.bot_ne_ret _ h.symm
    · exact M.not_step_ret hs

theorem Triple.proof_op {a : S.Act} {P : Set W} {Q : Set (S.R a × W)}
    (H : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ∃ O, M.step a w = some O ∧
      ∀ o ∈ O, ∃ B₁ x₁ h' w₁, o = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧
        SepAlg.Join h' g w₁ ∧ (x₁, h') ∈ Q) : M.Triple (Tree.op a) P Q := by
  intro h hh g w hj
  obtain ⟨O, hstep, hO⟩ := H h hh g w hj
  refine ⟨fun hf => (by rw [proof_faults_op_iff.1 hf] at hstep; cases hstep), fun B x w' hex => ?_⟩
  obtain ⟨O', hstep', hmem, -⟩ := proof_exits_op_iff.1 hex
  obtain rfl : O = O' := Option.some.inj (hstep.symm.trans hstep')
  exact hO _ hmem

theorem Triple.proof_of_op {a : S.Act} {P : Set W} {Q : Set (S.R a × W)}
    (hT : M.Triple (Tree.op a) P Q) :
    ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ∃ O, M.step a w = some O ∧
      ∀ o ∈ O, ∃ B₁ x₁ h' w₁, o = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧
        SepAlg.Join h' g w₁ ∧ (x₁, h') ∈ Q := by
  intro h hh g w hj
  obtain ⟨hnf, hex⟩ := hT h hh g w hj
  cases hstep : M.step a w with
  | none => exact (hnf (proof_faults_op_iff.2 hstep)).elim
  | some O =>
    refine ⟨O, rfl, fun o ho => ?_⟩
    obtain ⟨B, x, w', hx, rfl⟩ := proof_exitsTo_op_iff.2 ⟨O, hstep, ho⟩
    exact hex B x w' hx

theorem TripleTotal.proof_op {a : S.Act} {P : Set W} {Q : Set (S.R a × W)}
    (H : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ∃ O, M.step a w = some O ∧ O ≠ ∅ ∧
      ∀ o ∈ O, ∃ B₁ x₁ h' w₁, o = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧
        SepAlg.Join h' g w₁ ∧ (x₁, h') ∈ Q) : M.TripleTotal (Tree.op a) P Q := by
  refine ⟨Triple.proof_op fun h hh g w hj => ?_, fun h hh g w hj => ⟨proof_not_diverges_op, fun hb => ?_⟩⟩
  · obtain ⟨O, h1, -, h2⟩ := H h hh g w hj
    exact ⟨O, h1, h2⟩
  · obtain ⟨O, h1, h0, -⟩ := H h hh g w hj
    rw [proof_blocked_op_iff.1 hb] at h1
    exact h0 (Option.some.inj h1).symm

theorem proof_oneOut_op {a : S.Act} {w : W} {o : Res 𝔸 (S.R a × W)} (h : M.step a w = some {o}) :
    M.OneOut (Tree.op a) w := by
  refine ⟨fun hf => (by rw [proof_faults_op_iff.1 hf] at h; cases h), Or.inr ⟨o, proof_exitsTo_op_iff.2
    ⟨_, h, rfl⟩, proof_not_diverges_op, fun o' ho' => ?_⟩⟩
  obtain ⟨O, hstep, hmem⟩ := proof_exitsTo_op_iff.1 ho'
  obtain rfl : ({o} : Set _) = O := Option.some.inj (h.symm.trans hstep)
  exact hmem

theorem proof_roOut_op {a : S.Act} {w : W} {x : S.R a} (h : M.step a w = some {Res.mk ∅ (x, w)}) :
    M.RoOut (Tree.op a) w := by
  refine ⟨fun hf => (by rw [proof_faults_op_iff.1 hf] at h; cases h), Or.inr ⟨x, proof_exitsTo_op_iff.2
    ⟨_, h, rfl⟩, proof_not_diverges_op, fun o' ho' => ?_⟩⟩
  obtain ⟨O, hstep, hmem⟩ := proof_exitsTo_op_iff.1 ho'
  obtain rfl : ({Res.mk ∅ (x, w)} : Set _) = O := Option.some.inj (h.symm.trans hstep)
  exact hmem

theorem Nb.proof_op {a : S.Act} {P : Set W} {D₀ : Finset 𝔸}
    (H : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ∃ O, M.step a w = some O ∧ O ≠ ∅ ∧
      ∀ B x w', Res.mk B (x, w') ∈ O → Disjoint B (D₀ ∪ supp h ∪ supp g) →
        ∃ h', SepAlg.Join h' g w' ∧ supp (x, h') ⊆ D₀ ∪ supp h ∪ B) :
    M.Nb D₀ (Tree.op a) P := by
  intro h hh g w hj
  obtain ⟨O, hstep, h0, hO⟩ := H h hh g w hj
  refine ⟨fun hf => (by rw [proof_faults_op_iff.1 hf] at hstep; cases hstep), Or.inr ?_,
    fun B x w' hex hd => ?_⟩
  · obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 h0
    exact ⟨o, proof_exitsTo_op_iff.2 ⟨O, hstep, ho⟩⟩
  · obtain ⟨O', hstep', hmem, -⟩ := proof_exits_op_iff.1 hex
    obtain rfl : O = O' := Option.some.inj (hstep.symm.trans hstep')
    exact hO B x w' hmem hd

end Machine

end SSA
