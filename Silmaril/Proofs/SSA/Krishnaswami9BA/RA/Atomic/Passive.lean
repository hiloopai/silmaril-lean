module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Passive.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Passive.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

universe u

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W C : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 C]

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem ActStep.proof_passive {M : Machine 𝔸 S W} {a : S.Act} {w w' : W} {B : Finset 𝔸}
    {b : S.Ret a.kind} (h : M.ActStep a w B b w') (c : C) (hd : Disjoint B (supp c)) :
    (M.passive C).ActStep a (w, c) B b (w', c) := by
  obtain ⟨O, hstep, hmem, hsub, hdw⟩ := h
  refine ⟨besideOut c O, ?_, ⟨B, b, w', hmem, hd, rfl⟩, ?_, ?_⟩
  · rw [passive_step, hstep]
    rfl
  · refine hsub.trans ?_
    rw [supp_prod, supp_prod, supp_prod]
    exact Finset.union_subset_union_right Finset.subset_union_left
  · rw [supp_prod]
    exact Finset.disjoint_union_right.2 ⟨hdw, hd⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_besideOut_mem {A : Type u} [Nominal 𝔸 A] {c c' : C}
    {O : Set (Res 𝔸 (A × W))} {B : Finset 𝔸} {b : A} {w' : W}
    (hmem : Res.mk B (b, (w', c')) ∈ besideOut c O) :
    c' = c ∧ Res.mk B (b, w') ∈ O := by
  obtain ⟨B₀, b₀, w₀, hmem₀, hd₀, heq⟩ := hmem
  obtain ⟨π, hπ, hfix⟩ := Res.mk_eq_mk.1 heq.symm
  have hπ' : π • ((b₀, (w₀, c)) : A × W × C) = (b, (w', c')) := hπ
  have hb : π • b₀ = b := congrArg Prod.fst hπ'
  have hw : π • w₀ = w' := congrArg (fun y => y.2.1) hπ'
  have hc : π • c = c' := congrArg (fun y => y.2.2) hπ'
  have hsc : supp (𝔸 := 𝔸) c ⊆ supp ((b₀, (w₀, c)) : A × W × C) := by
    rw [supp_prod, supp_prod]
    exact Finset.subset_union_right.trans Finset.subset_union_right
  have hs₀ : supp (𝔸 := 𝔸) ((b₀, w₀) : A × W) ⊆ supp ((b₀, (w₀, c)) : A × W × C) := by
    rw [supp_prod, supp_prod, supp_prod]
    exact Finset.union_subset_union_right Finset.subset_union_left
  refine ⟨?_, ?_⟩
  · rw [← hc]
    exact smul_eq_of_fixes_supp fun x hx =>
      (hfix x (hsc hx)).1 fun hin => Finset.disjoint_left.1 hd₀ hin hx
  · have : (Res.mk B (b, w') : Res 𝔸 (A × W)) = Res.mk B₀ (b₀, w₀) :=
      (Res.mk_eq_mk.2 (show ResRel (B₀, ((b₀, w₀) : A × W)) (B, (b, w')) from
        ⟨π, Prod.ext hb hw, fun x hx => hfix x (hs₀ hx)⟩)).symm
    rw [this]
    exact hmem₀

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem ActStep.proof_of_passive {M : Machine 𝔸 S W} {a : S.Act} {w w' : W} {c c' : C}
    {B : Finset 𝔸} {b : S.Ret a.kind} (h : (M.passive C).ActStep a (w, c) B b (w', c')) :
    c' = c ∧ M.ActStep a w B b w' := by
  obtain ⟨O', hstep, hmem, hsub, hdw⟩ := h
  obtain ⟨O, hO, rfl⟩ := Option.map_eq_some_iff.1 hstep
  obtain ⟨hcc, hmem₀⟩ := proof_besideOut_mem hmem
  rw [supp_prod] at hdw
  obtain ⟨hdw1, hdw2⟩ := Finset.disjoint_union_right.1 hdw
  refine ⟨hcc, O, hO, hmem₀, fun x hx => ?_, hdw1⟩
  have := hsub hx
  rw [supp_prod, supp_prod, hcc] at this
  rw [supp_prod]
  simp only [Finset.mem_union] at this ⊢
  rcases this with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact (Finset.disjoint_left.1 hdw2 hx h1).elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 C] in
theorem proof_disjoint_map_supp {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) {B : Finset 𝔸} {x : X}
    (h : Disjoint B (supp x)) : Disjoint (B.map π.toEmbedding) (supp (π • x)) := by
  rw [← map_supp]
  exact (Finset.disjoint_map _).2 h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_besideOut_smul {A : Type u} [Nominal 𝔸 A] (π : FinPerm 𝔸)
    (c : C) (O : Set (Res 𝔸 (A × W))) :
    besideOut (π • c) ((fun x => π • x) '' O) = (fun x => π • x) '' besideOut c O := by
  ext o
  constructor
  · rintro ⟨B, b, w', ⟨o₀, ho₀, heq⟩, hd, rfl⟩
    refine ⟨Res.mk (B.map π⁻¹.toEmbedding) (π⁻¹ • b, (π⁻¹ • w', c)),
      ⟨B.map π⁻¹.toEmbedding, π⁻¹ • b, π⁻¹ • w', ?_, ?_, rfl⟩, ?_⟩
    · have : (Res.mk (B.map π⁻¹.toEmbedding) (π⁻¹ • b, π⁻¹ • w') : Res 𝔸 (A × W)) = o₀ := by
        have h1 : π⁻¹ • (Res.mk B (b, w') : Res 𝔸 (A × W)) = o₀ := by
          rw [← heq]
          exact inv_smul_smul π o₀
        rw [← h1, Res.smul_mk]
        rfl
      rw [this]
      exact ho₀
    · have := proof_disjoint_map_supp π⁻¹ hd
      rwa [inv_smul_smul] at this
    · show π • (Res.mk (B.map π⁻¹.toEmbedding) (π⁻¹ • b, (π⁻¹ • w', c)) : Res 𝔸 (A × W × C)) = _
      rw [Res.smul_mk]
      show Res.mk ((B.map π⁻¹.toEmbedding).map π.toEmbedding)
        (π • π⁻¹ • b, (π • π⁻¹ • w', π • c)) = _
      rw [smul_inv_smul, smul_inv_smul]
      congr 1
      ext x
      rw [mem_map_perm, mem_map_perm, inv_inv]
      simp
  · rintro ⟨_, ⟨B, b, w', hmem, hd, rfl⟩, rfl⟩
    refine ⟨B.map π.toEmbedding, π • b, π • w', ⟨Res.mk B (b, w'), hmem, ?_⟩,
      proof_disjoint_map_supp π hd, ?_⟩
    · show π • (Res.mk B (b, w') : Res 𝔸 (A × W)) = _
      rw [Res.smul_mk]
      rfl
    · show π • (Res.mk B (b, (w', c)) : Res 𝔸 (A × W × C)) = _
      rw [Res.smul_mk]
      rfl

theorem proof_passive_equivariant {M : Machine 𝔸 S W} (hM : M.Equivariant) :
    (M.passive C).Equivariant := by
  rintro π ⟨k, arg⟩ ⟨w, c⟩
  have e : M.step (π • (⟨k, arg⟩ : S.Act)) (π • w) =
      (M.step ⟨k, arg⟩ w).map fun O => (fun x => π • x) '' O := hM π ⟨k, arg⟩ w
  show (M.step (π • (⟨k, arg⟩ : S.Act)) (π • w)).map (besideOut (π • c)) =
    ((M.step ⟨k, arg⟩ w).map (besideOut c)).map fun O => (fun x => π • x) '' O
  rw [e, Option.map_map, Option.map_map]
  congr 1
  funext O
  exact proof_besideOut_smul π c O

theorem proof_passive_noInvent {M : Machine 𝔸 S W} (hM : M.NoInvent) : (M.passive C).NoInvent := by
  rintro a ⟨w, c⟩ O' hstep o ho
  obtain ⟨O, hO, rfl⟩ := Option.map_eq_some_iff.1 hstep
  obtain ⟨B, b, w', hmem, -, rfl⟩ := ho
  have h1 := hM a w O hO _ hmem
  intro x hx
  rw [Res.supp_mk, Finset.mem_sdiff, supp_prod, supp_prod] at hx
  rw [supp_prod, Finset.mem_union, Finset.mem_union]
  obtain ⟨hx, hxB⟩ := hx
  rw [Finset.mem_union, Finset.mem_union] at hx
  have h2 : x ∈ supp (𝔸 := 𝔸) ((b, w') : S.Ret a.kind × W) → x ∈ supp a ∨ x ∈ supp w := fun hin =>
    Finset.mem_union.1 (h1 (by rw [Res.supp_mk, Finset.mem_sdiff]; exact ⟨hin, hxB⟩))
  rw [supp_prod, Finset.mem_union] at h2
  rcases hx with hx | hx | hx
  · exact (h2 (Or.inl hx)).imp id Or.inl
  · exact (h2 (Or.inr hx)).imp id Or.inl
  · exact Or.inr (Or.inr hx)

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_passive_not_blocked {M : Machine 𝔸 S W} (hM : ∀ a w, M.step a w ≠ some ∅) (a : S.Act)
    (w : W × C) : (M.passive C).step a w ≠ some ∅ := by
  intro hb
  obtain ⟨O, hO, e⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 fun h => hM a w.1 (hO.trans (congrArg some h))
  obtain ⟨B, x, rfl, hd⟩ := Res.exists_rep_disjoint o (supp w.2)
  have hm : (Res.mk B (x.1, (x.2, w.2)) : Res 𝔸 (S.Ret a.kind × W × C)) ∈ besideOut w.2 O :=
    ⟨B, x.1, x.2, ho, hd, rfl⟩
  rw [e] at hm
  exact hm

theorem proof_passive_localAct {M : Machine 𝔸 S W} (hC : NomSepAlg.W1 𝔸 C) {a : S.Act}
    (ha : M.LocalAct a) : (M.passive C).LocalAct a where
  safe := fun {h g w} h0 hj =>
    (passive_step_ne_none M a w).2 (ha.safe ((passive_step_ne_none M a h).1 h0) hj.1)
  frame := fun {h g w O B b w'} h0 hj hstep hmem hsub hda hdw => by
    obtain ⟨hcc, O₁, hO₁, hmem₁, hsub₁, hdw₁⟩ :=
      ActStep.proof_of_passive (w := w.1) (c := w.2) (w' := w'.1) (c' := w'.2) ⟨O, hstep, hmem, hsub, hdw⟩
    obtain ⟨h₁, hj₁⟩ := ha.frame ((passive_step_ne_none M a h).1 h0) hj.1 hO₁ hmem₁ hsub₁ hda hdw₁
    refine ⟨(h₁, h.2), hj₁, ?_⟩
    show Join h.2 g.2 w'.2
    rw [hcc]
    exact hj.2
  move := fun {h g w O B b w' h' g₂ w₂} h0 hj hstep hmem hsub hda hdw hj' hj₂ hd => by
    obtain ⟨hcc, O₁, hO₁, hmem₁, hsub₁, hdw₁⟩ :=
      ActStep.proof_of_passive (w := w.1) (c := w.2) (w' := w'.1) (c' := w'.2) ⟨O, hstep, hmem, hsub, hdw⟩
    have hdg : Disjoint B (supp g₂.1) ∧ Disjoint B (supp g₂.2) := by
      have : Disjoint B (supp (𝔸 := 𝔸) ((g₂.1, g₂.2) : W × C)) := hd
      rw [supp_prod] at this
      exact Finset.disjoint_union_right.1 this
    obtain ⟨w₂₁, O₂, hj₂₁, hO₂, hmem₂⟩ := ha.move ((passive_step_ne_none M a h).1 h0) hj.1 hO₁
      hmem₁ hsub₁ hda hdw₁ hj'.1 hj₂.1 hdg.1
    have hh : h'.2 = h.2 := by
      have h1 : Join h'.2 g.2 w.2 := by
        rw [← hcc]
        exact hj'.2
      exact join_cancel h1 hj.2
    have hdw₂ : Disjoint B (supp w₂.2) := by
      rw [hC _ _ _ hj₂.2]
      refine Finset.disjoint_union_right.2 ⟨?_, hdg.2⟩
      have hdw' : Disjoint B (supp (𝔸 := 𝔸) ((w.1, w.2) : W × C)) := hdw
      rw [supp_prod, hC _ _ _ hj.2] at hdw'
      exact (Finset.disjoint_union_right.1 (Finset.disjoint_union_right.1 hdw').2).1
    refine ⟨(w₂₁, w₂.2), besideOut w₂.2 O₂, ⟨hj₂₁, ?_⟩, ?_, ⟨B, b, w₂₁, hmem₂, hdw₂, rfl⟩⟩
    · show Join h'.2 g₂.2 w₂.2
      rw [hh]
      exact hj₂.2
    · rw [passive_step, hO₂]
      rfl

end Machine

end SSA
