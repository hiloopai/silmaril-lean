module

public import Silmaril.SSA.Krishnaswami.Run.Sim.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Sim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Nom.Res

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β]

theorem proof_nu_transport {C C' F : Finset 𝔸} {p : α} {π : FinPerm 𝔸}
    (hF : ∀ a ∈ F, π a = a) (hout : ∀ a ∈ supp p, a ∉ C → π a = a)
    (hiff : ∀ a ∈ supp p, (a ∈ C ↔ π a ∈ C')) (hC : Disjoint C F) (hC' : Disjoint C' F)
    (o : Res 𝔸 β) (ho : supp o ⊆ supp p ∪ F) : nu C' (π • o) = nu C o := by
  induction o using Res.ind with
  | h E y =>
    rw [smul_mk, nu_mk, nu_mk]
    symm
    rw [supp_mk] at ho
    refine mk_eq_mk.2 ⟨π, rfl, fun a ha => ?_⟩
    have hmap : π a ∈ E.map π.toEmbedding ↔ a ∈ E := by
      rw [FinPerm.mem_map, FinPerm.inv_apply_self]
    show (a ∉ C ∪ E → π a = a) ∧ (a ∈ C ∪ E ↔ π a ∈ C' ∪ E.map π.toEmbedding)
    simp only [Finset.mem_union, hmap]
    by_cases hE : a ∈ E
    · exact ⟨fun h => absurd (Or.inr hE) h, ⟨fun _ => Or.inr hE, fun _ => Or.inr hE⟩⟩
    · rcases Finset.mem_union.1 (ho (Finset.mem_sdiff.2 ⟨ha, hE⟩)) with hp | hF'
      · exact ⟨fun h => hout a hp fun hc => h (Or.inl hc),
          ⟨fun h => h.elim (fun hc => Or.inl ((hiff a hp).1 hc)) fun he => absurd he hE,
            fun h => h.elim (fun hc => Or.inl ((hiff a hp).2 hc)) fun he => absurd he hE⟩⟩
      · have e := hF a hF'
        refine ⟨fun _ => e, ⟨fun h => h.elim (fun hc => ?_) fun he => absurd he hE,
          fun h => h.elim (fun hc => ?_) fun he => absurd he hE⟩⟩
        · exact absurd hF' (Finset.disjoint_left.1 hC hc)
        · rw [e] at hc
          exact absurd hF' (Finset.disjoint_left.1 hC' hc)

theorem proof_supp_inl {γ : Type*} [Nominal 𝔸 γ] (y : α) : supp (𝔸 := 𝔸) (Sum.inl y : α ⊕ γ) = supp y := by
  apply Finset.Subset.antisymm
  · exact supp_subset fun π hπ => congrArg Sum.inl (supp_supports y π hπ)
  · exact supp_subset fun π hπ => Sum.inl.inj (supp_supports (Sum.inl y : α ⊕ γ) π hπ)

theorem proof_supp_inr {γ : Type*} [Nominal 𝔸 γ] (y : α) : supp (𝔸 := 𝔸) (Sum.inr y : γ ⊕ α) = supp y := by
  apply Finset.Subset.antisymm
  · exact supp_subset fun π hπ => congrArg Sum.inr (supp_supports y π hπ)
  · exact supp_subset fun π hπ => Sum.inr.inj (supp_supports (Sum.inr y : γ ⊕ α) π hπ)

theorem proof_mk_inl_eq {γ γ' : Type*} [Nominal 𝔸 γ] [Nominal 𝔸 γ'] {B B' : Finset 𝔸} {y y' : α}
    {w w' : β} (h : mk B ((Sum.inl y : α ⊕ γ), w) = mk B' (Sum.inl y', w')) :
    mk B ((Sum.inl y : α ⊕ γ'), w) = mk B' (Sum.inl y', w') := by
  obtain ⟨π, hπ, hc⟩ := mk_eq_mk.1 h
  have e1 : π • y = y' := Sum.inl.inj (congrArg Prod.fst hπ)
  have e2 : π • w = w' := congrArg Prod.snd hπ
  refine mk_eq_mk.2 ⟨π, by rw [← e1, ← e2]; rfl, fun a ha => hc a ?_⟩
  rw [supp_prod, proof_supp_inl] at ha ⊢
  exact ha

end Nom.Res

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem proof_exists_exit (hI : M.NoInvent) {c : Tree S.R X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) {w : W} (hnf : ¬ M.Faults c w) (hnb : ¬ M.Blocked c w)
    (hnd : ¬ M.Diverges c w) : ∃ B x w', M.Exits c w B x w' := by
  by_contra hne
  refine hnd ⟨fun e v => (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) e) ∧ ¬ M.Faults e v ∧
    ¬ M.Blocked e v ∧ ¬ ∃ B x w', M.Exits e v B x w', ⟨⟨s, hs⟩, hnf, hnb, hne⟩, ?_⟩
  rintro e v ⟨⟨s, hs⟩, hnf, hnb, hne⟩
  rcases Tree.cases e with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact Or.inl rfl
  · exact (hne ⟨∅, x, v, Exits.ret x v⟩).elim
  · right
    cases hstep : M.step a v with
    | none => exact (hnf ⟨_, v, a, κ, Reaches.refl _ _, rfl, hstep⟩).elim
    | some O =>
      rcases Set.eq_empty_or_nonempty O with rfl | ⟨o, ho⟩
      · exact (hnb ⟨_, v, a, κ, Reaches.refl _ _, rfl, hstep⟩).elim
      · obtain ⟨B₀, ⟨b, w'⟩, rfl, hB₀⟩ := Res.exists_rep_disjoint o (s ∪ supp v)
        have hs' : M.Step (Tree.node a κ) v (B₀ ∩ supp (b, w')) (κ b) w' :=
          ⟨a, κ, O, b, rfl, hstep, by rw [Res.mk_inter_supp]; exact ho,
            Finset.inter_subset_right,
            ⟨s, hs, (hB₀.mono_left Finset.inter_subset_left).mono_right Finset.subset_union_left⟩,
            (hB₀.mono_left Finset.inter_subset_left).mono_right Finset.subset_union_right, rfl⟩
        exact ⟨_, _, _, hs', ⟨_, (hs'.supports hI hs).1⟩, fun hf => hnf (Halts.step hs' hf),
          fun hb => hnb (Halts.step hs' hb),
          fun ⟨B, x, w'', hex⟩ => hne ⟨_, x, w'', Exits.step hs' hex⟩⟩

section Sim

variable {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {Q : Set (Y × W)} {I : Set (X × W)} {J : Set (Z × W)} {D : Finset 𝔸} {g : W}

-- Rebind unused section hypotheses explicitly to retain the upstream signatures.
omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem SimGood.proof_smul [∀ k, Nominal 𝔸 (S.Arg k)] {sI : Finset 𝔸}
    (hI : Supports (↑sI : Set 𝔸) I) {π : FinPerm 𝔸} (hπ : ∀ a ∈ sI, π a = a) (hg : π • g = g)
    {x : X} {w : W} (h : M.SimGood I g x w) : M.SimGood I g (π • x) (π • w) := by
  obtain ⟨h₀, hj, hm⟩ := h
  refine ⟨π • h₀, ?_, ?_⟩
  · have := NomSepAlg.join_smul π hj
    rwa [hg] at this
  · have h1 : π • ((x, h₀) : X × W) ∈ π • I := Set.smul_mem_smul_set hm
    rwa [hI π fun a ha => hπ a (Finset.mem_coe.1 ha)] at h1

theorem proof_fst_of_mk_eq {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] {B B' : Finset 𝔸} {a a' : α}
    {w w' : β} (h : (Res.mk B (a, w) : Res 𝔸 (α × β)) = Res.mk B' (a', w')) :
    ∃ π : FinPerm 𝔸, π • a = a' := by
  obtain ⟨π, hπ, -⟩ := Res.mk_eq_mk.1 h
  exact ⟨π, congrArg Prod.fst hπ⟩

namespace SimHyp

variable (H : SimHyp M c d m Q I J g D)

include H

theorem proof_hats : FunSupports (↑D : Set 𝔸) (hat (Y := Y) m) := by
  intro π hπ u
  cases u with
  | inl y =>
    show π • (Tree.ret (Sum.inl y) : Tree S.R (Y ⊕ Z)) = Tree.ret (Sum.inl (π • y))
    rw [Tree.smul_ret]
    rfl
  | inr x =>
    show π • Tree.bind (m x) (fun z => (Tree.ret (Sum.inr z) : Tree S.R (Y ⊕ Z))) =
      Tree.bind (m (π • x)) fun z => Tree.ret (Sum.inr z)
    rw [Tree.smul_bind, H.ms π hπ]
    congr 1
    funext z
    rw [Tree.smul_ret]
    show Tree.ret (Sum.inr (π • π⁻¹ • z)) = _
    rw [smul_inv_smul]

omit H in
theorem proof_unfold_right (x : X) : Tree.bind (m x) (Tree.dagger d) =
    Tree.bind (Tree.bind (m x) d) (Sum.elim Tree.ret (Tree.dagger d)) := by
  rw [Tree.bind_assoc]
  congr 1
  funext z
  exact Tree.dagger_fix d z

theorem proof_triple_md (x : X) :
    M.Triple (Tree.bind (m x) d) {h | (x, h) ∈ I} (sumPost Q J) :=
  Triple.bind H.hE (H.ms.apply x) H.Js H.QJ (H.hm x).1 H.hd

theorem proof_sim_iff {x : X} {w : W} (hg : M.SimGood I g x w) :
    ¬ M.Faults (Tree.bind (c x) (hat m)) w ∧
    (∀ o, M.ExitsTo (Tree.bind (c x) (hat m)) w o ↔ M.ExitsTo (Tree.bind (m x) d) w o) ∧
      (M.Diverges (Tree.bind (c x) (hat m)) w ↔ M.Diverges (Tree.bind (m x) d) w) := by
  obtain ⟨h₀, hj, hm⟩ := hg
  have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
  obtain ⟨hF, hrest⟩ := out_eq_iff.1 (H.sim x h₀ hm' g w hj)
  have hnf : ¬ M.Faults (Tree.bind (c x) (hat m)) w :=
    fun hf => (H.proof_triple_md x h₀ hm' g w hj).1 (hF.1 hf)
  exact ⟨hnf, hrest hnf⟩

theorem proof_good_next {x x' : X} {w w₁ : W} {B : Finset 𝔸} (hg : M.SimGood I g x w)
    (hex : M.Exits (c x) w B (Sum.inr x') w₁) (hB : Disjoint B D) : M.SimGood I g x' w₁ := by
  obtain ⟨h₀, hj, hm⟩ := hg
  have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
  obtain ⟨h₁, hj₁, hm₁⟩ := (H.hc x).exits H.QI hm' hj hex
    (Finset.disjoint_union_right.2 ⟨hB.mono_right H.gs, hB⟩)
  exact ⟨h₁, hj₁, hm₁⟩

theorem proof_hat_inl {x : X} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.ExitsTo (Tree.bind (c x) (hat m)) w (Res.mk B (Sum.inl y, w'))) :
    M.ExitsTo (c x) w (Res.mk B (Sum.inl y, w')) := by
  obtain ⟨B₀, u₀, w₀, hex, heq⟩ := h
  obtain ⟨B₁, u, w₁, B₂, r, w₂, h1, h2, -, heq2⟩ := hex.of_bind H.hE (H.cs.apply x) ∅
  cases u with
  | inl y₁ =>
    have h2' : M.Exits (Tree.ret (Sum.inl y₁) : Tree S.R (Y ⊕ Z)) w₁ B₂ r w₂ := h2
    obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 h2'
    refine ⟨B₁, Sum.inl y₁, w₂, h1, ?_⟩
    rw [Finset.union_empty] at heq2
    exact Res.proof_mk_inl_eq (heq.trans heq2)
  | inr x' =>
    have h2' : M.Exits (Tree.bind (m x') fun z => (Tree.ret (Sum.inr z) : Tree S.R (Y ⊕ Z)))
      w₁ B₂ r w₂ := h2
    obtain ⟨B₅, z₅, v₅, B₆, y₁, w₆, -, h4, -, heq3⟩ :=
      h2'.of_bind H.hE (H.ms.apply x') ∅
    obtain ⟨-, rfl, -⟩ := M.exits_ret_iff.1 h4
    obtain ⟨π, hπ⟩ := proof_fst_of_mk_eq heq3
    obtain ⟨π', hπ'⟩ := proof_fst_of_mk_eq (heq.trans heq2)
    rw [← hπ'] at hπ
    have e : (Sum.inl (π • π' • y) : Y ⊕ Z) = Sum.inr z₅ := hπ
    cases e

theorem proof_hat_inr {x : X} {w v : W} {B : Finset 𝔸} {z : Z}
    (h : M.ExitsTo (Tree.bind (c x) (hat m)) w (Res.mk B (Sum.inr z, v))) (D' : Finset 𝔸) :
    ∃ B₃ x' w₃ B₅ z₅ v₅, M.Exits (c x) w B₃ (Sum.inr x') w₃ ∧ M.Exits (m x') w₃ B₅ z₅ v₅ ∧
      Disjoint (B₃ ∪ B₅) D' ∧
      (Res.mk B (Sum.inr z, v) : Res 𝔸 ((Y ⊕ Z) × W)) = Res.mk (B₃ ∪ B₅) (Sum.inr z₅, v₅) := by
  obtain ⟨B₀, u₀, w₀, hex, heq⟩ := h
  obtain ⟨B₁, u, w₁, B₂, r, w₂, h1, h2, hdis, heq2⟩ := hex.of_bind H.hE (H.cs.apply x) D'
  cases u with
  | inl y₁ =>
    have h2' : M.Exits (Tree.ret (Sum.inl y₁) : Tree S.R (Y ⊕ Z)) w₁ B₂ r w₂ := h2
    obtain ⟨-, rfl, -⟩ := M.exits_ret_iff.1 h2'
    obtain ⟨π', hπ'⟩ := proof_fst_of_mk_eq (heq.trans heq2)
    have e : (Sum.inr (π' • z) : Y ⊕ Z) = Sum.inl y₁ := hπ'
    cases e
  | inr x' =>
    have h2' : M.Exits (Tree.bind (m x') fun z => (Tree.ret (Sum.inr z) : Tree S.R (Y ⊕ Z)))
      w₁ B₂ r w₂ := h2
    obtain ⟨B₅, z₅, v₅, B₆, y₁, w₆, h3, h4, hdis', heq3⟩ :=
      h2'.of_bind H.hE (H.ms.apply x') D'
    obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 h4
    rw [Finset.union_empty] at heq3 hdis'
    refine ⟨B₁, x', w₁, B₅, z₅, w₆, h1, h3, Finset.disjoint_union_left.2
      ⟨(Finset.disjoint_union_left.1 hdis).1, hdis'⟩, ?_⟩
    rw [heq, heq2, ← Res.nu_mk, heq3, Res.nu_mk]

theorem proof_exits_right {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExits c D e w B y w') :
    ∀ x, e = c x → M.SimGood I g x w →
      M.ExitsTo (Tree.bind (m x) (Tree.dagger d)) w (Res.mk B (y, w')) := by
  have rd := H.ds.resume
  induction h with
  | @done e w w' B y h hB =>
    rintro x rfl hg
    have s1 : M.ExitsTo (Tree.bind (c x) (hat m)) w (Res.mk B (Sum.inl y, w')) := by
      have := ExitsTo.bind H.hE H.hI H.proof_hats ⟨B, _, _, h, rfl⟩ hB
        (o' := Res.mk ∅ (Sum.inl y, w')) ⟨∅, _, _, Exits.ret _ _, rfl⟩
      rwa [Res.nu_mk, Finset.union_empty] at this
    have s2 := ((H.proof_sim_iff hg).2.1 _).1 s1
    have s3 := ExitsTo.bind H.hE H.hI rd s2 hB (o' := Res.mk ∅ (y, w'))
      ⟨∅, _, _, Exits.ret _ _, rfl⟩
    rw [Res.nu_mk, Finset.union_empty] at s3
    rw [proof_unfold_right]
    exact s3
  | @next e w w₁ w' B B' x' y h hB _ ih =>
    rintro x rfl hg
    obtain ⟨B₀, y₀, w₀, hex₀, heq₀⟩ := ih x' rfl (H.proof_good_next hg h hB)
    obtain ⟨B₂, z', v', B₃, y₁, w₁', hm1, hd1, hdis, heq⟩ :=
      hex₀.of_bind H.hE (H.ms.apply x') D
    have hB₂ := (Finset.disjoint_union_left.1 hdis).1
    have s0 : M.ExitsTo (hat (Y := Y) m (Sum.inr x')) w₁ (Res.mk B₂ (Sum.inr z', v')) := by
      have := ExitsTo.bind H.hE H.hI (sd := ∅)
        (d := fun z => (Tree.ret (Sum.inr z) : Tree S.R (Y ⊕ Z)))
        (fun π _ z => Tree.smul_ret π _) ⟨B₂, z', v', hm1, rfl⟩ (Finset.disjoint_empty_right _)
        (o' := Res.mk ∅ (Sum.inr z', v')) ⟨∅, _, _, Exits.ret _ _, rfl⟩
      rwa [Res.nu_mk, Finset.union_empty] at this
    have s1 := ExitsTo.bind H.hE H.hI H.proof_hats ⟨B, _, _, h, rfl⟩ hB s0
    rw [Res.nu_mk] at s1
    have s2 := ((H.proof_sim_iff hg).2.1 _).1 s1
    have s3 := ExitsTo.bind H.hE H.hI rd s2 (Finset.disjoint_union_left.2 ⟨hB, hB₂⟩)
      (o' := Res.mk B₃ (y₁, w₁')) ⟨B₃, _, _, hd1, rfl⟩
    rw [proof_unfold_right]
    have e : (Res.mk (B ∪ B') (y, w') : Res 𝔸 (Y × W)) =
        Res.nu (B ∪ B₂) (Res.mk B₃ (y₁, w₁')) := by
      rw [← Res.nu_mk, heq₀, heq, Res.nu_mk, Res.nu_mk, Finset.union_assoc]
    rw [e]
    exact s3

end SimHyp

end Sim

theorem ExitsTo.proof_smul' (hE : M.Equivariant) {e : Tree S.R X} {w : W} {o : Res 𝔸 (X × W)}
    (h : M.ExitsTo e w o) (π : FinPerm 𝔸) : M.ExitsTo (π • e) (π • w) (π • o) := by
  obtain ⟨B, x, w', hex, rfl⟩ := h
  refine ⟨_, _, _, hex.smul hE π, ?_⟩
  rw [Res.smul_mk]
  rfl

theorem OneOut.proof_exits_eq {e : Tree S.R X} {w : W} (h : M.OneOut e w) {B B' : Finset 𝔸} {x x' : X}
    {w' w'' : W} (h1 : M.Exits e w B x w') (h2 : M.Exits e w B' x' w'') :
    Res.mk B (x, w') = Res.mk B' (x', w'') := by
  obtain ⟨-, ⟨-, hno⟩ | ⟨o, -, -, hu⟩⟩ := h
  · exact (hno _ ⟨B, x, w', h1, rfl⟩).elim
  · exact (hu _ ⟨_, _, _, h1, rfl⟩).trans (hu _ ⟨_, _, _, h2, rfl⟩).symm

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_disjoint_map_of_fixes [DecidableEq 𝔸] [Infinite 𝔸] {B D : Finset 𝔸}
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) (h : Disjoint B D) :
    Disjoint (B.map π.toEmbedding) D := by
  rw [Finset.disjoint_left] at h ⊢
  intro a ha hD
  rw [FinPerm.mem_map] at ha
  have e : π⁻¹ a = a := by
    have := hπ a hD
    conv_lhs => rw [← this]
    exact FinPerm.inv_apply_self π a
  rw [e] at ha
  exact h ha hD

section Sim2

variable {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {Q : Set (Y × W)} {I : Set (X × W)} {J : Set (Z × W)} {D : Finset 𝔸} {g : W}

namespace SimHyp

variable (H : SimHyp M c d m Q I J g D)

include H

omit H in
theorem proof_fixc (_H : SimHyp M c d m Q I J g D) {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) :
    ∀ a ∈ (↑D : Set 𝔸), π a = a :=
  fun a ha => hπ a (Finset.mem_coe.1 ha)

theorem proof_good_smul {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) {x : X} {w : W}
    (hg : M.SimGood I g x w) : M.SimGood I g (π • x) (π • w) :=
  SimGood.proof_smul H.Is hπ (supp_supports g π fun a ha => hπ a (H.gs (Finset.mem_coe.1 ha))) hg

theorem proof_m_total {x : X} {w : W} (hg : M.SimGood I g x w) :
    ¬ M.Faults (m x) w ∧ ¬ M.Diverges (m x) w ∧ ¬ M.Blocked (m x) w := by
  obtain ⟨h₀, hj, hm⟩ := hg
  exact ⟨((H.hm x).1 h₀ hm g w hj).1, (H.hm x).2 h₀ hm g w hj⟩

theorem proof_m_exit {x : X} {w : W} (hg : M.SimGood I g x w) :
    ∃ B z v, M.Exits (m x) w B z v ∧ Disjoint B D := by
  obtain ⟨hnf, hnd, hnb⟩ := H.proof_m_total hg
  obtain ⟨B, z, v, hex⟩ := proof_exists_exit H.hI (H.ms.apply x) hnf hnb hnd
  obtain ⟨B₁, z₁, v₁, hex₁, -, hdis⟩ := hex.exists_rep_disjoint H.hE D
  exact ⟨B₁, z₁, v₁, hex₁, hdis⟩

theorem proof_good_m {x : X} {z : Z} {w v : W} {B : Finset 𝔸} (hg : M.SimGood I g x w)
    (hex : M.Exits (m x) w B z v) (hB : Disjoint B D) : M.SimGood J g z v := by
  obtain ⟨h₀, hj, hm⟩ := hg
  have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
  obtain ⟨h₁, hj₁, hm₁⟩ := (H.hm x).1.exits H.Js hm' hj hex
    (Finset.disjoint_union_right.2 ⟨hB.mono_right H.gs, hB⟩)
  exact ⟨h₁, hj₁, hm₁⟩

theorem proof_hat_exit {x x' : X} {w w₁ v : W} {B₁ B₂ : Finset 𝔸} {z : Z}
    (h1 : M.Exits (c x) w B₁ (Sum.inr x') w₁) (hB : Disjoint B₁ D)
    (h2 : M.Exits (m x') w₁ B₂ z v) :
    M.ExitsTo (Tree.bind (c x) (hat m)) w (Res.mk (B₁ ∪ B₂) (Sum.inr z, v)) := by
  have s0 : M.ExitsTo (hat (Y := Y) m (Sum.inr x')) w₁ (Res.mk B₂ (Sum.inr z, v)) := by
    have := ExitsTo.bind H.hE H.hI (sd := ∅)
      (d := fun z => (Tree.ret (Sum.inr z) : Tree S.R (Y ⊕ Z)))
      (fun π _ z => Tree.smul_ret π _) ⟨B₂, z, v, h2, rfl⟩ (Finset.disjoint_empty_right _)
      (o' := Res.mk ∅ (Sum.inr z, v)) ⟨∅, _, _, Exits.ret _ _, rfl⟩
    rwa [Res.nu_mk, Finset.union_empty] at this
  have s1 := ExitsTo.bind H.hE H.hI H.proof_hats ⟨B₁, _, _, h1, rfl⟩ hB s0
  rwa [Res.nu_mk] at s1

theorem proof_exits_left {e : Tree S.R (Y ⊕ Z)} {v v' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExits d D e v B y v') :
    ∀ (x : X) (w : W) (B₁ : Finset 𝔸) (z : Z), e = d z → M.SimGood I g x w →
      M.Exits (m x) w B₁ z v → Disjoint B₁ D →
      M.ExitsTo (Tree.dagger c x) w (Res.mk (B₁ ∪ B) (y, v')) := by
  have rc := H.cs.resume
  induction h with
  | @done e v v' B y h hB =>
    rintro x w B₁ z rfl hg hm hB₁
    have s1 : M.ExitsTo (Tree.bind (m x) d) w (Res.mk (B₁ ∪ B) (Sum.inl y, v')) := by
      have := ExitsTo.bind H.hE H.hI H.ds ⟨B₁, _, _, hm, rfl⟩ hB₁
        (o' := Res.mk B (Sum.inl y, v')) ⟨B, _, _, h, rfl⟩
      rwa [Res.nu_mk] at this
    have s2 := H.proof_hat_inl (((H.proof_sim_iff hg).2.1 _).2 s1)
    have s3 := ExitsTo.bind H.hE H.hI rc s2 (Finset.disjoint_union_left.2 ⟨hB₁, hB⟩)
      (o' := Res.mk ∅ (y, v')) ⟨∅, _, _, Exits.ret _ _, rfl⟩
    rw [Res.nu_mk, Finset.union_empty] at s3
    rw [Tree.dagger_fix]
    exact s3
  | @next e v v₁ v' B B' z' y h hB hrest ih =>
    rintro x w B₁ z rfl hg hm hB₁
    have s1 : M.ExitsTo (Tree.bind (m x) d) w (Res.mk (B₁ ∪ B) (Sum.inr z', v₁)) := by
      have := ExitsTo.bind H.hE H.hI H.ds ⟨B₁, _, _, hm, rfl⟩ hB₁
        (o' := Res.mk B (Sum.inr z', v₁)) ⟨B, _, _, h, rfl⟩
      rwa [Res.nu_mk] at this
    obtain ⟨B₃, x', w₃, B₅, z₅, v₅, hc1, hm1, hdis, heq⟩ :=
      H.proof_hat_inr (((H.proof_sim_iff hg).2.1 _).2 s1) D
    have hB₃ := (Finset.disjoint_union_left.1 hdis).1
    have hB₅ := (Finset.disjoint_union_left.1 hdis).2
    have hBB := Finset.disjoint_union_left.2 ⟨hB₁, hB⟩
    obtain ⟨π, hπ, hfix, hout, hiff⟩ := Res.exists_perm_of_mk_eq heq D hBB hdis
    have e1 : π • z' = z₅ := Sum.inr.inj (congrArg Prod.fst hπ)
    have e2 : π • v₁ = v₅ := congrArg Prod.snd hπ
    have hfix' : ∀ a ∈ D, π⁻¹ a = a := fun a ha => fixes_inv (H.proof_fixc hfix) a (Finset.mem_coe.2 ha)
    have hg' := H.proof_good_next hg hc1 hB₃
    have hm2 : M.Exits (m (π⁻¹ • x')) (π⁻¹ • w₃) (B₅.map π⁻¹.toEmbedding) z' v₁ := by
      have := hm1.smul H.hE π⁻¹
      rw [H.ms π⁻¹ (H.proof_fixc hfix'), ← e1, ← e2, inv_smul_smul, inv_smul_smul] at this
      exact this
    have s2 := ih (π⁻¹ • x') (π⁻¹ • w₃) _ z' rfl (H.proof_good_smul hfix' hg') hm2
      (proof_disjoint_map_of_fixes hfix' hB₅)
    have s3 := ExitsTo.proof_smul' H.hE s2 π
    rw [H.cs.dagger π (H.proof_fixc hfix), smul_inv_smul, smul_inv_smul] at s3
    have s4 := ExitsTo.bind H.hE H.hI rc ⟨B₃, _, _, hc1, rfl⟩ hB₃ s3
    rw [Tree.dagger_fix]
    -- the names of the rest of the run are among those of `(inr z', v₁)` and `D`
    have ho : supp (Res.mk B' (y, v')) ⊆ supp ((Sum.inr z' : Y ⊕ Z), v₁) ∪ D := by
      obtain ⟨Bs, ys, ws, hexs, heqs⟩ := hrest.exits H.ds (Finset.Subset.refl D)
      rw [← Tree.dagger_fix] at hexs
      rw [heqs]
      refine (hexs.supp_subset H.hI (H.ds.dagger.apply z')).trans ?_
      rw [supp_prod, Res.proof_supp_inr]
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      tauto
    have e : (Res.mk (B₁ ∪ (B ∪ B')) (y, v') : Res 𝔸 (Y × W)) =
        Res.nu B₃ (π • Res.mk (B₅.map π⁻¹.toEmbedding ∪ B') (y, v')) := by
      have t := Res.proof_nu_transport hfix hout hiff hBB hdis (Res.mk B' (y, v')) ho
      rw [Res.smul_mk, Res.nu_mk, Res.nu_mk] at t
      rw [Res.smul_mk, Res.nu_mk, Finset.map_union, FinPerm.map_inv_map, ← Finset.union_assoc,
        ← Finset.union_assoc, t]
    rw [e]
    exact s4

theorem proof_div_left {x : X} {w : W} (hg : M.SimGood I g x w)
    (hdiv : M.Diverges (Tree.bind (m x) (Tree.dagger d)) w) : M.Diverges (Tree.dagger c x) w := by
  have mds : FunSupports (↑D : Set 𝔸) (fun x => Tree.bind (m x) d) := by
    have := FunSupports.bind H.ms H.ds
    rwa [Set.union_self] at this
  refine LoopDiverges.diverges H.hE H.cs (Finset.Subset.refl D)
    ⟨fun x w => M.SimGood I g x w ∧ M.Diverges (Tree.bind (m x) (Tree.dagger d)) w,
      ⟨hg, hdiv⟩, ?_⟩
  rintro x w ⟨hg, hdiv⟩
  rw [proof_unfold_right] at hdiv
  rcases Diverges.of_bind H.hE (mds.apply x) hdiv D with h1 | ⟨B, u, v, hex, hB, h2⟩
  · have h1' := (H.proof_sim_iff hg).2.2.2 h1
    rcases Diverges.of_bind H.hE (H.cs.apply x) h1' D with h3 | ⟨B₁, u₁, w₁, hex₁, hB₁, h4⟩
    · exact Or.inl h3
    · cases u₁ with
      | inl y => exact (M.not_diverges_ret h4).elim
      | inr x' =>
        exfalso
        have h4' : M.Diverges (Tree.bind (m x') fun z =>
          (Tree.ret (Sum.inr z) : Tree S.R (Y ⊕ Z))) w₁ := h4
        rcases Diverges.of_bind H.hE (H.ms.apply x') h4' ∅ with h5 | ⟨_, _, _, -, -, h6⟩
        · exact (H.proof_m_total (H.proof_good_next hg hex₁ hB₁)).2.1 h5
        · exact M.not_diverges_ret h6
  · cases u with
    | inl y => exact (M.not_diverges_ret h2).elim
    | inr z =>
      obtain ⟨B₃, x', w₃, B₅, z₅, v₅, hc1, hm1, hdis, heq⟩ :=
        H.proof_hat_inr (((H.proof_sim_iff hg).2.1 _).2 ⟨B, _, _, hex, rfl⟩) D
      have hB₃ := (Finset.disjoint_union_left.1 hdis).1
      have hB₅ := (Finset.disjoint_union_left.1 hdis).2
      right
      refine ⟨B₃, x', w₃, hc1, hB₃, H.proof_good_next hg hc1 hB₃, ?_⟩
      refine Diverges.bind_right H.ds.dagger hm1 hB₅ ?_
      exact Diverges.transport H.hE H.ds.resume heq hB hdis h2

theorem proof_simT_smul {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) {z : Z} {v : W}
    (h : M.SimT c m I g D z v) : M.SimT c m I g D (π • z) (π • v) := by
  obtain ⟨x, w, B, hg, hl, hex, hB⟩ := h
  refine ⟨π • x, π • w, B.map π.toEmbedding, H.proof_good_smul hπ hg,
    hl.smul H.hE H.cs hπ (Finset.Subset.refl D), ?_, proof_disjoint_map_of_fixes hπ hB⟩
  have := hex.smul H.hE π
  rwa [H.ms π (H.proof_fixc hπ)] at this

theorem proof_div_right_of
    (hT : ∀ z v, M.SimT c m I g D z v → M.Diverges (d z) v ∨
      ∃ B z' v', M.Exits (d z) v B (Sum.inr z') v' ∧ Disjoint B D ∧ M.SimT c m I g D z' v')
    {x : X} {w : W} (hg : M.SimGood I g x w) (hdiv : M.Diverges (Tree.dagger c x) w) :
    M.Diverges (Tree.bind (m x) (Tree.dagger d)) w := by
  obtain ⟨B, z, v, hex, hB⟩ := H.proof_m_exit hg
  refine Diverges.bind_right H.ds.dagger hex hB ?_
  exact LoopDiverges.diverges H.hE H.ds (Finset.Subset.refl D)
    ⟨M.SimT c m I g D, ⟨x, w, B, hg, hdiv.rounds H.hE H.cs D, hex, hB⟩, hT⟩

theorem proof_stepT_fun (hfun : ∀ x w, M.SimGood I g x w → M.OneOut (m x) w) :
    ∀ z v, M.SimT c m I g D z v → M.Diverges (d z) v ∨
      ∃ B z' v', M.Exits (d z) v B (Sum.inr z') v' ∧ Disjoint B D ∧ M.SimT c m I g D z' v' := by
  rintro z v ⟨x, w, B, hg, hl, hex, hB⟩
  rcases hl.unfold with h1 | ⟨B₁, x', w', hc1, hB₁, hl'⟩
  · left
    have h2 := (H.proof_sim_iff hg).2.2.1 (Diverges.bind_left H.hE H.proof_hats h1)
    rcases Diverges.of_bind H.hE (H.ms.apply x) h2 D with h3 | ⟨B', z', v', hex', hB', h4⟩
    · exact ((H.proof_m_total hg).2.1 h3).elim
    · exact Diverges.transport H.hE H.ds ((hfun x w hg).proof_exits_eq hex' hex) hB' hB h4
  · right
    have hg' := H.proof_good_next hg hc1 hB₁
    obtain ⟨B₂, z', v', hm2, hB₂⟩ := H.proof_m_exit hg'
    obtain ⟨B₀, u₀, w₀, hex₀, heq₀⟩ := ((H.proof_sim_iff hg).2.1 _).1 (H.proof_hat_exit hc1 hB₁ hm2)
    obtain ⟨B₃, z₃, v₃, B₄, u₄, v₄, hm3, hd4, hdis, heq⟩ :=
      hex₀.of_bind H.hE (H.ms.apply x) D
    have hB₃ := (Finset.disjoint_union_left.1 hdis).1
    have hB₄ := (Finset.disjoint_union_left.1 hdis).2
    obtain ⟨σ, hσ, hσfix, -, -⟩ := Res.exists_perm_of_mk_eq (heq₀.trans heq) D
      (Finset.disjoint_union_left.2 ⟨hB₁, hB₂⟩) hdis
    have e1 : (Sum.inr (σ • z') : Y ⊕ Z) = u₄ := congrArg Prod.fst hσ
    have e2 : σ • v' = v₄ := congrArg Prod.snd hσ
    subst e1
    have hT4 : M.SimT c m I g D (σ • z') v₄ := by
      rw [← e2]
      exact H.proof_simT_smul hσfix ⟨x', w', B₂, hg', hl', hm2, hB₂⟩
    obtain ⟨π, hπ, hπfix, -, -⟩ :=
      Res.exists_perm_of_mk_eq ((hfun x w hg).proof_exits_eq hm3 hex) D hB₃ hB
    have f1 : π • z₃ = z := congrArg Prod.fst hπ
    have f2 : π • v₃ = v := congrArg Prod.snd hπ
    have hd' := hd4.smul H.hE π
    rw [H.ds π (H.proof_fixc hπfix), f1, f2] at hd'
    exact ⟨B₄.map π.toEmbedding, π • σ • z', π • v₄, hd', proof_disjoint_map_of_fixes hπfix hB₄,
      H.proof_simT_smul hπfix hT4⟩

theorem proof_stepT_det (hdet : ∀ x w, M.SimGood I g x w → M.OneOut (c x) w)
    (hnb : ∀ z v, M.SimGood J g z v → M.Diverges (d z) v ∨ ∃ o, M.ExitsTo (d z) v o) :
    ∀ z v, M.SimT c m I g D z v → M.Diverges (d z) v ∨
      ∃ B z' v', M.Exits (d z) v B (Sum.inr z') v' ∧ Disjoint B D ∧ M.SimT c m I g D z' v' := by
  rintro z v ⟨x, w, B, hg, hl, hex, hB⟩
  rcases hnb z v (H.proof_good_m hg hex hB) with h1 | ⟨o, B₀, u₀, v₀, hex₀, -⟩
  · exact Or.inl h1
  · right
    obtain ⟨B₄, u, v₄, hd4, -, hB₄⟩ := hex₀.exists_rep_disjoint H.hE D
    have s1 : M.ExitsTo (Tree.bind (m x) d) w (Res.mk (B ∪ B₄) (u, v₄)) := by
      have := ExitsTo.bind H.hE H.hI H.ds ⟨B, _, _, hex, rfl⟩ hB
        (o' := Res.mk B₄ (u, v₄)) ⟨B₄, _, _, hd4, rfl⟩
      rwa [Res.nu_mk] at this
    have s2 := ((H.proof_sim_iff hg).2.1 _).2 s1
    rcases hl.unfold with h1 | ⟨B₁, x₁, w₁, hc1, hB₁, hl₁⟩
    · exfalso
      obtain ⟨-, ⟨-, hno⟩ | ⟨o, ho, hnd, -⟩⟩ := hdet x w hg
      · obtain ⟨B', u', w', hex', -⟩ := s2
        obtain ⟨B₅, u₅, w₅, _, _, _, hc5, -, -, -⟩ := hex'.of_bind H.hE (H.cs.apply x) ∅
        exact hno _ ⟨B₅, u₅, w₅, hc5, rfl⟩
      · exact hnd h1
    · cases u with
      | inl y =>
        exfalso
        obtain ⟨B', u', w', hex', heq'⟩ := H.proof_hat_inl s2
        obtain ⟨π, hπ⟩ := proof_fst_of_mk_eq (heq'.trans ((hdet x w hg).proof_exits_eq hex' hc1))
        have e : (Sum.inl (π • y) : Y ⊕ X) = Sum.inr x₁ := hπ
        cases e
      | inr z₄ =>
        obtain ⟨B₃, x', w₃, B₅, z₅, v₅, hc3, hm5, hdis, heq⟩ := H.proof_hat_inr s2 D
        have hB₃ := (Finset.disjoint_union_left.1 hdis).1
        have hB₅ := (Finset.disjoint_union_left.1 hdis).2
        obtain ⟨ρ, hρ, hρfix, -, -⟩ :=
          Res.exists_perm_of_mk_eq ((hdet x w hg).proof_exits_eq hc1 hc3) D hB₁ hB₃
        have r1 : ρ • x₁ = x' := Sum.inr.inj (congrArg Prod.fst hρ)
        have r2 : ρ • w₁ = w₃ := congrArg Prod.snd hρ
        have hl₃ : M.LoopDiverges c D x' w₃ := by
          rw [← r1, ← r2]
          exact hl₁.smul H.hE H.cs hρfix (Finset.Subset.refl D)
        have hT5 : M.SimT c m I g D z₅ v₅ :=
          ⟨x', w₃, B₅, H.proof_good_next hg hc3 hB₃, hl₃, hm5, hB₅⟩
        obtain ⟨σ, hσ, hσfix, -, -⟩ := Res.exists_perm_of_mk_eq heq.symm D hdis
          (Finset.disjoint_union_left.2 ⟨hB, hB₄⟩)
        have e1 : σ • z₅ = z₄ := Sum.inr.inj (congrArg Prod.fst hσ)
        have e2 : σ • v₅ = v₄ := congrArg Prod.snd hσ
        refine ⟨B₄, z₄, v₄, hd4, hB₄, ?_⟩
        rw [← e1, ← e2]
        exact H.proof_simT_smul hσfix hT5

theorem proof_out_eq (Qs : Supports (↑D : Set 𝔸) Q)
    (hT : ∀ z v, M.SimT c m I g D z v → M.Diverges (d z) v ∨
      ∃ B z' v', M.Exits (d z) v B (Sum.inr z') v' ∧ Disjoint B D ∧ M.SimT c m I g D z' v')
    {x : X} (hx : supp x ⊆ D) {h w : W} (hh : (x, h) ∈ I) (hj : SepAlg.Join h g w) :
    M.out (Tree.dagger c x) w = M.out (Tree.bind (m x) (Tree.dagger d)) w := by
  have hg : M.SimGood I g x w := ⟨h, hj, hh⟩
  have hh' : h ∈ {h | (x, h) ∈ I} := hh
  have hnf : ¬ M.Faults (Tree.dagger c x) w :=
    (Triple.dagger H.hE H.cs Qs H.QI H.hc x h hh' g w hj).1
  have hnf' : ¬ M.Faults (Tree.bind (m x) (Tree.dagger d)) w :=
    (Triple.bind H.hE (H.ms.apply x) H.Js Qs (H.hm x).1
      (fun z => Triple.dagger H.hE H.ds Qs H.QJ H.hd z) h hh' g w hj).1
  refine out_eq_iff.2 ⟨⟨fun hf => (hnf hf).elim, fun hf => (hnf' hf).elim⟩, fun _ =>
    ⟨fun o => ⟨?_, ?_⟩, fun hd => H.proof_div_right_of hT hg hd, fun hd => H.proof_div_left hg hd⟩⟩
  · rintro ⟨B, y, w', hex, rfl⟩
    obtain ⟨B₁, y₁, w₁, hr, heq⟩ := hex.rounds H.hE H.cs
      (Finset.union_subset (Finset.Subset.refl D) hx)
    rw [heq]
    exact H.proof_exits_right hr x rfl hg
  · rintro ⟨B, y, w', hex, rfl⟩
    obtain ⟨B₁, z, v, B₂, y₁, w₁, hm1, hd1, hdis, heq⟩ :=
      hex.of_bind H.hE (H.ms.apply x) D
    obtain ⟨B₃, y₃, w₃, hr, heq₃⟩ := hd1.rounds (D := D ∪ supp z) H.hE H.ds
      (Finset.union_subset_union_left (Finset.Subset.refl D))
    have := H.proof_exits_left (hr.mono Finset.subset_union_left) x w B₁ z rfl hg hm1
      (Finset.disjoint_union_left.1 hdis).1
    rwa [heq, ← Res.nu_mk, heq₃, Res.nu_mk]

end SimHyp

end Sim2

end Machine

end SSA
