module

public import Silmaril.SSA.Krishnaswami.Thread.Seq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Seq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section Names

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_disjoint_map_of_fixes {B F : Finset 𝔸} {ρ : FinPerm 𝔸} (hB : Disjoint B F)
    (hρ : ∀ a ∈ F, ρ a = a) : Disjoint (B.map ρ.toEmbedding) F := by
  rw [Finset.disjoint_left]
  intro a ha haF
  have h1 : ρ⁻¹ a ∈ B := FinPerm.mem_map.1 ha
  have h2 : ρ⁻¹ a = a := by
    conv_lhs => rw [← hρ a haF]
    exact FinPerm.inv_apply_self ρ a
  rw [h2] at h1
  exact Finset.disjoint_left.1 hB h1 haF

variable {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A : Type u} [Nominal 𝔸 A]

theorem Res.proof_mk_lpart {B B' : Finset 𝔸} {b b' : A} {w w' : W} {τ : Tok 𝔸 Fml} (o : Obs)
    (h : Res.mk B (b, w) = Res.mk B' (b', w')) (hB : Disjoint B (supp τ))
    (hB' : Disjoint B' (supp τ)) :
    Res.mk B (b, (((w, τ), o) : LPart 𝔸 W Fml)) = Res.mk B' (b', ((w', τ), o)) := by
  obtain ⟨π, hπ, hfix, hout, hiff⟩ := Res.exists_perm_of_mk_eq h (supp τ) hB hB'
  have hτ : π • τ = τ := smul_eq_of_fixes_supp hfix
  have hb : π • b = b' := congrArg Prod.fst hπ
  have hw : π • w = w' := congrArg Prod.snd hπ
  rw [Res.mk_eq_mk]
  refine ⟨π, ?_, fun a ha => ?_⟩
  · show (π • b, ((π • w, π • τ), o)) = (b', ((w', τ), o))
    rw [hτ, hb, hw]
  · have ha' : a ∈ supp (b, w) ∨ a ∈ supp τ := by
      have ha₂ : a ∈ supp (b, (((w, τ), o) : LPart 𝔸 W Fml)) := ha
      rw [supp_prod, supp_lpart] at ha₂
      rw [supp_prod]
      simp only [Finset.mem_union] at ha₂ ⊢
      tauto
    rcases ha' with ha' | ha'
    · exact ⟨hout a ha', hiff a ha'⟩
    · refine ⟨fun _ => hfix a ha', ?_⟩
      rw [hfix a ha']
      exact ⟨fun hb => (Finset.disjoint_left.1 hB hb ha').elim,
        fun hb => (Finset.disjoint_left.1 hB' hb ha').elim⟩

theorem Res.proof_of_mk_lpart {B B' : Finset 𝔸} {b b' : A} {q : LPart 𝔸 W Fml} {w' : W}
    {τ : Tok 𝔸 Fml} {o : Obs}
    (h : Res.mk B (b, q) = Res.mk B' (b', (((w', τ), o) : LPart 𝔸 W Fml)))
    (hB : Disjoint B (supp τ)) (hB' : Disjoint B' (supp τ)) :
    ∃ w, q = ((w, τ), o) ∧ Res.mk B (b, w) = Res.mk B' (b', w') := by
  obtain ⟨π, hπ, hfix, hout, hiff⟩ := Res.exists_perm_of_mk_eq h.symm (supp τ) hB' hB
  have hτ : π • τ = τ := smul_eq_of_fixes_supp hfix
  have hb : π • b' = b := congrArg Prod.fst hπ
  have hq : (((π • w', π • τ), o) : LPart 𝔸 W Fml) = q := congrArg Prod.snd hπ
  rw [hτ] at hq
  refine ⟨π • w', hq.symm, ?_⟩
  rw [eq_comm, Res.mk_eq_mk]
  refine ⟨π, ?_, fun a ha => ?_⟩
  · show (π • b', π • w') = (b, π • w')
    rw [hb]
  · have ha' : a ∈ supp (b', (((w', τ), o) : LPart 𝔸 W Fml)) := by
      have ha₂ : a ∈ supp (b', w') := ha
      rw [supp_prod, supp_lpart]
      rw [supp_prod] at ha₂
      simp only [Finset.mem_union] at ha₂ ⊢
      tauto
    exact ⟨hout a ha', hiff a ha'⟩

end Names

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

theorem proof_supports_of_thr {s : Set 𝔸} {c : Tree S.R X}
    (hs : Supports s (thr c : Tree (thrSig 𝔸 S).R X)) : Supports s c :=
  fun π hπ => thr_injective (𝔸 := 𝔸) (by rw [← smul_thr, hs π hπ])

omit [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_thr_eq_node {c : Tree S.R X} {a : (thrSig 𝔸 S).Act}
    {κ' : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} (h : thr c = node a κ') :
    ∃ (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree S.R X),
      c = node (⟨k, v⟩ : S.Act) κ ∧ a = ⟨.inl k, v⟩ := by
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · rw [thr_bot] at h
    exact (bot_ne_node _ _ h).elim
  · rw [thr_ret] at h
    exact (ret_ne_node _ _ _ h).elim
  · rw [thr_node_mk] at h
    exact ⟨k, v, κ, rfl, (node_act_inj h).symm⟩

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

section Def

variable {Fml : Type u} [Nominal 𝔸 Fml] {A : Type u} [Nominal 𝔸 A]

theorem proof_mem_seqSet {q q' : LPart 𝔸 W Fml} {O : Set (Res 𝔸 (A × W))} {B : Finset 𝔸} {b : A}
    (hB : Disjoint B (supp q.1.2)) :
    Res.mk B (b, q') ∈ seqSet q O ↔ ∃ w', q' = ((w', q.1.2), q.2) ∧ Res.mk B (b, w') ∈ O := by
  constructor
  · rintro ⟨B₁, b₁, w₁, hmem, hB₁, heq⟩
    obtain ⟨w', rfl, heq'⟩ := Res.proof_of_mk_lpart heq hB hB₁
    exact ⟨w', rfl, heq' ▸ hmem⟩
  · rintro ⟨w', rfl, hmem⟩
    exact ⟨B, b, w', hmem, hB, rfl⟩

theorem proof_of_mem_seqSet {q q' : LPart 𝔸 W Fml} {O : Set (Res 𝔸 (A × W))} {B : Finset 𝔸} {b : A}
    (hmem : Res.mk B (b, q') ∈ seqSet q O) (hsub : B ⊆ supp (b, q'))
    (hd : Disjoint B (supp q)) :
    ∃ w', q' = ((w', q.1.2), q.2) ∧ Res.mk B (b, w') ∈ O ∧ B ⊆ supp (b, w') ∧
      Disjoint B (supp q.1.1) ∧ Disjoint B (supp q.1.2) := by
  have hBτ : Disjoint B (supp q.1.2) := hd.mono_right
    (supp_map_subset (fun q : LPart 𝔸 W Fml => q.1.2) (fun _ _ => rfl) q)
  obtain ⟨w', rfl, hmem'⟩ := (proof_mem_seqSet hBτ).1 hmem
  refine ⟨w', rfl, hmem', fun a ha => ?_, hd.mono_right
    (supp_map_subset (fun q : LPart 𝔸 W Fml => q.1.1) (fun _ _ => rfl) q), hBτ⟩
  have h1 := hsub ha
  rw [supp_prod, supp_lpart] at h1
  have h2 : a ∉ supp q.1.2 := fun h => Finset.disjoint_left.1 hBτ ha h
  rw [supp_prod]
  simp only [Finset.mem_union] at h1 ⊢
  tauto

@[local simp] theorem proof_seqSet_empty (q : LPart 𝔸 W Fml) :
    seqSet q (∅ : Set (Res 𝔸 (A × W))) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, h, _⟩ => h

theorem proof_seqSet_eq_empty {q : LPart 𝔸 W Fml} {O : Set (Res 𝔸 (A × W))} :
    seqSet q O = ∅ ↔ O = ∅ := by
  refine ⟨fun h => Set.eq_empty_of_forall_notMem fun r hr => ?_, fun h => h ▸ proof_seqSet_empty q⟩
  obtain ⟨B, ⟨b, w'⟩, rfl, hB⟩ := Res.exists_rep_disjoint r (supp q.1.2)
  have : Res.mk B (b, ((w', q.1.2), q.2)) ∈ seqSet q O := ⟨B, b, w', hr, hB, rfl⟩
  rw [h] at this
  exact this

theorem proof_seqSet_smul (π : FinPerm 𝔸) (q : LPart 𝔸 W Fml) (O : Set (Res 𝔸 (A × W))) :
    seqSet (π • q) ((π • ·) '' O) = (π • ·) '' seqSet q O := by
  have hdis : ∀ (ρ : FinPerm 𝔸) (τ : Tok 𝔸 Fml) (B : Finset 𝔸), Disjoint B (supp τ) →
      Disjoint (B.map ρ.toEmbedding) (supp (ρ • τ)) := by
    intro ρ τ B hB
    rw [Finset.disjoint_left]
    intro e he he'
    exact Finset.disjoint_left.1 hB (FinPerm.mem_map.1 he) (mem_supp_smul.1 he')
  ext r
  constructor
  · rintro ⟨B, b, w', ⟨r₀, hr₀, heq⟩, hB, rfl⟩
    have heq' : r₀ = Res.mk (B.map π⁻¹.toEmbedding) (π⁻¹ • b, π⁻¹ • w') :=
      (inv_smul_smul π r₀).symm.trans (congrArg (π⁻¹ • ·) heq)
    refine ⟨Res.mk (B.map π⁻¹.toEmbedding) (π⁻¹ • b, ((π⁻¹ • w', q.1.2), q.2)),
      ⟨_, _, _, heq' ▸ hr₀, ?_, rfl⟩, ?_⟩
    · have := hdis π⁻¹ (π • q).1.2 B hB
      rwa [show π⁻¹ • (π • q).1.2 = q.1.2 from inv_smul_smul π q.1.2] at this
    · show π • Res.mk _ _ = _
      rw [Res.smul_mk, FinPerm.map_inv_map]
      show Res.mk B (π • π⁻¹ • b, ((π • π⁻¹ • w', π • q.1.2), q.2)) = _
      rw [smul_inv_smul, smul_inv_smul]
      rfl
  · rintro ⟨_, ⟨B, b, w', hmem, hB, rfl⟩, rfl⟩
    exact ⟨B.map π.toEmbedding, π • b, π • w', ⟨_, hmem, rfl⟩, hdis π q.1.2 B hB, rfl⟩

theorem proof_supp_seqSet_subset {q : LPart 𝔸 W Fml} {O : Set (Res 𝔸 (A × W))}
    {r : Res 𝔸 (A × LPart 𝔸 W Fml)} (hr : r ∈ seqSet q O) {s : Finset 𝔸}
    (hO : ∀ r₀ ∈ O, supp r₀ ⊆ s ∪ supp q.1.1) : supp r ⊆ s ∪ supp q := by
  obtain ⟨B, b, w', hmem, -, rfl⟩ := hr
  have h1 := hO _ hmem
  have h2 : supp (𝔸 := 𝔸) q.1.1 ⊆ supp q :=
    supp_map_subset (fun q : LPart 𝔸 W Fml => q.1.1) (fun _ _ => rfl) q
  have h3 : supp (𝔸 := 𝔸) q.1.2 ⊆ supp q :=
    supp_map_subset (fun q : LPart 𝔸 W Fml => q.1.2) (fun _ _ => rfl) q
  rw [Res.supp_mk] at h1 ⊢
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_sdiff.1 ha
  have ha₃ : a ∈ supp (b, w') ∨ a ∈ supp q.1.2 := by
    rw [supp_prod, supp_lpart] at ha₁
    rw [supp_prod]
    simp only [Finset.mem_union] at ha₁ ⊢
    tauto
  rcases ha₃ with ha₃ | ha₃
  · rcases Finset.mem_union.1 (h1 (Finset.mem_sdiff.2 ⟨ha₃, ha₂⟩)) with h4 | h4
    · exact Finset.mem_union_left _ h4
    · exact Finset.mem_union_right _ (h2 h4)
  · exact Finset.mem_union_right _ (h3 ha₃)

end Def

variable {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml]

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
@[local simp] theorem proof_seq_step_inl (k : S.Kind) (v : S.Arg k) (q : LPart 𝔸 W Fml) :
    (M.seq Fml).step (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) q =
      (M.step ⟨k, v⟩ q.1.1).map (seqSet q) := rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
@[local simp] theorem proof_seq_step_inr (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k) (q : LPart 𝔸 W Fml) :
    (M.seq Fml).step (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) q = none := rfl

theorem proof_seq_equivariant (h : M.Equivariant) : (M.seq Fml).Equivariant := by
  rintro π ⟨k, v⟩ q
  cases k with
  | inl k =>
    show (M.step (π • (⟨k, v⟩ : S.Act)) (π • q.1.1)).map (seqSet (π • q)) =
      ((M.step ⟨k, v⟩ q.1.1).map (seqSet q)).map fun O => (π • ·) '' O
    rw [h π ⟨k, v⟩ q.1.1]
    cases M.step ⟨k, v⟩ q.1.1 with
    | none => rfl
    | some O => exact congrArg some (proof_seqSet_smul π q O)
  | inr k => rfl

theorem proof_seq_noInvent (h : M.NoInvent) : (M.seq Fml).NoInvent := by
  rintro ⟨k, v⟩ q O hstep r hr
  rw [ActSig.supp_act]
  cases k with
  | inl k =>
    obtain ⟨O₀, hO₀, rfl⟩ := Option.map_eq_some_iff.1 hstep
    refine proof_supp_seqSet_subset hr fun r₀ hr₀ => ?_
    have := h ⟨k, v⟩ q.1.1 O₀ hO₀ r₀ hr₀
    rwa [ActSig.supp_act] at this
  | inr k => cases hstep

section ThrNode

variable {X : Type u} [Nominal 𝔸 X]

theorem proof_seq_faults_of_reaches_thrNode {c : Tree (thrSig 𝔸 S).R X} {q q' : LPart 𝔸 W Fml}
    {k : ThrKind.{u}} {v : ThrKind.Arg 𝔸 k}
    {κ : (thrSig 𝔸 S).R ⟨.inr k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (h : (M.seq Fml).Reaches c q (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ) q') :
    (M.seq Fml).Faults c q :=
  ⟨_, q', _, κ, h, rfl, rfl⟩

theorem proof_not_faults_seq_reaches {c : Tree (thrSig 𝔸 S).R X} {q q' : LPart 𝔸 W Fml}
    (hnf : ¬ (M.seq Fml).Faults c q) {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    (h : (M.seq Fml).Reaches c q (Tree.node a κ) q') :
    ∃ (k : S.Kind) (v : S.Arg k), a = ⟨.inl k, v⟩ ∧ M.step ⟨k, v⟩ q'.1.1 ≠ none := by
  obtain ⟨k, v⟩ := a
  cases k with
  | inl k =>
    refine ⟨k, v, rfl, fun e => hnf ⟨_, q', _, κ, h, rfl, ?_⟩⟩
    show (M.step ⟨k, v⟩ q'.1.1).map _ = none
    rw [e]
    rfl
  | inr k => exact (hnf (proof_seq_faults_of_reaches_thrNode h)).elim

end ThrNode

section Runs

variable {X : Type u} [Nominal 𝔸 X]

theorem Step.proof_seq {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸} (h : M.Step c w B c' w')
    {τ : Tok 𝔸 Fml} (hB : Disjoint B (supp τ)) (o : Obs) :
    (M.seq Fml).Step (Tree.thr c) ((w, τ), o) B (Tree.thr c') ((w', τ), o) := by
  obtain ⟨⟨k, v⟩, κ, O, b, rfl, hstep, hmem, hsub, ⟨s, hs, hd⟩, hdis, rfl⟩ := h
  refine ⟨⟨.inl k, v⟩, fun b => Tree.thr (κ b), seqSet ((w, τ), o) O, b, Tree.thr_node_mk k v κ, ?_,
    ⟨B, b, w', hmem, hB, rfl⟩, ?_, ⟨s, Tree.thr_supports hs, hd⟩, ?_, rfl⟩
  · show (M.step ⟨k, v⟩ w).map _ = _
    rw [hstep]
    rfl
  · exact hsub.trans (supp_map_subset (fun y : S.Ret k × LPart 𝔸 W Fml => (y.1, y.2.1.1))
      (fun _ _ => rfl) (b, ((w', τ), o)))
  · rw [supp_lpart, Finset.disjoint_union_right]
    exact ⟨hdis, hB⟩

theorem proof_seq_step_thr {c : Tree S.R X} {q q' : LPart 𝔸 W Fml} {B : Finset 𝔸}
    {t : Tree (thrSig 𝔸 S).R X} (h : (M.seq Fml).Step (Tree.thr c) q B t q') :
    ∃ c' w', t = Tree.thr c' ∧ q' = ((w', q.1.2), q.2) ∧ M.Step c q.1.1 B c' w' ∧
      Disjoint B (supp q.1.2) := by
  obtain ⟨a, κ', O', b, hc, hstep, hmem, hsub, ⟨s, hs, hd⟩, hdis, rfl⟩ := h
  obtain ⟨k, v, κ, rfl, rfl⟩ := Tree.proof_thr_eq_node hc
  rw [Tree.thr_node_mk] at hc
  obtain rfl := Tree.node_inj hc
  obtain ⟨O, hO, rfl⟩ := Option.map_eq_some_iff.1 hstep
  obtain ⟨w', rfl, hmem', hsub', hdw, hBτ⟩ := proof_of_mem_seqSet hmem hsub hdis
  exact ⟨κ b, w', rfl, rfl,
    ⟨⟨k, v⟩, κ, O, b, rfl, hO, hmem', hsub', ⟨s, Tree.proof_supports_of_thr hs, hd⟩, hdw, rfl⟩, hBτ⟩

theorem Step.proof_fresh (hE : M.Equivariant) {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (h : M.Step c w B c' w') (D : Finset 𝔸) :
    ∃ ρ : FinPerm 𝔸, M.Step c w (B.map ρ.toEmbedding) (ρ • c') (ρ • w') ∧
      Disjoint (B.map ρ.toEmbedding) D := by
  obtain ⟨s, hs, hBs⟩ := h.avoids
  obtain ⟨ρ, hfix, hρD⟩ := exists_fresh_perm B (s ∪ supp w) D
    (Finset.disjoint_union_right.2 ⟨hBs, h.disjoint⟩)
  have hc : ρ • c = c := hs ρ fun a ha => hfix a (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
  have hw : ρ • w = w := smul_eq_of_fixes_supp fun a ha => hfix a (Finset.mem_union_right _ ha)
  have hs' := h.smul hE ρ
  rw [hc, hw] at hs'
  exact ⟨ρ, hs', hρD⟩

theorem proof_seq_reaches_thr {c : Tree S.R X} {q q' : LPart 𝔸 W Fml} {t : Tree (thrSig 𝔸 S).R X}
    (h : (M.seq Fml).Reaches (Tree.thr c) q t q') :
    ∃ c' w', t = Tree.thr c' ∧ q' = ((w', q.1.2), q.2) ∧ M.Reaches c q.1.1 c' w' := by
  generalize ht : Tree.thr c = t₀ at h
  induction h generalizing c with
  | refl t q => exact ⟨c, q.1.1, ht.symm, rfl, Reaches.refl _ _⟩
  | step hs _ ih =>
    subst ht
    obtain ⟨c₁, w₁, rfl, rfl, hs', -⟩ := proof_seq_step_thr hs
    obtain ⟨c', w', rfl, rfl, hr⟩ := ih rfl
    exact ⟨c', w', rfl, rfl, Reaches.step hs' hr⟩

theorem Reaches.proof_seq (hE : M.Equivariant) {c c' : Tree S.R X} {w w' : W}
    (h : M.Reaches c w c' w') (τ : Tok 𝔸 Fml) (o : Obs) :
    ∃ π : FinPerm 𝔸,
      (M.seq Fml).Reaches (Tree.thr c) ((w, τ), o) (Tree.thr (π • c')) ((π • w', τ), o) := by
  suffices H : ∀ π₀ : FinPerm 𝔸, ∃ π : FinPerm 𝔸, (M.seq Fml).Reaches (Tree.thr (π₀ • c))
      ((π₀ • w, τ), o) (Tree.thr (π • c')) ((π • w', τ), o) by
    simpa using H 1
  induction h with
  | refl c w => exact fun π₀ => ⟨π₀, Reaches.refl _ _⟩
  | step hs _ ih =>
    intro π₀
    obtain ⟨ρ, hs', hd⟩ := (hs.smul hE π₀).proof_fresh hE (supp τ)
    obtain ⟨π, hr⟩ := ih (ρ * π₀)
    rw [mul_smul, mul_smul] at hr
    exact ⟨π, Reaches.step (hs'.proof_seq hd o) hr⟩

theorem proof_seq_faults_thr {c : Tree S.R X} {q : LPart 𝔸 W Fml}
    (h : (M.seq Fml).Faults (Tree.thr c) q) : M.Faults c q.1.1 := by
  obtain ⟨t, q', a, κ', hr, rfl, hstep⟩ := h
  obtain ⟨c', w', ht, rfl, hr'⟩ := proof_seq_reaches_thr hr
  obtain ⟨k, v, κ, rfl, rfl⟩ := Tree.proof_thr_eq_node ht.symm
  exact ⟨_, w', ⟨k, v⟩, κ, hr', rfl, Option.map_eq_none_iff.1 hstep⟩

theorem Faults.proof_seq (hE : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Faults c w)
    (τ : Tok 𝔸 Fml) (o : Obs) : (M.seq Fml).Faults (Tree.thr c) ((w, τ), o) := by
  obtain ⟨c', w', a, κ, hr, rfl, hstep⟩ := h
  obtain ⟨π, hr'⟩ := hr.proof_seq hE τ o
  rw [Tree.smul_node, Tree.thr_node] at hr'
  refine ⟨_, _, _, _, hr', rfl, ?_⟩
  show (M.step (π • a) (π • w')).map _ = none
  rw [hE π a w', hstep]
  rfl

theorem proof_seq_blocked_thr {c : Tree S.R X} {q : LPart 𝔸 W Fml}
    (h : (M.seq Fml).Blocked (Tree.thr c) q) : M.Blocked c q.1.1 := by
  obtain ⟨t, q', a, κ', hr, rfl, hstep⟩ := h
  obtain ⟨c', w', ht, rfl, hr'⟩ := proof_seq_reaches_thr hr
  obtain ⟨k, v, κ, rfl, rfl⟩ := Tree.proof_thr_eq_node ht.symm
  obtain ⟨O, hO, hOe⟩ := Option.map_eq_some_iff.1 hstep
  rw [proof_seqSet_eq_empty] at hOe
  exact ⟨_, w', ⟨k, v⟩, κ, hr', rfl, hOe ▸ hO⟩

theorem Blocked.proof_seq (hE : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Blocked c w)
    (τ : Tok 𝔸 Fml) (o : Obs) : (M.seq Fml).Blocked (Tree.thr c) ((w, τ), o) := by
  obtain ⟨c', w', a, κ, hr, rfl, hstep⟩ := h
  obtain ⟨π, hr'⟩ := hr.proof_seq hE τ o
  rw [Tree.smul_node, Tree.thr_node] at hr'
  refine ⟨_, _, _, _, hr', rfl, ?_⟩
  show (M.step (π • a) (π • w')).map _ = some ∅
  rw [hE π a w', hstep]
  show some (seqSet _ ((π • ·) '' ∅)) = some ∅
  rw [Set.image_empty, proof_seqSet_empty]

theorem proof_seq_diverges_thr {c : Tree S.R X} {q : LPart 𝔸 W Fml}
    (h : (M.seq Fml).Diverges (Tree.thr c) q) : M.Diverges c q.1.1 := by
  refine ⟨fun c w => (M.seq Fml).Diverges (Tree.thr c) ((w, q.1.2), q.2), h, fun c w hd => ?_⟩
  rcases hd.unfold with h0 | ⟨B, t, q', hs, hd'⟩
  · exact Or.inl (Tree.thr_injective (𝔸 := 𝔸) (h0.trans Tree.thr_bot.symm))
  · obtain ⟨c', w', rfl, rfl, hs', -⟩ := proof_seq_step_thr hs
    exact Or.inr ⟨B, c', w', hs', hd'⟩

theorem Diverges.proof_seq (hE : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Diverges c w)
    (τ : Tok 𝔸 Fml) (o : Obs) : (M.seq Fml).Diverges (Tree.thr c) ((w, τ), o) := by
  refine ⟨fun t q => ∃ c w, t = Tree.thr c ∧ q = ((w, τ), o) ∧ M.Diverges c w,
    ⟨c, w, rfl, rfl, h⟩, ?_⟩
  rintro _ _ ⟨c, w, rfl, rfl, hd⟩
  rcases hd.unfold with rfl | ⟨B, c', w', hs, hd'⟩
  · exact Or.inl Tree.thr_bot
  · obtain ⟨ρ, hs', hdis⟩ := hs.proof_fresh hE (supp τ)
    exact Or.inr ⟨_, _, _, hs'.proof_seq hdis o, ρ • c', ρ • w', rfl, rfl, hd'.smul hE ρ⟩

theorem proof_seq_exits_thr {c : Tree S.R X} {q q' : LPart 𝔸 W Fml} {B : Finset 𝔸} {x : X}
    (h : (M.seq Fml).Exits (Tree.thr c) q B x q') :
    ∃ w', q' = ((w', q.1.2), q.2) ∧ M.Exits c q.1.1 B x w' ∧ Disjoint B (supp q.1.2) := by
  generalize ht : Tree.thr c = t at h
  induction h generalizing c with
  | ret x q =>
    obtain rfl : c = Tree.ret x := Tree.thr_injective (𝔸 := 𝔸) (ht.trans (Tree.thr_ret x).symm)
    exact ⟨q.1.1, rfl, Exits.ret _ _, Finset.disjoint_empty_left _⟩
  | step hs _ ih =>
    subst ht
    obtain ⟨c₁, w₁, rfl, rfl, hs', hd⟩ := proof_seq_step_thr hs
    obtain ⟨w', rfl, hex, hd'⟩ := ih rfl
    exact ⟨w', rfl, Exits.step hs' hex, Finset.disjoint_union_left.2 ⟨hd, hd'⟩⟩

theorem Exits.proof_seq {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X} (h : M.Exits c w B x w')
    {τ : Tok 𝔸 Fml} (hB : Disjoint B (supp τ)) (o : Obs) :
    (M.seq Fml).Exits (Tree.thr c) ((w, τ), o) B x ((w', τ), o) := by
  induction h with
  | ret x w =>
    rw [Tree.thr_ret]
    exact Exits.ret _ _
  | step hs _ ih =>
    rw [Finset.disjoint_union_left] at hB
    exact Exits.step (hs.proof_seq hB.1 o) (ih hB.2)

theorem proof_seq_exitsTo_thr {c : Tree S.R X} {q : LPart 𝔸 W Fml} {r : Res 𝔸 (X × LPart 𝔸 W Fml)}
    (h : (M.seq Fml).ExitsTo (Tree.thr c) q r) : r ∈ seqSet q {r₀ | M.ExitsTo c q.1.1 r₀} := by
  obtain ⟨B, x, q', hex, rfl⟩ := h
  obtain ⟨w', rfl, hex', hB⟩ := proof_seq_exits_thr hex
  exact ⟨B, x, w', ⟨B, x, w', hex', rfl⟩, hB, rfl⟩

theorem ExitsTo.proof_seq (hE : M.Equivariant) {c : Tree S.R X} {q : LPart 𝔸 W Fml}
    {r : Res 𝔸 (X × LPart 𝔸 W Fml)} (h : r ∈ seqSet q {r₀ | M.ExitsTo c q.1.1 r₀}) :
    (M.seq Fml).ExitsTo (Tree.thr c) q r := by
  obtain ⟨B, x, w', ⟨B₁, x₁, w₁, hex, heq⟩, hB, rfl⟩ := h
  obtain ⟨B₂, x₂, w₂, hex₂, heq₂, hB₂⟩ := hex.exists_rep_disjoint hE (supp q.1.2)
  exact ⟨B₂, x₂, ((w₂, q.1.2), q.2), hex₂.proof_seq hB₂ q.2, Res.proof_mk_lpart q.2 (heq.trans heq₂) hB hB₂⟩

theorem ExitsTo.proof_seq_mk (hE : M.Equivariant) {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsTo c w (Res.mk B (x, w'))) {τ : Tok 𝔸 Fml} (hB : Disjoint B (supp τ)) (o : Obs) :
    (M.seq Fml).ExitsTo (Tree.thr c) ((w, τ), o) (Res.mk B (x, ((w', τ), o))) :=
  ExitsTo.proof_seq hE ⟨B, x, w', h, hB, rfl⟩

theorem proof_out_seq (hE : M.Equivariant) (c : Tree S.R X) (q : LPart 𝔸 W Fml) :
    (M.seq Fml).out (Tree.thr c) q = (M.out c q.1.1).map (seqOut q) := by
  by_cases hf : M.Faults c q.1.1
  · rw [out, out, ite_eq_left (hf.proof_seq hE q.1.2 q.2), ite_eq_left hf]
    rfl
  · rw [out, out, ite_eq_right (mt proof_seq_faults_thr hf), ite_eq_right hf, Option.map_some]
    congr 1
    ext r
    constructor
    · rintro (⟨B, x, q', hex, rfl⟩ | ⟨hd, rfl⟩)
      · obtain ⟨w', rfl, hex', hB⟩ := proof_seq_exits_thr hex
        exact Or.inr ⟨_, rfl, B, x, w', Or.inl ⟨B, x, w', hex', rfl⟩, hB, rfl⟩
      · exact Or.inl ⟨rfl, Or.inr ⟨proof_seq_diverges_thr hd, rfl⟩⟩
    · rintro (⟨rfl, hn⟩ | ⟨r', rfl, hr'⟩)
      · rcases hn with ⟨_, _, _, _, h⟩ | ⟨hd, -⟩
        · cases h
        · exact Or.inr ⟨hd.proof_seq hE q.1.2 q.2, rfl⟩
      · have hr'' : r' ∈ seqSet q {r₀ | M.ExitsTo c q.1.1 r₀} := by
          obtain ⟨B, x, w', hmem, hB, rfl⟩ := hr'
          refine ⟨B, x, w', ?_, hB, rfl⟩
          rcases hmem with ⟨B₁, x₁, w₁, hex, heq⟩ | ⟨-, h⟩
          · exact ⟨B₁, x₁, w₁, hex, Option.some.inj heq⟩
          · cases h
        obtain ⟨B, x, q', hex, rfl⟩ := ExitsTo.proof_seq hE hr''
        exact Or.inl ⟨B, x, q', hex, rfl⟩

end Runs

section Transfer

variable {X : Type u} [Nominal 𝔸 X]

theorem Triple.proof_exits_rep {c : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q)
    {h g w w' : W} (hh : h ∈ P) (hj : Join h g w) {B : Finset 𝔸} {x : X}
    (hex : M.Exits c w B x w') (D : Finset 𝔸) :
    ∃ B₁ x₁ h' w₁, Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧
      Join h' g w₁ ∧ (x₁, h') ∈ Q ∧ Disjoint B₁ D := by
  obtain ⟨B₁, x₁, h', w₁, heq, hB₁g, ⟨sQ, hsQ, hB₁Q⟩, hj', hmem⟩ := (hT h hh g w hj).2 B x w' hex
  obtain ⟨ρ, hfix, hρD⟩ := exists_fresh_perm B₁ (supp g ∪ sQ ∪ (supp (x₁, w₁) \ B₁)) D (by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hB₁g, hB₁Q⟩, Finset.disjoint_sdiff⟩)
  have hg : ρ • g = g := smul_eq_of_fixes_supp fun a ha =>
    hfix a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
  have hres : ρ • Res.mk B₁ (x₁, w₁) = Res.mk B₁ (x₁, w₁) := smul_eq_of_fixes_supp fun a ha =>
    hfix a (by rw [Res.supp_mk] at ha; exact Finset.mem_union_right _ ha)
  rw [Res.smul_mk] at hres
  refine ⟨B₁.map ρ.toEmbedding, ρ • x₁, ρ • h', ρ • w₁, heq.trans hres.symm,
    proof_disjoint_map_of_fixes hB₁g fun a ha =>
      hfix a (Finset.mem_union_left _ (Finset.mem_union_left _ ha)),
    ⟨sQ, hsQ, proof_disjoint_map_of_fixes hB₁Q fun a ha =>
      hfix a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))⟩, ?_, ?_, hρD⟩
  · have := NomSepAlg.join_smul ρ hj'
    rwa [hg] at this
  · exact hsQ.smul_mem (fun a ha =>
      hfix a (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_coe.1 ha)))) hmem

theorem Triple.proof_seq {c : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q) :
    (M.seq Fml).Triple (Tree.thr c) (liftS P) (liftQ Q) := by
  rintro ⟨⟨h, pτ⟩, po⟩ ⟨hp, rfl, rfl⟩ ⟨⟨g, τ⟩, o⟩ ⟨⟨w, qτ⟩, qo⟩ ⟨⟨hjw, hjτ⟩, hjo⟩
  obtain rfl : τ = qτ := join_func (join_comm (join_emp τ)) hjτ
  obtain rfl : qo = o := Obs.join_none_left_iff.1 hjo
  refine ⟨fun hf => (hT h hp g w hjw).1 (proof_seq_faults_thr hf), fun B x q' hex => ?_⟩
  obtain ⟨w', rfl, hex', hBτ⟩ := proof_seq_exits_thr hex
  obtain ⟨B₁, x₁, h', w₁, heq, hB₁g, ⟨sQ, hsQ, hB₁Q⟩, hj', hmem, hB₁τ⟩ :=
    hT.proof_exits_rep hp hjw hex' (supp τ)
  refine ⟨B₁, x₁, ((h', emp), Obs.none), ((w₁, τ), qo), Res.proof_mk_lpart qo heq hBτ hB₁τ, ?_,
    ⟨sQ, supports_liftQ hsQ, hB₁Q⟩, ⟨⟨hj', hjτ⟩, hjo⟩, hmem, rfl, rfl⟩
  rw [supp_lpart, Finset.disjoint_union_right]
  exact ⟨hB₁g, hB₁τ⟩

theorem TripleTotal.proof_seq {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (hT : M.TripleTotal c P Q) : (M.seq Fml).TripleTotal (Tree.thr c) (liftS P) (liftQ Q) := by
  refine ⟨hT.1.proof_seq, ?_⟩
  rintro p ⟨hp, -, -⟩ g q hj
  obtain ⟨h1, h2⟩ := hT.2 p.1.1 hp g.1.1 q.1.1 hj.1.1
  exact ⟨fun hd => h1 (proof_seq_diverges_thr hd), fun hb => h2 (proof_seq_blocked_thr hb)⟩

theorem Ro.proof_seq (hE : M.Equivariant) {c : Tree S.R X} {P : Set W} (h : M.Ro c P) :
    (M.seq Fml).Ro (Tree.thr c) (liftS P) := by
  rintro ⟨⟨h₀, pτ⟩, po⟩ ⟨hp, -, -⟩ ⟨⟨g, gτ⟩, go⟩ ⟨⟨w, τ⟩, o⟩ ⟨⟨hjw, -⟩, -⟩
  obtain ⟨hnf, ⟨hd, hno⟩ | ⟨x, hx, hnd, huniq⟩⟩ := h h₀ hp g w hjw
  · exact ⟨fun hf => hnf (proof_seq_faults_thr hf), Or.inl ⟨hd.proof_seq hE τ o, fun r hr => by
      obtain ⟨B, x, w', hmem, -, -⟩ := proof_seq_exitsTo_thr hr
      exact hno _ hmem⟩⟩
  · refine ⟨fun hf => hnf (proof_seq_faults_thr hf), Or.inr ⟨x,
      hx.proof_seq_mk hE (Finset.disjoint_empty_left _) o, fun hd => hnd (proof_seq_diverges_thr hd),
      fun r hr => ?_⟩⟩
    obtain ⟨B, x', w', hmem, hB, rfl⟩ := proof_seq_exitsTo_thr hr
    exact Res.proof_mk_lpart o (huniq _ hmem) hB (Finset.disjoint_empty_left _)

theorem Det.proof_seq (hE : M.Equivariant) {c : Tree S.R X} {P : Set W} (h : M.Det c P) :
    (M.seq Fml).Det (Tree.thr c) (liftS P) := by
  rintro ⟨⟨h₀, pτ⟩, po⟩ ⟨hp, -, -⟩ ⟨⟨g, gτ⟩, go⟩ ⟨⟨w, τ⟩, o⟩ ⟨⟨hjw, -⟩, -⟩
  obtain ⟨hnf, ⟨hd, hno⟩ | ⟨r₀, hr₀, hnd, huniq⟩⟩ := h h₀ hp g w hjw
  · exact ⟨fun hf => hnf (proof_seq_faults_thr hf), Or.inl ⟨hd.proof_seq hE τ o, fun r hr => by
      obtain ⟨B, x, w', hmem, -, -⟩ := proof_seq_exitsTo_thr hr
      exact hno _ hmem⟩⟩
  · obtain ⟨B₀, ⟨x₀, w₀⟩, rfl, hB₀⟩ := Res.exists_rep_disjoint r₀ (supp τ)
    refine ⟨fun hf => hnf (proof_seq_faults_thr hf), Or.inr ⟨_, hr₀.proof_seq_mk hE hB₀ o,
      fun hd => hnd (proof_seq_diverges_thr hd), fun r hr => ?_⟩⟩
    obtain ⟨B, x', w', hmem, hB, rfl⟩ := proof_seq_exitsTo_thr hr
    exact Res.proof_mk_lpart o (huniq _ hmem) hB hB₀

theorem Nb.proof_seq (hE : M.Equivariant) {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    (h : M.Nb D₀ c P) : (M.seq Fml).Nb D₀ (Tree.thr c) (liftS P) := by
  rintro ⟨⟨h₀, pτ⟩, po⟩ ⟨hp, rfl, rfl⟩ ⟨⟨g, τ⟩, o⟩ ⟨⟨w, qτ⟩, qo⟩ ⟨⟨hjw, hjτ⟩, hjo⟩
  obtain rfl : τ = qτ := join_func (join_comm (join_emp τ)) hjτ
  obtain rfl : qo = o := Obs.join_none_left_iff.1 hjo
  obtain ⟨hnf, hsome, hex⟩ := h h₀ hp g w hjw
  have e1 : supp (𝔸 := 𝔸) (((h₀, emp), Obs.none) : LPart 𝔸 W Fml) = supp h₀ := by
    rw [supp_lpart, NomSepAlg.supp_emp, Finset.union_empty]
  refine ⟨fun hf => hnf (proof_seq_faults_thr hf), ?_, fun B x q' hx hB => ?_⟩
  · rcases hsome with hd | ⟨r₀, hr₀⟩
    · exact Or.inl (hd.proof_seq hE τ qo)
    · obtain ⟨B₀, ⟨x₀, w₀⟩, rfl, hB₀⟩ := Res.exists_rep_disjoint r₀ (supp τ)
      exact Or.inr ⟨_, hr₀.proof_seq_mk hE hB₀ qo⟩
  · obtain ⟨w', rfl, hx', hBτ⟩ := proof_seq_exits_thr hx
    rw [e1, supp_lpart, ← Finset.union_assoc, Finset.disjoint_union_right] at hB
    obtain ⟨h', hj', hs'⟩ := hex B x w' hx' hB.1
    refine ⟨((h', emp), Obs.none), ⟨⟨hj', hjτ⟩, hjo⟩, ?_⟩
    rw [e1]
    have e2 : supp (𝔸 := 𝔸) (x, (((h', emp), Obs.none) : LPart 𝔸 W Fml)) = supp (x, h') := by
      rw [supp_prod, supp_lpart, NomSepAlg.supp_emp, Finset.union_empty, supp_prod]
    rw [e2]
    exact hs'

end Transfer

section Local

variable {k : S.Kind} {v : S.Arg k}

theorem PersAct.proof_seq (ha : M.PersAct ⟨k, v⟩) :
    (M.seq Fml).PersAct (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) := by
  have hW : NomSepAlg.W1 𝔸 (Tok 𝔸 Fml) := prodAlg_W1 FMap.w1 (prodAlg_W1 FMap.w1 FMap.w1)
  have h0' : ∀ {h : LPart 𝔸 W Fml}, (M.seq Fml).step ⟨.inl k, v⟩ h ≠ none →
      M.step ⟨k, v⟩ h.1.1 ≠ none := fun h0 e => h0 (Option.map_eq_none_iff.2 e)
  refine ⟨fun h0 hj e => ha.safe (h0' h0) hj.1.1 (Option.map_eq_none_iff.1 e), ?_, ?_⟩
  · intro h g w O B b w' h0 hj hstep hmem hsub hda hdw
    obtain ⟨O₀, hO₀, rfl⟩ := Option.map_eq_some_iff.1 hstep
    obtain ⟨w₀, rfl, hmem₀, hsub₀, hdw₀, -⟩ := proof_of_mem_seqSet hmem hsub hdw
    obtain ⟨h', hj'⟩ := ha.frame (h0' h0) hj.1.1 hO₀ hmem₀ hsub₀
      (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw₀
    exact ⟨((h', h.1.2), h.2), ⟨hj', hj.1.2⟩, hj.2⟩
  · intro h g w O B b w' h' g₂ w₂ w₂' h0 hj hstep hmem hsub hda hdw hj' hj₂ hj₂' hd
    obtain ⟨O₀, hO₀, rfl⟩ := Option.map_eq_some_iff.1 hstep
    obtain ⟨w₀, rfl, hmem₀, hsub₀, hdw₀, hBτ⟩ := proof_of_mem_seqSet hmem hsub hdw
    have eτ : h'.1.2 = h.1.2 := join_cancel hj'.1.2 hj.1.2
    have eo : h'.2 = h.2 := join_cancel hj'.2 hj.2
    obtain ⟨O₂, hO₂, hmem₂⟩ := ha.move (h0' h0) hj.1.1 hO₀ hmem₀ hsub₀
      (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw₀ hj'.1.1 hj₂.1.1 hj₂'.1.1
      (hd.mono_right (supp_map_subset (fun q : LPart 𝔸 W Fml => q.1.1) (fun _ _ => rfl) g₂))
    have e₂ : w₂' = ((w₂'.1.1, w₂.1.2), w₂.2) :=
      Prod.ext (Prod.ext rfl (join_func hj₂'.1.2 (eτ ▸ hj₂.1.2))) (join_func hj₂'.2 (eo ▸ hj₂.2))
    refine ⟨seqSet w₂ O₂, ?_, ?_⟩
    · show (M.step ⟨k, v⟩ w₂.1.1).map _ = _
      rw [hO₂]
      rfl
    · rw [e₂]
      refine ⟨B, b, w₂'.1.1, hmem₂, ?_, rfl⟩
      rw [hW _ _ _ hj₂.1.2, Finset.disjoint_union_right]
      refine ⟨hBτ.mono_right ?_, hd.mono_right
        (supp_map_subset (fun q : LPart 𝔸 W Fml => q.1.2) (fun _ _ => rfl) g₂)⟩
      rw [hW _ _ _ hj.1.2]
      exact Finset.subset_union_left

theorem LocalAct.proof_seq (ha : M.LocalAct ⟨k, v⟩) :
    (M.seq Fml).LocalAct (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) := by
  have hp := PersAct.proof_seq (Fml := Fml) ha.persAct
  refine ⟨hp.safe, hp.frame, ?_⟩
  intro h g w O B b w' h' g₂ w₂ h0 hj hstep hmem hsub hda hdw hj' hj₂ hd
  obtain ⟨O₀, hO₀, rfl⟩ := Option.map_eq_some_iff.1 hstep
  obtain ⟨w₀, rfl, hmem₀, hsub₀, hdw₀, -⟩ := proof_of_mem_seqSet hmem hsub hdw
  obtain ⟨w₂₀, O₂, hj₂₀, -, -⟩ := ha.move
    (fun e => h0 (Option.map_eq_none_iff.2 e)) hj.1.1 hO₀ hmem₀ hsub₀
    (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw₀ hj'.1.1 hj₂.1.1
    (hd.mono_right (supp_map_subset (fun q : LPart 𝔸 W Fml => q.1.1) (fun _ _ => rfl) g₂))
  have eτ : h'.1.2 = h.1.2 := join_cancel hj'.1.2 hj.1.2
  have eo : h'.2 = h.2 := join_cancel hj'.2 hj.2
  have hj₂' : Join h' g₂ ((w₂₀, w₂.1.2), w₂.2) :=
    ⟨⟨hj₂₀, eτ ▸ hj₂.1.2⟩, eo ▸ hj₂.2⟩
  obtain ⟨O₂', hO₂', hmem₂'⟩ := hp.move h0 hj hstep hmem hsub hda hdw hj' hj₂ hj₂' hd
  exact ⟨_, O₂', hj₂', hO₂', hmem₂'⟩

theorem proof_seq_localAct_thrNode (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k) :
    (M.seq Fml).LocalAct (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) where
  safe h0 := (h0 rfl).elim
  frame h0 := (h0 rfl).elim
  move h0 := (h0 rfl).elim

theorem proof_seq_persAct_thrNode (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k) :
    (M.seq Fml).PersAct (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) :=
  (proof_seq_localAct_thrNode k v).persAct

theorem proof_seq_persAct (h : ∀ a, M.PersAct a) (a : (thrSig 𝔸 S).Act) : (M.seq Fml).PersAct a := by
  obtain ⟨k, v⟩ := a
  cases k with
  | inl k => exact PersAct.proof_seq (h ⟨k, v⟩)
  | inr k => exact proof_seq_persAct_thrNode k v

theorem proof_seq_localAct (h : ∀ a, M.LocalAct a) (a : (thrSig 𝔸 S).Act) : (M.seq Fml).LocalAct a := by
  obtain ⟨k, v⟩ := a
  cases k with
  | inl k => exact LocalAct.proof_seq (h ⟨k, v⟩)
  | inr k => exact proof_seq_localAct_thrNode k v

end Local

end Machine

end SSA
