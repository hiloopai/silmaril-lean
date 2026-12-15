module

public import Silmaril.SSA.Krishnaswami.Seg.SegIn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegRet.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Seg

variable {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L] {E : NEnv 𝔸 P L}

theorem NMoves.proof_exists_marked {m : Mark} {p p' : P} {N : Finset 𝔸} (h : NMoves E m p N p')
    (hm : m.marked = true) :
    ∃ m₁ N₁ p₁ N₀ p₂ m₂ N₂, NMoves E m₁ p N₁ p₁ ∧ E.move p₁ N₀ true p₂ ∧
      NMoves E m₂ p₂ N₂ p' := by
  induction h with
  | refl p => simp at hm
  | @head b p p₁ p₂ N N' m hmv nm ih =>
    cases b with
    | true => exact ⟨1, ∅, p, N, p₁, m, N', NMoves.refl p, hmv, nm⟩
    | false =>
      obtain ⟨m₁, N₁, q₁, N₀, q₂, m₂, N₂, h1, h2, h3⟩ := ih (by simpa using hm)
      exact ⟨_, _, q₁, N₀, q₂, m₂, N₂, NMoves.head hmv h1, h2, h3⟩

end Seg

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem AExits.proof_ret_moves (hN : E.Named G) {D : Finset 𝔸} {t : Tree S.R X} {h h' : W}
    {s s' : E.marks.Q} {B N : Finset 𝔸} {x' : X} (e : M.AExits E.marks D t h s B N x' h' s') :
    ∀ {x : X}, t = Tree.ret x → G ∪ supp h ⊆ D →
      ∀ hs : Supports (↑D : Set 𝔸) (s : E.Q × Seg.Mark).1,
      B = ∅ ∧ x' = x ∧ h' = h ∧ ∃ (q' : E.FsQ) (m : Seg.Mark),
        q'.1 = (s' : E.Q × Seg.Mark).1 ∧
        (s' : E.Q × Seg.Mark).2 = (s : E.Q × Seg.Mark).2 * m ∧
        Seg.NMoves (E.nenv hN) m (h, Env.FsQ.of (s : E.Q × Seg.Mark).1 hs) N (h, q') := by
  induction e with
  | ret D x₀ h q =>
    intro x ht _ hs
    exact ⟨rfl, Tree.ret_inj ht, rfl, _, 1, rfl, (mul_one _).symm, Seg.NMoves.refl _⟩
  | step _ hs _ _ _ _ =>
    intro x ht
    subst ht
    exact (M.not_step_ret hs).elim
  | @move D c h w h'' q q' q'' B N N' x₀ acc hm hj hd hdh _ ih =>
    intro x ht hD hs
    have hs₁ : Supports (↑(D ∪ N) : Set 𝔸) (q' : E.Q × Seg.Mark).1 :=
      hN.made D _ N acc _ (Finset.union_subset_left hD) hs hm.1
    obtain ⟨rfl, rfl, rfl, q₂, m, hq₂, hmk, nm⟩ :=
      ih ht (hD.trans Finset.subset_union_left) hs₁
    refine ⟨rfl, rfl, rfl, q₂, ⟨true, acc⟩ * m, hq₂, ?_, Seg.NMoves.head ?_ nm⟩
    · exact hmk.trans ((congrArg (· * m) hm.2).trans (mul_assoc _ _ _))
    · refine ⟨rfl, hm.1, ⟨w, hj⟩, hd.mono_right ?_⟩
      rw [supp_prod]
      exact Finset.union_subset (Finset.union_subset_left hD)
        (Finset.union_subset (Finset.union_subset_right hD) (Env.FsQ.supp_of_subset _ hs))

theorem ARuns.proof_of_ret_eq {E : Env 𝔸 W} {D : Finset 𝔸} {t c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D t h q B N c' h' q') :
    ∀ {x : X}, t = Tree.ret x → B = ∅ ∧ c' = Tree.ret x ∧ h' = h := by
  induction r with
  | refl D c h q => exact fun ht => ⟨rfl, ht, rfl⟩
  | step _ hs _ _ _ _ =>
    intro x ht
    subst ht
    exact (M.not_step_ret hs).elim
  | move _ _ _ _ _ ih => exact fun ht => ih ht

theorem proof_moves_run (hN : E.Named G) (x : X) {m : Seg.Mark} {p p' : W × E.FsQ} {N : Finset 𝔸}
    (nm : Seg.NMoves (E.nenv hN) m p N p') :
    ∀ (π : FinPerm 𝔸), (∀ a ∈ G, π a = a) → ∀ D : Finset 𝔸, G ∪ supp (π • p) ⊆ D →
      ∀ m₁ : Seg.Mark, ∃ (N' : Finset 𝔸) (ρ : FinPerm 𝔸), (∀ a ∈ G, ρ a = a) ∧
        (ρ • p').1 = (π • p).1 ∧
        M.AExits E.marks D (Tree.ret x) (π • p).1 (E.withMarks (π • p).2.1 m₁) ∅ N' x (π • p).1
          (E.withMarks (ρ • p').2.1 (m₁ * m)) ∧
        Res.mk N' (Seg.Pt.pt.{u}, ρ • p') = π • Res.mk N (Seg.Pt.pt.{u}, p') := by
  induction nm with
  | refl p =>
    intro π hπ D hD m₁
    refine ⟨∅, π, hπ, rfl, ?_, ?_⟩
    · rw [mul_one]
      exact AExits.ret D x _ _
    · rw [Res.smul_mk, Finset.map_empty]
      rfl
  | @head b p p₁ p₂ N N' m hm nm' ih =>
    intro π hπ D hD m₁
    have hm' : Env.posMove E G (π • p) (N.map π.toEmbedding) b (π • p₁) :=
      (E.nenv hN).move_eqv π hπ _ _ _ _ hm
    obtain ⟨σ, hσ, hσD⟩ :=
      exists_fresh_perm (N.map π.toEmbedding) (G ∪ supp (π • p)) D hm'.2.2.2
    have hσG : ∀ a ∈ G, σ a = a := fun a ha => hσ a (Finset.mem_union_left _ ha)
    have hσp : σ • π • p = π • p :=
      smul_eq_of_fixes_supp fun a ha => hσ a (Finset.mem_union_right _ ha)
    have hm'' : Env.posMove E G (π • p) ((N.map π.toEmbedding).map σ.toEmbedding) b
        ((σ * π) • p₁) := by
      have := (E.nenv hN).move_eqv σ hσG _ _ _ _ hm'
      rw [hσp, ← mul_smul] at this
      exact this
    have hσπ : ∀ a ∈ G, (σ * π) a = a := fun a ha => by
      rw [FinPerm.mul_apply, hπ a ha, hσG a ha]
    have hmade := (E.nenv hN).made _ _ _ _ hm''
    obtain ⟨N'', ρ, hρ, hρ1, e, hcl⟩ := ih (σ * π) hσπ
      (D ∪ (N.map π.toEmbedding).map σ.toEmbedding) (by
        intro a ha
        have h1 := @hmade a
        have h2 := @hD a
        simp only [Finset.mem_union] at ha h1 h2 ⊢
        tauto) (m₁ * ⟨true, b⟩)
    obtain ⟨w, hw⟩ := hm''.2.2.1
    refine ⟨(N.map π.toEmbedding).map σ.toEmbedding ∪ N'', ρ, hρ, hρ1.trans hm''.1, ?_, ?_⟩
    · rw [hm''.1, mul_assoc] at e
      refine AExits.move (E := E.marks)
        (q' := E.withMarks ((σ * π) • p₁).2.1 (m₁ * ⟨true, b⟩)) ⟨hm''.2.1, rfl⟩ hw hσD ?_ e
      refine hm''.2.2.2.mono_right fun a ha => ?_
      have : supp (𝔸 := 𝔸) (π • p) = supp (π • p).1 ∪ supp (π • p).2 := supp_prod _ _
      rw [this]
      exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
    · have h1 : Res.mk ((N.map π.toEmbedding).map σ.toEmbedding ∪ N'') (Seg.Pt.pt.{u}, ρ • p₂) =
          σ • π • Res.mk (N ∪ N') (Seg.Pt.pt.{u}, p₂) := by
        rw [← Res.nu_mk, hcl, mul_smul, ← Res.nu_mk N N', Seg.smul_nu, Seg.smul_nu]
      rw [h1]
      refine smul_eq_of_fixes_supp fun a ha => hσ a ?_
      have h2 := supp_smul_subset ha
      rw [Res.supp_mk, supp_prod, Seg.supp_pt, Finset.empty_union] at h2
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h2
      have h5 := (Seg.NMoves.head hm nm').made h3
      have h6 : π⁻¹ a ∈ G ∪ supp p := by
        simp only [Finset.mem_union] at h4 h5 ⊢
        tauto
      rcases Finset.mem_union.1 h6 with h7 | h7
      · refine Finset.mem_union_left _ ?_
        have := hπ _ h7
        rw [FinPerm.apply_inv_self] at this
        rw [this]
        exact h7
      · exact Finset.mem_union_right _ (mem_supp_smul.2 h7)

theorem proof_segFam_ret (hN : E.Named G) (x : X) (p : W × E.FsQ) :
    M.segFam E G (FsTree.ret x : FsTree 𝔸 S X) p =
      ((Seg.segN.{_, u} 𝔸 (E.nenv hN)).ret x).1.1 p := by
  rw [Seg.segN_ret_run]
  obtain ⟨h, q⟩ := p
  have hK : G ∪ supp h ⊆ segKnown G (FsTree.ret x : FsTree 𝔸 S X) (h, q) := fun a ha => by
    simp only [segKnown, Finset.mem_union] at ha ⊢
    tauto
  have hKq : Supports (↑(segKnown G (FsTree.ret x : FsTree 𝔸 S X) (h, q)) : Set 𝔸) q.1 :=
    (aKnown_plain hN (FsTree.ret x : FsTree 𝔸 S X) (h, q) subset_rfl).state
  have hKx : supp x ⊆ segKnown G (FsTree.ret x : FsTree 𝔸 S X) (h, q) :=
    (aKnown_plain hN (FsTree.ret x : FsTree 𝔸 S X) (h, q) subset_rfl).supp_ret
  have hKp' : G ∪ supp (h, q) ⊆ segKnown G (FsTree.ret x : FsTree 𝔸 S X) (h, q) :=
    fun a ha => by
      rw [supp_prod] at ha
      simp only [segKnown, Finset.mem_union] at ha ⊢
      tauto
  have hKp : G ∪ supp ((1 : FinPerm 𝔸) • (h, q)) ⊆
      segKnown G (FsTree.ret x : FsTree 𝔸 S X) (h, q) := by
    rw [one_smul]
    exact hKp'
  have hx : ∀ π : FinPerm 𝔸, (∀ a ∈ supp x, π a = a) → ∀ z : Seg.Pt.{u},
      π • (fun _ : Seg.Pt.{u} => x) z = (fun _ : Seg.Pt.{u} => x) (π • z) :=
    fun π hπ _ => smul_eq_of_fixes_supp hπ
  -- a run of `ret x` from the mark `1`, as moves
  have run_moves : ∀ {B N : Finset 𝔸} {x' : X} {h' : W} {q' : E.FsQ} {m : Seg.Mark},
      M.AExits E.marks (segKnown G (FsTree.ret x : FsTree 𝔸 S X) (h, q)) (Tree.ret x) h
        (E.withMarks q.1 1) B N x' h' (E.withMarks q'.1 m) →
      B = ∅ ∧ x' = x ∧ h' = h ∧ Seg.NMoves (E.nenv hN) m (h, q) N (h, q') ∧
        Disjoint N (supp x) := by
    intro B N x' h' q' m e
    obtain ⟨hB, hx', hh', q₂, m', hq₂, hm', nm⟩ := e.proof_ret_moves hN rfl hK hKq
    obtain rfl : q₂ = q' := Subtype.ext hq₂
    obtain rfl : m = m' := hm'.trans (one_mul m')
    exact ⟨hB, hx', hh', nm, e.names_disjoint.mono_right hKx⟩
  -- moves, as a run of `ret x` from the mark `1`
  have moves : ∀ {m : Seg.Mark} {N : Finset 𝔸} {p' : W × E.FsQ},
      Seg.NMoves (E.nenv hN) m (h, q) N p' → ∃ (N' : Finset 𝔸) (q'' : E.FsQ),
        M.AExits E.marks (segKnown G (FsTree.ret x : FsTree 𝔸 S X) (h, q)) (Tree.ret x) h
          (E.withMarks q.1 1) ∅ N' x h (E.withMarks q''.1 m) ∧
        Res.mk N' (Seg.Pt.pt.{u}, (h, q'')) = Res.mk N (Seg.Pt.pt.{u}, p') := by
    intro m N p' nm
    obtain ⟨N', ρ, -, hρ1, e, hcl⟩ := proof_moves_run (M := M) hN x nm 1 (fun _ _ => rfl) _ hKp 1
    rw [one_smul, one_mul] at e
    rw [one_smul] at hcl hρ1
    refine ⟨N', (ρ • p').2, e, ?_⟩
    rw [← hcl]
    exact congrArg (fun z => Res.mk N' (Seg.Pt.pt.{u}, z)) (Prod.ext hρ1.symm rfl)
  refine Seg.Obs.ext' (fun m o => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨B, N, x', h', q', e, rfl⟩
      obtain ⟨rfl, rfl, rfl, nm, hdis⟩ := run_moves e
      refine ⟨N, (h', q'), nm, ?_⟩
      rw [Seg.kmap_mk hx hdis, Finset.empty_union]
    · rintro ⟨N, p', nm, rfl⟩
      obtain ⟨N', q'', e, hcl⟩ := moves nm
      refine ⟨∅, N', x, h, q'', e, ?_⟩
      rw [← hcl, Seg.kmap_mk hx (e.names_disjoint.mono_right hKx), Finset.empty_union]
  · constructor
    · rintro ⟨B, N, c', h', q', r, hd⟩
      obtain ⟨rfl, rfl, rfl⟩ := r.proof_of_ret_eq rfl
      rcases hd with rfl | ⟨hd, -⟩
      · obtain ⟨m, hm⟩ := (r.exits rfl).to_marks
        have e := hm 1
        rw [one_mul] at e
        obtain ⟨-, -, -, nm, -⟩ := run_moves e
        exact ⟨m, N, (h', q'), nm, rfl⟩
      · exact (ADiv.not_ret hd).elim
    · rintro ⟨m, N, p', nm, rfl⟩
      obtain ⟨N', q'', e, hcl⟩ := moves nm
      refine ⟨∅, N', Tree.ret x, h, q'', e.of_marks.runs, Or.inl ?_⟩
      exact (congrArg (Seg.rmap (fun z : Seg.Pt.{u} × (W × E.FsQ) =>
        (Sum.inl z.2.2 : E.FsQ ⊕ E.FsQ)) (fun _ _ => rfl)) hcl).symm
  · constructor
    · intro hi
      refine ⟨fun p => ∃ D : Finset 𝔸, G ∪ supp p ⊆ D ∧ M.AInfs E D (Tree.ret x) p.1 p.2.1,
        ⟨_, hKp', hi⟩, ?_⟩
      rintro ⟨h, q⟩ ⟨D, hD, hi⟩
      obtain ⟨B, N, c₁, h₁, q₁, N₀, q₂, w, r, hmv, hj, hd, hdh, hi'⟩ := hi.unfold
      obtain ⟨rfl, rfl, rfl⟩ := r.proof_of_ret_eq rfl
      rw [supp_prod] at hD
      have hq : Supports (↑D : Set 𝔸) q.1 := fun π hπ => q.supports π fun a ha =>
        hπ a (Finset.mem_coe.2 (hD (by simp [Finset.mem_coe.1 ha])))
      obtain ⟨m, hm⟩ := (r.exits rfl).to_marks
      obtain ⟨-, -, -, q₁', m', hq₁', -, nm⟩ := (hm 1).proof_ret_moves hN rfl
        (fun a ha => hD (by simp only [Finset.mem_union] at ha ⊢; tauto)) hq
      have hq₁' : q₁'.1 = q₁ := hq₁'
      have hq₁s : Supports (↑(D ∪ N) : Set 𝔸) q₁'.1 := by
        rw [hq₁']
        exact r.state_supports (hN.mono (Finset.union_subset_left hD)) hq
      have hq₂s : Supports (↑(D ∪ N ∪ N₀) : Set 𝔸) q₂ :=
        hN.made (D ∪ N) q₁ N₀ true q₂ (fun a ha => by
          have := @hD a
          simp only [Finset.mem_union] at this ⊢
          tauto) (by rw [← hq₁']; exact hq₁s) hmv
      have pm : Env.posMove E G (h₁, q₁') N₀ true (h₁, Env.FsQ.of q₂ hq₂s) := by
        refine ⟨rfl, by rw [hq₁']; exact hmv, ⟨w, hj⟩, ?_⟩
        rw [Finset.union_empty] at hd
        refine hd.mono_right fun a ha => ?_
        rw [supp_prod] at ha
        have h1 := @hD a
        have h2 : a ∈ supp q₁' → a ∈ D ∪ N := fun h => Env.FsQ.supp_subset hq₁s h
        simp only [Finset.mem_union] at ha h1 h2 ⊢
        tauto
      refine ⟨m' * (⟨true, true⟩ * 1), N ∪ (N₀ ∪ ∅), (h₁, Env.FsQ.of q₂ hq₂s),
        nm.trans (Seg.NMoves.head pm (Seg.NMoves.refl _)), by simp, D ∪ ∅ ∪ N ∪ N₀, ?_, hi'⟩
      intro a ha
      rw [supp_prod] at ha
      have h1 := @hD a
      have h2 : a ∈ supp (Env.FsQ.of q₂ hq₂s) → a ∈ D ∪ N ∪ N₀ :=
        fun h => Env.FsQ.supp_of_subset q₂ hq₂s h
      simp only [Finset.mem_union] at ha h1 h2 ⊢
      tauto
    · intro hi
      refine AInfs.coind (fun D c h q => c = Tree.ret x ∧ ∃ p : W × E.FsQ, p.1 = h ∧ p.2.1 = q ∧
        G ∪ supp p ⊆ D ∧ Seg.NMInf (E.nenv hN) p)
        ⟨rfl, (h, q), rfl, rfl, hKp', hi⟩ ?_
      rintro D c h q ⟨rfl, p, rfl, rfl, hD, hi⟩
      obtain ⟨m, N, p', nm, hmk, hi'⟩ := hi.unfold
      obtain ⟨m₁, N₁, p₁, N₀, p₂, m₂, N₂, nm₁, hmv, nm₂⟩ := nm.proof_exists_marked hmk
      obtain ⟨N', ρ, hρ, hρ1, e, -⟩ := proof_moves_run (M := M) hN x nm₁ 1 (fun _ _ => rfl) D
        (by rw [one_smul]; exact hD) 1
      rw [one_smul] at e hρ1
      have hmv' : Env.posMove E G (ρ • p₁) (N₀.map ρ.toEmbedding) true (ρ • p₂) :=
        (E.nenv hN).move_eqv ρ hρ _ _ _ _ hmv
      obtain ⟨σ, hσ, hσD⟩ := exists_fresh_perm (N₀.map ρ.toEmbedding) (G ∪ supp (ρ • p₁))
        (D ∪ ∅ ∪ N') hmv'.2.2.2
      have hσG : ∀ a ∈ G, σ a = a := fun a ha => hσ a (Finset.mem_union_left _ ha)
      have hmv'' : Env.posMove E G (ρ • p₁) ((N₀.map ρ.toEmbedding).map σ.toEmbedding) true
          (σ • ρ • p₂) := by
        have := (E.nenv hN).move_eqv σ hσG _ _ _ _ hmv'
        rw [smul_eq_of_fixes_supp (x := ρ • p₁) fun a ha =>
          hσ a (Finset.mem_union_right _ ha)] at this
        exact this
      obtain ⟨w, hw⟩ := hmv''.2.2.1
      have hsub : supp (ρ • p₁) ⊆ D ∪ N' := by
        have hp : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod _ _
        have hq : Supports (↑D : Set 𝔸) p.2.1 := fun π hπ => p.2.supports π fun a ha =>
          hπ a (Finset.mem_coe.2 (hD (by rw [hp]; simp [Finset.mem_coe.1 ha])))
        have h1 : supp (ρ • p₁).2 ⊆ D ∪ N' := Env.FsQ.supp_subset
          ((Env.supports_marks _).1 (e.state_supports
            (hN.marks.mono (Finset.union_subset_left hD)) ((Env.supports_marks 1).2 hq)))
        have h2 : supp (𝔸 := 𝔸) (ρ • p₁) = supp (ρ • p₁).1 ∪ supp (ρ • p₁).2 := supp_prod _ _
        rw [h2, hρ1]
        refine Finset.union_subset (fun a ha => ?_) h1
        exact Finset.mem_union_left _ (hD (by rw [hp]; simp [ha]))
      refine ⟨∅, N', Tree.ret x, p.1, (ρ • p₁).2.1, _, (σ • ρ • p₂).2.1, w,
        e.of_marks.runs, hmv''.2.1, by rw [← hρ1]; exact hw, hσD, ?_, rfl, σ • ρ • p₂,
        hmv''.1.trans hρ1, rfl, ?_,
        ((Seg.NMInf.of_moves nm₂ hi').smul hρ).smul hσG⟩
      · rw [← hρ1]
        refine hmv''.2.2.2.mono_right fun a ha => ?_
        have : supp (𝔸 := 𝔸) (ρ • p₁) = supp (ρ • p₁).1 ∪ supp (ρ • p₁).2 := supp_prod _ _
        rw [this]
        exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
      · intro a ha
        have h1 := @hD a
        have h2 : supp (σ • ρ • p₂) ⊆ G ∪ (supp (ρ • p₁) ∪
            (N₀.map ρ.toEmbedding).map σ.toEmbedding) := (E.nenv hN).made _ _ _ _ hmv''
        have h3 := @hsub a
        have h4 := @h2 a
        simp only [Finset.mem_union] at ha h1 h3 h4 ⊢
        grind

end Machine

end SSA
