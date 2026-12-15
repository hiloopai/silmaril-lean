module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed6.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

theorem Env.proof_still_named {g : Part 𝔸 W Fml} {G : Finset 𝔸} (hg : supp g ⊆ G) :
    (Env.still X g).Named G where
  part _ hπ _ := (smul_eq_of_fixes_supp fun a ha => hπ a (hg ha)).symm
  move _ _ _ _ _ _ _ _ h := h.elim
  known _ _ _ _ _ _ h := h.elim
  made _ _ _ _ _ _ _ _ _ h := h.elim
  fresh _ _ _ _ _ _ h := h.elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_estep_still_iff {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × PUnit.{u + 1}} :
    (sys M sem (Env.still X g)).step s s' ↔ ∃ B, GStep M sem g s.1 s.2.1 B s'.1 s'.2.1 := by
  constructor
  · intro h
    cases h with
    | mk hF hs hd => exact ⟨_, GStep.mk hF hs hd⟩
  · rintro ⟨B, h⟩
    obtain ⟨D, σ, u⟩ := s
    obtain ⟨D', σ', u'⟩ := s'
    cases h with
    | mk hF hs hd => exact EStep.mk (part := (Env.still X g).part) (q := u) hF hs hd

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_reach_still_iff {u u' : PUnit.{u + 1}} :
    (sys M sem (Env.still X g)).Reach (D, σ, u) (D', σ', u') ↔
      ∃ B, RunG M sem g D σ B D' σ' := by
  constructor
  · intro h
    have key : ∀ s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × PUnit.{u + 1},
        (sys M sem (Env.still X g)).Reach (D, σ, u) s' →
          ∃ B, RunG M sem g D σ B s'.1 s'.2.1 := by
      intro s' h
      induction h with
      | refl => exact ⟨∅, RunG.refl D σ⟩
      | tail _ ht ih =>
        obtain ⟨B, hr⟩ := ih
        rcases ht with hs | ⟨acc, hm⟩
        · obtain ⟨B', hg⟩ := proof_estep_still_iff.1 hs
          exact ⟨B ∪ B', hr.trans (RunG.single hg)⟩
        · cases hm with
          | mk _ hmv _ _ _ => exact hmv.elim
    exact key _ h
  · rintro ⟨B, h⟩
    induction h with
    | refl D σ => exact Sys.Reach.refl _
    | @step D D₁ D' σ σ₁ σ' B B' hs _ ih =>
      exact (Sys.Reach.step ((proof_estep_still_iff (s := (D, σ, u)) (s' := (D₁, σ₁, u))).2
        ⟨B, hs⟩)).trans ih

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_div_still_iff {u : PUnit.{u + 1}} :
    (sys M sem (Env.still X g)).Div (D, σ, u) ↔ DivG M sem g D σ := by
  constructor
  · rintro ⟨I, hI, hstep⟩
    refine ⟨fun D σ => I (D, σ, PUnit.unit), hI, fun D σ h => ?_⟩
    rcases hstep _ h with hb | ⟨⟨D', σ', u'⟩, hs, hI'⟩
    · exact Or.inl hb
    · obtain ⟨B, hg⟩ := proof_estep_still_iff.1 hs
      exact Or.inr ⟨B, D', σ', hg, hI'⟩
  · rintro ⟨I, hI, hstep⟩
    refine ⟨fun s => I s.1 s.2.1, hI, fun s h => ?_⟩
    rcases hstep _ _ h with hb | ⟨B, D', σ', hg, hI'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨(D', σ', PUnit.unit), proof_estep_still_iff.2 ⟨B, hg⟩, hI'⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_ends_still_iff {u u' : PUnit.{u + 1}} :
    Ends M sem (Env.still X g) D σ u σ' u' ↔
      σ'.pool.dom = ∅ ∧ ∃ B D', RunG M sem g D σ B D' σ' := by
  constructor
  · rintro ⟨h0, D', hr⟩
    obtain ⟨B, h⟩ := proof_reach_still_iff.1 hr
    exact ⟨h0, B, D', h⟩
  · rintro ⟨h0, B, D', h⟩
    exact ⟨h0, D', proof_reach_still_iff.2 ⟨B, h⟩⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_divAt_still_iff {u u' : PUnit.{u + 1}} :
    DivAt M sem (Env.still X g) D σ u u' ↔ DivG M sem g D σ := by
  constructor
  · rintro ⟨D', σ', hr, hd⟩
    obtain ⟨B, h⟩ := proof_reach_still_iff.1 hr
    exact DivG.of_run h (proof_div_still_iff.1 hd)
  · intro h
    exact ⟨D, σ, Sys.Reach.refl _, proof_div_still_iff.2 h⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_not_infs_still {u : PUnit.{u + 1}} : ¬ Infs M sem (Env.still X g) D σ u := by
  intro h
  obtain ⟨s₁, s₂, -, hm, -⟩ := Sys.Inf.unfold h
  cases hm with
  | mk _ hmv _ _ _ => exact hmv.elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem RunG.proof_disjoint {B : Finset 𝔸} (h : RunG M sem g D σ B D' σ') : Disjoint B D := by
  induction h with
  | refl => exact Finset.disjoint_empty_left _
  | step hs hr ih =>
    have hsub := (RunG.single hs).subset
    cases hs with
    | mk _ _ hd =>
      exact Finset.disjoint_union_left.2
        ⟨hd.mono_right Finset.subset_union_left, ih.mono_right hsub⟩

theorem RunG.proof_res_eq (hI : M.NoInvent) (hR : Rel M sem t₀ g D σs w σ) (hw : supp w ⊆ D)
    {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') (h0 : σ'.pool.dom = ∅) {x : X}
    {p : Part 𝔸 W Fml} (hout : σ'.out.val t₀ = some (x, p)) {τ' : Tok 𝔸 Fml}
    (hF' : FitsAt sem σ' g (w', τ')) :
    Res.mk B (x, w') = Res.mk (supp (x, w') \ D) (x, w') := by
  obtain ⟨σs', w'', hR', hex⟩ := Rel.run_back hrun _ _ hR
  obtain ⟨τ'', e⟩ := hR'.whole_eq hF'
  obtain ⟨rfl, -⟩ := Prod.mk.inj e
  have hexit := Machine.exits_of_poolExits (hex x (hR'.corr.done_of_out h0 hout))
  have hsup : Supports (↑D : Set 𝔸) (run σs) := fun π hπ => by
    rw [smul_run, hR.corr.supports π hπ]
  have hsub := hexit.supp_subset_union (Machine.withSched_noInvent hI) hsup
  refine Res.mk_congr fun a ha => ?_
  rw [Finset.mem_sdiff]
  constructor
  · exact fun hB => ⟨ha, fun hD => Finset.disjoint_left.1 hrun.proof_disjoint hB hD⟩
  · rintro ⟨-, hD⟩
    rcases Finset.mem_union.1 (hsub ha) with h1 | h1
    · rcases Finset.mem_union.1 h1 with h2 | h2
      · exact (hD h2).elim
      · exact (hD (hw h2)).elim
    · exact h1

theorem proof_exitsTo_closed_iff_ends (hE : M.Equivariant) (hI : M.NoInvent)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hw : supp w ⊆ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W) (τ' : Tok 𝔸 Fml),
        Ends M sem (Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) PUnit.unit σ'
          PUnit.unit ∧
        σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧
        o = Res.mk (supp (x, w') \ D) (x, w') := by
  have hR := Rel.init (M := M) hs hF hτ ht₀
  rw [exitsTo_closed_iff hE hs hF hτ ht₀]
  constructor
  · rintro ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF', rfl⟩
    exact ⟨σ', x, p, w', τ', proof_ends_still_iff.2 ⟨h0, B, D', hrun⟩, hout, hF',
      RunG.proof_res_eq hI hR hw hrun h0 hout hF'⟩
  · rintro ⟨σ', x, p, w', τ', hends, hout, hF', rfl⟩
    obtain ⟨h0, B, D', hrun⟩ := proof_ends_still_iff.1 hends
    exact ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF',
      (RunG.proof_res_eq hI hR hw hrun h0 hout hF').symm⟩

end Pool

end SSA
