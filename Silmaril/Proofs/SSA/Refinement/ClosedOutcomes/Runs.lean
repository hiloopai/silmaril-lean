module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Simulation.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.12
at `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his SC `Thread/PoolClosed3–6` simulation to validity on runs.
-/

public section

namespace SSA.Refinement.ClosedOutcomes

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace Proofs

theorem run_back {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), Related M sem Post t₀ g D σs w σ →
      ∃ σs' w', Related M sem Post t₀ g D' σs' w' σ' ∧ M.PoolReaches σs w σs' w' ∧
      ∀ x, σs'.Done x → M.PoolExits σs w B x w' := by
  induction hrun with
  | refl D σ => exact fun σs w hR => ⟨σs, w, hR, .refl _ _, fun x hx => .done hx⟩
  | step hs _ ih =>
    intro σs w hR
    rcases hR.backward hs with ⟨rfl, hR', -⟩ | ⟨σs₁, w₁, hps, hR'⟩
    · obtain ⟨σs', w', hR'', hr, hex⟩ := ih σs w hR'
      exact ⟨σs', w', hR'', hr, fun x hx => by rw [Finset.empty_union]; exact hex x hx⟩
    · obtain ⟨σs', w', hR'', hr, hex⟩ := ih σs₁ w₁ hR'
      exact ⟨σs', w', hR'', .step hps hr, fun x hx => .step hps (hex x hx)⟩

theorem divG (hE : M.Equivariant) (hR : Related M sem Post t₀ g D σs w σ)
    (hdiv : M.withSched.Diverges (run σs) w) : DivG M sem g D σ := by
  refine DivG.of_runs
    (fun D σ => ∃ (σs : St 𝔸 S X) (w : W), Related M sem Post t₀ g D σs w σ ∧
      M.withSched.Diverges (run σs) w) ⟨σs, w, hR, hdiv⟩ ?_
  rintro D σ ⟨σs, w, hR, hdiv⟩
  rcases Machine.diverges_run_step hE hdiv D with ⟨i, hi⟩ | ⟨B, σs', w', hps, hd, hdiv'⟩
  · obtain ⟨c, p, hp, hc⟩ := hR.corr.of_tree hi not_ended_bot
    have hbot : c = ⊥ := by
      have h := hc.symm
      unfold Tree.forget at h
      exact Tree.mapSig_eq_bot_iff.1 h
    subst hbot
    exact Or.inl ⟨_, p, hp⟩
  · obtain ⟨D₁, σ₁, D', σ', hrun, hgs, hR'⟩ := hR.forward hps hd
    exact Or.inr ⟨D₁, σ₁, B, D', σ', hrun, hgs, σs', w', hR', hdiv'⟩

theorem poolDiverges (hR : Related M sem Post t₀ g D σs w σ) (hdiv : DivG M sem g D σ) :
    M.PoolDiverges σs w := by
  refine ⟨fun σs w => ∃ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X), Related M sem Post t₀ g D σs w σ ∧
    DivG M sem g D σ, ⟨D, σ, hR, hdiv⟩, ?_⟩
  rintro σs w ⟨D, σ, hR, hdiv⟩
  generalize hn : σ.pool.dom.card = n
  induction n using Nat.strong_induction_on generalizing D σ with
  | _ n ih =>
    obtain ⟨I, hI, hstep⟩ := hdiv
    rcases hstep D σ hI with ⟨t, p, hp⟩ | ⟨B, D', σ', hgs, hI'⟩
    · obtain ⟨i, -, -, htr⟩ := hR.corr.of_pool hp
      exact Or.inl ⟨i, by rw [htr, Tree.forget_bot]⟩
    · have hdiv' : DivG M sem g D' σ' := ⟨I, hI', hstep⟩
      rcases hR.backward hgs with ⟨rfl, hR', hlt⟩ | ⟨σs', w', hps, hR'⟩
      · exact ih _ (by rw [← hn]; exact hlt) _ _ hR' hdiv' rfl
      · exact Or.inr ⟨B, σs', w', hps, D', σ', hR', hdiv'⟩

/-- Reachability correspondence up to a permutation of private names. -/
theorem reach_forward (hE : M.Equivariant) (hr : M.PoolReaches σs w σs' w')
    (π : FinPerm 𝔸) (hR : Related M sem Post t₀ g D (π • σs) (π • w) σ) :
    ∃ ρ : FinPerm 𝔸, ∃ B D' σ', RunG M sem g D σ B D' σ' ∧
      Related M sem Post t₀ g D' (ρ • σs') (ρ • w') σ' := by
  induction hr generalizing π D σ with
  | refl => exact ⟨π, ∅, _, _, .refl _ _, hR⟩
  | @step s s₁ _ v v₁ _ B hs _ ih =>
    have hs₁ := hs.smul hE π
    obtain ⟨ρ, hfix, hd⟩ := exists_fresh_swap (B.map π.toEmbedding)
      (D ∪ supp (π • s) ∪ supp (π • v))
    have hsfix : ρ • π • s = π • s := smul_eq_of_fixes_supp fun b hb =>
      hfix b (fun h => Finset.disjoint_left.mp hs₁.disjoint_st h hb)
        (fun h => Finset.disjoint_left.mp hd h (by simp [hb]))
    have hvfix : ρ • π • v = π • v := smul_eq_of_fixes_supp fun b hb =>
      hfix b (fun h => Finset.disjoint_left.mp hs₁.disjoint_w h hb)
        (fun h => Finset.disjoint_left.mp hd h (by simp [hb]))
    have hs₂ := hs₁.smul hE ρ
    rw [hsfix, hvfix, ← mul_smul, ← mul_smul] at hs₂
    obtain ⟨_, _, _, _, pre, one, hR'⟩ := hR.forward hs₂
      (hd.mono_right (Finset.subset_union_left.trans Finset.subset_union_left))
    obtain ⟨τ, _, _, _, post, hR''⟩ := ih (ρ * π) hR'
    exact ⟨τ, _, _, _, (pre.snoc one).trans post, hR''⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem sub_whole {z p : Part 𝔸 W Fml} (fit : FitsAt sem σ g z)
    {t c} (ht : σ.pool.val t = some (c, p)) : Sub p z := by
  obtain ⟨_, _, hj⟩ := fit.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  exact Sub.of_join_left hj

private theorem joinable (hc : Corr t₀ D σs σ) {z : Part 𝔸 W Fml} (fit : FitsAt sem σ g z)
    {a Q} (hj : Sub (hdl W a Q) z) : σs.Joinable a := by
  have hh := hdl_sub hj
  rw [fit.agree.hdls] at hh
  refine St.joinable_iff.mpr ((hc.th a).mpr ((σ.th.hdom a).mpr ?_))
  intro he
  rw [he] at hh
  cases hh

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem lock {z : Part 𝔸 W Fml} (fit : FitsAt sem σ g z)
    {ℓ cl} (hj : Sub (cell W ℓ cl) z) : ∃ R e, σ.lk.val ℓ = some (R, e) := by
  obtain ⟨_, he, _⟩ := cell_sub hj
  rw [fit.agree.cells] at he
  cases tab : σ.lk.val ℓ with
  | none => rw [tab] at he; cases he
  | some e => exact ⟨_, _, rfl⟩

/-- No scheduler fault at a related state. The part's token requirements
force the corresponding entries in the shared table. -/
theorem no_fault (hR : Related M sem Post t₀ g D σs w σ) : ¬ M.PoolFault σs w := by
  obtain ⟨τ, fit⟩ := hR.whole
  have hc := hR.corr
  intro bad
  cases bad with
  | base ht he =>
    obtain ⟨_, _, _, hp, hv, _⟩ := hc.node ht (fun h => nomatch h)
    obtain rfl := hv.symm
    obtain ⟨_, hj⟩ := sub_whole fit hp
    exact (not_thrFault_act (hR.noFault hp) (join_comm hj.1)).1 he
  | join ht he =>
    obtain ⟨_, _, _, hp, hv, _⟩ := hc.node ht (fun h => nomatch h)
    obtain rfl := hv.symm
    obtain ⟨_, _, hj⟩ := not_thrFault_join (hR.noFault hp)
    exact he (joinable hc fit ((Sub.of_join_right hj).trans (sub_whole fit hp)))
  | detach ht he =>
    obtain ⟨_, _, _, hp, hv, _⟩ := hc.node ht (fun h => nomatch h)
    obtain rfl := hv.symm
    obtain ⟨_, _, hj, _⟩ := not_thrFault_detach (hR.noFault hp)
    exact he (joinable hc fit ((Sub.of_join_right hj).trans (sub_whole fit hp)))
  | acquire ht he =>
    obtain ⟨_, _, _, hp, hv, _⟩ := hc.node ht (fun h => nomatch h)
    obtain rfl := hv.symm
    obtain ⟨_, _, _, hj⟩ := not_thrFault_acquire (hR.noFault hp)
    obtain ⟨_, _, tab⟩ := lock fit ((Sub.of_join_right hj).trans (sub_whole fit hp))
    rw [hc.lk, tab] at he
    cases he
  | release ht he =>
    obtain ⟨ℓ, _, _, hp, hv, _⟩ := hc.node ht (fun h => nomatch h)
    obtain rfl := hv.symm
    obtain ⟨cl, _, _, _, held, hj, _⟩ := not_thrFault_release (hR.noFault hp)
    have part := (Sub.of_join_right hj).trans (sub_whole fit hp)
    obtain ⟨R, e, tab⟩ := lock fit part
    have hh := (cell_sub_full (s := e.isHeld) (R := R) part (by rw [fit.agree.cells, tab]; rfl)).2 held
    cases e with
    | free _ => cases hh
    | held => exact he (by rw [hc.lk, tab]; rfl)
  | destroy ht he =>
    obtain ⟨ℓ, _, _, hp, hv, _⟩ := hc.node ht (fun h => nomatch h)
    obtain rfl := hv.symm
    obtain ⟨R, _, hj⟩ := not_thrFault_destroy (hR.noFault hp)
    have part := (Sub.of_join_right hj).trans (sub_whole fit hp)
    obtain ⟨_, e, tab⟩ := lock fit part
    have agree := cell_full_sub part
    rw [fit.agree.cells, tab] at agree
    cases e with
    | held => exact Bool.noConfusion (congrArg LCell.held (Option.some.inj agree))
    | free _ => exact he (by rw [hc.lk, tab]; rfl)

theorem excludes_faults (hE : M.Equivariant) (hR : Related M sem Post t₀ g D σs w σ) :
    ¬ M.withSched.Faults (run σs) w := by
  rw [Machine.faults_run_iff hE]
  rintro ⟨s, u, hr, bad⟩
  obtain ⟨π, _, _, _, _, next⟩ := reach_forward hE hr 1 (by rwa [one_smul, one_smul])
  have renamed := (Machine.body_faults_iff.mpr bad).smul (Machine.withSched_equivariant hE) π
  rw [smul_body] at renamed
  exact no_fault next (Machine.body_faults_iff.mp renamed)

theorem divergence (hE : M.Equivariant) (hR : Related M sem Post t₀ g D σs w σ) :
    M.withSched.Diverges (run σs) w ↔ DivAt M sem (Pool.Env.still X g) D σ .unit .unit := by
  rw [divAt_still_iff]
  exact ⟨divG hE hR, fun h => (Machine.diverges_run_iff hE).mpr (poolDiverges hR h)⟩

theorem exits (hE : M.Equivariant) (hR : Related M sem Post t₀ g D σs w σ) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run σs) w o ↔
      ∃ (B D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W)
        (τ' : Tok 𝔸 Fml), RunG M sem g D σ B D' σ' ∧ σ'.pool.dom = ∅ ∧
          σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧ o = Res.mk B (x, w') := by
  constructor
  · rintro ⟨B, x, w', hex, rfl⟩
    obtain ⟨B₁, x₁, w₁, hpe, heq⟩ := Machine.poolExits_of_exits hE hex
    obtain ⟨B₂, x₂, w₂, σs₂, ⟨D₂, σ₂⟩, hch, hR₂, hdone, heq₂⟩ :=
      Machine.PoolExits.chain hE
        (fun σs w (a : Finset 𝔸 × Cfg 𝔸 S W Fml X) => Related M sem Post t₀ g a.1 σs w a.2)
        (fun a => a.1) (fun a B a' => RunG M sem g a.1 a.2 B a'.1 a'.2)
        (fun σs w a B σs' w' hR hps hd => by
          obtain ⟨D₁, σ₁, D', σ', hrun, hgs, hR'⟩ := hR.forward hps hd
          exact ⟨(D', σ'), hrun.snoc hgs, hR'⟩)
        hpe (a := (D, σ)) hR
    have hrun := RunG.of_chain hch
    have hR₂' : Related M sem Post t₀ g D₂ σs₂ w₂ σ₂ := hR₂
    obtain ⟨D₃, σ₃, hfl, hR₃, h0⟩ := hR₂'.flush (St.done_iff.1 hdone).2
    obtain ⟨p, hout⟩ := hR₃.corr.out_of_done hdone h0
    obtain ⟨τ₃, hF₃⟩ := hR₃.whole
    have hall := hrun.trans hfl
    rw [Finset.union_empty] at hall
    exact ⟨B₂, D₃, σ₃, x₂, p, w₂, τ₃, hall, h0, hout, hF₃, heq.trans heq₂⟩
  · rintro ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF', rfl⟩
    obtain ⟨σs', w'', hR', _, hex⟩ := run_back hrun _ _ hR
    obtain ⟨τ'', e⟩ := hR'.whole_eq hF'
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    exact ⟨B, x, w', Machine.exits_of_poolExits (hex x (hR'.corr.done_of_out h0 hout)), rfl⟩

private theorem res_eq (hI : M.NoInvent) (hR : Related M sem Post t₀ g D σs w σ) (hw : supp w ⊆ D)
    {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') (h0 : σ'.pool.dom = ∅) {x : X}
    {p : Part 𝔸 W Fml} (hout : σ'.out.val t₀ = some (x, p)) {τ' : Tok 𝔸 Fml}
    (hF' : FitsAt sem σ' g (w', τ')) :
    Res.mk B (x, w') = Res.mk (supp (x, w') \ D) (x, w') := by
  obtain ⟨σs', w'', hR', _, hex⟩ := run_back hrun _ _ hR
  obtain ⟨τ'', e⟩ := hR'.whole_eq hF'
  obtain ⟨rfl, -⟩ := Prod.mk.inj e
  have hexit := Machine.exits_of_poolExits (hex x (hR'.corr.done_of_out h0 hout))
  have hsup : Supports (↑D : Set 𝔸) (run σs) := fun π hπ => by
    rw [smul_run, hR.corr.supports π hπ]
  have hsub := hexit.supp_subset_union (Machine.withSched_noInvent hI) hsup
  refine Res.mk_congr fun a ha => ?_
  rw [Finset.mem_sdiff]
  constructor
  · exact fun hB => ⟨ha, fun hD => Finset.disjoint_left.1 hrun.disjoint hB hD⟩
  · rintro ⟨-, hD⟩
    rcases Finset.mem_union.1 (hsub ha) with h1 | h1
    · rcases Finset.mem_union.1 h1 with h2 | h2
      · exact (hD h2).elim
      · exact (hD (hw h2)).elim
    · exact h1

theorem ends (hE : M.Equivariant) (hI : M.NoInvent) (hR : Related M sem Post t₀ g D σs w σ)
    (hw : supp w ⊆ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run σs) w o ↔
      ∃ (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W) (τ' : Tok 𝔸 Fml),
        Ends M sem (Pool.Env.still X g) D σ .unit σ' .unit ∧
        σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧
        o = Res.mk (supp (x, w') \ D) (x, w') := by
  rw [exits hE hR]
  constructor
  · rintro ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF', rfl⟩
    exact ⟨σ', x, p, w', τ', ends_still_iff.2 ⟨h0, B, D', hrun⟩, hout, hF',
      res_eq hI hR hw hrun h0 hout hF'⟩
  · rintro ⟨σ', x, p, w', τ', hends, hout, hF', rfl⟩
    obtain ⟨h0, B, D', hrun⟩ := ends_still_iff.1 hends
    exact ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF',
      (res_eq hI hR hw hrun h0 hout hF').symm⟩

variable {s : Finset 𝔸} {c d : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
  {h f : W} {τ : Tok 𝔸 Fml}

theorem joined (hW : NomSepAlg.W1 𝔸 W) (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp))
    (hj : Join h f w) (t : 𝔸) :
    ∃ D, s ⊆ D ∧ supp w ⊆ D ∧ Start (Pool.Env.still X ((f, emp) : Part 𝔸 W Fml)) D Tbl.nil t (h, emp) none .unit ∧
      Related M sem Post t (f, emp) D (St.init (Tree.forget c)) w (Cfg.closed t c (h, emp)) := by
  let g : Part 𝔸 W Fml := (f, emp)
  let k : Part 𝔸 W Fml := (h, emp)
  let D := insert t (s ∪ supp w ∪ supp g ∪ supp k)
  have hd : s ⊆ D := by intro a ha; simp [D, ha]
  have hw : supp w ⊆ D := by intro a ha; simp [D, ha]
  have hg : supp g ⊆ D := by intro a ha; simp [D, ha]
  have hk : supp k ⊆ D := by intro a ha; simp [D, ha]
  have he := start_still (X := X) hg (Finset.mem_insert_self t _) hk
  have hf : FitsAt sem (Cfg.closed t c k) g (w, emp) := fitsAt_closed ⟨hj, join_emp _⟩
  exact ⟨D, hd, hw, he, Related.init hW hv hd he hf⟩

end Proofs
end SSA.Refinement.ClosedOutcomes
