module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed5.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_fitsAt_closed {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (h : Join k g (w, (emp : Tok 𝔸 Fml))) :
    FitsAt sem (Cfg.closed t₀ c k : Cfg 𝔸 S W Fml X) g (w, (emp : Tok 𝔸 Fml)) := by
  have hs : (Cfg.closed t₀ c k : Cfg 𝔸 S W Fml X).slots =
      insert Slot.rest (insert Slot.env {Slot.thr t₀}) := by
    simp [Cfg.slots, Cfg.closed]
  refine ⟨?_, ⟨fun a => rfl, fun ℓ => rfl, fun a Q h => ?_, fun a Q p h => ?_⟩,
    ⟨fun ℓ R r h => ?_, fun a Q p h => ?_, fun ℓ e h => ?_⟩, ?_⟩
  · rw [hs]
    have h1 := BigJoin.singleton ((Cfg.closed t₀ c k : Cfg 𝔸 S W Fml X).part g) (Slot.thr t₀)
    rw [Cfg.part_thr_of (e := (c, k)) (FMap.val_single_self _ _)] at h1
    have h2 := BigJoin.insert (i := Slot.env) (by simp) h1 (join_comm h)
    exact BigJoin.insert (i := Slot.rest) (by simp) h2 (join_comm (join_emp _))
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · show Disjoint _ (∅ : Finset 𝔸)
    exact Finset.disjoint_empty_right _

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem RunG.proof_of_chain {a a' : Finset 𝔸 × Cfg 𝔸 S W Fml X} {B : Finset 𝔸}
    (h : Machine.Chain (fun a B a' => RunG M sem g a.1 a.2 B a'.1 a'.2) a B a') :
    RunG M sem g a.1 a.2 B a'.1 a'.2 := by
  induction h with
  | refl a => exact RunG.refl _ _
  | step hT _ ih => exact hT.trans ih

namespace Corr

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_out_of_done (hc : Corr t₀ D σs σ) {x : X} (hdone : σs.Done x) (h0 : σ.pool.dom = ∅) :
    ∃ p : Part 𝔸 W Fml, σ.out.val t₀ = some (x, p) := by
  rcases hc.tree Thr.main _ (St.done_iff.1 hdone).1 with ⟨c, p, h1, -⟩ |
    ⟨-, ⟨-, κ, h2⟩ | ⟨x', p, h1, h2⟩⟩
  · have h3 := FMap.mem_dom_of_eq_some h1
    rw [h0] at h3
    exact (Finset.notMem_empty _ h3).elim
  · exact (Tree.ret_ne_node _ _ _ h2).elim
  · obtain rfl := Tree.ret_inj h2
    exact ⟨p, h1⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_done_of_out (hc : Corr t₀ D σs σ) {x : X} {p : Part 𝔸 W Fml} (h0 : σ.pool.dom = ∅)
    (hout : σ.out.val t₀ = some (x, p)) : σs.Done x := by
  have hno : ∀ (a : 𝔸) (e : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml),
      σ.pool.val a ≠ some e := by
    intro a e h1
    have h3 := FMap.mem_dom_of_eq_some h1
    rw [h0] at h3
    exact Finset.notMem_empty _ h3
  refine St.done_iff.2 ⟨?_, fun i tr htr => ?_⟩
  · rcases hc.tree Thr.main _ (St.tree_main σs) with ⟨c, p₁, h1, -⟩ |
      ⟨-, ⟨h1, -⟩ | ⟨x', p₁, h1, h2⟩⟩
    · exact (hno _ _ h1).elim
    · exact (h1 (FMap.mem_dom_of_eq_some hout)).elim
    · have h3 : (x', p₁) = (x, p) := Option.some.inj (h1.symm.trans hout)
      obtain ⟨rfl, -⟩ := Prod.mk.inj h3
      rw [St.tree_main, h2]
  · rcases hc.tree i tr htr with ⟨c, p₁, h1, -⟩ | ⟨-, ⟨-, κ, rfl⟩ | ⟨x', p₁, -, rfl⟩⟩
    · exact (hno _ _ h1).elim
    · exact ended_stop κ
    · exact ended_ret x'

end Corr

namespace Rel

theorem proof_init {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    Rel M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) := by
  have hsup : Supports (↑D : Set 𝔸) (Tree.forget c) := Tree.forget_supports hs.supports
  have hmain : (St.init (Tree.forget c) : St 𝔸 S X).tree Thr.main = some (Tree.forget c) :=
    St.tree_init_main ⟨D, hsup⟩
  have htree : ∀ (i : Thr 𝔸) (tr : Tree (thrSig 𝔸 S).R X),
      (St.init (Tree.forget c) : St 𝔸 S X).tree i = some tr →
        i = Thr.main ∧ tr = Tree.forget c := by
    intro i tr h
    cases i with
    | inl a =>
      rw [St.tree_inl, St.thr_init] at h
      cases h
    | inr u => exact ⟨rfl, (Option.some.inj (hmain.symm.trans h)).symm⟩
  refine ⟨?_, ⟨τ, hF⟩, fun t c' p h => ?_, fun τ' hF' => ?_⟩
  · refine
      { main := ht₀
        fresh := by rw [St.thr_init]; exact Finset.notMem_empty _
        thrD := by rw [St.thr_init]; exact Finset.empty_subset _
        lkD := by rw [St.lk_init]; exact Finset.empty_subset _
        sup := fun i tr h => by
          obtain ⟨-, rfl⟩ := htree i tr h
          exact hsup
        tree := fun i tr h => by
          obtain ⟨rfl, rfl⟩ := htree i tr h
          exact Or.inl ⟨c, k, FMap.val_single_self _ _, rfl⟩
        pool := fun a ha => by
          have ha' : a ∈ ({t₀} : Finset 𝔸) := ha
          rw [Finset.mem_singleton] at ha'
          exact ⟨Thr.main, St.main_mem_threads _, ha'.symm⟩
        out := fun a ha => (Finset.notMem_empty a ha).elim
        th := fun a => by
          unfold St.mode
          rw [St.thr_init]
          exact ⟨fun h => (by cases h), fun h => (Finset.notMem_empty a h).elim⟩
        run := fun a Q e h => nomatch h
        lk := fun ℓ => by
          rw [St.lk_init]
          rfl }
  · by_cases ht : t = t₀
    · subst ht
      have h' : some (c, k) = some (c', p) := (FMap.val_single_self _ _).symm.trans h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      exact hs.weaken (Finset.Subset.refl _) (fun _ _ _ _ _ => rfl)
        (fun _ _ _ _ h => h.elim)
    · have h' : (FMap.single t₀ (c, k)).val t = some (c', p) := h
      rw [FMap.val_single_of_ne ht] at h'
      cases h'
  · obtain rfl : τ' = τ := (Prod.mk.inj (hF'.prod.func hF.prod)).2
    exact hτ

theorem proof_run_back {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), Rel M sem t₀ g D σs w σ →
      ∃ σs' w', Rel M sem t₀ g D' σs' w' σ' ∧ ∀ x, σs'.Done x → M.PoolExits σs w B x w' := by
  induction hrun with
  | refl D σ => exact fun σs w hR => ⟨σs, w, hR, fun x hx => .done hx⟩
  | step hs _ ih =>
    intro σs w hR
    rcases hR.backward hs with ⟨rfl, hR', -⟩ | ⟨σs₁, w₁, hps, hR'⟩
    · obtain ⟨σs', w', hR'', hex⟩ := ih σs w hR'
      exact ⟨σs', w', hR'', fun x hx => by rw [Finset.empty_union]; exact hex x hx⟩
    · obtain ⟨σs', w', hR'', hex⟩ := ih σs₁ w₁ hR'
      exact ⟨σs', w', hR'', fun x hx => .step hps (hex x hx)⟩

theorem proof_divG (hE : M.Equivariant) (hR : Rel M sem t₀ g D σs w σ)
    (hdiv : M.withSched.Diverges (run σs) w) : DivG M sem g D σ := by
  refine DivG.of_runs
    (fun D σ => ∃ (σs : St 𝔸 S X) (w : W), Rel M sem t₀ g D σs w σ ∧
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

theorem proof_poolDiverges (hR : Rel M sem t₀ g D σs w σ) (hdiv : DivG M sem g D σ) :
    M.PoolDiverges σs w := by
  refine ⟨fun σs w => ∃ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X), Rel M sem t₀ g D σs w σ ∧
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

end Rel

theorem proof_exitsTo_closed_iff (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (B D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W)
        (τ' : Tok 𝔸 Fml), RunG M sem g D (Cfg.closed t₀ c k) B D' σ' ∧ σ'.pool.dom = ∅ ∧
          σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧ o = Res.mk B (x, w') := by
  have hR := Rel.proof_init (M := M) hs hF hτ ht₀
  constructor
  · rintro ⟨B, x, w', hex, rfl⟩
    obtain ⟨B₁, x₁, w₁, hpe, heq⟩ := Machine.poolExits_of_exits hE hex
    obtain ⟨B₂, x₂, w₂, σs₂, ⟨D₂, σ₂⟩, hch, hR₂, hdone, heq₂⟩ :=
      Machine.PoolExits.chain hE
        (fun σs w (a : Finset 𝔸 × Cfg 𝔸 S W Fml X) => Rel M sem t₀ g a.1 σs w a.2)
        (fun a => a.1) (fun a B a' => RunG M sem g a.1 a.2 B a'.1 a'.2)
        (fun σs w a B σs' w' hR hps hd => by
          obtain ⟨D₁, σ₁, D', σ', hrun, hgs, hR'⟩ := hR.forward hps hd
          exact ⟨(D', σ'), hrun.snoc hgs, hR'⟩)
        hpe (a := (D, Cfg.closed t₀ c k)) hR
    have hrun := RunG.proof_of_chain hch
    have hR₂' : Rel M sem t₀ g D₂ σs₂ w₂ σ₂ := hR₂
    obtain ⟨D₃, σ₃, hfl, hR₃, h0⟩ := hR₂'.flush (St.done_iff.1 hdone).2
    obtain ⟨p, hout⟩ := hR₃.corr.proof_out_of_done hdone h0
    obtain ⟨τ₃, hF₃⟩ := hR₃.whole
    have hall := hrun.trans hfl
    rw [Finset.union_empty] at hall
    exact ⟨B₂, D₃, σ₃, x₂, p, w₂, τ₃, hall, h0, hout, hF₃, heq.trans heq₂⟩
  · rintro ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF', rfl⟩
    obtain ⟨σs', w'', hR', hex⟩ := Rel.proof_run_back hrun _ _ hR
    obtain ⟨τ'', e⟩ := hR'.whole_eq hF'
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    exact ⟨B, x, w', Machine.exits_of_poolExits (hex x (hR'.corr.proof_done_of_out h0 hout)), rfl⟩

end Pool

end SSA
