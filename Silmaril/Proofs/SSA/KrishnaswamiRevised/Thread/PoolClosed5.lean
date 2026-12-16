module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed4.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed5.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

namespace RelRev

theorem proof_init {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    RelRev M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) := by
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
    ∀ (σs : St 𝔸 S X) (w : W), RelRev M sem t₀ g D σs w σ →
      ∃ σs' w', RelRev M sem t₀ g D' σs' w' σ' ∧ ∀ x, σs'.Done x → M.PoolExits σs w B x w' := by
  induction hrun with
  | refl D σ => exact fun σs w hR => ⟨σs, w, hR, fun x hx => .done hx⟩
  | step hs _ ih =>
    intro σs w hR
    rcases hR.backward hs with ⟨rfl, hR', -⟩ | ⟨σs₁, w₁, hps, hR'⟩
    · obtain ⟨σs', w', hR'', hex⟩ := ih σs w hR'
      exact ⟨σs', w', hR'', fun x hx => by rw [Finset.empty_union]; exact hex x hx⟩
    · obtain ⟨σs', w', hR'', hex⟩ := ih σs₁ w₁ hR'
      exact ⟨σs', w', hR'', fun x hx => .step hps (hex x hx)⟩

theorem proof_divG (hE : M.Equivariant) (hR : RelRev M sem t₀ g D σs w σ)
    (hdiv : M.withSched.Diverges (run σs) w) : DivG M sem g D σ := by
  refine DivG.of_runs
    (fun D σ => ∃ (σs : St 𝔸 S X) (w : W), RelRev M sem t₀ g D σs w σ ∧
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

theorem proof_poolDiverges (hR : RelRev M sem t₀ g D σs w σ) (hdiv : DivG M sem g D σ) :
    M.PoolDiverges σs w := by
  refine ⟨fun σs w => ∃ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X), RelRev M sem t₀ g D σs w σ ∧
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

end RelRev

theorem proof_exitsTo_closed_iffRev (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (B D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W)
        (τ' : Tok 𝔸 Fml), RunG M sem g D (Cfg.closed t₀ c k) B D' σ' ∧ σ'.pool.dom = ∅ ∧
          σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧ o = Res.mk B (x, w') := by
  have hR := RelRev.proof_init (M := M) hs hF hτ ht₀
  constructor
  · rintro ⟨B, x, w', hex, rfl⟩
    obtain ⟨B₁, x₁, w₁, hpe, heq⟩ := Machine.poolExits_of_exits hE hex
    obtain ⟨B₂, x₂, w₂, σs₂, ⟨D₂, σ₂⟩, hch, hR₂, hdone, heq₂⟩ :=
      Machine.PoolExits.chain hE
        (fun σs w (a : Finset 𝔸 × Cfg 𝔸 S W Fml X) => RelRev M sem t₀ g a.1 σs w a.2)
        (fun a => a.1) (fun a B a' => RunG M sem g a.1 a.2 B a'.1 a'.2)
        (fun σs w a B σs' w' hR hps hd => by
          obtain ⟨D₁, σ₁, D', σ', hrun, hgs, hR'⟩ := hR.forward hps hd
          exact ⟨(D', σ'), hrun.snoc hgs, hR'⟩)
        hpe (a := (D, Cfg.closed t₀ c k)) hR
    have hrun := RunG.of_chain hch
    have hR₂' : RelRev M sem t₀ g D₂ σs₂ w₂ σ₂ := hR₂
    obtain ⟨D₃, σ₃, hfl, hR₃, h0⟩ := hR₂'.flush (St.done_iff.1 hdone).2
    obtain ⟨p, hout⟩ := hR₃.corr.out_of_done hdone h0
    obtain ⟨τ₃, hF₃⟩ := hR₃.whole
    have hall := hrun.trans hfl
    rw [Finset.union_empty] at hall
    exact ⟨B₂, D₃, σ₃, x₂, p, w₂, τ₃, hall, h0, hout, hF₃, heq.trans heq₂⟩
  · rintro ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF', rfl⟩
    obtain ⟨σs', w'', hR', hex⟩ := RelRev.proof_run_back hrun _ _ hR
    obtain ⟨τ'', e⟩ := hR'.whole_eq hF'
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    exact ⟨B, x, w', Machine.exits_of_poolExits (hex x (hR'.corr.done_of_out h0 hout)), rfl⟩

end Pool

end SSA
