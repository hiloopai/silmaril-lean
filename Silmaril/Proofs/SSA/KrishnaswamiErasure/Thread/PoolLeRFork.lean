module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRFork.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRFork.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem LeR.proof_poolLeR₂ (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : LeR M sem Sp₁ s₁ c₁ c₁' p₁) (h₂ : LeR M sem Sp₂ s₂ c₂ c₂' p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hdom : σ.pool.dom ⊆ {t₁, t₂}) (hout : σ.out.dom = ∅) {q : E.Q}
    (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    PoolLeR M sem E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q := by
  -- the pool between: `c₁'` and `c₂`
  obtain ⟨g₁, -, -, hrest⟩ := replace_start ht₁ hG.here.fits
  have hdom' : (σ.setThr t₁ c₁' p₁).pool.dom ⊆ {t₁, t₂} := by
    intro x hx
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · exact hdom hx
  have ht₁' : (σ.setThr t₁ c₁' p₁).pool.val t₁ = some (c₁', p₁) := FMap.val_insert_self _ _ _
  have ht₂' : (σ.setThr t₁ c₁' p₁).pool.val t₂ = some (c₂, p₂) :=
    (FMap.val_insert_of_ne _ hne _).trans ht₂
  have hK₁ : Known E D (σ.setThr t₁ c₁' p₁) q :=
    hK.setThr ht₁ (h₁.valid'.sup.mono (Finset.coe_subset.2 hs₁))
  have hG₁ : Sound M sem E (D, σ.setThr t₁ c₁' p₁, q) :=
    ValidRuns.sound_two hW hM hE hI hsem h₁.valid' h₂.valid hs₁ hs₂ ht₁' ht₂' hdom' hout hK₁
      (hrest c₁').2 hSp₁ hSp₂
  -- the pool after: `c₁'` and `c₂'`
  obtain ⟨g₂, -, -, hrest₂⟩ := replace_start ht₂' hG₁.here.fits
  have hdom'' : ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂).pool.dom ⊆ {t₁, t₂} := by
    intro x hx
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact Finset.mem_insert_self _ _
    · exact hdom hx
  have hG₂ : Sound M sem E (D, (σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂, q) :=
    ValidRuns.sound_two hW hM hE hI hsem h₁.valid' h₂.valid' hs₁ hs₂
      (show ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂).pool.val t₁ = some (c₁', p₁) from
        (FMap.val_insert_of_ne _ hne.symm _).trans ht₁')
      (FMap.val_insert_self _ _ _) hdom'' hout
      (hK₁.setThr ht₂' (h₂.valid'.sup.mono (Finset.coe_subset.2 hs₂))) (hrest₂ c₂').2 hSp₁ hSp₂
  refine ⟨h₁.shows.poolLe₂_valid hW hM hE hI hsem h₂.shows h₁.valid' h₂.valid h₂.valid'.sup
    hs₁ hs₂ hne ht₁ ht₂ hdom hout hK hG hSp₁ hSp₂, fun q' hs => ?_⟩
  exact h₂.shows.replace_stuck hW hM hE hI hsem h₂.valid'.sup h₂.stuck hs₂ ht₂' hK₁ hG₁ hG₂
    hSp₂ q'
    (h₁.shows.replace_stuck hW hM hE hI hsem h₁.valid'.sup h₁.stuck hs₁ ht₁ hK hG hG₁ hSp₁ q' hs)

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸} {P Qf : Fml}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {t : 𝔸} {p : Part 𝔸 W Fml}

theorem proof_fork_untilR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      LeR M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      LeR M sem Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    (sys M sem E).Until (sys M sem E)
      (ForkStR M sem E Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
        (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') t p)
      (fun u v => v.1 = u.1 ∧ v.2.2 = u.2.2 ∧ PoolLeR M sem E u.1 u.2.1 v.2.1 u.2.2) where
  step := by
    rintro u v u' hR hstep
    obtain @⟨D, T, tk, out, rest, q, hD, hK, hG, hout, hSp⟩ := hR
    have hK' := hK.step hW hstep
    have hG' := hG.step hstep
    have hR₀ := prel_one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p tk out rest
    cases hstep with
    | @mk _ _ σ₁ _ s B N z hF hs hd =>
      obtain rfl : s = t := Finset.mem_singleton.1 hs.mem_pool
      obtain ⟨pc, pp, pp', z₀, a, T', rfl, rfl, hP, hpc, hj, hap, hao, hact, hz₀, haz, rfl⟩ :=
        hs.fork_inv (FMap.val_single_self _ _)
      have hat : a ≠ s := fun e => hap (e ▸ Finset.mem_singleton_self _)
      have haD : a ∉ D₀ := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self a)
        (Finset.mem_union_left _ (hD h))
      obtain ⟨-, hjh, rfl⟩ := hact.fork_inv
      have hsub : insert a D₀ ⊆ D ∪ {a} ∪ supp z.1 := by
        intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD hb))
      refine ⟨(D ∪ {a} ∪ supp z.1, _, q),
        EStep.mk (hR₀.fitsAt hF) (Step.fork (FMap.val_single_self _ _) hP hpc hj hap hao
          (show TAct sem T pp (.fork a Qf) (T.thIns a (Qf, .running)) pp' from hact)
          (by rw [hR₀.part_eq, hR₀.slots_eq]; exact hz₀) haz) hd,
        Or.inr ⟨rfl, rfl, ?_⟩⟩
      have key := LeR.proof_poolLeR₂ hW hM hE hI hsem (hchild a haD pc pp hpc hj)
        (hparent a haD pc pp pp' hpc hj hjh) hsub hsub hat.symm
        (show (Cfg.pool _).val a = some (κ (Sum.inr PUnit.unit), pc) from
          (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _))
        (FMap.val_insert_self _ _ _)
        (by
          intro x hx
          simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.dom_insert, FMap.dom_single,
            Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto)
        hout hK' hG'
        (by
          rw [show (Cfg.tok _).val a = some Qf from FMap.val_insert_self _ _ _]
          exact fun _ => subset_rfl)
        (by
          rw [show (Cfg.tok _).val s = tk.val s from FMap.val_insert_of_ne _ hat.symm _]
          exact hSp)
      convert key using 1
      refine congrArg (fun pl => (⟨T.thIns a (Qf, .running), pl, tk.insert a Qf, out, rest⟩ :
        Cfg 𝔸 S W Fml X)) (FMap.ext_val (funext fun b => ?_))
      simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.val_insert, FMap.val_single]
      split_ifs <;> rfl
  move := by
    rintro u v acc u' hR hmove
    obtain @⟨D, T, tk, out, rest, q, hD, hK, hG, hout, hSp⟩ := hR
    have hK' := hK.move hmove
    have hG' := hG.move hmove
    have hR₀ := prel_one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p tk out rest
    cases hmove with
    | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit hd =>
      have hsub₁ : σ₁.out.dom ⊆ out.dom := hmv.ids.2
      obtain ⟨T₁, tk₁, out₁, rfl, htk, hm'⟩ := hmv.one (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ')
      have hto : t ∉ out.dom := by
        rw [hout]
        exact Finset.notMem_empty t
      have hout₁ : out₁.dom = ∅ := Finset.subset_empty.1 (hout ▸ hsub₁)
      refine ⟨acc, (D ∪ N ∪ supp z.1, _, q'),
        EMove.mk (hR₀.fitsAt hF) hmE hm' ((prel_one _ _ _ _ _ _ _ _).fits_iff.2 hfit) hd,
        fun e => e, Or.inl ?_⟩
      exact ForkStR.mk (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        hK' hG' hout₁ (by rw [htk hto]; exact hSp)
  bot := by
    rintro _ _ ⟨-, -, -, -, -⟩ ⟨s, p₁, hs⟩
    by_cases hst : s = t
    · subst hst
      rw [show (FMap.single s _).val s = _ from FMap.val_single_self _ _] at hs
      exact (Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj hs)).1.symm).elim
    · rw [show (FMap.single t _).val s = none from FMap.val_single_of_ne hst _] at hs
      cases hs

theorem LeR.proof_fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      LeR M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      LeR M sem Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    LeR M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p := by
  have key : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D₀ ⊆ D → Start E D T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p o) (E.part q) →
      PoolLeR M sem E D (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p o)
        (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p o) q := by
    intro E _ D q t T o hD hSt hSp hF
    have hU := proof_fork_untilR (E := E) (t := t) hW hM hE hI hsem hchild hparent
    have hR : ForkStR M sem E Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
        (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') t p
        (D, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p o, q)
        (D, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p o, q) :=
      ForkStR.mk hD (hSt.known (hv.sup.mono (Finset.coe_subset.2 hD)))
        (hv.valid hW hD hSt hSp hF).sound rfl (by rw [tokOne_val_self]; exact hSp)
    obtain ⟨h1, h2, h3, h4⟩ := PoolLe.of_until hU
      (by
        rintro _ _ ⟨-, -, -, -, -⟩
        exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩)
      (fun u v h => ⟨h.1, h.2.1, h.2.2.le⟩) hR
    refine ⟨⟨h1, h2, h3, h4⟩, fun q' hs => ?_⟩
    refine stuck_of_until hU ?_ ?_ hR hs
    · -- before the fork the two pools have one thread, at the same node
      rintro _ _ ⟨-, -, -, -, -⟩ hd -
      refine ⟨rfl, Finset.singleton_ne_empty t, dead_rel (prel_one _ t _ _ p _ _ _) ?_ hd⟩
      intro s c₁ c₂ p₁ h₁ h₂
      have h₁' : (FMap.single t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ', p)).val s =
          some (c₁, p₁) := h₁
      have h₂' : (FMap.single t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p)).val s =
          some (c₂, p₁) := h₂
      by_cases hst : s = t
      · rw [hst, FMap.val_single_self] at h₁' h₂'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h₁')
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h₂')
        exact .node fun _ => trivial
      · rw [FMap.val_single_of_ne hst] at h₁'
        cases h₁'
    · rintro u v ⟨e₁, e₂, hle⟩ q' hs
      rw [e₁, e₂]
      exact hle.stuck q' hs
  exact ⟨hv, hv', showsLeS_iff.2 fun E _ D q t T o hD hK hSp hF =>
      (key E D q t T o hD hK hSp hF).le,
    fun E _ D q t T o hD hK hSp hF => (key E D q t T o hD hK hSp hF).stuck⟩

theorem EquivR.proof_fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      EquivR M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      EquivR M sem Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    EquivR M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p :=
  ⟨LeR.proof_fork hW hM hE hI hsem hv hv' (fun a ha pc pp h1 h2 => (hchild a ha pc pp h1 h2).1)
      (fun a ha pc pp pp' h1 h2 h3 => (hparent a ha pc pp pp' h1 h2 h3).1),
    LeR.proof_fork hW hM hE hI hsem hv' hv (fun a ha pc pp h1 h2 => (hchild a ha pc pp h1 h2).2)
      (fun a ha pc pp pp' h1 h2 h3 => (hparent a ha pc pp pp' h1 h2 h3).2)⟩

end Pool

end SSA
