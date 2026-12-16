module

public import Silmaril.Proofs.SSA.PoolTraces.Exchange

/-! Adapt synchronization up to the fork step. Replace both the child and
parent using the typing discipline for unfinished prefixes.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolFork`. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {R : Discipline M sem X} {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem OpenLe.poolLe₂ (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : OpenLe R Sp₁ s₁ c₁ c₁' p₁) (h₂ : OpenLe R Sp₂ s₂ c₂ c₂' p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂)) {q : E.Q}
    (hK : Known E D σ q) (hG : Checked R D σ (E.part q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    PoolLe M sem E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q :=
  (h₁.replace ⟨hW, hM, hE, hI, hsem⟩ hs₁ ht₁ hK hG hSp₁).trans
    (h₂.replace ⟨hW, hM, hE, hI, hsem⟩ hs₂
      (show (σ.setThr t₁ c₁' p₁).pool.val t₂ = some (c₂, p₂) from
        (FMap.val_insert_of_ne _ hne _).trans ht₂)
      (hK.setThr ht₁ ((R.advance h₁.safe').sup.mono (Finset.coe_subset.2 hs₁)))
      (hG.change ht₁ h₁.safe' hs₁ hSp₁) hSp₂)

/-! ## The pool of one thread at `fork`, until it forks -/

/-- Two states of the pools of one thread `t`, at `c` and at `c'` with the part `p`, beside `E`: the
same table, run tokens, outbox and rest, the same names known, which have `D₀`, and the same state
of `E`.  The first pool is good, and the names of its state are known.  The thread may stop with a
part of `Sp`, by its run token. -/
inductive OpenForkSt (R : Discipline M sem X) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D₀ : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (t : 𝔸) (p : Part 𝔸 W Fml) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
      {rest : Part 𝔸 W Fml} {q : E.Q} :
      D₀ ⊆ D → Known E D (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q →
      Checked R D (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q) →
      StopOk sem Sp (tk.val t) →
      OpenForkSt R E Sp D₀ c c' t p (D, ⟨T, FMap.single t (c, p), tk, out, rest⟩, q)
        (D, ⟨T, FMap.single t (c', p), tk, out, rest⟩, q)

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸} {P Qf : Fml}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {t : 𝔸} {p : Part 𝔸 W Fml}

/-- **Until the thread forks**, the two pools take the same moves.  The step of `fork` is the same in
both, and after it the pools are in the order, by (P3) for the child and for the parent. -/
theorem until_fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      OpenLe R (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      OpenLe R Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    (sys M sem E).Until (sys M sem E)
      (OpenForkSt R E Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
        (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') t p)
      (fun u v => v.1 = u.1 ∧ v.2.2 = u.2.2 ∧ PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2) where
  step := by
    rintro u v u' hR hstep
    obtain @⟨D, T, tk, out, rest, q, hD, hK, hG, hSp⟩ := hR
    have hK' := hK.step hW hstep
    have hG' := Checked.estep hstep hG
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
      have key := OpenLe.poolLe₂ hW hM hE hI hsem (hchild a haD pc pp hpc hj)
        (hparent a haD pc pp pp' hpc hj hjh) hsub hsub hat.symm
        (show (Cfg.pool _).val a = some (κ (Sum.inr PUnit.unit), pc) from
          (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _))
        (FMap.val_insert_self _ _ _) hK' hG'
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
    obtain @⟨D, T, tk, out, rest, q, hD, hK, hG, hSp⟩ := hR
    have hK' := hK.move hmove
    have hG' := Checked.emove hmove hG
    have hR₀ := prel_one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p tk out rest
    cases hmove with
    | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit hd =>
      obtain ⟨T₁, tk₁, out₁, rfl, htk, hm'⟩ := hmv.one (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ')
      have hto : t ∉ out.dom := fun hm => Finset.disjoint_left.1 hF.out
        (Finset.mem_singleton_self t) hm
      refine ⟨acc, (D ∪ N ∪ supp z.1, _, q'),
        EMove.mk (hR₀.fitsAt hF) hmE hm' ((prel_one _ _ _ _ _ _ _ _).fits_iff.2 hfit) hd,
        fun e => e, Or.inl ?_⟩
      exact OpenForkSt.mk (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        hK' hG' (by rw [htk hto]; exact hSp)
  bot := by
    rintro _ _ ⟨-, -, -, -⟩ ⟨s, p₁, hs⟩
    by_cases hst : s = t
    · subst hst
      rw [show (FMap.single s _).val s = _ from FMap.val_single_self _ _] at hs
      exact (Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj hs)).1.symm).elim
    · rw [show (FMap.single t _).val s = none from FMap.val_single_of_ne hst _] at hs
      cases hs

theorem OpenLe.fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hs : R.ok Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hs' : R.ok Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      OpenLe R (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      OpenLe R Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    OpenLe R Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p := by
  refine ⟨hs, hs', showsLeS_iff.2 fun E _ D q t T o hD hSt hSp hF => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := PoolLe.of_until
    (until_fork (E := E) (t := t) hW hM hE hI hsem hchild hparent)
    (by
      rintro _ _ ⟨-, -, -, -⟩
      exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩)
    (fun u v h => h)
    (OpenForkSt.mk hD (hSt.known ((R.advance hs).sup.mono (Finset.coe_subset.2 hD)))
      (checked_one hs hD hSp hF) (by rw [tokOne_val_self]; exact hSp))
  exact ⟨h1, h2, h3, h4⟩

end SSA.Pool.PoolTraces.Proofs
