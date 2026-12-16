module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLocalFirst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem SStep.proof_inv {s : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {k₀ : S.Kind} {v₀ : S.Arg k₀}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : SStep M sem E s (D, σ, q) u')
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) :
    ∃ (z e : Part 𝔸 W Fml) (B : Finset 𝔸) (b : S.Ret k₀) (w' h' : W),
      FitsAt sem σ (E.part q) z ∧ BigJoin (σ.part (E.part q)) (σ.slots.erase (.thr s)) e ∧
      Join p e z ∧ M.ActStep ⟨k₀, v₀⟩ z.1 B b w' ∧ Join h' e.1 w' ∧
      Disjoint B (D ∪ supp z.1) ∧
      u' = (D ∪ (supp z.1 ∪ supp (b, w')) ∪ supp z.1, σ.setThr s (κ b) (h', p.2), q) := by
  cases h with
  | mk hF ht he hpe hact hj' hd =>
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e₁
    obtain rfl := Tree.node_inj e₁
    exact ⟨_, _, _, _, _, _, hF, he, hpe, hact, hj', hd, rfl⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem TRun.proof_srun {s : 𝔸} {Y : Type u} {k : Y → Tree (thrSigF 𝔸 Fml S).R X}
    {c : Tree (thrSigF 𝔸 Fml S).R Y} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Y}
    (h : TRun M sem E s k c u y u') : SRun M sem E s u u' := by
  induction h with
  | ret y u => exact Relation.ReflTransGen.refl
  | step hF ht he hpe hact hj' hd _ ih =>
    rw [Tree.bind_node] at ht
    exact Relation.ReflTransGen.head (SStep.mk hF ht he hpe hact hj' hd) ih

variable [MulAction (FinPerm 𝔸) E.Q]

theorem proof_local_first (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Y : Type u} [Nominal 𝔸 Y] {tot : Prop} (ht : tot) {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml Y}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hsafe : M.SafeDTotRev tot sem lvl Q Sp D₀ c p m O)
    (hloc : Machine.Acts (M.LocalNode Fml) c) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {s : 𝔸} (k : Y → Tree (thrSigF 𝔸 Fml S).R X) (hD : D₀ ⊆ D) (hK : Known E D σ q)
    (hG : GoodRev M sem D σ (E.part q)) (hs : σ.pool.val s = some (c.bind k, p)) :
    RunsFirst M sem E s D σ q c k := by
  revert hloc D σ q s
  refine Machine.SafeDTotRev.induction (P := fun _ _ D₀ c p _ _ => Machine.Acts (M.LocalNode Fml) c →
    ∀ {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸}, D₀ ⊆ D → Known E D σ q →
      GoodRev M sem D σ (E.part q) → σ.pool.val s = some (c.bind k, p) →
      RunsFirst M sem E s D σ q c k) ?_ hsafe
  intro Q Sp D₀ c p m O hF hloc D σ q s hD hK hG hs
  rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
  · exact (hF.bot rfl ht).elim
  · -- the end of `c`
    rw [Tree.ret_bind] at hs
    have e : σ.setThr s (k y) p = σ := Cfg.setThr_self hs
    refine ⟨fun Φ d _ _ h => ⟨D, y, p, ?_, ?_⟩, fun h => ⟨D, y, p, ?_, ?_⟩⟩
    · rw [e]
      exact TRun.ret y _
    · rw [e]
      exact h.mono fun w hw => ⟨1, fun _ _ => rfl, by rw [one_smul]; exact hw⟩
    · rw [e]
      exact TRun.ret y _
    · rw [e]
      exact h
  · -- an action of the model
    obtain ⟨⟨k₀, v₀, rfl, hL⟩, hκ⟩ := hloc.node
    rw [Tree.bind_node] at hs
    have hbase := hF.base k₀ v₀ κ rfl
    have htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅ := fun g w hj =>
      (hbase g w hj).2.1 ht
    -- after a step of `s`
    have hnext : ∀ u', SStep M sem E s (D, σ, q) u' → ∃ (D' : Finset 𝔸) (b : S.Ret k₀) (h' : W),
        u' = (D', σ.setThr s ((κ b).bind k) (h', p.2), q) ∧ D ⊆ D' ∧
          RunsFirst M sem E s D' (σ.setThr s ((κ b).bind k) (h', p.2)) q (κ b) k ∧
          ∀ y u'', TRun M sem E s k (κ b) (D', σ.setThr s ((κ b).bind k) (h', p.2), q) y u'' →
            TRun M sem E s k (Tree.node ⟨.inl k₀, v₀⟩ κ) (D, σ, q) y u'' := by
      intro u' hstep
      obtain ⟨z, e, B, b, w', h', hFz, he, hpe, hact, hj', hd, rfl⟩ := hstep.proof_inv hs
      obtain ⟨h'', hj'', -, hIH⟩ := (hbase e.1 z.1 hpe.1).2.2 B b w' hact
        (hd.mono_right (hD.trans Finset.subset_union_left))
      obtain rfl : h'' = h' := join_cancel hj'' hj'
      refine ⟨_, b, h'', rfl, Finset.subset_union_left.trans Finset.subset_union_left,
        hIH (hκ b) ?_ (Known.step hW hK hstep.step) (EStep.goodRev (part := E.part) hstep.step hG)
          (FMap.val_insert_self _ _ _),
        fun y u'' hr => TRun.step hFz (by rw [Tree.bind_node]; exact hs) he hpe hact hj' hd hr⟩
      intro x hx
      have := @hD x
      simp only [Finset.mem_union] at hx ⊢
      tauto
    refine ⟨fun Φ d hΦ hd h => ?_, fun h => ?_⟩
    · obtain ⟨u', hstep, hfin⟩ := advance_fin hW hE hI hP hsem hL hK hG hs htot hΦ hd h
      obtain ⟨D', b, h', rfl, hDD', hRF, hT⟩ := hnext u' hstep
      have hΦ' : ∀ (σ' : Cfg 𝔸 S W Fml X) (q' : E.Q),
          (∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • (σ', q'))) →
          σ'.pool.dom = ∅ ∨
            ∀ σ'' : Cfg 𝔸 S W Fml X, ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • (σ'', q')) := by
        rintro σ' q' ⟨π, hπ, hw⟩
        rcases hΦ _ _ hw with h0 | hall
        · left
          by_contra hne
          obtain ⟨t, ht'⟩ := Finset.nonempty_iff_ne_empty.2 hne
          obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ht'
          have hm : π t ∈ (π • σ').pool.dom :=
            FMap.mem_dom_of_eq_some (FMap.smul_val_of_some π hx)
          rw [h0] at hm
          exact Finset.notMem_empty _ hm
        · exact Or.inr fun σ'' => ⟨π, hπ, hall (π • σ'')⟩
      have hd' : d = true → ∀ (σ' σ'' : Cfg 𝔸 S W Fml X) (q' : E.Q),
          (∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • (σ', q'))) →
          ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • (σ'', q')) := by
        rintro e σ' σ'' q' ⟨π, hπ, hw⟩
        exact ⟨π, hπ, hd e _ _ _ hw⟩
      obtain ⟨D'', y, p', hrun, hfin'⟩ := hRF.1
        (fun x => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • x)) d hΦ' hd' hfin
      rw [Cfg.setThr_setThr] at hrun hfin'
      refine ⟨D'', y, p', hT y _ hrun, hfin'.mono ?_⟩
      rintro w ⟨π₂, hπ₂, π₁, hπ₁, hw⟩
      refine ⟨π₁ * π₂, fun a ha => ?_, ?_⟩
      · rw [FinPerm.mul_apply, hπ₂ a (hDD' ha), hπ₁ a ha]
      · rw [mul_smul]
        exact hw
    · obtain ⟨u', hstep, hinf⟩ := advance_inf hW hE hI hP hsem hL hK hG hs htot h
      obtain ⟨D', b, h', rfl, -, hRF, hT⟩ := hnext u' hstep
      obtain ⟨D'', y, p', hrun, hinf'⟩ := hRF.2 hinf
      rw [Cfg.setThr_setThr] at hrun hinf'
      exact ⟨D'', y, p', hT y _ hrun, hinf'⟩

end Pool

end SSA
