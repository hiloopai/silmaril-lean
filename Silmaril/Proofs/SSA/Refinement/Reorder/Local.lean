module

public import Silmaril.SSA.Refinement.Reorder.Defs
import Silmaril.Proofs.SSA.Refinement.Reorder.Step
import Silmaril.Proofs.SSA.Refinement.Reorder.Advance
import Silmaril.Proofs.SSA.Refinement.Reorder.Dead

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolLocalFirst.lean`.
See `NOTICES/KrishnaswamiSSA`. The run invariant uses local fault freedom.
The dead-endpoint branch is new. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

theorem local_first (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Y : Type u} [Nominal 𝔸 Y] {tot : Prop} (ht : tot) {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml Y}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hsafe : M.SafeDTotRev tot sem lvl Q Sp D₀ c p m O)
    (hloc : Machine.Acts (M.LocalNode Fml) c) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {s : 𝔸} (k : Y → Tree (thrSigF 𝔸 Fml S).R X) (hD : D₀ ⊆ D) (hK : Known E D σ q)
    (hG : Fits sem σ (E.part q) ∧ Free M sem E (D, σ, q)) (hs : σ.pool.val s = some (c.bind k, p)) :
    First M sem E s D σ q c k := by
  revert hloc D σ q s
  refine Machine.SafeDTotRev.induction (P := fun _ _ D₀ c p _ _ => Machine.Acts (M.LocalNode Fml) c →
    ∀ {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸}, D₀ ⊆ D → Known E D σ q →
      Fits sem σ (E.part q) ∧ Free M sem E (D, σ, q) → σ.pool.val s = some (c.bind k, p) →
      First M sem E s D σ q c k) ?_ hsafe
  intro Q Sp D₀ c p m O hF hloc D σ q s hD hK hG hs
  rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
  · exact (hF.bot rfl ht).elim
  · -- the end of `c`
    rw [Tree.ret_bind] at hs
    have e : σ.setThr s (k y) p = σ := Cfg.setThr_self hs
    refine ⟨⟨fun Φ d _ _ h => ⟨D, y, p, ?_, ?_⟩, fun h => ⟨D, y, p, ?_, ?_⟩⟩, ?_⟩
    · rw [e]
      exact TRun.ret y _
    · rw [e]
      exact h.mono fun w hw => ⟨1, fun _ _ => rfl, by rw [one_smul]; exact hw⟩
    · rw [e]
      exact TRun.ret y _
    · rw [e]
      exact h
    · intro K τ q' hr hd
      refine ⟨D, y, p, K, ?_⟩
      rw [e]
      exact ⟨TRun.ret y _, hr, hd⟩
  · -- an action of the model
    obtain ⟨⟨k₀, v₀, rfl, hL⟩, hκ⟩ := hloc.node
    rw [Tree.bind_node] at hs
    have hbase := hF.base k₀ v₀ κ rfl
    have htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅ := fun g w hj =>
      (hbase g w hj).2.1 ht
    -- after a step of `s`
    have hnext : ∀ u', SStep M sem E s (D, σ, q) u' → ∃ (D' : Finset 𝔸) (b : S.Ret k₀) (h' : W),
        u' = (D', σ.setThr s ((κ b).bind k) (h', p.2), q) ∧ D ⊆ D' ∧
          First M sem E s D' (σ.setThr s ((κ b).bind k) (h', p.2)) q (κ b) k ∧
          ∀ y u'', TRun M sem E s k (κ b) (D', σ.setThr s ((κ b).bind k) (h', p.2), q) y u'' →
            TRun M sem E s k (Tree.node ⟨.inl k₀, v₀⟩ κ) (D, σ, q) y u'' := by
      intro u' hstep
      obtain ⟨z, e, B, b, w', h', hFz, he, hpe, hact, hj', hd, rfl⟩ := hstep.inv hs
      obtain ⟨h'', hj'', -, hIH⟩ := (hbase e.1 z.1 hpe.1).2.2 B b w' hact
        (hd.mono_right (hD.trans Finset.subset_union_left))
      obtain rfl : h'' = h' := join_cancel hj'' hj'
      refine ⟨_, b, h'', rfl, Finset.subset_union_left.trans Finset.subset_union_left,
        hIH (hκ b) ?_ (Known.step hW hK hstep.step)
          ⟨fits_reach (Sys.Reach.step hstep.step) hG.1, hG.2.reach (Sys.Reach.step hstep.step)⟩
          (FMap.val_insert_self _ _ _),
        fun y u'' hr => TRun.step hFz (by rw [Tree.bind_node]; exact hs) he hpe hact hj' hd hr⟩
      intro x hx
      have := @hD x
      simp only [Finset.mem_union] at hx ⊢
      tauto
    refine ⟨⟨fun Φ d hΦ hd h => ?_, fun h => ?_⟩, ?_⟩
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
      obtain ⟨D'', y, p', hrun, hfin'⟩ := hRF.runs.1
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
      obtain ⟨D'', y, p', hrun, hinf'⟩ := hRF.runs.2 hinf
      rw [Cfg.setThr_setThr] at hrun hinf'
      exact ⟨D'', y, p', hT y _ hrun, hinf'⟩
    · intro K τ q' hr hd
      obtain ⟨u', K', st, rest, dead⟩ := advance_dead hW hE hI hP hsem hL hK hG hs htot hr hd
      obtain ⟨D', b, h', rfl, _, rf, prepend⟩ := hnext u' st
      obtain ⟨D'', y, p', K'', run, rest', dead'⟩ := rf.dead rest dead
      rw [Cfg.setThr_setThr] at run rest'
      exact ⟨D'', y, p', K'', prepend y _ run, rest', dead'⟩

end SSA.Refinement.Reorder.Proofs
