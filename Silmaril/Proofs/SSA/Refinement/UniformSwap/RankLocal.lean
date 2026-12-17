module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankAdvance

/-!
# Running a total local prefix before the observer

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
The induction adapts his `Thread/PoolLocalFirst.lean` to tests.
-/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool.UniformSwap.Proofs

open Sys.MarkRank

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

/-- The local actor runs alone to the end of its prefix. It need
not terminate after the prefix. -/
@[expose] def LocalTests {Y : Type u} (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml X) (s : 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q : E.Q)
    (c : Tree (thrSigF 𝔸 Fml S).R Y) (k : Y → Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∀ test, Pass (sys M sem E) test (D, σ, q) →
    ∃ D' y p', TRun M sem E s k c (D, σ, q) y (D', σ.setThr s (k y) p', q) ∧
      Pass (sys M sem E) test (D', σ.setThr s (k y) p', q)

theorem local_tests (branch : LocalDivergence.FiniteBranching M sem X) (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Y : Type u} [Nominal 𝔸 Y] {tot : Prop} (ht : tot) {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml Y}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hsafe : M.SafeDTotRev tot sem lvl Q Sp D₀ c p m O)
    (hloc : Machine.Acts (M.LocalNode Fml) c) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {s : 𝔸} (k : Y → Tree (thrSigF 𝔸 Fml S).R X) (hD : D₀ ⊆ D) (hK : Known E D σ q)
    (hG : GoodRev M sem D σ (E.part q)) (hs : σ.pool.val s = some (c.bind k, p)) :
    LocalTests M sem E s D σ q c k := by
  revert hloc D σ q s
  refine Machine.SafeDTotRev.induction (P := fun _ _ D₀ c p _ _ => Machine.Acts (M.LocalNode Fml) c →
    ∀ {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸}, D₀ ⊆ D → Known E D σ q →
      GoodRev M sem D σ (E.part q) → σ.pool.val s = some (c.bind k, p) →
      LocalTests M sem E s D σ q c k) ?_ hsafe
  intro Q Sp D₀ c p m O hF hloc D σ q s hD hK hG hs
  rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
  · exact (hF.bot rfl ht).elim
  · -- the end of `c`
    rw [Tree.ret_bind] at hs
    have e : σ.setThr s (k y) p = σ := Cfg.setThr_self hs
    exact fun _ yes => ⟨D, y, p, by rw [e]; exact TRun.ret y _, by rw [e]; exact yes⟩
  · -- an action of the model
    obtain ⟨⟨k₀, v₀, rfl, hL⟩, hκ⟩ := hloc.node
    rw [Tree.bind_node] at hs
    have hbase := hF.base k₀ v₀ κ rfl
    have htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅ := fun g w hj =>
      (hbase g w hj).2.1 ht
    -- after a step of `s`
    have hnext : ∀ u', SStep M sem E s (D, σ, q) u' → ∃ (D' : Finset 𝔸) (b : S.Ret k₀) (h' : W),
        u' = (D', σ.setThr s ((κ b).bind k) (h', p.2), q) ∧ D ⊆ D' ∧
          LocalTests M sem E s D' (σ.setThr s ((κ b).bind k) (h', p.2)) q (κ b) k ∧
          ∀ y u'', TRun M sem E s k (κ b) (D', σ.setThr s ((κ b).bind k) (h', p.2), q) y u'' →
            TRun M sem E s k (Tree.node ⟨.inl k₀, v₀⟩ κ) (D, σ, q) y u'' := by
      intro u' hstep
      obtain ⟨z, e, B, b, w', h', hFz, he, hpe, hact, hj', hd, rfl⟩ := hstep.inv hs
      obtain ⟨h'', hj'', -, hIH⟩ := (hbase e.1 z.1 hpe.1).2.2 B b w' hact
        (hd.mono_right (hD.trans Finset.subset_union_left))
      obtain rfl : h'' = h' := join_cancel hj'' hj'
      refine ⟨_, b, h'', rfl, Finset.subset_union_left.trans Finset.subset_union_left,
        hIH (hκ b) ?_ (Known.step hW hK hstep.step) (hstep.step.goodRev hG)
          (FMap.val_insert_self _ _ _),
        fun y u'' hr => TRun.step hFz (by rw [Tree.bind_node]; exact hs) he hpe hact hj' hd hr⟩
      intro x hx
      have := @hD x
      simp only [Finset.mem_union] at hx ⊢
      tauto
    intro test yes
    obtain ⟨u', edge, pass⟩ := advance_test hW hP hE hI hsem hL branch htot hK hG hs test yes
    obtain ⟨D', b, h', rfl, _, next, cons⟩ := hnext u' edge
    obtain ⟨G, y, r, run, ok⟩ := next test pass
    rw [Cfg.setThr_setThr] at run ok
    exact ⟨G, y, r, cons y _ run, ok⟩

end Pool.UniformSwap.Proofs

end SSA
