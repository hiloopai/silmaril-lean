module

public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClDead.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolSoundAll.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTripleRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosedStuckRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotClEnd.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}}

theorem GoodCl.proof_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hG : GoodCl M sem lvl D σ Rk) (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) :
    Sound M sem E (D, σ, q) :=
  sound_all hW hM hE hI hsem hK hfit fun t c p ht => (hG.thr t c p ht).validRuns

theorem GoodCl.proof_quiet (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {g : Part 𝔸 W Fml} (hg : NoHeld g) (hG : GoodCl M sem lvl D σ Rk)
    (hK : Known (SSA.Pool.Env.still X g) D σ PUnit.unit) (hfit : Fits sem σ g) :
    ¬ DivAt M sem (SSA.Pool.Env.still X g) D σ PUnit.unit PUnit.unit ∧
      ¬ StuckAt M sem (SSA.Pool.Env.still X g) D σ PUnit.unit PUnit.unit := by
  have hwf : WellFounded (Relation.CutExpand (fun a b : Ordinal.{u} => a < b)) :=
    WellFounded.cutExpand (hr := wellFounded_lt)
  generalize hμ : σ.pool.dom.val.map Rk = μ
  induction μ using hwf.induction generalizing D σ Rk with
  | _ μ ih =>
    subst hμ
    by_cases hb : ∃ (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml)
        (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸) (m : WithTop ℕ)
        (O : Finset ℕ) (β : Ordinal.{u}), σ.pool.val t = some (c, p) ∧ D₀ ⊆ D ∧ β < Rk t ∧
          ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'})
            (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D₀ c p ∧
          TotClBelow M sem (TotClO M sem lvl β) Q Sp D₀ c p m O ∧ HeldInv lvl p O ∧
          ThrPost sem lvl (σ.tok.val t) Q Sp m
    · -- a thread is at its stage by (below): the pool with the witness
      obtain ⟨t, c, p, Q, Sp, D₀, m, O, β, ht, hD₀, hβ, hv,
        ⟨Y, _, c₀, c₀', k, D₁, rfl, hD₁, hk, hle, hs'⟩, hI', hP⟩ := hb
      have hv' := (totClO_iff.1 hs').1
      have hDD : D ⊆ D ∪ D₁ := Finset.subset_union_left
      have hD₁' : D₁ ⊆ D ∪ D₁ := Finset.subset_union_right
      have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
      obtain ⟨hG', hcut⟩ := hG.goOn (σ' := σ.setThr t (c₀'.bind k) p) htm hDD rfl rfl rfl rfl hβ
        ⟨Q, Sp, D₁, m, O, hD₁', hs', hI', hP⟩ (fun _ _ h => h) hG.free hG.stopped
      have hK' : Known (SSA.Pool.Env.still X g) (D ∪ D₁) (σ.setThr t (c₀'.bind k) p) PUnit.unit :=
        (hK.mono hDD).setThr ht (hv'.sup.mono (Finset.coe_subset.2 hD₁'))
      obtain ⟨g₁, -, -, hrep⟩ := replace_start ht hfit
      have hfit' : Fits sem (σ.setThr t (c₀'.bind k) p) g := (hrep _).2
      obtain ⟨hnd, hns⟩ := ih _ hcut hG' hK' hfit' rfl
      have hle' : LeR M sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D₁ (c₀.bind k) (c₀'.bind k) p :=
        LeRet.bind_left hW hM hE hI hsem hk subset_rfl hle
          ((hv.mono hD₁).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
          (hv'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      have hP' : PoolLeR M sem (SSA.Pool.Env.still X g) (D ∪ D₁) σ (σ.setThr t (c₀'.bind k) p)
          PUnit.unit :=
        hle'.poolLeR hW hM hE hI hsem hD₁' ht (hK.mono hDD)
          ((hG.mono hDD).proof_sound hW hM hE hI hsem (hK.mono hDD) hfit)
          (hG'.proof_sound hW hM hE hI hsem hK' hfit') hP.stopOk
      exact ⟨fun hd => hnd (hP'.le.divAt _ (divAt_still_more hW hE hsem hK D₁ hd)),
        fun hs => hns (hP'.stuck _ (stuckAt_still_more hW hE hsem hK D₁ hs))⟩
    · -- every thread is at its stage by (step)
      have hstep : ∀ t c p, σ.pool.val t = some (c, p) →
          ∃ (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸) (m : WithTop ℕ)
            (O : Finset ℕ) (β : Ordinal.{u}), D₀ ⊆ D ∧ β < Rk t ∧
              M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D₀ c p m O ∧ HeldInv lvl p O ∧
              ThrPost sem lvl (σ.tok.val t) Q Sp m := by
        intro t c p ht
        obtain ⟨Q, Sp, D₀, m, O, hD₀, hs, hI', hP⟩ := hG.thr t c p ht
        obtain ⟨hv, β, hβ, hF | hB⟩ := totClO_iff.1 hs
        · exact ⟨Q, Sp, D₀, m, O, β, hD₀, hβ, hF, hI', hP⟩
        · exact (hb ⟨t, c, p, Q, Sp, D₀, m, O, β, ht, hD₀, hβ, hv, hB, hI', hP⟩).elim
      have hS : Sound M sem (SSA.Pool.Env.still X g) (D, σ, PUnit.unit) :=
        hG.proof_sound hW hM hE hI hsem hK hfit
      -- after one step
      have hnext : ∀ u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (SSA.Pool.Env.still X g).Q,
          (sys M sem (SSA.Pool.Env.still X g)).tr (D, σ, PUnit.unit) u₁ →
          ¬ DivAt M sem (SSA.Pool.Env.still X g) u₁.1 u₁.2.1 PUnit.unit PUnit.unit ∧
            ¬ StuckAt M sem (SSA.Pool.Env.still X g) u₁.1 u₁.2.1 PUnit.unit PUnit.unit := by
        rintro u₁ (hs | ⟨acc, hm⟩)
        · have hK₁ := Known.step (M := M) (sem := sem) (E := SSA.Pool.Env.still X g) hW
            (s := (D, σ, PUnit.unit)) (s' := u₁) hK hs
          cases hs with
          | mk hFz hst hdis =>
            obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.1 hst.mem_pool
            obtain ⟨Q, Sp, D₀, m, O, β, hD₀, hβ, hF, hI', hP⟩ := hstep _ c p ht
            obtain ⟨Rk', hG', hcut⟩ := hG.step hFz hst
              (hdis.mono_right Finset.subset_union_left) ht hD₀ hβ hF hI' hP
            exact ih _ hcut (hG'.mono Finset.subset_union_left) hK₁ (hst.fits hfit) rfl
        · cases hm with
          | mk _ hmv _ _ _ => exact hmv.elim
      constructor
      · rintro ⟨D', σ', hr, hdiv⟩
        rcases Relation.ReflTransGen.cases_head hr with e | ⟨u₁, htr, hr'⟩
        · cases e
          rcases hdiv.unfold with hbot | ⟨u₁, hs, hd'⟩
          · obtain ⟨t, p, ht⟩ := hbot
            obtain ⟨Q, Sp, D₀, m, O, β, -, -, hF, -, -⟩ := hstep t _ p ht
            exact hF.bot rfl trivial
          · exact (hnext u₁ (Or.inl hs)).1 ⟨u₁.1, u₁.2.1, Relation.ReflTransGen.refl, hd'⟩
        · exact (hnext u₁ htr).1 ⟨D', σ', hr', hdiv⟩
      · rintro ⟨D', σ', hr, hne, hdead⟩
        rcases Relation.ReflTransGen.cases_head hr with e | ⟨u₁, htr, hr'⟩
        · cases e
          obtain ⟨z, hFz⟩ := hfit
          refine GoodCl.not_dead (E := SSA.Pool.Env.still X g) (q := PUnit.unit) hG hg hFz hS.here.nofault
            (fun t c p ht => ?_) hne hdead
          obtain ⟨Q, Sp, D₀, m, O, β, -, -, hF, hI', hP⟩ := hstep t c p ht
          exact ⟨_, Q, Sp, D₀, m, O, hF, hI', hP⟩
        · exact (hnext u₁ htr).2 ⟨D', σ', hr', hne, hdead⟩

omit [NomSepAlg 𝔸 W] in
theorem proof_noHeld_world (w : W) : NoHeld ((w, emp) : Part 𝔸 W Fml) := by
  intro ℓ c h
  have h' : (none : Option (LCell Fml)) = some c := h
  cases h'

theorem TotCl.proof_run_tripleTotal (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ a w, M.step a w ≠ some ∅)
    {𝒬 : Set (X × Part 𝔸 W Fml)} {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬)
    {Pre : Set W} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      TotCl M sem lvl (retPost True 𝒬) (fun _ _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) Pre (Machine.plus 𝒬) := by
  have hval : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      ValidRuns M sem (fun _ => 𝒬) (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) := by
    intro h hh
    obtain ⟨D, hD, ht⟩ := H h hh
    exact ⟨D, hD, ht.validRuns.conseq (fun _ y hy => by obtain ⟨O', hy⟩ := hy; exact hy.1)
      fun _ r hr => by obtain ⟨O', hr⟩ := hr; exact hr⟩
  refine ⟨validRuns_run_triple hE hI hW1 h𝒬 hval, fun h hh g₀ w hj => ?_⟩
  obtain ⟨D, hD, α, hα⟩ := H h hh
  obtain ⟨D', hD', hs⟩ := hval h hh
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  -- the names known: those of the two readings, of the frame, and the id of the thread
  have hDs : D ⊆ insert t₀ (D ∪ D' ∪ supp g₀) :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have hDs' : D' ⊆ insert t₀ (D ∪ D' ∪ supp g₀) :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have ht₀ : t₀ ∈ insert t₀ (D ∪ D' ∪ supp g₀) := Finset.mem_insert_self _ _
  have hk : supp ((h, emp) : Part 𝔸 W Fml) ⊆ insert t₀ (D ∪ D' ∪ supp g₀) := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hD.trans hDs
  have hg' : supp ((g₀, emp) : Part 𝔸 W Fml) ⊆ insert t₀ (D ∪ D' ∪ supp g₀) := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none)
      ((g₀, emp) : Part 𝔸 W Fml) (w, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed (t₀ := t₀) (c := c) (k := ((h, emp) : Part 𝔸 W Fml))
      (g := ((g₀, emp) : Part 𝔸 W Fml)) ⟨hj, join_emp _⟩
  have hs' := hs.mono hDs'
  have hτ := runs_whole_closed hs'.sup hF ht₀ hg' hk
  -- the pool of the one thread has the invariant
  have hG : GoodCl M sem lvl (insert t₀ (D ∪ D' ∪ supp g₀))
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none) fun _ => α :=
    GoodCl.one ⟨retPost True 𝒬, fun _ _ => ∅, D, ⊤, ∅, hDs, hα, (proof_noHeld_world h).heldInv,
      ⟨fun O _ y hy => ⟨hy.2 trivial, rfl⟩, fun _ _ r hr => (Set.notMem_empty r hr).elim,
        fun Qf e => by cases e⟩⟩
  have hK : Known (SSA.Pool.Env.still X ((g₀, emp) : Part 𝔸 W Fml)) (insert t₀ (D ∪ D' ∪ supp g₀))
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none) PUnit.unit :=
    (start_still (X := X) hg' ht₀ hk).known hs'.sup
  obtain ⟨hnd, hns⟩ := hG.proof_quiet hW1 hM hE hI hsem (proof_noHeld_world g₀) hK ⟨_, hF⟩
  exact ⟨fun hd => hnd ((diverges_closed_iff_divAt_runs hW1 hE hs' hF hτ ht₀ hg' hk).1 hd),
    fun hbl => hns ((blocked_closed_iff_stuckAt_runs hW1 hE hnb hs' hF hτ ht₀ hg' hk).1 hbl)⟩

end SC.Pool

end SSA
