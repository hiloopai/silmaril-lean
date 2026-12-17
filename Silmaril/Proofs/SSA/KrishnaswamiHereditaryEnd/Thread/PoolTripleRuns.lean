module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTripleRuns.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_validRuns_run_triple (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {𝒬 : Set (X × Part 𝔸 W Fml)} {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬) {Pre : Set W}
    {c : Tree (thrSigF 𝔸 Fml S).R X}
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      ValidRuns M sem (fun _ => 𝒬) (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) :
    M.withSched.Triple (run (St.init (Tree.forget c))) Pre (Machine.plus 𝒬) := by
  intro h hh g₀ w hj
  obtain ⟨D, hD, hs⟩ := H h hh
  refine ⟨validRuns_not_faults hW1 hE hs hD hj, fun B x w' hex => ?_⟩
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  -- the names known: those of `h`, of the frame and of `𝒬`, and the id of the thread
  have hDD : D ⊆ insert t₀ (D ∪ supp g₀ ∪ s𝒬) :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have hgD : supp g₀ ⊆ insert t₀ (D ∪ supp g₀ ∪ s𝒬) :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have hQD : s𝒬 ⊆ insert t₀ (D ∪ supp g₀ ∪ s𝒬) :=
    Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have ht₀ : t₀ ∈ insert t₀ (D ∪ supp g₀ ∪ s𝒬) := Finset.mem_insert_self _ _
  have hk : supp ((h, emp) : Part 𝔸 W Fml) ⊆ insert t₀ (D ∪ supp g₀ ∪ s𝒬) := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hD.trans hDD
  have hg' : supp ((g₀, emp) : Part 𝔸 W Fml) ⊆ insert t₀ (D ∪ supp g₀ ∪ s𝒬) := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hgD
  have hw : supp w ⊆ insert t₀ (D ∪ supp g₀ ∪ s𝒬) :=
    (supp_join_subset hj).trans (Finset.union_subset (hD.trans hDD) hgD)
  have hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none)
      ((g₀, emp) : Part 𝔸 W Fml) (w, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed (t₀ := t₀) (c := c) (k := ((h, emp) : Part 𝔸 W Fml))
      (g := ((g₀, emp) : Part 𝔸 W Fml)) ⟨hj, join_emp _⟩
  have hs' := hs.mono hDD
  have hτ := runs_whole_closed hs'.sup hF ht₀ hg' hk
  -- the exit is an end of the pool
  obtain ⟨σ', x₁, p, w₁, τ', ⟨-, D', hr⟩, hout, hF', ho⟩ :=
    (exitsTo_closed_iff_ends_runs hW1 hE hI hs' hF hτ ht₀ hw hg' hk).1 ⟨B, x, w', hex, rfl⟩
  -- its result is in the postcondition
  have hok := hs'.runs (SSA.Pool.Env.still X ((g₀, emp) : Part 𝔸 W Fml)) _ PUnit.unit t₀ _ none
    subset_rfl (start_still hg' ht₀ hk) (stopOk_empty none) ⟨_, hF⟩ D' σ' PUnit.unit hr
  have hQ : (x₁, p) ∈ 𝒬 := (hok.out t₀ x₁ p hout).2
  -- the whole is the frame and the product of the other parts, which has the part of the result
  obtain ⟨r, hr₁, hgr⟩ := hF'.prod.take Cfg.env_mem_slots
  have hto : Slot.out t₀ ∈ σ'.slots.erase Slot.env :=
    Finset.mem_erase.2 ⟨by simp, Cfg.out_mem_slots.2 (FMap.mem_dom_of_eq_some hout)⟩
  obtain ⟨r', -, hpr⟩ := hr₁.take hto
  rw [Cfg.part_out_of hout] at hpr
  refine ⟨supp (x₁, w₁) \ insert t₀ (D ∪ supp g₀ ∪ s𝒬), x₁, r.1, w₁, ho, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.2 fun a ha hag => (Finset.mem_sdiff.1 ha).2 (hgD hag)
  · exact ⟨s𝒬, Machine.supports_plus h𝒬,
      Finset.disjoint_left.2 fun a ha haQ => (Finset.mem_sdiff.1 ha).2 (hQD haQ)⟩
  · exact join_comm hgr.1
  · exact ⟨p.1, p.2, hQ, Sub.of_join_left hpr.1⟩

section More

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q}

theorem proof_moreRel_start (hK : Known E D σ q) (D' : Finset 𝔸) :
    MoreRel E D D' (D, σ, q) (D ∪ D', σ, q) := by
  refine ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩
  rw [one_smul, one_smul, FinPerm.map_eq_of_fixes fun a _ => FinPerm.one_apply a]

theorem DivAt.proof_more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (D' : Finset 𝔸) {q' : E.Q} (h : DivAt M sem E D σ q q') :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ DivAt M sem E (D ∪ D') σ q (π • q') := by
  obtain ⟨D₁, σ₁, hr, hd⟩ := h
  obtain ⟨v', hr', hR'⟩ := (more_sim hW hE hsem hK.env D').reach (proof_moreRel_start hK D') hr
  have hd' := (more_sim hW hE hsem hK.env D').div hR' hd
  obtain ⟨-, -, π, hπ, rfl⟩ := hR'
  exact ⟨π, hπ, _, _, hr', hd'⟩

theorem StuckAt.proof_more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (D' : Finset 𝔸) {q' : E.Q} (h : StuckAt M sem E D σ q q') :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ StuckAt M sem E (D ∪ D') σ q (π • q') := by
  obtain ⟨D₁, σ₁, hr, hne, hd⟩ := h
  obtain ⟨v', hr', hR'⟩ := (more_sim hW hE hsem hK.env D').reach (proof_moreRel_start hK D') hr
  obtain ⟨-, -, π, hπ, rfl⟩ := hR'
  refine ⟨π, hπ, _, _, hr', ?_, ?_⟩
  · show (π • σ₁).pool.dom ≠ ∅
    rw [Cfg.smul_pool, FMap.smul_dom]
    exact fun e => hne (Finset.map_eq_empty.1 e)
  · exact (fewer_sim (M := M) (sem := sem) (E := E)).dead
      (u := (D₁.map π.toEmbedding ∪ D', π • σ₁, π • q'))
      (v := (D₁.map π.toEmbedding, π • σ₁, π • q')) ⟨Finset.subset_union_left, rfl⟩
      (dead_smul hE hsem hK.env hπ hd)

end More

theorem proof_divAt_still_more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (hK : Known (SSA.Pool.Env.still X g) D σ PUnit.unit) (D' : Finset 𝔸)
    (h : DivAt M sem (SSA.Pool.Env.still X g) D σ PUnit.unit PUnit.unit) :
    DivAt M sem (SSA.Pool.Env.still X g) (D ∪ D') σ PUnit.unit PUnit.unit := by
  obtain ⟨π, -, h'⟩ := DivAt.proof_more hW hE hsem hK D' h
  exact h'

theorem proof_stuckAt_still_more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (hK : Known (SSA.Pool.Env.still X g) D σ PUnit.unit) (D' : Finset 𝔸)
    (h : StuckAt M sem (SSA.Pool.Env.still X g) D σ PUnit.unit PUnit.unit) :
    StuckAt M sem (SSA.Pool.Env.still X g) (D ∪ D') σ PUnit.unit PUnit.unit := by
  obtain ⟨π, -, h'⟩ := StuckAt.proof_more hW hE hsem hK D' h
  exact h'

end SC.Pool

end SSA
