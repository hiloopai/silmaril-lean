module

public import Silmaril.SSA.KrishnaswamiPoolLiberal.Thread.PoolLiberal.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberal.lean
   Revision c93ed2c83d55637022dc372f55ffaeef75a74928. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- A support of a state supports its pool, its product and the state of `E`, and has its stand-ins and
the names of its entries. -/
theorem LibSt.proof_supports_iff {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {x : LibSt 𝔸 S W Fml X Q} :
    Supports (↑s : Set 𝔸) x ↔ Supports (↑s : Set 𝔸) x.pool ∧ Supports (↑s : Set 𝔸) x.prod ∧
      Supports (↑s : Set 𝔸) x.env ∧ x.free ⊆ s ∧ x.priv ⊆ s := by
  have key : ∀ P : Finset 𝔸, (∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) →
      P.map π.toEmbedding = P) → P ⊆ s := by
    intro P hP a ha
    by_contra has
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (P ∪ s ∪ {a})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb
    obtain ⟨⟨hbP, hbs⟩, hba⟩ := hb
    have h1 := hP (FinPerm.swap a b) fun c hc => FinPerm.swap_apply_of_ne_of_ne
      (fun e => has (e ▸ hc)) (fun e => hbs (e ▸ hc))
    have h2 : FinPerm.swap a b a ∈ P.map (FinPerm.swap a b).toEmbedding :=
      Finset.mem_map_of_mem _ ha
    rw [h1, FinPerm.swap_apply_left] at h2
    exact hbP h2
  constructor
  · intro hx
    exact ⟨fun π hπ => congrArg LibSt.pool (hx π hπ), fun π hπ => congrArg LibSt.prod (hx π hπ),
      fun π hπ => congrArg LibSt.env (hx π hπ),
      key _ fun π hπ => congrArg LibSt.free (hx π hπ),
      key _ fun π hπ => congrArg LibSt.priv (hx π hπ)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ π hπ
    obtain ⟨σ, g, q, V, P⟩ := x
    rw [LibSt.smul_def]
    simp only at h1 h2 h3 h4 h5 ⊢
    rw [h1 π hπ, h2 π hπ, h3 π hπ, FinPerm.map_eq_of_fixes fun a ha => hπ a (h4 ha),
      FinPerm.map_eq_of_fixes fun a ha => hπ a (h5 ha)]

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A finite map without the names of `P`, permuted. -/
theorem FMap.proof_smul_without {β : Type*} [SMul (FinPerm 𝔸) β] (π : FinPerm 𝔸) (m : FMap 𝔸 β)
    (P : Finset 𝔸) : π • (m.without P) = (π • m).without (P.map π.toEmbedding) := by
  refine FMap.ext_val (funext fun a => ?_)
  simp only [FMap.smul_val, FMap.without, FinPerm.mem_map]
  split_ifs <;> rfl

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A finite map without no name. -/
theorem FMap.proof_without_empty {β : Type*} (m : FMap 𝔸 β) : m.without ∅ = m :=
  FMap.ext_val (funext fun a => by simp [FMap.without])

omit [Infinite 𝔸] in
/-- The tokens of a part without the names of `P`, permuted. -/
theorem proof_stripTok_smul (π : FinPerm 𝔸) (P : Finset 𝔸) (g : Part 𝔸 W Fml) :
    π • stripTok P g = stripTok (P.map π.toEmbedding) (π • g) := by
  obtain ⟨w, t₁, t₂, t₃⟩ := g
  simp only [stripTok, Prod.smul_mk, FMap.proof_smul_without]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- With no name left out it is the part. -/
theorem proof_stripTok_empty (g : Part 𝔸 W Fml) : stripTok ∅ g = g := by
  obtain ⟨w, t₁, t₂, t₃⟩ := g
  simp only [stripTok, FMap.proof_without_empty]

variable {M : Machine 𝔸 S W}

section Liberal

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {x x' : LibSt 𝔸 S W Fml X E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}

omit [Infinite 𝔸] in
/-- A stand-in that is new to the pool and to `E`, permuted. -/
theorem proof_new_smul (π : FinPerm 𝔸) {σ₂ : Cfg 𝔸 S W Fml X} {q : E.Q} {B V : Finset 𝔸}
    (h : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
      Disjoint (B ∩ V) s₀) :
    ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) (π • σ₂) ∧ Supports (↑s₀ : Set 𝔸) (π • q) ∧
      Disjoint (B.map π.toEmbedding ∩ V.map π.toEmbedding) s₀ := by
  obtain ⟨s₀, h1, h2, h3⟩ := h
  refine ⟨s₀.map π.toEmbedding, supports_map_smul π h1, supports_map_smul π h2, ?_⟩
  rw [← Finset.map_inter]
  exact (Finset.disjoint_map _).2 h3

/-- A step of a thread of the pool of the liberal environment, permuted. -/
theorem LbThr.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) (h : LbThr M sem E x B N l x') :
    LbThr M sem E (π • x) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • x') := by
  cases h with
  | @out σ₂ σ₂' g₁ g₁' q s B N V P l hbs hmade hnew hprod =>
    rw [LibSt.smul_def, LibSt.smul_def]
    simp only
    rw [Finset.map_sdiff, Finset.map_sdiff]
    refine LbThr.out (hbs.smul hE hsem π) (by rw [MvLbl.made_smul, hmade, Finset.map_empty])
      (proof_new_smul π hnew) ?_
    rw [hN.part π hπ, Cfg.slots_smul]
    exact Cfg.prod_smul π hprod
  | @own σ₂ σ₂' g₁ g₁' q s B N V P hst hna hnew hprod =>
    rw [LibSt.smul_def, LibSt.smul_def]
    simp only
    rw [Finset.map_sdiff, Finset.map_sdiff, Finset.map_union, MvLbl.smul_quiet]
    refine LbThr.own (s := π s) ?_ ?_ (proof_new_smul π hnew) ?_
    · rw [hN.part π hπ]
      exact hst.smul hE hsem π
    · intro k v κ p hp
      have h1 := Cfg.pool_smul_node (S := S) (X := X) π⁻¹ (k := Sum.inl k) hp
      rw [inv_smul_smul, FinPerm.inv_apply_self] at h1
      exact hna k _ _ _ h1
    · rw [hN.part π hπ, Cfg.slots_smul]
      exact Cfg.prod_smul π hprod

/-- The names that the step names as made are among those that are known after it. -/
theorem LbThr.proof_known (hW : NomSepAlg.W1 𝔸 W) (h : LbThr M sem E x B N l x') : B ⊆ N := by
  cases h with
  | out hbs _ _ _ => exact Finset.sdiff_subset.trans (hbs.made_subset hW)
  | own hst _ _ _ => exact Finset.sdiff_subset.trans hst.made_subset

/-- The label of the step makes no entry. -/
theorem LbThr.proof_made_eq (h : LbThr M sem E x B N l x') : l.made = ∅ := by
  cases h with
  | out _ hmade _ _ => exact hmade
  | own _ _ _ _ => rfl

/-- **A step of a thread of the pool of the liberal environment invents no name**: the state after it,
and its label, have the names of the state before, those named as made, and those that the pool
gives.  A stand-in that the step makes is a name of the state before. -/
theorem LbThr.proof_made (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s) (hx : Supports (↑s : Set 𝔸) x)
    (h : LbThr M sem E x B N l x') :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) x' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l := by
  obtain ⟨hσ, -, hq, hV, hP⟩ := LibSt.proof_supports_iff.1 hx
  cases h with
  | @out σ₂ σ₂' g₁ g₁' q t B N V P l hbs hmade _ hprod =>
    simp only at hσ hq hV hP
    have hss : s ⊆ s ∪ (B \ V) ∪ l.given :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hsub : s ∪ B ∪ l.given ⊆ s ∪ (B \ V) ∪ l.given := by
      intro a ha
      simp only [Finset.mem_union, Finset.mem_sdiff] at ha ⊢
      by_cases haV : a ∈ V
      · exact Or.inl (Or.inl (hV haV))
      · tauto
    obtain ⟨h1, h2⟩ := hbs.supports hW hM hI hσ
    have h1' := h1.mono (Finset.coe_subset.2 hsub)
    have hq' := hq.mono (Finset.coe_subset.2 hss)
    refine ⟨LibSt.proof_supports_iff.2 ⟨h1', Cfg.supports_prod h1'
      (supports_iff_supp.2 (hN.supp_part (hGs.trans hss) hq')) hprod, hq',
      Finset.sdiff_subset.trans (hV.trans hss), hP.trans hss⟩,
      h2.mono (Finset.coe_subset.2 hsub)⟩
  | @own σ₂ σ₂' g₁ g₁' q t B N V P hst hna _ hprod =>
    simp only at hσ hq hV hP
    have hss : s ⊆ s ∪ (B \ V) ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml X).given :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hsub : s ∪ B ⊆ s ∪ (B \ V) ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml X).given := by
      intro a ha
      simp only [Finset.mem_union, Finset.mem_sdiff] at ha ⊢
      by_cases haV : a ∈ V
      · exact Or.inl (Or.inl (hV haV))
      · tauto
    have h1 := (hst.supports_made hW hI hM hσ fun k v κ p hp => absurd hp (hna k v κ p)).mono
      (Finset.coe_subset.2 hsub)
    have hq' := hq.mono (Finset.coe_subset.2 hss)
    refine ⟨LibSt.proof_supports_iff.2 ⟨h1, Cfg.supports_prod h1
      (supports_iff_supp.2 (hN.supp_part (hGs.trans hss) hq')) hprod, hq',
      Finset.sdiff_subset.trans (hV.trans hss),
      Finset.union_subset (hP.trans hss) (Finset.subset_union_right.trans hsub)⟩,
      MvLbl.supports_iff.2 (Finset.empty_subset _)⟩

end Liberal

/-- **The liberal environment has names**, if `E` has, and the permutations that fix them keep `F`. -/
theorem Env.Named.proof_liberal (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (Env.liberal M sem E F).Named G where
  part π hπ x := (proof_stripTok_smul π x.priv x.prod).symm
  move π hπ x B N l acc x' hm := by
    rcases hm with ⟨hb, hacc⟩ | ⟨hm, hfree, hpriv⟩
    · exact Or.inl ⟨hb.proof_smul hE hsem hN hπ, fun h => hF π hπ _ (hacc h)⟩
    · refine Or.inr ⟨hm.smul hsem hN hπ, ?_, ?_⟩
      · show x'.free.map π.toEmbedding = x.free.map π.toEmbedding
        rw [hfree]
      · show x'.priv.map π.toEmbedding = x.priv.map π.toEmbedding
        rw [hpriv]
  known x B N l acc x' hm := by
    rcases hm with ⟨hb, -⟩ | ⟨hm, -, -⟩
    · exact hb.proof_known hW
    · exact hm.known hN
  made s x B N l acc x' hGs hx hm := by
    rcases hm with ⟨hb, -⟩ | ⟨hm, hfree, hpriv⟩
    · exact hb.proof_made hW hM hI hN hGs hx
    · obtain ⟨hσ, hg, hq, hV, hP⟩ := LibSt.proof_supports_iff.1 hx
      have hss : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
      obtain ⟨h1, h2⟩ := hm.made hN hGs (supports_pair hσ (supports_pair hg hq))
      refine ⟨LibSt.proof_supports_iff.2 ⟨fun π hπ => congrArg Prod.fst (h1 π hπ),
        fun π hπ => congrArg (fun y => y.2.1) (h1 π hπ),
        fun π hπ => congrArg (fun y => y.2.2) (h1 π hπ), ?_, ?_⟩, h2⟩
      · rw [hfree]
        exact hV.trans hss
      · rw [hpriv]
        exact hP.trans hss
  fresh x B N l acc x' hm := by
    rcases hm with ⟨hb, -⟩ | ⟨hm, -, -⟩
    · rw [hb.proof_made_eq]
      exact Finset.empty_subset _
    · exact hm.fresh hN

/-! ## With no thread beside it -/

section Start

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

/-- The part that the liberal environment shows with no thread beside it is the part of `E`. -/
theorem proof_liberal_part_start (q : E.Q) :
    (Env.liberal M sem E F).part (LibSt.start S X (E.part q) q) = E.part q :=
  proof_stripTok_empty _

/-- **With no thread beside it and no stand-in the liberal environment is `E`**: a step of a pool beside
`E` is its step beside the liberal environment, and a move of `E` is its move, with the same mark. -/
theorem proof_liberal_start :
    Sys.Sim (sys M sem E) (sys M sem (Env.liberal M sem E F))
      fun u v => v = (u.1, u.2.1, LibSt.start S X (E.part u.2.2) u.2.2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u v u' rfl hs
    cases hs with
    | @mk D σ σ' q t B N z hfit hst hd =>
      refine ⟨_, ?_, rfl⟩
      show EStep M sem (Env.liberal M sem E F).part _ _
      refine EStep.mk (z := z) (t := t) ?_ ?_ hd
      · rw [proof_liberal_part_start]
        exact hfit
      · rw [proof_liberal_part_start]
        exact hst
  · rintro u v b u' rfl hm
    cases hm with
    | @mk D σ σ' q q' B N l z hfit hmE hmv hfit' hd =>
      refine ⟨b, _, ?_, fun h => h, rfl⟩
      show EMove sem (Env.liberal M sem E F).part _ _ _
      refine EMove.mk (z := z) (l := l) (q' := LibSt.start S X (E.part q') q') ?_ ?_ ?_ ?_ hd
      · rw [proof_liberal_part_start]
        exact hfit
      · refine Or.inr ⟨BsEnv.env hmE ?_ hmv.ok ?_, rfl, rfl⟩
        · intro l₀ _
          exact Finset.disjoint_empty_right _
        · have hsl : (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
              Cfg 𝔸 S W Fml X).slots = insert .rest (insert .env ∅) := by
            simp [Cfg.slots, Tbl.nil]
          show BigJoin (Cfg.part ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ (E.part q'))
            (Cfg.slots ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩) (E.part q')
          rw [hsl]
          refine BigJoin.insert (by simp) (BigJoin.insert (Finset.notMem_empty _) BigJoin.empty
            (join_emp _)) (join_comm (join_emp _))
      · rw [proof_liberal_part_start, proof_liberal_part_start]
        exact hmv
      · rw [proof_liberal_part_start]
        exact hfit'
  · rintro u v rfl hb
    exact hb

/-- The names of a pool beside `E` are known beside the liberal environment with no thread beside it. -/
theorem Start.proof_liberal (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q))
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (h : Start E D T t p o q) :
    Start (Env.liberal M sem E F) D T t p o (LibSt.start S X (E.part q) q) := by
  refine ⟨Env.Named.proof_liberal hW hM hE hI hsem h.env hF, h.id, h.tbl, h.part, h.tok, ?_⟩
  refine LibSt.proof_supports_iff.2 ⟨?_, supports_iff_supp.2 (h.env.supp_part subset_rfl h.state),
    h.state, Finset.empty_subset _, Finset.empty_subset _⟩
  exact Cfg.supports_iff.2 ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
    fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩

end Start

end SC.Pool

end SSA
