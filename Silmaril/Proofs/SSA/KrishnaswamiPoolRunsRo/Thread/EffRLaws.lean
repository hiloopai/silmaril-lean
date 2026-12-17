module

public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRLaws.lean
   Revision af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

section Follow

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_ro_follow_reach {F : Env 𝔸 W Fml Z} (hmv : ∀ q B N l acc q', ¬ F.move q B N l acc q')
    {q : E.Q} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × F.Q} (hr : (sys M sem F).Reach u u')
    (hg : F.part u.2.2 = E.part q) {Dv : Finset 𝔸} {τ : Cfg 𝔸 S W Fml Y}
    {τ₀ : Cfg 𝔸 S W Fml Z} (hDv : Dv ⊆ u.1) (hU : Unret u.2.1.out.dom u.2.1 τ₀)
    (hR : PRel (Cont d) NoRes τ₀ τ) :
    ∃ (Dv' : Finset 𝔸) (τ' : Cfg 𝔸 S W Fml Y) (τ₀' : Cfg 𝔸 S W Fml Z), Dv' ⊆ u'.1 ∧
      Unret u'.2.1.out.dom u'.2.1 τ₀' ∧ PRel (Cont d) NoRes τ₀' τ' ∧
      (sys M sem E).SReach (Dv, τ, q) (Dv', τ', q) ∧ u'.2.2 = u.2.2 := by
  induction hr with
  | refl => exact ⟨Dv, τ, τ₀, hDv, hU, hR, Relation.ReflTransGen.refl, rfl⟩
  | @tail b u' _ htr ih =>
    obtain ⟨Dv', τ', τ₀', hDv', hU', hR', hsr, hq⟩ := ih
    rcases htr with hs | ⟨acc, hm⟩
    · have hs' : EStep M sem F.part b u' := hs
      cases hs' with
      | @mk Db σ σ' qb s B N z hF hst hd =>
        have hq' : qb = u.2.2 := hq
        have hDb : Dv' ⊆ Db := hDv'
        have hUσ : Unret σ.out.dom σ τ₀' := hU'
        have hpart : F.part qb = E.part q := (congrArg F.part hq').trans hg
        rw [hpart] at hF hst
        have hsP : s ∉ σ.out.dom := Finset.disjoint_left.1 hF.out hst.mem_pool
        by_cases hret : ∃ x ps, σ.pool.val s = some (Tree.ret x, ps)
        · obtain ⟨x, ps, hsx⟩ := hret
          obtain ⟨-, rfl, rfl⟩ := hst.ret_inv hsx
          exact ⟨Dv', τ', τ₀',
            hDb.trans (Finset.subset_union_left.trans Finset.subset_union_left),
            hUσ.ret hsx hsP (FMap.val_eq_none hsP), hR', hsr, hq'⟩
        · have hnr : ∀ x ps, σ.pool.val s ≠ some (Tree.ret x, ps) :=
            fun x ps e => hret ⟨x, ps, e⟩
          obtain ⟨τ₁, hst₁, hU₁⟩ := hst.unret hUσ hF hnr
          obtain ⟨τ₂, hst₂, hR₂⟩ := Step.rel hR' hst₁ fun c₀ c₀' p₀ h1 h2 hne => by
            obtain ⟨c'', h2', hC⟩ := hR'.thr h1
            obtain rfl : c'' = c₀' := (Prod.mk.inj (Option.some.inj (h2'.symm.trans h2))).1
            have hC' : c'' = Tree.bind c₀ d := hC
            subst hC'
            have hσs : σ.pool.val s = some (c₀, p₀) := (hUσ.same s hsP).1.symm.trans h1
            exact head_cont d hne fun x e => hnr x p₀ (e ▸ hσs)
          exact ⟨Dv' ∪ N ∪ supp z.1, τ₂, τ₁,
            Finset.union_subset_union_left (Finset.union_subset_union_left hDb), hU₁, hR₂,
            hsr.tail (EStep.mk (part := E.part) (hR'.fitsAt_iff.2 (hUσ.fitsAt hF)) hst₂
              (hd.mono_right (Finset.union_subset_union_left hDb))), hq'⟩
    · cases hm with
      | mk _ hmE _ _ _ => exact (hmv _ _ _ _ _ _ hmE).elim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
theorem proof_ro_prel_one_bind {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml} {o : Option Fml} :
    PRel (Cont d) NoRes (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c d) p o) :=
  ⟨rfl, rfl, fun a => by
      by_cases ha : a = t
      · subst ha
        exact Or.inr ⟨_, _, FMap.val_single_self _ _, FMap.val_single_self _ _, rfl, rfl⟩
      · exact Or.inl ⟨FMap.val_single_of_ne ha _, FMap.val_single_of_ne ha _⟩,
    fun _ => Or.inl ⟨rfl, rfl⟩, rfl⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
theorem proof_ro_done_cont {T : Tbl 𝔸 W Fml} {t : 𝔸} {e : Z} {p : Part 𝔸 W Fml} {o : Option Fml}
    {τ : Cfg 𝔸 S W Fml Y} {τ₀ : Cfg 𝔸 S W Fml Z}
    (hU : Unret (((Cfg.one T t (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R Z) p o).dropThr t).putOut
        t e p).out.dom
      (((Cfg.one T t (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R Z) p o).dropThr t).putOut t e p) τ₀)
    (hR : PRel (Cont d) NoRes τ₀ τ) : τ = Cfg.one T t (d e) p o := by
  have hout : ∀ a, τ.out.val a = none := fun a => by
    rcases hR.out a with ⟨-, h⟩ | ⟨x, y, -, -, hf, -⟩
    · exact h
    · exact hf.elim
  have htP : t ∈ (((Cfg.one T t (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R Z) p o).dropThr t).putOut
      t e p).out.dom := FMap.mem_dom_of_eq_some one_done_out
  obtain ⟨x, p', h1, -, h3, -⟩ := hU.pend t htP
  rw [one_done_out] at h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
  obtain ⟨c', hc', hC⟩ := hR.thr h3
  have hc'' : c' = d e := (show c' = Tree.bind (Tree.ret e) d from hC).trans (Tree.ret_bind _ _)
  have hpool : τ.pool = FMap.single t (d e, p) := FMap.ext_val (funext fun a => by
    by_cases ha : a = t
    · subst ha
      rw [hc', hc'', FMap.val_single_self]
    · rw [FMap.val_single_of_ne ha]
      have haP : a ∉ (((Cfg.one T t (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R Z) p o).dropThr
          t).putOut t e p).out.dom := fun hm => by
        obtain ⟨b, hb⟩ := FMap.mem_dom_iff.1 hm
        have hb' : ((FMap.empty : FMap 𝔸 (Z × Part 𝔸 W Fml)).insert t (e, p)).val a = some b := hb
        rw [FMap.val_insert_of_ne _ ha] at hb'
        cases hb'
      have h0 : τ₀.pool.val a = none :=
        (hU.same a haP).1.trans (FMap.val_eq_none (by
          rw [one_done_pool]
          exact Finset.notMem_empty _))
      rcases hR.pool a with ⟨-, h⟩ | ⟨x, y, hx, -⟩
      · exact h
      · rw [h0] at hx
        cases hx)
  have hout' : τ.out = FMap.empty := FMap.ext_val (funext hout)
  have htbl : τ.toTbl = T := hR.tbl.trans hU.tbl
  have hrest : τ.rest = emp := hR.rest.trans hU.rest
  have htok : τ.tok = tokOne t o := hR.tok.trans hU.tok
  obtain ⟨Tτ, poolτ, tokτ, outτ, restτ⟩ := τ
  obtain rfl : Tτ = T := htbl
  obtain rfl : poolτ = FMap.single t (d e, p) := hpool
  obtain rfl : tokτ = tokOne t o := htok
  obtain rfl : outτ = FMap.empty := hout'
  obtain rfl : restτ = emp := hrest
  rfl

variable {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml} {e : Z}

theorem LeRet.proof_ro_sreach_bind (h : LeRet M sem D c (Tree.ret e) p) [MulAction (FinPerm 𝔸) E.Q]
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    ∃ D₂ : Finset 𝔸, (sys M sem E).SReach (D₁, Cfg.one T t (Tree.bind c d) p o, q)
      (D₂, Cfg.one T t (d e) p o, q) := by
  obtain ⟨z, hz⟩ := hF
  have hKq : Start (Env.quiet 𝔸 W Fml Z) D₁ T t p o (E.part q) :=
    ⟨Env.quiet_named D₁, hK.id, hK.tbl, hK.part, hK.tok,
      supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)⟩
  have hFq : Fits sem (Cfg.one T t c p o) ((Env.quiet 𝔸 W Fml Z).part (E.part q)) :=
    ⟨z, fitsAt_one_cast hz⟩
  obtain ⟨-, D₂, hr⟩ := h.exists_end (E := Env.quiet 𝔸 W Fml Z) Env.quiet_no_move hD hKq hFq
  obtain ⟨Dv', τ', τ₀', -, hU, hR, hsr, -⟩ := proof_ro_follow_reach (E := E) (d := d) (q := q)
    (Dv := D₁) Env.quiet_no_move hr rfl (Finset.Subset.refl D₁) (Unret.refl _) proof_ro_prel_one_bind
  obtain rfl := proof_ro_done_cont hU hR
  exact ⟨Dv', hsr⟩

theorem ValidRuns.proof_ro_of_bind_ret (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (Y × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hde : Supports (↑D : Set 𝔸) (d e)) (h : LeRet M sem D c (Tree.ret e) p)
    (hv : ValidRuns M sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c d) p) :
    ValidRuns M sem (fun _ => Q₀) (fun _ => S₀) D (d e) p := by
  refine ⟨hde, fun E _ D₁ q t T o hD hSt hSo hF D' σ' q' hr => ?_⟩
  have hFb : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q) := fits_one_iff.1 hF
  obtain ⟨D₂, hsr⟩ := h.proof_ro_sreach_bind (d := d) hD hSt hFb
  have hD₂ : D₁ ⊆ D₂ := reach_names hsr.reach
  have hK := hSt.known (hde.mono (Finset.coe_subset.2 hD))
  have hR₀ : MoreRel E D₁ D₂ (D₁, Cfg.one T t (d e) p o, q) (D₂, Cfg.one T t (d e) p o, q) := by
    refine ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩
    show (D₂, Cfg.one T t (d e) p o, q) =
      (D₁.map (1 : FinPerm 𝔸).toEmbedding ∪ D₂, (1 : FinPerm 𝔸) • Cfg.one T t (d e) p o,
        (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul, Finset.union_eq_right.2 hD₂]
  obtain ⟨v', hr', -, hK', π, hπ, rfl⟩ := (more_sim hW hE hsem hSt.env D₂).reach hR₀ hr
  have hok := hv.runs E D₁ q t T o hD hSt hSo hFb _ _ _ (hsr.reach.trans hr')
  have hπD : ∀ a ∈ D, π a = a := fun a ha => hπ a (hD ha)
  have hπt : π t = t := hπ t hSt.id
  have hi : ∀ a ∈ (↑D : Set 𝔸), π⁻¹ a = a :=
    fun a ha => FinPerm.inv_apply_of_fixes (hπD a (Finset.mem_coe.1 ha))
  refine ⟨fun hf => hok.nofault (hf.rename hE hW hsem π D₂ fun t c p ht =>
    (Cfg.supports_thr hK'.pool ht).2.1), fun s₁ x r ho => ?_, fun κ r ht => ?_⟩
  · have ho' : (π • σ').out.val (π s₁) = some (π • x, π • r) := FMap.smul_val_of_some π ho
    obtain ⟨e', hm⟩ := hok.out _ _ _ ho'
    refine ⟨π.injective (e'.trans hπt.symm), ?_⟩
    have h1 : π⁻¹ • (π • ((x, r) : Y × Part 𝔸 W Fml)) ∈ π⁻¹ • Q₀ := Set.smul_mem_smul_set hm
    rwa [inv_smul_smul, hQ π⁻¹ hi] at h1
  · have ht' := Cfg.pool_smul_node π ht
    rw [hπt] at ht'
    have h1 : π⁻¹ • (π • r) ∈ π⁻¹ • S₀ := Set.smul_mem_smul_set (hok.stop _ _ ht')
    rwa [inv_smul_smul, hS π⁻¹ hi] at h1

theorem ValidRuns.proof_ro_of_bind_ret_univ (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (h : LeRet M sem D c (Tree.ret e) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (d e) p :=
  ValidRuns.proof_ro_of_bind_ret hW hE hsem (fun _ _ => Set.smul_set_univ) (fun _ _ => Set.smul_set_empty)
    (hd.apply_of hsd (supports_iff_supp.2 h.supp_ret)) h hv

end Follow

section Unit

variable {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {p : Part 𝔸 W Fml} {e : Z}

theorem EquivRet.proof_ro_bind_of_ret (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (h : LeRet M sem D c (Tree.ret e) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p) :
    EquivRet M sem D (Tree.bind c d) (d e) p := by
  have hv' := ValidRuns.proof_ro_of_bind_ret_univ hW hE hsem hd hsd h hv
  have key := EquivRet.bind_left hW hM hE hI hsem hd hsd ⟨h, h.ret_conv hW hE hsem⟩ hv
    (by rw [Tree.ret_bind]; exact hv')
  rwa [Tree.ret_bind] at key

theorem EquivRet.proof_ro_bind_of_bot (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (h : LeRet M sem D c ⊥ p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p) :
    EquivRet M sem D (Tree.bind c d) ⊥ p := by
  have key := EquivRet.bind_left hW hM hE hI hsem hd hsd ⟨h, h.bot_conv⟩ hv
    (by rw [Tree.bot_bind]; exact ValidRuns.bot _ _ D p)
  rwa [Tree.bot_bind] at key

end Unit

section Laws

variable {D : Finset 𝔸} {p : Part 𝔸 W Fml}

omit [Nominal 𝔸 Z] in
theorem EquivRet.proof_ro_discard_roR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : Tree (thrSigF 𝔸 Fml S).R Y}
    (hro : ∃ e : X, LeRet M sem D c (Tree.ret e) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D r p) :
    EquivRet M sem D (Tree.bind c fun _ => r) r p := by
  obtain ⟨e, he⟩ := hro
  exact EquivRet.proof_ro_bind_of_ret (d := fun _ : X => r) hW hM hE hI hsem
    (fun π hπ _ => hv'.sup π hπ) (Finset.Subset.refl D) he hv

theorem EquivRet.proof_ro_duplicate_roR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z}
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hro : RoR M sem D c p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun x => r x x) p) :
    EquivRet M sem D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p := by
  have hsub := Finset.Subset.refl D
  rcases hro with ⟨e, he⟩ | hb
  · -- both sides are `r e e`
    have h1 : EquivRet M sem D (Tree.bind c fun x => Tree.bind c fun y => r x y)
        (Tree.bind c fun y => r e y) p :=
      EquivRet.proof_ro_bind_of_ret (d := fun x => Tree.bind c fun y => r x y) hW hM hE hI hsem
        (Machine.funSupports_bind_snd he.valid.sup hr) hsub he hv
    have h2 : EquivRet M sem D (Tree.bind c fun y => r e y) (r e e) p :=
      EquivRet.proof_ro_bind_of_ret (d := fun y => r e y) hW hM hE hI hsem
        (Machine.funSupports_left hr he.supp_ret) hsub he h1.1.valid'
    have h3 : EquivRet M sem D (Tree.bind c fun x => r x x) (r e e) p :=
      EquivRet.proof_ro_bind_of_ret (d := fun x => r x x) hW hM hE hI hsem (Machine.funSupports_diag hr) hsub he
        hv'
    exact (h1.trans h2).trans h3.symm
  · -- both sides are `⊥`
    have h1 : EquivRet M sem D (Tree.bind c fun x => Tree.bind c fun y => r x y) ⊥ p :=
      EquivRet.proof_ro_bind_of_bot (d := fun x => Tree.bind c fun y => r x y) hW hM hE hI hsem
        (Machine.funSupports_bind_snd hb.valid.sup hr) hsub hb hv
    have h3 : EquivRet M sem D (Tree.bind c fun x => r x x) ⊥ p :=
      EquivRet.proof_ro_bind_of_bot (d := fun x => r x x) hW hM hE hI hsem (Machine.funSupports_diag hr) hsub hb
        hv'
    exact h1.trans h3.symm

theorem EquivRet.proof_ro_commute_roR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {c₂ : Tree (thrSigF 𝔸 Fml S).R Y}
    {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z}
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hro₁ : RoR M sem D c₁ p)
    (hro₂ : RoR M sem D c₂ p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p) :
    EquivRet M sem D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p := by
  have hsub := Finset.Subset.refl D
  have hc₁ : Supports (↑D : Set 𝔸) c₁ := hro₁.elim (fun ⟨_, h⟩ => h.valid.sup) fun h => h.valid.sup
  have hc₂ : Supports (↑D : Set 𝔸) c₂ := hro₂.elim (fun ⟨_, h⟩ => h.valid.sup) fun h => h.valid.sup
  have hdL := Machine.funSupports_bind_snd hc₂ hr
  have hdR := Machine.funSupports_bind_fst hc₁ hr
  rcases hro₁ with ⟨e₁, he₁⟩ | hb₁
  · have hL : EquivRet M sem D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
        (Tree.bind c₂ fun y => r e₁ y) p :=
      EquivRet.proof_ro_bind_of_ret (d := fun x => Tree.bind c₂ fun y => r x y) hW hM hE hI hsem hdL hsub
        he₁ hv
    rcases hro₂ with ⟨e₂, he₂⟩ | hb₂
    · -- both sides are `r e₁ e₂`
      have hL' : EquivRet M sem D (Tree.bind c₂ fun y => r e₁ y) (r e₁ e₂) p :=
        EquivRet.proof_ro_bind_of_ret (d := fun y => r e₁ y) hW hM hE hI hsem
          (Machine.funSupports_left hr he₁.supp_ret) hsub he₂ hL.1.valid'
      have hR : EquivRet M sem D (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y)
          (Tree.bind c₁ fun x => r x e₂) p :=
        EquivRet.proof_ro_bind_of_ret (d := fun y => Tree.bind c₁ fun x => r x y) hW hM hE hI hsem hdR
          hsub he₂ hv'
      have hR' : EquivRet M sem D (Tree.bind c₁ fun x => r x e₂) (r e₁ e₂) p :=
        EquivRet.proof_ro_bind_of_ret (d := fun x => r x e₂) hW hM hE hI hsem
          (Machine.funSupports_right hr he₂.supp_ret) hsub he₁ hR.1.valid'
      exact (hL.trans hL').trans (hR.trans hR').symm
    · -- both sides are `⊥`
      have hL' : EquivRet M sem D (Tree.bind c₂ fun y => r e₁ y) ⊥ p :=
        EquivRet.proof_ro_bind_of_bot (d := fun y => r e₁ y) hW hM hE hI hsem
          (Machine.funSupports_left hr he₁.supp_ret) hsub hb₂ hL.1.valid'
      have hR : EquivRet M sem D (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) ⊥ p :=
        EquivRet.proof_ro_bind_of_bot (d := fun y => Tree.bind c₁ fun x => r x y) hW hM hE hI hsem hdR
          hsub hb₂ hv'
      exact (hL.trans hL').trans hR.symm
  · have hL : EquivRet M sem D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) ⊥ p :=
      EquivRet.proof_ro_bind_of_bot (d := fun x => Tree.bind c₂ fun y => r x y) hW hM hE hI hsem hdL hsub
        hb₁ hv
    rcases hro₂ with ⟨e₂, he₂⟩ | hb₂
    · have hR : EquivRet M sem D (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y)
          (Tree.bind c₁ fun x => r x e₂) p :=
        EquivRet.proof_ro_bind_of_ret (d := fun y => Tree.bind c₁ fun x => r x y) hW hM hE hI hsem hdR
          hsub he₂ hv'
      have hR' : EquivRet M sem D (Tree.bind c₁ fun x => r x e₂) ⊥ p :=
        EquivRet.proof_ro_bind_of_bot (d := fun x => r x e₂) hW hM hE hI hsem
          (Machine.funSupports_right hr he₂.supp_ret) hsub hb₁ hR.1.valid'
      exact hL.trans (hR.trans hR').symm
    · have hR : EquivRet M sem D (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) ⊥ p :=
        EquivRet.proof_ro_bind_of_bot (d := fun y => Tree.bind c₁ fun x => r x y) hW hM hE hI hsem hdR
          hsub hb₂ hv'
      exact hL.trans hR.symm

end Laws

end Pool

end SSA
