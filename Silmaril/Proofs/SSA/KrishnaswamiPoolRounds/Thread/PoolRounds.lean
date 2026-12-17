module

public import Silmaril.SSA.KrishnaswamiPoolRounds.Thread.PoolRounds.Defs
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolRounds.lean
   Revision 488dd80e56e92af0a1f7b2bed52e6e11b609dd8e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

section Round

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {s : RStart 𝔸 S W Fml Y A E.Q} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

theorem RoundAt.proof_reach' (hW : NomSepAlg.W1 𝔸 W) (h : RoundAt M sem E c F Mid Sp t s u v)
    (hr : (sys M sem E).Reach u u') : ∃ v', RoundAt M sem E c F Mid Sp t s u' v' := by
  obtain ⟨v', hv, hrel⟩ := (resume_split_sound hW).reach h.rel hr
  have hv' : (sys M sem (E.resume M sem (Tree.go c) F)).Reach v v' := reach_resume_iff.2 hv
  exact ⟨v', h.start, h.sup, h.fits, h.reach.trans hv', h.valid.reach hv', hrel⟩

theorem RoundAt.proof_tr (hW : NomSepAlg.W1 𝔸 W) (h : RoundAt M sem E c F Mid Sp t s u v)
    (ht : (sys M sem E).tr u u') : ∃ v', RoundAt M sem E c F Mid Sp t s u' v' :=
  h.proof_reach' hW (Relation.ReflTransGen.single ht)

theorem RoundAt.proof_ret (hK : Known E u.1 u.2.1 u.2.2) (h : RoundAt M sem E c F Mid Sp t s u v)
    {x' : A} {p' : Part 𝔸 W Fml}
    (hs : v.2.1.pool.val t = some (Tree.ret (Sum.inr x'), p')) :
    u.2.1.pool.val t = some (Tree.dagger c x', p') ∧ v.1 = u.1 ∧
      (Sum.inr x', p') ∈ Mid u.1 ∧ Supports (↑u.1 : Set 𝔸) x' := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  have hval := h.valid
  obtain ⟨ρ₁, hP, hJ, hDD, hsubD, -, -⟩ := h.rel
  cases hJ with
  | mk hsp hside hfit hsub hids =>
    obtain ⟨z, hF⟩ := hfit
    have hz : supp z.1 ⊆ D := hK.supp_whole hF
    obtain rfl : D₁ = D :=
      Finset.Subset.antisymm ((hsubD z hF).trans (Finset.union_subset (Finset.Subset.refl _) hz))
        hDD
    obtain ⟨c', hρ, hb⟩ := hP.thr hs
    obtain rfl : c' = Tree.dagger c x' := by
      rw [show c' = Tree.bind (Tree.ret (Sum.inr x')) (Tree.go c) from hb]
      exact Tree.go_inr c x'
    have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
    have hstep : (W3r M sem E (Tree.go c)).a (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ ∅ ∪ supp z.1, (σ₁.dropThr t).putOut t (Sum.inr x') p', (σ₂, g₁, q)) :=
      EStep.mk hF₁ (Step.ret hs) (Finset.disjoint_empty_left _)
    have htr : (sys M sem (E.resume M sem (Tree.go c) F)).tr (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ ∅ ∪ supp z.1, (σ₁.dropThr t).putOut t (Sum.inr x') p', (σ₂, g₁, q)) := by
      rw [sys_resume]
      exact Sys3.apart_tr_iff.2 (Or.inl (Or.inl hstep))
    have hmid := ((hval.tr htr).here.2.out t (Sum.inr x') p' (by simp [Cfg.putOut])).2
    have e : D₁ ∪ ∅ ∪ supp z.1 = D₁ := by
      rw [Finset.union_empty, Finset.union_eq_left.2 hz]
    rw [e] at hmid
    have hsup : Supports (↑D₁ : Set 𝔸)
        (Tree.ret (Sum.inr x') : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) :=
      hval.here.1.sup t _ p' hs
    exact ⟨hsp.pool.left hρ, rfl, hmid, fun π hπ =>
      Sum.inr.inj (Tree.ret_inj ((Tree.smul_ret π (Sum.inr x')).symm.trans (hsup π hπ)))⟩

theorem RoundAt.proof_init (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hc : FunSupports (↑sd : Set 𝔸) c)
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {x : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (ht : σ.pool.val t = some (Tree.dagger c x, p))
    (hv : ValidRuns M sem Mid Sp D (c x) p) (hSp : StopOk sem Sp (σ.tok.val t)) :
    ∃ g₁, RoundAt M sem E c F Mid Sp t ⟨D, σ.toTbl, x, p, σ.tok.val t, (σ.sansD16 t, g₁, q)⟩
      (D, σ, q) (D, Cfg.one σ.toTbl t (c x) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) := by
  have hfit : Fits sem σ (E.part q) := hG.here.fits
  obtain ⟨g₁, hside⟩ := split_sideD16 ht hfit
  obtain ⟨htD, -, hp⟩ := Cfg.supports_thr hK.pool ht
  have hσ₂ : Supports (↑D : Set 𝔸) (σ.sansD16 t) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK.pool (Finset.mem_coe.2 htD)) (Finset.mem_coe.2 htD))
      Tbl.supports_nil
  have hSt : Start E D σ.toTbl t p (σ.tok.val t) q :=
    ⟨hK.env, htD, Cfg.supports_tbl hK.pool, hp, fun Q hQ => (Cfg.supports_tok hK.pool hQ).2,
      hK.state⟩
  have hgo : FunSupports (↑sd : Set 𝔸) (Tree.go c) := funSupports_elim_ret hc.dagger
  have hSt' : Start (E.resume M sem (Tree.go c) F) D σ.toTbl t p (σ.tok.val t)
      (σ.sansD16 t, g₁, q) :=
    Start.resume hW hM hE hI hsem hgo hsd
      (fun π hπ => hFπ π fun a ha => hπ a (hsd ha)) hSt hσ₂ hside
  have hfit₁ : Fits sem (Cfg.one σ.toTbl t (c x) p (σ.tok.val t)) g₁ :=
    split_fitsD16 ht hfit hside (c x)
  have hval := hv.valid hW (Finset.Subset.refl D) hSt' hSp hfit₁
  have e : σ.setThr t (Tree.bind (c x) (Tree.go c)) p = σ := by
    rw [show Tree.bind (c x) (Tree.go c) = Tree.dagger c x from (Tree.dagger_fix c x).symm]
    exact Cfg.setThr_self ht
  have hrel := split_frel_of (d := Tree.go c) (I := Sound M sem E) ht hfit hside
    (Cfg.ids_subset hK.pool) (c x) (by rw [e]; exact hG)
  rw [e] at hrel
  exact ⟨g₁, hSt', hv.sup, hfit₁, Relation.ReflTransGen.refl, hval, hrel⟩

end Round

theorem proof_list_choose {α β : Type*} {P : α → β → Prop} (L : List (α × β))
    (h : ∀ e ∈ L, ∃ v', P e.1 v') :
    ∃ L' : List (α × β), L'.map Prod.fst = L.map Prod.fst ∧ ∀ e ∈ L', P e.1 e.2 := by
  induction L with
  | nil => exact ⟨[], rfl, fun e he => (List.not_mem_nil he).elim⟩
  | cons e L ih =>
    obtain ⟨v', hv'⟩ := h e List.mem_cons_self
    obtain ⟨L', hL', hP⟩ := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨(e.1, v') :: L', by simp [hL'], fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hv'
    · exact hP e' he'

section Rounds

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {o : Option Fml} {D₀ : Finset 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {L : List (RStart 𝔸 S W Fml Y A E.Q ×
    (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)))}

theorem Rounds.proof_tr (hW : NomSepAlg.W1 𝔸 W) (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    (ht : (sys M sem E).tr u u') :
    ∃ L', L'.map Prod.fst = L.map Prod.fst ∧ Rounds M sem E c F Mid Sp t o D₀ u' L' := by
  obtain ⟨L', hL', hR⟩ := proof_list_choose (P := fun s v => RoundAt M sem E c F Mid Sp t s u' v) L
    fun e he => (h.rounds e he).proof_tr hW ht
  refine ⟨L', hL', ?_⟩
  have hG' := h.sound.tr ht
  obtain ⟨hb, hK, -, htD, htok, -⟩ := h
  rcases ht with hs | ⟨acc, hm⟩
  · have hK' := hK.step hW hs
    cases hs with
    | @mk D σ σ' q s B N z hF hst hd =>
      have htB : t ∉ B := fun hB => Finset.disjoint_left.1 hd hB (Finset.mem_union_left _ htD)
      exact ⟨hb.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', hG',
        Finset.mem_union_left _ (Finset.mem_union_left _ htD), fun h => by
          rw [hst.tok_of htB h]
          rcases Finset.mem_union.1 (hst.pool_dom h) with h' | h'
          · exact htok h'
          · exact (htB h').elim, hR⟩
  · have hK' := hK.move hm
    cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit' hd =>
      exact ⟨hb.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', hG',
        Finset.mem_union_left _ (Finset.mem_union_left _ htD), fun h => by
          have h' : t ∈ σ.pool.dom := by
            rw [← hmv.ids.1]
            exact h
          rw [hmv.tok_of hF.out h']
          exact htok h', hR⟩

theorem Rounds.proof_reach (hW : NomSepAlg.W1 𝔸 W) (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    (hr : (sys M sem E).Reach u u') :
    ∃ L', L'.map Prod.fst = L.map Prod.fst ∧ Rounds M sem E c F Mid Sp t o D₀ u' L' := by
  induction hr with
  | refl => exact ⟨L, rfl, h⟩
  | tail _ ht ih =>
    obtain ⟨L₁, hL₁, h₁⟩ := ih
    obtain ⟨L₂, hL₂, h₂⟩ := h₁.proof_tr hW ht
    exact ⟨L₂, hL₂.trans hL₁, h₂⟩

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hc : FunSupports (↑D₀ : Set 𝔸) c)
  (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) → ∀ q, F q → F (π • q))
  (hSp : StopOk sem Sp o)
  (hk : ∀ D x p, D₀ ⊆ D → Supports (↑D : Set 𝔸) x → (Sum.inr x, p) ∈ Mid D →
    ValidRuns M sem Mid Sp D (c x) p)

include hW hM hE hI hsem hc hFπ hSp hk

theorem Rounds.proof_snoc (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    {e : RStart 𝔸 S W Fml Y A E.Q ×
      (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q))}
    (he : e ∈ L) {x' : A} {p' : Part 𝔸 W Fml}
    (hs : e.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), p')) :
    ∃ e', Rounds M sem E c F Mid Sp t o D₀ u (L ++ [e']) ∧ e'.1.x = x' ∧ e'.1.p = p' ∧
      e'.1.D = u.1 := by
  obtain ⟨hthr, -, hmid, hsup⟩ := (h.rounds e he).proof_ret h.known hs
  obtain ⟨D, σ, q⟩ := u
  have htok : σ.tok.val t = o := h.tok (FMap.mem_dom_of_eq_some hthr)
  obtain ⟨g₁, hR⟩ := RoundAt.proof_init (F := F) hW hM hE hI hsem hc hFπ h.base h.known h.sound hthr
    (hk D x' p' h.base hsup hmid) (by rw [htok]; exact hSp)
  refine ⟨(⟨D, σ.toTbl, x', p', σ.tok.val t, (σ.sansD16 t, g₁, q)⟩,
    (D, Cfg.one σ.toTbl t (c x') p' (σ.tok.val t), (σ.sansD16 t, g₁, q))),
    ⟨h.base, h.known, h.sound, h.tid, h.tok, fun e' he' => ?_⟩, rfl, rfl, rfl⟩
  rcases List.mem_append.1 he' with he' | he'
  · exact h.rounds e' he'
  · obtain rfl := List.mem_singleton.1 he'
    exact hR

omit hk in
theorem Rounds.proof_init {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}
    (hD : D₀ ⊆ D) (hSt : Start E D T t p o q)
    (hG : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hv : ValidRuns M sem Mid Sp D (c a) p) :
    ∃ e, Rounds M sem E c F Mid Sp t o D₀ (D, Cfg.one T t (Tree.dagger c a) p o, q) [e] ∧
      e.1.x = a ∧ e.1.p = p ∧ e.1.D = D := by
  have hthr : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).pool.val t =
      some (Tree.dagger c a, p) := FMap.val_single_self _ _
  have htok : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).tok.val t = o :=
    tokOne_val_self t o
  have hK : Known E D (Cfg.one T t (Tree.dagger c a) p o) q :=
    hSt.known (hG.here.sup t _ p hthr)
  obtain ⟨g₁, hR⟩ := RoundAt.proof_init (F := F) hW hM hE hI hsem hc hFπ hD hK hG hthr hv
    (by rw [htok]; exact hSp)
  refine ⟨(?s, ?v), ⟨hD, hK, hG, hSt.id, fun _ => htok, fun e' he' => ?h⟩, ?_, ?_, ?_⟩
  case h =>
    obtain rfl := List.mem_singleton.1 he'
    exact hR
  all_goals rfl

end Rounds

end SSA.SC.Pool
