module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClDiv.Defs
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClEnd.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryDiv.Thread.PoolTotClDiv.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolTotClDiv.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (TotClBelow ThrPost)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

variable {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}}

theorem StageAt.proof_mono {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {α : Ordinal.{u}} (h : StageAt M sem lvl D o c p α) (hD : D ⊆ D') :
    StageAt M sem lvl D' o c p α := by
  obtain ⟨Q, Sp, D₀, m, O, hD₀, hs, hSp⟩ := h
  exact ⟨Q, Sp, D₀, m, O, hD₀.trans hD, hs, hSp⟩

theorem StageCl.proof_mono (hG : StageCl M sem lvl D σ Rk) (hD : D ⊆ D') :
    StageCl M sem lvl D' σ Rk := fun t c p ht => (hG t c p ht).proof_mono hD

theorem GoodCl.proof_stageCl (hG : GoodCl M sem lvl D σ Rk) : StageCl M sem lvl D σ Rk :=
  fun t c p ht => by
    obtain ⟨Q, Sp, D₀, m, O, hD₀, hs, -, hP⟩ := hG.thr t c p ht
    exact ⟨Q, Sp, D₀, m, O, hD₀, hs, hP.stopOk⟩

theorem StageCl.proof_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hG : StageCl M sem lvl D σ Rk) (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) :
    Sound M sem E (D, σ, q) :=
  SSA.SC.Pool.sound_all hW hM hE hI hsem hK hfit fun t c p ht => by
    obtain ⟨Q, Sp, D₀, m, O, hD₀, hs, hSp⟩ := hG t c p ht
    exact ⟨_, D₀, hD₀, hSp, (totClO_iff.1 hs).1.conseq (fun _ _ _ => trivial) fun _ => subset_rfl⟩

theorem StageCl.proof_goOn {t : 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml}
    {β : Ordinal.{u}} (hG : StageCl M sem lvl D σ Rk) (htm : t ∈ σ.pool.dom) (hD : D ⊆ D')
    (hpool : σ'.pool = σ.pool.insert t (c', p')) (htok : σ'.tok = σ.tok) (hβ : β < Rk t)
    (hc : StageAt M sem lvl D' (σ.tok.val t) c' p' β) :
    StageCl M sem lvl D' σ' (Function.update Rk t β) ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map (Function.update Rk t β))
        (σ.pool.dom.val.map Rk) := by
  refine ⟨fun s c₁ p₁ hs => ?_, ?_⟩
  · rw [hpool] at hs
    rw [htok]
    by_cases hst : s = t
    · subst hst
      rw [FMap.val_insert_self] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      rw [Function.update_self]
      exact hc
    · rw [FMap.val_insert_of_ne _ hst] at hs
      rw [Function.update_of_ne hst]
      exact (hG s c₁ p₁ hs).proof_mono hD
  · rw [hpool, FMap.dom_insert, Finset.insert_eq_of_mem htm]
    exact cutExpand_update _ Rk _ htm hβ

theorem StageCl.proof_step {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {m : WithTop ℕ} {O : Finset ℕ} {β : Ordinal.{u}}
    (hG : StageCl M sem lvl D σ Rk) (hfit : FitsAt sem σ g z) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) (ht : σ.pool.val t = some (c, p)) (hD₀ : D₀ ⊆ D) (hβ : β < Rk t)
    (hF : M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D₀ c p m O)
    (hSp : StopOk sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) (σ.tok.val t)) :
    ∃ Rk' : 𝔸 → Ordinal.{u}, StageCl M sem lvl (D ∪ N) σ' Rk' ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map Rk') (σ.pool.dom.val.map Rk) := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hDN : D ⊆ D ∪ N := Finset.subset_union_left
  rcases SSA.SC.Pool.Step.safeDTF_tok h hF ht hfit (hd.mono_right hD₀) with
    ⟨hpool, htok⟩ | ⟨c', p', D₁, m', O', hD₁, hpool, htok, hs⟩ |
    ⟨a, cc, pc, c', p', Qf, hap, haD, hpool, htok, hsc, hsp⟩
  · refine ⟨Rk, fun s c₁ p₁ hs => ?_, ?_⟩
    · rw [hpool] at hs
      have hst : s ≠ t := by
        rintro rfl
        rw [FMap.val_erase_self] at hs
        cases hs
      rw [FMap.val_erase_of_ne _ hst] at hs
      rw [htok s hst]
      exact (hG s c₁ p₁ hs).proof_mono hDN
    · rw [hpool, FMap.dom_erase]
      exact cutExpand_erase _ Rk _ htm
  · exact ⟨_, hG.proof_goOn htm hDN hpool htok hβ
      ⟨Q, Sp, D₁, m', O', hD₁.trans (Finset.union_subset_union_left hD₀), hs, hSp⟩⟩
  · have hta : t ≠ a := fun e => hap (e ▸ htm)
    have haD' : insert a D₀ ⊆ D ∪ N := haD.trans (Finset.union_subset_union_left hD₀)
    refine ⟨Function.update (Function.update Rk a β) t β, fun s c₁ p₁ hs => ?_, ?_⟩
    · rw [hpool] at hs
      rw [htok]
      by_cases hst : s = t
      · subst hst
        rw [FMap.val_insert_self] at hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
        rw [Function.update_self, FMap.val_insert_of_ne _ hta]
        exact ⟨Q, Sp, _, m, O, haD', hsp, hSp⟩
      · rw [FMap.val_insert_of_ne _ hst] at hs
        rw [Function.update_of_ne hst]
        by_cases hsa : s = a
        · subst hsa
          rw [FMap.val_insert_self] at hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
          rw [Function.update_self, FMap.val_insert_self]
          exact ⟨_, _, _, _, _, haD', hsc, fun _ r hr => by obtain ⟨O', hr⟩ := hr; exact hr.1⟩
        · rw [FMap.val_insert_of_ne _ hsa] at hs
          rw [Function.update_of_ne hsa, FMap.val_insert_of_ne _ hsa]
          exact (hG s c₁ p₁ hs).proof_mono hDN
    · rw [hpool, FMap.dom_insert, FMap.dom_insert,
        Finset.insert_eq_of_mem (Finset.mem_insert_of_mem htm)]
      exact cutExpand_fork _ Rk _ htm hap hβ

theorem StageCl.proof_move {g g' z : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hG : StageCl M sem lvl D σ Rk) (hfit : FitsAt sem σ g z) (h : Move sem σ g l σ' g') :
    StageCl M sem lvl D σ' Rk := by
  cases h with
  | quiet _ => exact hG
  | node _ _ => exact hG
  | @cont _ t x p₀ p₀' ho _ _ =>
    intro s c p hs
    have hs' : σ.pool.val s = some (c, p) := hs
    have hst : s ≠ t := by
      rintro rfl
      exact Finset.disjoint_left.1 hfit.out (FMap.mem_dom_of_eq_some hs')
        (FMap.mem_dom_of_eq_some ho)
    show StageAt M sem lvl D ((σ.tok.erase t).val s) c p (Rk s)
    rw [FMap.val_erase_of_ne _ hst]
    exact hG s c p hs'

theorem StageCl.proof_below_divAt (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hG : StageCl M sem lvl D σ Rk) (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hb : AtBelow M sem lvl D σ Rk) :
    ∃ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (Rk' : 𝔸 → Ordinal.{u}),
      StageCl M sem lvl D' σ' Rk' ∧ Known E D' σ' q ∧ Fits sem σ' (E.part q) ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map Rk') (σ.pool.dom.val.map Rk) ∧
      ∀ q', DivAt M sem E D σ q q' → ∃ q'', DivAt M sem E D' σ' q q'' := by
  obtain ⟨t, c, p, Q, Sp, D₀, m, O, β, ht, hD₀, hβ, hv,
    ⟨Y, _, c₀, c₀', k, D₁, rfl, hD₁, hk, hle, hs'⟩, hSp⟩ := hb
  have hv' := (totClO_iff.1 hs').1
  have hDD : D ⊆ D ∪ D₁ := Finset.subset_union_left
  have hD₁' : D₁ ⊆ D ∪ D₁ := Finset.subset_union_right
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  obtain ⟨hG', hcut⟩ := hG.proof_goOn (σ' := σ.setThr t (c₀'.bind k) p) htm hDD rfl rfl hβ
    ⟨Q, Sp, D₁, m, O, hD₁', hs', hSp⟩
  have hK' : Known E (D ∪ D₁) (σ.setThr t (c₀'.bind k) p) q :=
    (hK.mono hDD).setThr ht (hv'.sup.mono (Finset.coe_subset.2 hD₁'))
  obtain ⟨g₁, -, -, hrep⟩ := replace_start ht hfit
  have hfit' : Fits sem (σ.setThr t (c₀'.bind k) p) (E.part q) := (hrep _).2
  have hle' : LeR M sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D₁ (c₀.bind k) (c₀'.bind k) p :=
    LeRet.bind_left hW hM hE hI hsem hk subset_rfl hle
      ((hv.mono hD₁).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      (hv'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
  have hP' : PoolLeR M sem E (D ∪ D₁) σ (σ.setThr t (c₀'.bind k) p) q :=
    hle'.poolLeR hW hM hE hI hsem hD₁' ht (hK.mono hDD)
      ((hG.proof_mono hDD).proof_sound hW hM hE hI hsem (hK.mono hDD) hfit)
      (hG'.proof_sound hW hM hE hI hsem hK' hfit') hSp
  refine ⟨D ∪ D₁, _, _, hG', hK', hfit', hcut, fun q' hd => ?_⟩
  obtain ⟨π, -, hd'⟩ := SSA.SC.Pool.DivAt.more hW hE hsem hK D₁ hd
  exact ⟨π • q', hP'.le.divAt _ hd'⟩

theorem StageCl.proof_unfold_of_not_atBelow {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hG : StageCl M sem lvl D σ Rk) (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hb : ¬ AtBelow M sem lvl D σ Rk) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    ∃ (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸) (m : WithTop ℕ)
      (O : Finset ℕ) (β : Ordinal.{u}), D₀ ⊆ D ∧ β < Rk t ∧
        M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D₀ c p m O ∧
        StopOk sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) (σ.tok.val t) := by
  obtain ⟨Q, Sp, D₀, m, O, hD₀, hs, hSp⟩ := hG t c p ht
  obtain ⟨hv, hcl⟩ := totClO_iff.1 hs
  obtain ⟨β, hβ, hF | hB⟩ := hcl (HasStart.of_thr hK hfit ht)
  · exact ⟨Q, Sp, D₀, m, O, β, hD₀, hβ, hF, hSp⟩
  · exact (hb ⟨t, c, p, Q, Sp, D₀, m, O, β, ht, hD₀, hβ, hv, hB, hSp⟩).elim

theorem StageCl.proof_not_divAt (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hG : StageCl M sem lvl D σ Rk) (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) :
    ∀ q', ¬ DivAt M sem E D σ q q' := by
  have hwf : WellFounded (Relation.CutExpand (fun a b : Ordinal.{u} => a < b)) :=
    WellFounded.cutExpand (hr := wellFounded_lt)
  generalize hμ : σ.pool.dom.val.map Rk = μ
  induction μ using hwf.induction generalizing D σ Rk q with
  | _ μ ih =>
    rintro q' ⟨D', σ', hr, hdiv⟩

    have hB : ∀ (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (Rk : 𝔸 → Ordinal.{u}),
        StageCl M sem lvl v.1 v.2.1 Rk → Known E v.1 v.2.1 v.2.2 →
        Fits sem v.2.1 (E.part v.2.2) → v.2.1.pool.dom.val.map Rk = μ →
        AtBelow M sem lvl v.1 v.2.1 Rk → ∀ q₁, DivAt M sem E v.1 v.2.1 v.2.2 q₁ → False := by
      intro v Rk hG hK hfit hμ hb q₁ hd
      obtain ⟨D₂, σ₂, Rk₂, hG₂, hK₂, hfit₂, hcut, htr⟩ :=
        hG.proof_below_divAt hW hM hE hI hsem hK hfit hb
      obtain ⟨q'', hd''⟩ := htr q₁ hd
      exact ih _ (hμ ▸ hcut) hG₂ hK₂ hfit₂ rfl q'' hd''

    have hS : ∀ (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (Rk : 𝔸 → Ordinal.{u}),
        StageCl M sem lvl v.1 v.2.1 Rk → Known E v.1 v.2.1 v.2.2 →
        Fits sem v.2.1 (E.part v.2.2) → v.2.1.pool.dom.val.map Rk = μ →
        ¬ AtBelow M sem lvl v.1 v.2.1 Rk →
        ∀ v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q, (sys M sem E).step v v₁ →
          ∀ q₁, DivAt M sem E v₁.1 v₁.2.1 v₁.2.2 q₁ → False := by
      intro v Rk hG hK hfit hμ hb v₁ hs q₁ hd
      have hK₁ := Known.step (M := M) (sem := sem) (E := E) hW (s := v) (s' := v₁) hK hs
      cases hs with
      | mk hFz hst hdis =>
        obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.1 hst.mem_pool
        obtain ⟨Q, Sp, D₀, m, O, β, hD₀, hβ, hF, hSp⟩ := hG.proof_unfold_of_not_atBelow hK hfit hb ht
        obtain ⟨Rk', hG', hcut⟩ := hG.proof_step hFz hst
          (hdis.mono_right Finset.subset_union_left) ht hD₀ hβ hF hSp
        exact ih _ (hμ ▸ hcut) (hG'.proof_mono Finset.subset_union_left) hK₁ (hst.fits hfit) rfl q₁ hd

    have key : ∀ v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q, (sys M sem E).Reach v (D', σ', q') →
        ∀ Rk : 𝔸 → Ordinal.{u}, StageCl M sem lvl v.1 v.2.1 Rk → Known E v.1 v.2.1 v.2.2 →
          Fits sem v.2.1 (E.part v.2.2) → v.2.1.pool.dom.val.map Rk = μ → False := by
      intro v hrv
      induction hrv using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro Rk hG hK hfit hμ
        by_cases hb : AtBelow M sem lvl D' σ' Rk
        · exact hB (D', σ', q') Rk hG hK hfit hμ hb q' ⟨D', σ', Relation.ReflTransGen.refl, hdiv⟩
        · rcases hdiv.unfold with hbot | ⟨v₁, hs, hd'⟩
          · obtain ⟨t, p, ht⟩ := hbot
            obtain ⟨Q, Sp, D₀, m, O, β, -, -, hF, -⟩ := hG.proof_unfold_of_not_atBelow hK hfit hb ht
            exact hF.bot rfl trivial
          · exact hS (D', σ', q') Rk hG hK hfit hμ hb v₁ hs v₁.2.2
              ⟨v₁.1, v₁.2.1, Relation.ReflTransGen.refl, hd'⟩
      | @head a b htr hr' ihr =>
        intro Rk hG hK hfit hμ
        by_cases hb : AtBelow M sem lvl a.1 a.2.1 Rk
        · exact hB a Rk hG hK hfit hμ hb q' ⟨D', σ', Relation.ReflTransGen.head htr hr', hdiv⟩
        · rcases htr with hs | ⟨acc, hm⟩
          · exact hS a Rk hG hK hfit hμ hb b hs q' ⟨D', σ', hr', hdiv⟩
          · have hK₁ := Known.reach (M := M) (sem := sem) (E := E) hW (s := a) (s' := b)
              (Relation.ReflTransGen.single (Or.inr ⟨acc, hm⟩)) hK
            cases hm with
            | mk hFz _ hmv hfit' _ =>
              refine ihr Rk ((hG.proof_move hFz hmv).proof_mono
                (Finset.subset_union_left.trans Finset.subset_union_left)) hK₁ hfit' ?_
              rw [← hμ, hmv.pool_eq]
    exact key (D, σ, q) hr Rk hG hK hfit hμ

theorem TotCl.proof_not_divAt (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : TotCl M sem lvl Q Sp D c p m O) {D₁ : Finset 𝔸} (hD : D ⊆ D₁) {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {o : Option Fml} {q : E.Q} (hS : Start E D₁ T t p o q)
    (hSp : StopOk sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) o)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) (q' : E.Q) :
    ¬ DivAt M sem E D₁ (Cfg.one T t c p o) q q' := by
  obtain ⟨α, hα⟩ := hs
  have hG : StageCl M sem lvl D₁ (Cfg.one T t c p o) fun _ => α := by
    intro s c₁ p₁ hs
    have hst : s = t := by
      by_contra hne
      rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val s = none
        from FMap.val_single_of_ne hne _] at hs
      cases hs
    subst hst
    rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml X).pool.val s = some (c, p)
      from FMap.val_single_self _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml X).tok.val s = o from tokOne_val_self s o]
    exact ⟨Q, Sp, D, m, O, hD, hα, hSp⟩
  exact hG.proof_not_divAt hW hM hE hI hsem
    (hS.known ((totClO_iff.1 hα).1.sup.mono (Finset.coe_subset.2 hD))) hF q'

theorem TotCl.proof_not_le_bot (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : PostT 𝔸 W Fml X} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hst : HasStart S X sem D p)
    (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) : ¬ LeRet M sem D c ⊥ p := by
  intro h
  obtain ⟨E, _, D₁, q, t, T, o, hD, hK, hF⟩ := hst
  have hSp : StopOk sem (fun D' => {r | ∃ O', r ∈ (fun _ _ => ∅ : PostP 𝔸 W Fml) O' D'}) o :=
    StopOk.anti (fun _ r hr => by obtain ⟨_, hr⟩ := hr; exact hr) (stopOk_empty o)
  exact hs.proof_not_divAt hW hM hE hI hsem hD hK hSp (fits_one_iff.1 hF) q
    ⟨D₁, _, Relation.ReflTransGen.refl, h.div_of_le_bot hD hK (fits_one_iff.1 hF)⟩

theorem TotCl.proof_ends_of_ro (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : PostT 𝔸 W Fml X} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hst : HasStart S X sem D p)
    (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) (hro : RoR M sem D c p) :
    ∃ e : X, LeRet M sem D c (Tree.ret e) p :=
  hro.resolve_right (hs.proof_not_le_bot hW hM hE hI hsem hst)

end SSA.V5f8fd950.SC.Pool
