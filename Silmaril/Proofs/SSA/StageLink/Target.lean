module

public import Silmaril.SSA.StageLink.Fresh.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreStart.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-! Independent proofs for Neel Krishnaswami's stage proposal. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

variable {G D : Finset 𝔸} {J₀ : Set (A × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {z' : Y ⊕ A'} {p : Part 𝔸 W Fml}

open SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable {g : Part 𝔸 W Fml} {sn B N : Finset 𝔸} {t : 𝔸} {tk : Option Fml}
  {bs : List (𝔸 × 𝔸)}

namespace Proofs

omit [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem install (t : 𝔸) (u : Tree (thrSigF 𝔸 Fml S).R Y)
    (p : Part 𝔸 W Fml) (tk : Option Fml) :
    ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
      Cfg 𝔸 S W Fml Y).setThr t u p).putTok t tk = Cfg.one Tbl.nil t u p tk := by
  have hpool : FMap.empty.insert t (u, p) = FMap.single t (u, p) := FMap.ext_val rfl
  cases tk with
  | none =>
    have htk : (FMap.empty : FMap 𝔸 Fml).erase t = FMap.empty := by
      apply FMap.ext_val
      funext a
      by_cases h : a = t <;> simp [h]
    change Cfg.mk _ (FMap.empty.insert t (u, p)) (FMap.empty.erase t) _ _ = _
    rw [hpool, htk]
    rfl
  | some φ =>
    have htk : FMap.empty.insert t φ = FMap.single t φ := FMap.ext_val rfl
    change Cfg.mk _ (FMap.empty.insert t (u, p)) (FMap.empty.insert t φ) _ _ = _
    rw [hpool, htk]
    rfl

theorem cont_target (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) {q : E.Q} {x : LzSt 𝔸 S W Fml Y E.Q}
    (cont : LzThr M sem E G (Rs G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g q sn) B N (.cont t z' p tk) x)
    (hg : G ⊆ sn) (hsn : sn ⊆ D) (st : Supports (↑D : Set 𝔸) (LzSt.start S Y g q sn))
    (label : (MvLbl.cont t z' p tk : MvLbl 𝔸 W Fml (Y ⊕ A')).given ⊆ D)
    (new : Disjoint B D) (pr : PrAt bs x) {K : Finset 𝔸}
    (reserve : D ∪ B ∪ (bs.map Prod.snd).toFinset ⊆ K) (av : Finset 𝔸) :
    ∃ (z : Y ⊕ A) (j : Finset 𝔸),
      Disjoint j (av ∪ K) ∧ j = supp (𝔸 := 𝔸) z \ K ∧ Supports (↑(K ∪ j) : Set 𝔸) z ∧
      (z, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (K ∪ j)) ∧ Sum.map id τ z = z' ∧
      ∀ T : Tbl 𝔸 W Fml, (bdPerm bs • x.pool).withTbl T = Cfg.one T t (Tree.go c z) p tk := by
  obtain ⟨-, u, hr, hpool, -, hw, -, hb, -, hseen, -, hs⟩ := LzThr.cont_start cont
  obtain ⟨pre, he, hp⟩ := pr
  rw [hb, List.append_nil] at he
  subst pre
  let L := (MvLbl.cont t z' p tk : MvLbl 𝔸 W Fml (Y ⊕ A')).given
  have hL : L = {t} ∪ (supp z' ∪ (supp p ∪ supp tk)) := rfl
  have hG : G ⊆ D := hg.trans hsn
  have hD : D ⊆ K := Finset.subset_union_left.trans (Finset.subset_union_left.trans reserve)
  -- Bindings can move stand-ins but must leave the visible label alone.
  have fix : ∀ a ∈ G ∪ L, bdPerm bs a = a := by
    intro a ha
    apply hp.fix
    · rw [hseen]
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hg ha))
      · exact Finset.mem_union_right _ ha
    · rw [hw]
      exact Finset.disjoint_left.mp new.symm ((Finset.union_subset hG label) ha)
  have fixG : ∀ a ∈ G, bdPerm bs a = a := fun _ ha => fix _ (Finset.mem_union_left _ ha)
  have fixL : ∀ a ∈ L, bdPerm bs a = a := fun _ ha => fix _ (Finset.mem_union_right _ ha)
  have idt : bdPerm bs t = t := fixL t (by simp [hL])
  have visible : supp (𝔸 := 𝔸) z' ⊆ L := by
    rw [hL]
    exact Finset.subset_union_left.trans Finset.subset_union_right
  have part : supp (𝔸 := 𝔸) p ⊆ L := by
    rw [hL]
    exact Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have idz : bdPerm bs • z' = z' := smul_eq_of_fixes_supp fun _ ha => fixL _ (visible ha)
  have idp : bdPerm bs • p = p := smul_eq_of_fixes_supp fun _ ha => fixL _ (part ha)
  have idk : bdPerm bs • tk = tk := smul_eq_of_fixes_supp fun a ha => fixL a (by simp [hL, ha])
  have allowed := Rs.smul hc ht hJ (bdPerm bs) fixG hr
  rw [idz, idp] at allowed
  -- The continuation may use stand-ins. Their images are among the
  -- names reserved for the future bindings, even if they are new to D.
  have hu : Supports (↑(D ∪ B) : Set 𝔸) u :=
    (hs D hG st).mono (Finset.coe_subset.mpr
      (Finset.union_subset subset_rfl (label.trans Finset.subset_union_left)))
  have hwD : x.wait ⊆ D ∪ B := by rw [hw]; exact Finset.subset_union_right
  have hbu : Supports (↑K : Set 𝔸) (bdPerm bs • u) := by
    apply (supports_map_smul (bdPerm bs) hu).mono
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
    exact reserve (bdPerm_seen hp hwD hv)
  obtain ⟨z, j, hd, hj, hz, hm, he, hu'⟩ :=
    (Rs.fresh_iff hc ht hJ (hG.trans hD) (part.trans (label.trans hD))).mpr
      ⟨allowed, supports_iff_supp.mpr (visible.trans (label.trans hD)), hbu⟩ av
  refine ⟨z, j, hd, hj, hz, hm, he, fun T => ?_⟩
  rw [hpool, install, Cfg.smul_one, idt, idp, idk, hu']
  rfl

theorem link_target (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')}
    {o : LibSt 𝔸 S W Fml Y E.Q} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) F D σ g o sn)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G (Rs G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g o sn) B N (.cont t z' p tk) x)
    (mv : Move sem σ g (.cont t z' p tk) σ' (LzSt.shown x)) (new : Disjoint B D)
    (pr : PrAt bs x) (whole : Part 𝔸 W Fml) (av : Finset 𝔸) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let U := (bs.map Prod.snd).toFinset
    let K := D₁ ∪ U
    (∃ s : Finset 𝔸, s ⊆ D ∧ Disjoint s (x.env.free ∪ (U \ D₁)) ∧
      Supports (↑s : Set 𝔸) σ'.toTbl ∧
      (MvLbl.cont t z' p tk : MvLbl 𝔸 W Fml (Y ⊕ A')).names ⊆ s) ∧
    ∃ (z : Y ⊕ A) (j : Finset 𝔸),
      Disjoint j (av ∪ K) ∧ j = supp (𝔸 := 𝔸) z \ K ∧ Supports (↑(K ∪ j) : Set 𝔸) z ∧
      (z, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (K ∪ j)) ∧ Sum.map id τ z = z' ∧
      (bdPerm bs • x.pool).withTbl σ'.toTbl = Cfg.one σ'.toTbl t (Tree.go c z) p tk := by
  obtain ⟨hNB, _, _, _, he, _⟩ := LzThr.cont_start cont
  subst B
  dsimp only
  constructor
  · obtain ⟨s, hs, hd⟩ := pre.conf
    have hσ := pre.known.pool.inter hs
    have hl : (MvLbl.cont t z' p tk : MvLbl 𝔸 W Fml (Y ⊕ A')).names ⊆ D ∩ s :=
      mv.given_subset hσ
    refine ⟨D ∩ s, Finset.inter_subset_left, ?_, ?_, hl⟩
    · rw [he, Finset.disjoint_union_right]
      refine ⟨hd.mono_left Finset.inter_subset_right, Finset.sdiff_disjoint.symm.mono_left ?_⟩
      exact Finset.inter_subset_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    · intro π hπ
      exact congrArg Cfg.toTbl (mv.supports hσ hl π hπ)
  · have st := supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) pre.known.state
    obtain ⟨z, j, hd, hj, hz, hm, hr, pool⟩ := cont_target hc ht hJ cont pre.seen.2.1 pre.seen.1
      st (mv.given_subset pre.known.pool) new pr
      (K := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1 ∪ (bs.map Prod.snd).toFinset)
      (Finset.union_subset_union_left Finset.subset_union_left) av
    exact ⟨z, j, hd, hj, hz, hm, hr, pool σ'.toTbl⟩

end Proofs

end SSA.Pool.StageLink
