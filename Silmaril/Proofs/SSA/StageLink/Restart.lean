module

public import Silmaril.SSA.StageLink.Boundary.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-! Independent return boundary proof for Neel Krishnaswami's stage proposal. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {G D sn : Finset 𝔸} {g : Part 𝔸 W Fml}
  {σ : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y E.Q}
  {t : 𝔸} {tk : Option Fml} {p : Part 𝔸 W Fml}

namespace Proofs

theorem restart_of_ids {Z₁ : Type u} {η : Cfg 𝔸 S W Fml Z₁}
    {K K₁ D₁ B N : Finset 𝔸} {bs : List (𝔸 × 𝔸)} {fz : Z₁ → Y} {z : Z}
    {u : Tree (thrSigF 𝔸 Fml S).R Y} {σ' : Cfg 𝔸 S W Fml Z} {whole : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {o' : LibSt 𝔸 S W Fml Y E.Q}
    (named : E.Named G) (ok : LibOk E G o')
    (pre : PreStart M sem E G R F D σ g o sn) (apart : Apart σ o) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (ids : η.pool.dom ⊆ σ'.pool.dom)
    (rel : LzBackT M sem E F fz bs ⟨∅⟩ D₁ η (LzSt.shown x) x K (Cfg.one σ'.toTbl t u p tk) o')
    (known : Known (SSA.SC.Pool.Env.liberal M sem E F) K (Cfg.one σ'.toTbl t u p tk) o')
    (sub : D ⊆ D₁) (before : D ⊆ K₁) (after : K ⊆ K₁)
    (next : Z → Tree (thrSigF 𝔸 Fml S).R Z) (hn : FunSupports (↑G : Set 𝔸) next) :
    let g' := (SSA.SC.Pool.Env.liberal M sem E F).part o'
    let ρ := Cfg.one σ'.toTbl t (next z) p tk
    PreStart M sem E G R F K₁ ρ g' o' K₁ ∧ Apart ρ o' ∧ Fits sem ρ g' := by
  intro g' ρ
  obtain ⟨st, -, clear, tkFree, fitAll⟩ :=
    collected_of_ids named ok pre apart fit cont mv ids rel known
  have st' := st.mono after
  have hG := pre.seen.2.1.trans (pre.seen.1.trans before)
  -- The old pool's confined support may contain names that become private
  -- stand-ins. Intersect it with D *before* adding the permanent names.
  obtain ⟨s, hs, dis⟩ := pre.conf
  let V := (D ∩ s) ∪ G
  have inK : V ⊆ K₁ := Finset.union_subset (Finset.inter_subset_left.trans before) hG
  have off : Disjoint V o'.free := by
    obtain ⟨-, _, _, _, env, _⟩ := LzThr.cont_start cont
    obtain ⟨_, -, -, -, -, lib, _⟩ := rel
    rw [env] at lib
    refine Finset.disjoint_union_left.mpr ⟨?_, ok.gFree⟩
    apply Disjoint.mono_right lib.free.2.1
    exact Finset.disjoint_union_right.mpr ⟨dis.mono_left Finset.inter_subset_right,
      Finset.sdiff_disjoint.symm.mono_left (Finset.inter_subset_left.trans sub)⟩
  have hσ : Supports (↑V : Set 𝔸) σ :=
    (pre.known.pool.inter hs).mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have label : (MvLbl.cont t z p tk : MvLbl 𝔸 W Fml Z).names ⊆ V := mv.given_subset hσ
  have pool : Supports (↑V : Set 𝔸) ρ := by
    intro π hπ
    have tbl := congrArg Cfg.toTbl (mv.supports hσ label π hπ)
    change π • σ'.toTbl = σ'.toTbl at tbl
    change {t} ∪ (supp z ∪ (supp p ∪ supp tk)) ⊆ V at label
    have idt := hπ t (label (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
    have idz : π • z = z := smul_eq_of_fixes_supp fun a ha => hπ a (label (by simp [ha]))
    have idp : π • p = p := smul_eq_of_fixes_supp fun a ha => hπ a (label (by simp [ha]))
    have idtk : π • tk = tk := smul_eq_of_fixes_supp fun a ha => hπ a (label (by simp [ha]))
    unfold ρ
    rw [Cfg.smul_one, tbl, idt, idp, idtk, hn π (fun a ha => hπ a (Finset.mem_union_right _ ha)), idz]
  have hp : Supports (↑K₁ : Set 𝔸) g' :=
    supports_iff_supp.mpr (st'.env.supp_part subset_rfl st'.state)
  have emptyPart : Supports (↑K₁ : Set 𝔸) (emp : Part 𝔸 W Fml) := fun π _ => NomSepAlg.smul_emp π
  have lz : Supports (↑K₁ : Set 𝔸) (LzSt.start S Y g' o' K₁) := by
    apply LzSt.supports_iff.mpr
    exact ⟨Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
      emptyPart, FMap.supports_empty⟩, hp, st'.state, Finset.empty_subset _, Finset.empty_subset _,
      fun _ h => (List.not_mem_nil h).elim, subset_rfl, emptyPart⟩
  have id := Finset.disjoint_singleton_left.mpr clear
  have apart' : Apart ρ o' := by
    change Disjoint (({t} : Finset 𝔸) ∪ ∅) (o'.pool.pool.dom ∪ o'.pool.out.dom ∪ o'.priv)
    rwa [Finset.union_empty]
  have tok : ρ.tok.dom ⊆ {t} := by
    change (tokOne t tk).dom ⊆ {t}
    cases tk with
    | none => exact Finset.empty_subset _
    | some _ => exact subset_rfl
  obtain ⟨⟨w, hw⟩, old⟩ := fitAll u
  refine ⟨?_, apart', w, fitsAt_one_cast hw⟩
  exact
    { known := ⟨pre.known.env.mono before, pool.mono (Finset.coe_subset.mpr inK),
        fun π hπ => congrArg Sum.inl (lz π hπ)⟩
      seen := ⟨subset_rfl, hG, st'.state, hp⟩
      libProd := ok.prod
      conf := ⟨V, pool, off⟩
      libConf := ok.conf
      outThr := Finset.disjoint_empty_left _
      libThr := id.symm.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)
      libTok := (id.mono_left tok).mono_right Finset.subset_union_left
      libPrivThr := id.symm.mono_left Finset.subset_union_right
      libOld := ok.old
      tkFree := tkFree
      gFree := ok.gFree
      oldTok := fun _ h => old _ (fitsAt_one_cast h) }

theorem restart {K K₁ D₁ B N : Finset 𝔸} {bs : List (𝔸 × 𝔸)} {fz : Z → Y} {z : Z}
    {u : Tree (thrSigF 𝔸 Fml S).R Y} {σ' : Cfg 𝔸 S W Fml Z} {whole : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {o' : LibSt 𝔸 S W Fml Y E.Q}
    (named : E.Named G) (ok : LibOk E G o')
    (pre : PreStart M sem E G R F D σ g o sn) (apart : Apart σ o) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (rel : LzBackT M sem E F fz bs ⟨∅⟩ D₁ σ' (LzSt.shown x) x K (Cfg.one σ'.toTbl t u p tk) o')
    (known : Known (SSA.SC.Pool.Env.liberal M sem E F) K (Cfg.one σ'.toTbl t u p tk) o')
    (sub : D ⊆ D₁) (before : D ⊆ K₁) (after : K ⊆ K₁)
    (next : Z → Tree (thrSigF 𝔸 Fml S).R Z) (hn : FunSupports (↑G : Set 𝔸) next) :
    let g' := (SSA.SC.Pool.Env.liberal M sem E F).part o'
    let ρ := Cfg.one σ'.toTbl t (next z) p tk
    PreStart M sem E G R F K₁ ρ g' o' K₁ ∧ Apart ρ o' ∧ Fits sem ρ g' :=
  restart_of_ids named ok pre apart fit cont mv subset_rfl rel known sub before after next hn

end Proofs
end SSA.Pool.StageLink
