module

public import Silmaril.SSA.StageForward.Defs
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyS4Inv.Defs
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.SSA.StageLink.Entry.Thms
import Silmaril.SSA.StageLink.Forward.Thms
import Silmaril.SSA.StageValid.Entry.Thms

/-! Initialize the nested opaque observer.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-entry.md`. -/

public section

universe u

namespace SSA.Pool.StageForward.Entry.Proofs

open Nom SepAlg
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y} {q : E.Q}

open SSA.Ve2a996fe.SC.Pool (LzSt)
open SSA.SC.Pool (LibSt)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Ve2a996fe.SC.Pool.Env (lazyOf)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τ : A → X} {own : W → Finset 𝔸}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Ve2a996fe.SC.Pool (PreStart)
open SSA.SC.Pool.Env (liberal)
open SSA.Vf590ad4c.SC.Pool (FwdAt)

variable {o : LibSt 𝔸 S W Fml Y E.Q} {fz : Y ⊕ X → Y}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}

theorem clean (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀) (named : E.Named G)
    (gd : G ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (st : Start E D T t p tk q) (fit : Fits sem (Cfg.one T t (c a) p tk) (E.part q)) :
    let g := E.part q
    let o := LibSt.start S Y g q
    let y := LzSt.start S Y g o D
    FwdAt M sem E own G (StageLink.Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
      (Sum.map id τ) (Tree.go c) 1 [] ⟨∅⟩ y (D, Cfg.one T t (c a) p tk, (y.pool, g, o))
      (D, Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p tk, .inl y) := by
  intro g o y
  have sub := sdG.trans gd
  have image : Supports (↑D : Set 𝔸) (τ a) := fun π hπ =>
    (h.hτs π (fun i hi => hπ i (sub hi)) a).trans (congrArg τ (ha π hπ))
  have body : Supports (↑D : Set 𝔸) (b (τ a)) := fun π hπ =>
    (h.hcs' π (fun i hi => hπ i (sub hi)) _).trans (congrArg b (image π hπ))
  let R := StageLink.Rs G (Machine.namesPost J₀) c τ
  let H := liberal M sem E (fun _ => False)
  have equal : H.part o = g := SSA.SC.Pool.liberal_part_start q
  have hg : Supports (↑D : Set 𝔸) g :=
    supports_iff_supp.mpr (st.env.supp_part subset_rfl st.state)
  have idle : Supports (↑D : Set 𝔸) (cfg0 S Y : Cfg 𝔸 S W Fml Y) :=
    Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
      fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩
  have ho : Supports (↑D : Set 𝔸) o := LibSt.supports_iff.mpr
    ⟨idle, hg, st.state, Finset.empty_subset _, Finset.empty_subset _⟩
  have hx : Supports (↑D : Set 𝔸) y := LzSt.supports_iff.mpr
    ⟨idle, hg, ho, Finset.empty_subset _, Finset.empty_subset _,
      fun _ h => (List.not_mem_nil h).elim, subset_rfl, fun π _ => NomSepAlg.smul_emp π⟩
  have lazyName := StageLink.named_lazyOf (F := fun _ => False) h sdG hJ named (fun _ _ _ h => h)
  have start : Start (lazyOf M sem E G R (fun _ => False)) D T t p tk (.inl y) :=
    ⟨lazyName.mono gd, st.id, st.tbl, st.part, st.tok, fun π hπ => congrArg Sum.inl (hx π hπ)⟩
  have pk := start.known body
  have pre : PreStart M sem E G R (fun _ => False) D (Cfg.one T t (b (τ a)) p tk) g o D :=
    { known := pk
      seen := ⟨subset_rfl, gd, ho, hg⟩
      libProd := bigJoin_cfg0 g
      conf := ⟨D, pk.pool, Finset.disjoint_empty_right _⟩
      libConf := ⟨D, idle, st.state, Finset.disjoint_empty_right _⟩
      outThr := Finset.disjoint_empty_left _
      libThr := Finset.disjoint_empty_left _
      libTok := Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩
      libPrivThr := Finset.disjoint_empty_left _
      libOld := ⟨Finset.union_subset subset_rfl subset_rfl, Finset.disjoint_empty_left _⟩
      tkFree := Finset.disjoint_empty_right _
      gFree := Finset.disjoint_empty_right _
      oldTok := fun _ _ => Finset.disjoint_empty_right _ }
  have nH : H.Named D := SSA.SC.Pool.Env.Named.liberal h.hW h.hM h.hE h.hI h.hsem st.env (fun _ _ _ h => h)
  have nP : (goOn M sem E (fun _ => False) (Tree.go c)).Named D :=
    Env.Named.resume h.hW h.hM h.hE h.hI h.hsem h.hcs.resume sub nH (fun _ _ _ h => h)
  obtain ⟨w, hw⟩ := fit
  have fit' : Fits sem (Cfg.one T t (b (τ a)) p tk) g := ⟨w, fitsAt_one_cast hw⟩
  have both := (StageLink.enter own sdG h.hcs h.hτs ha mem nP
    (equal.symm ▸ pre) (equal.symm ▸ fit')).2.2
  rw [equal] at both
  exact both

end SSA.Pool.StageForward.Entry.Proofs
