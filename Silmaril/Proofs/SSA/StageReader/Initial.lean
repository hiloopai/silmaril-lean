module

public import Silmaril.SSA.StageReader.Progress.Thms
public import Silmaril.SSA.StageLink.Forward.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.SC.Pool (LibSt)
open StageLink (Rs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {D G : Finset 𝔸} {p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {a : A} {T : Tbl 𝔸 W Fml}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {own : W → Finset 𝔸}

namespace Proofs

theorem initial {q : E.Q}
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (gd : G ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (st : Start E D T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (run : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p tk) q) :
    let pub := Cfg.one T t (Tree.dagger b (τ a)) p tk
    Next M sem E own J₀ J' sd G c b τ D T t a p tk (LibSt.start S Y (E.part q) q) 1 (D, pub, q) pub := by
  intro pub
  let L := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
  let R := Rs G (Machine.namesPost J₀) c τ
  let o := LibSt.start S Y (E.part q) q
  let g := L.part o
  have ge : g = E.part q := SSA.SC.Pool.liberal_part_start q
  have sdD := sdG.trans gd
  have img : Supports (↑D : Set 𝔸) (τ a) := fun π hπ =>
    (unif.hτs π (fun i hi => hπ i (sdD hi)) a).trans (congrArg τ (ha π hπ))
  have body : Supports (↑D : Set 𝔸) (b (τ a)) := fun π hπ =>
    (unif.hcs' π (fun i hi => hπ i (sdD hi)) _).trans (congrArg b (img π hπ))
  have loop : Supports (↑D : Set 𝔸) (Tree.dagger b (τ a)) := fun π hπ =>
    (unif.hcs'.dagger π (fun i hi => hπ i (sdD hi)) _).trans (congrArg (Tree.dagger b) (img π hπ))
  obtain ⟨w, hw⟩ := fit
  have joined := SSA.Ve4af7af9.SC.Pool.libJoinF_start back.w1 back.equiv back.noInv back.pers
    back.semEq gd (st.known loop) (show Fits sem pub (E.part q) from ⟨w, fitsAt_one_cast hw⟩)
  have known := joined.base.base.knownS
  have hg : Supports (↑D : Set 𝔸) g :=
    supports_iff_supp.mpr (known.env.supp_part subset_rfl known.state)
  have ho : Supports (↑D : Set 𝔸) o := known.state
  have idle := (LibSt.supports_iff.mp ho).1
  have x : Supports (↑D : Set 𝔸) (LzSt.start S Y g o D) :=
    LzSt.supports_iff.mpr ⟨idle, hg, ho, Finset.empty_subset _, Finset.empty_subset _,
      fun _ h => (List.not_mem_nil h).elim, subset_rfl, fun π _ => NomSepAlg.smul_emp π⟩
  have named := StageLink.named_lazyOf (F := fun _ => False) unif sdG hJ back.named (fun _ _ _ h => h)
  have start : Start (Env.lazyOf M sem E G R (fun _ => False)) D T t p tk (.inl (LzSt.start S Y g o D)) :=
    ⟨named.mono gd, st.id, st.tbl, st.part, st.tok, fun π hπ => congrArg Sum.inl (x π hπ)⟩
  have pubKnown := start.known body
  have pre : PreStart M sem E G R (fun _ => False) D (Cfg.one T t (b (τ a)) p tk) g o D :=
    { known := pubKnown
      seen := ⟨subset_rfl, gd, ho, hg⟩
      libProd := joined.base.base.libProd
      conf := ⟨D, pubKnown.pool, Finset.disjoint_empty_right _⟩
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
  have fits : Fits sem (Cfg.one T t (b (τ a)) p tk) g := by
    rw [ge]
    exact ⟨w, fitsAt_one_cast hw⟩
  have namedGo : (goOn M sem E (fun _ => False) (Tree.go c)).Named D :=
    Env.Named.resume back.w1 back.pers back.equiv back.noInv back.semEq unif.hcs.resume
      sdD known.env (fun _ _ _ h => h)
  obtain ⟨stage, _, split⟩ := StageLink.enter own sdG unif.hcs unif.hτs ha mem namedGo pre fits
  have apart : StageLink.Apart (Cfg.one T t (b (τ a)) p tk) o := by
    change Disjoint _ ((∅ : Finset 𝔸) ∪ ∅ ∪ ∅)
    rw [Finset.union_empty, Finset.union_empty]
    exact Finset.disjoint_empty_right _
  exact ⟨SSA.SC.Pool.liberal_start.inf rfl run, joined, pre, apart, stage, split,
    StageValid.entries unif sdD ha mem st.env (fun _ _ _ h => h) pre.known.start stage.fit⟩

theorem loop_inf {q : E.Q}
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (gd : G ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (st : Start E D T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (run : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p tk) q)
    (forward : BatchProgress M sem E own J₀ J' sd G c b τ D t
      (D, Cfg.one T t (Tree.dagger b (τ a)) p tk, q)) :
    Infs M sem E D (Cfg.one T t (Tree.dagger b (τ a)) p tk) q := by
  exact (initial unif sdG hJ back gd ha mem st fit run).external unif sdG hJ back ha mem forward
end Proofs
end SSA.Pool.StageReader
