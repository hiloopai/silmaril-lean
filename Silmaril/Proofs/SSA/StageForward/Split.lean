module

public import Silmaril.SSA.StageForward.Reader.Thms
public import Silmaril.SSA.StageForward.Split.Defs
import Silmaril.SSA.StageReader.Initial.Thms
import Silmaril.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyS4Chain.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyS4Inv.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStep.Thms
import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms

/-! Instantiate the guarded simulation with the split stage invariant.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-forward.md`. -/

public section

universe u

namespace SSA.Pool.StageForward

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y} {q : E.Q}

open SSA.SC.Pool (LibSt)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {τ : A → X} {own : W → Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Ve2a996fe.SC.Pool (BackHyp PreStart)
open SSA.Vc314fd3e.SC.Pool (PEHyp FwdHyp)
open SSA.Vf590ad4c.SC.Pool (FwdRunOk)
open SSA.SC.Pool.Env (liberal)

variable {o : LibSt 𝔸 S W Fml Y E.Q}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}
  {fz : Y ⊕ X → Y}

namespace Proofs

/-- Recover an initialized guarded relation at a positive width. -/
theorem launch_of_run
    (h : UnifHypR M sem J J' sd c b τ) (hle : Compare M sem J sd c b τ)
    (sdG : sd ⊆ G) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    {n : ℕ} (pos : 0 < n)
    (forward : FwdHyp M sem E fz own G (StageLink.Rs G J c τ) (fun _ => False)
      (Sum.map id τ) (Tree.go c) (StageLink.Jr G J))
    (apart : ∀ u v w, Join u v w → Disjoint (own u) (own v))
    (moves : Moves M sem fz own c τ)
    (run : FwdRunOk M sem E fz own G (StageLink.Rs G J c τ) (fun _ => False)
      (StageLink.Jr G J) J J' sd (Tree.rounds c n) (Tree.rounds b n) τ) :
    let g := (liberal M sem E (fun _ => False)).part o
    PreStart M sem E G (StageLink.Rs G J c τ) (fun _ => False) D (Cfg.one T t (b (τ a)) p tk) g o D →
    Fits sem (Cfg.one T t (c a) p tk) g →
    Launch M sem E own G J c τ D T t a p tk o n := by
  intro g pre fit
  have gd := pre.seen.2.1
  have bat := unif_rounds h n
  have ready := StageReader.pre_rounds pos pre (h.hcs'.mono (Finset.coe_subset.mpr sdG))
  have named := SSA.SC.Pool.Env.Named.liberal (F := fun _ => False)
    h.hW h.hM h.hE h.hI h.hsem (forward.back.named.mono gd) (fun _ _ _ h => h)
  have orig : (goOn M sem E (fun _ => False) (Tree.go (Tree.rounds c n))).Named D :=
    Env.Named.resume h.hW h.hM h.hE h.hI h.hsem bat.hcs.resume (sdG.trans gd) named (fun _ _ _ h => h)
  obtain ⟨_, fits⟩ := fit
  obtain ⟨stage, guarded, both⟩ := StageLink.enter own sdG bat.hcs bat.hτs ha mem orig ready
    ⟨_, fitsAt_one_cast fits⟩
  unfold FwdRunOk at run
  rw [Tree.go_rounds c pos] at run both
  have pe : PEHyp M sem own := { forward.back with ownApart := apart }
  obtain ⟨R, weak, start, step, move⟩ := run forward pe SSA.V77bedd6d.SC.Pool.givenChainOk
    (fun E _ G Rs F Jr => ⟨SSA.Vf590ad4c.SC.Pool.fwdStepOk E fz own G Rs F _ _ Jr,
      moves E G Rs F Jr⟩) bat
    (fun _ _ _ => LeRet.rounds_unif_runs h hle n) (fun K _ _ sub h => ⟨K, sub, h⟩)
  refine ⟨R, ⟨fun _ _ _ _ _ _ hr => (weak _ _ _ _ _ _ hr).toFwdAtW, ?_, move⟩, ?_⟩
  · intro θ pre gh x r r' l rel hs safe empty
    obtain ⟨θ', gh', l', edge, _, _, dst⟩ := step _ _ _ _ _ _ _ rel hs safe empty
    exact ⟨θ', gh', l', edge, dst⟩
  · have round := both.round
    rw [one_smul] at round
    have slots := both.slotFree
    rw [SSA.Ve2a996fe.SC.Pool.LzSt.shown_start] at slots
    have keys := ((both.keyFree.mono_left Finset.subset_union_left).mono_left
      Finset.subset_union_left).mono_left Finset.subset_union_left
    exact start _ _ _ _ _ _ round rfl guarded both.knownL pre.libConf pre.tkFree pre.gFree
      keys slots both.freeSeen ⟨_, fitsAt_one_cast fits⟩ rfl both.knownR stage

/-- The one-way infinite-mark clause at a tight fitting singleton. All split
transition and invariant preservation obligations are explicit. -/
theorem loop_inf_of_split
    (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (hle : Compare M sem (Machine.namesPost J₀) sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E fz own G)
    (tight : ∀ q B N l acc q', E.move q B N l acc q' → N = B)
    (apart : ∀ u v w, Join u v w → Disjoint (own u) (own v))
    (moves : Moves M sem fz own c τ)
    (keep : ∀ k, 0 < k → ∃ n, k ≤ n ∧ SSA.Vf590ad4c.SC.Pool.S4KeepOk M sem E fz own G
      (StageLink.Rs G (Machine.namesPost J₀) c τ) (fun _ => False) (StageLink.Jr G (Machine.namesPost J₀))
      (Machine.namesPost J₀) J' sd (Tree.rounds c n) (Tree.rounds b n) τ)
    (gd : G ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (st : Start E D T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (run : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p tk) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger b (τ a)) p tk) q := by
  have idBack : BackHyp M sem E (id : Y → Y) own G := { back with fzEq := fun _ _ => rfl }
  have first := StageReader.initial h sdG hJ idBack gd ha mem st fit run
  refine external first h hle sdG hJ idBack ha mem ?_
  intro K T a p tk q π v m _ _ sup mem entry _ k pos
  obtain ⟨n, ge, holds⟩ := keep k pos
  have sub := Finset.coe_subset.mpr sdG
  have forward := StageLink.fwdHyp (F := fun _ => False) (h.hcs.mono sub) (h.hτs.mono sub) hJ
    back tight (fun _ _ _ h => h)
  exact ⟨n, ge, launch_of_run h hle sdG sup mem (lt_of_lt_of_le pos ge) forward apart moves
    (SSA.Vf590ad4c.SC.Pool.fwdRunOk_of holds) entry.ready entry.stage.fit⟩

end Proofs

end SSA.Pool.StageForward
