module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Code.Thms
import Silmaril.SSA.StageOccupied.Response.Thms
public import Silmaril.SSA.StageForward.Batch.Thms
import Silmaril.SSA.StageReader.Initial.Thms
import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms

/-! Independent extension of Neel Krishnaswami’s §4.15. The start
argument adapts Silmaril's StageForward.launch_of_run. -/

public section

universe u

namespace SSA.Pool.StageOccupied.Proofs
open StageForward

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
open SSA.SC.Pool.Env (liberal)

variable {o : LibSt 𝔸 S W Fml Y E.Q}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}
  {fz : Y ⊕ X → Y}

open SSA.Ve2a996fe.SC.Pool (LzSt)

/-- A local launch uses a code restriction on just this mapped batch,
without either universal S3 moves or the multi-round S4 premise. -/
theorem launch
    (h : UnifHypR M sem J J' sd c b τ)
    (sdG : sd ⊆ G) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    {n : ℕ} (pos : 0 < n)
    (forward : FwdHyp M sem E fz own G (StageLink.Rs G J c τ) (fun _ => False)
      (Sum.map id τ) (Tree.go c) (StageLink.Jr G J))
    (no : NoNode E) (idle : o.pool.pool = FMap.empty) (free : o.free = ∅)
    (code : NoCreate (Tree.bind (Tree.rounds c n a) (Tree.rmap τ))) :
    let g := (liberal M sem E (fun _ => False)).part o
    PreStart M sem E G (StageLink.Rs G J c τ) (fun _ => False) D (Cfg.one Tbl.nil t (b (τ a)) p none) g o D →
    Fits sem (Cfg.one Tbl.nil t (c a) p none) g →
    Launch M sem E own G J c τ D Tbl.nil t a p none o n := by
  intro g pre fit
  have gd := pre.seen.2.1
  have bat := unif_rounds h n
  have ready := StageReader.pre_rounds pos pre (h.hcs'.mono (Finset.coe_subset.mpr sdG))
  have named := SSA.SC.Pool.Env.Named.liberal (F := fun _ => False)
    h.hW h.hM h.hE h.hI h.hsem (forward.back.named.mono gd) (fun _ _ _ h => h)
  have orig : (goOn M sem E (fun _ => False) (Tree.go (Tree.rounds c n))).Named D :=
    Env.Named.resume h.hW h.hM h.hE h.hI h.hsem bat.hcs.resume (sdG.trans gd) named (fun _ _ _ h => h)
  obtain ⟨_, fits⟩ := fit
  obtain ⟨_, _, both⟩ := StageLink.enter own sdG bat.hcs bat.hτs ha mem orig ready
    ⟨_, fitsAt_one_cast fits⟩
  rw [Tree.go_rounds c pos] at both
  refine ⟨_, responses forward no, both, ⟨⟨rfl, rfl⟩, idle, free, Finset.empty_subset _⟩, ?_⟩
  intro s tree r seen
  change (FMap.single t _).val s = _ at seen
  by_cases eq : s = t
  · subst s; rw [FMap.val_single_self] at seen; cases seen; exact code
  · rw [FMap.val_single_of_ne eq] at seen; cases seen

/-- All sufficiently large positive widths work in this fragment. -/
theorem active_batches
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sdG : sd ⊆ G) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (forward : FwdHyp M sem E fz own G (StageLink.Rs G J c τ) (fun _ => False)
      (Sum.map id τ) (Tree.go c) (StageLink.Jr G J))
    (no : NoNode E) (idle : o.pool.pool = FMap.empty) (free : o.free = ∅)
    (code : ∀ v, NoCreate (c v)) :
    let H := liberal M sem E (fun _ => False)
    let g := H.part o
    PreStart M sem E G (StageLink.Rs G J c τ) (fun _ => False) D (Cfg.one Tbl.nil t (b (τ a)) p none) g o D →
    Fits sem (Cfg.one Tbl.nil t (c a) p none) g →
    Infs M sem H D (Cfg.one Tbl.nil t (Tree.dagger c a) p none) o →
    Active M sem H t (D, Cfg.one Tbl.nil t (Tree.dagger c a) p none, o) →
    ∃ k, 0 < k ∧ ∀ n, k ≤ n → PublicBatch M sem E G J J' c b τ D Tbl.nil t a p none o n := by
  intro H g pre fit inf alive
  obtain ⟨k, pos, width⟩ := StageForward.active_batches (own := own) h cmp sdG ha mem
    (forward.back.named.mono pre.seen.2.1) pre fit inf alive
  refine ⟨k, pos, fun n large => width n large ?_⟩
  refine launch h sdG ha mem (lt_of_lt_of_le pos large) forward no idle free ?_ pre fit
  exact (NoCreate.rounds code n a).bind (fun z => by cases z <;> exact NoCreate.ret _)

end SSA.Pool.StageOccupied.Proofs
