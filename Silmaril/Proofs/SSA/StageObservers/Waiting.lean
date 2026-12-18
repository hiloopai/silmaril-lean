module

public import Silmaril.SSA.StageObservers.Defs
public import Silmaril.SSA.StageDemand.Boundary.Thms
import Silmaril.Proofs.SSA.StageObservers.Restriction
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms
import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms

/-! Waiting observers and Neel Krishnaswami's finite-departure theorem.
See `docs/ssa/ssa-v2/comparisons/stage-observers.md`. -/

public section

universe u

namespace SSA.Pool.StageObservers
open Nom SepAlg
open scoped Pointwise ProdAlg
open StageForward (Full Compare)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} {t : 𝔸} {s : Full S E}

namespace Proofs

variable {U : Set E.Q} {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- Deleting collections makes even a first mark unreachable while waiting. -/
theorem waits_no_mark (wait : Waits E U) (init : s.2.2 ∈ U) {v w : Full S E}
    (path : (sys M sem (withoutCollection E)).Reach s v) :
    ¬ (sys M sem (withoutCollection E)).move v true w := by
  have stays : v.2.2 ∈ U := by
    induction path with
    | refl => exact init
    | tail _ edge ih =>
      rcases edge with hs | ⟨b, hm⟩
      · cases hs; exact ih
      · cases hm with
        | mk _ act _ _ _ => exact (wait _ _ _ _ _ _ ih act.1 act.2).1
  intro mark
  cases mark with
  | mk _ act _ _ _ => exact Bool.noConfusion (wait _ _ _ _ _ _ stays act.1 act.2).2

/-- A valid marked run impossible without collection reaches a state
with no active principal and a marked infinite suffix. -/
theorem departure_of_collection
    (valid : Valid M sem E Q Sp t s) (inf : (sys M sem E).Inf s)
    (needs : ¬ (sys M sem (withoutCollection E)).Inf s) :
    ∃ v, (sys M sem E).Reach s v ∧ t ∉ v.2.1.pool.dom ∧ (sys M sem E).Inf v := by
  by_contra no
  apply needs
  refine inf_withoutCollection valid inf ?_
  intro v path tail
  by_contra off
  exact no ⟨v, path, off, tail⟩

/-- Only the non-collection condition is needed for departure, even
when the waiting set is not closed under permutations. -/
theorem departure_of_waiting
    (wait : Waits E U) (init : s.2.2 ∈ U) (valid : Valid M sem E Q Sp t s) (inf : (sys M sem E).Inf s) :
    ∃ v, (sys M sem E).Reach s v ∧ t ∉ v.2.1.pool.dom ∧ (sys M sem E).Inf v := by
  refine departure_of_collection valid inf ?_
  intro marks
  obtain ⟨_, _, pre, tick, _⟩ := marks.unfold
  exact waits_no_mark wait init pre tick

variable [MulAction (FinPerm 𝔸) E.Q] {A X : Type u} [Nominal 𝔸 A] [Nominal 𝔸 X]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {τ : A → X}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {sd D K : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : Option Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}

/-- Forward infinite marks for a waiting observer, at the same larger
reservation and without a name-preservation assumption on the map. -/
theorem infs_of_waiting (wait : Waits E U) (waiting : q ∈ U)
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (start : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (marks : Infs M sem E K (Cfg.one T t (Tree.dagger c a) p tk) q) :
    Infs M sem E K (Cfg.one T t (Tree.dagger b (τ a)) p tk) q := by
  have hs : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
    Tree.supports_ret_iff.mpr ha
  have valid := (h.valid_dagger sub hs mem).valid h.hW larger start (stopOk_empty tk) fit
  obtain ⟨_, path, off, tail⟩ := departure_of_waiting wait waiting valid marks
  exact SSA.SC.Pool.LeRet.unif_infs_of_left h cmp sub hs mem larger start fit path off tail

open SSA.SC.Pool.Env (liberal)
variable {J₀ : Set (A × Part 𝔸 W Fml)} {G : Finset 𝔸} {own : W → Finset 𝔸}
  {o : SSA.SC.Pool.LibSt 𝔸 S W Fml Y E.Q} {U' : Set (SSA.SC.Pool.LibSt 𝔸 S W Fml Y E.Q)}
  {π : FinPerm 𝔸} {v : Full S E} {m : Cfg 𝔸 S W Fml Y}

/-- At a reachable waiting boundary, the public external run can
finish the marked comparison even though the batch premise fails. -/
theorem waiting_boundary
    (wait : StageDemand.WaitsForResult (liberal M sem E (fun _ => False)) (fun _ => False) U')
    (isWaiting : o ∈ U')
    (entry : StageReader.Next M sem E own J₀ J' sd G c b τ K T t a p tk o π v m)
    (sub : D ⊆ K) (path : (sys M sem E).Reach s v)
    (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (cmp : Compare M sem (Machine.namesPost J₀) sd c b τ)
    (loc : ∀ a, M.LocalAct a) (tok : TokNamed sem) (named : E.Named G)
    (ha : Supports (↑K : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ K) :
    (sys M sem E).Inf v ∧ (sys M sem E).Inf s ∧
    ¬ StageReader.BatchProgress M sem E own J₀ J' sd G c b τ D t s := by
  let H := liberal M sem E (fun _ => False)
  have hs := entry.ready.known.start
  have hn : H.Named K := SSA.SC.Pool.Env.Named.liberal
    h.hW h.hM h.hE h.hI h.hsem (named.mono entry.stage.gD) (fun _ _ _ h => h)
  have st : Start H K T t p tk o := ⟨hn, hs.id, hs.tbl, hs.part, hs.tok, entry.ready.seen.2.2.1⟩
  have hp := infs_of_waiting wait.other isWaiting h cmp (entry.stage.sdG.trans entry.stage.gD)
    subset_rfl ha mem st entry.valid.loop.sound.here.fits entry.original
  have out := SSA.Ve4af7af9.SC.Pool.libJoinF_inf h.hW h.hE h.hI h.hM loc h.hsem tok named entry.joined hp
  exact ⟨out, .of_reach path out, wait.not_batchProgress sub path ha mem entry isWaiting⟩

end Proofs
end SSA.Pool.StageObservers
