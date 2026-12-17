module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.Defs
public import Silmaril.SSA.LocalDivergence.Runs.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Observer.Joined

/-!
# A structural rule for equality of loops on the standard heap

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml X Y : Type u}

/-- With no fork node there are no pending children along any branch. -/
theorem ForkFree.joined {w : Tree (thrSigF 𝔸 Fml S).R X} (h : ForkFree w) : Joined ∅ w :=
  ObserverProofs.forkFree_joined h

variable {P : Type u} {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}

/-- In particular, every round can fork and join its own children. -/
theorem JoinedBatches.of_joined (J : Set (X × P)) (ok : ∀ x, Joined ∅ (c x)) : JoinedBatches J c :=
  fun x _ _ n => ⟨n, le_rfl, joined_rounds ok n x⟩

/-- Only the source must be fork-free. No check on the projected tree. -/
theorem JoinedBatches.of_forkFree (J : Set (X × P)) (ok : ∀ x, ForkFree (c x)) : JoinedBatches J c :=
  .of_joined J fun x => (ok x).joined

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {W Z : Type u} [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {J : Set (X × Part 𝔸 W Fml)} {sc : Finset 𝔸}
  {τ : X → Z}

/-- An incident requires a live descendant at a backedge. -/
theorem JoinedBatches.not_recurs (h : JoinedBatches J c) : ¬ Contact.Recurs M sem J sc c τ :=
  ObserverProofs.not_recurs h

end SSA.Pool.UniformSwap

namespace SSA.Designated.SC.Std

open _root_.SSA.Std (sigD16)
open _root_.SSA.Designated.Ref Pool.UniformSwap
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {M : LTyR (thr 𝔸).parts Γ m} {M' : LTyR (thr 𝔸).parts Γ m'}
  {s : CTm (thr 𝔸) Γ ξ l (.lab k)} {h : CTm (thr 𝔸) Γ ξ m' (.lab m)}
  {t : CTm (thr 𝔸) Γ ξ (.prod k m) (.lab m)} {t' : CTm (thr 𝔸) Γ ξ (.prod k m') (.lab m')}

/-- Validity on runs suffices. The common exit and target may fork freely. -/
theorem fixUnif_runs_of_joinedBatches (hp : h.Pure)
    (hs : (scRuns (thr 𝔸)).ValidLab L s K) (ht : (scRuns (thr 𝔸)).ValidLab (.prod K M) t M)
    (ht' : (scRuns (thr 𝔸)).ValidLab (.prod K M') t' M') (hh : (scRuns (thr 𝔸)).ValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    (guard : ∀ γ o, JoinedBatches (postD M γ o) (t.den γ)) :
    PoolRelRuns.Lab L (.fix s t) (h.ssubst (.fix s t')) M :=
  fixUnif_runs_of_tests hp hs ht ht' hh sq fun γ o _ _ live => ((guard γ o).not_recurs live).elim

/-- Krishnaswami's proposed no-fork side condition on the first body. -/
theorem fixUnif_runs_of_forkFree (hp : h.Pure)
    (hs : (scRuns (thr 𝔸)).ValidLab L s K) (ht : (scRuns (thr 𝔸)).ValidLab (.prod K M) t M)
    (ht' : (scRuns (thr 𝔸)).ValidLab (.prod K M') t' M') (hh : (scRuns (thr 𝔸)).ValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    (guard : ∀ γ x, ForkFree (t.den γ x)) :
    PoolRelRuns.Lab L (.fix s t) (h.ssubst (.fix s t')) M :=
  fixUnif_runs_of_joinedBatches hp hs ht ht' hh sq fun γ _ => .of_forkFree _ (guard γ)

end SSA.Designated.SC.Std
