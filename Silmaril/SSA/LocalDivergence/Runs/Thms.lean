module

public import Silmaril.SSA.LocalDivergence.Runs.Label.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Defs
public import Silmaril.SSA.Refinement.UniformSwap.Choices.Thms

/-!
# Unrestricted semantic uniformity on the standard SC heap

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std

open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Finite sets of outcomes for the actual heap with binary choice. -/
theorem finiteOutcomes : Pool.RunLimit.FiniteOutcomes (model 𝔸).Mt :=
  fun a w _ h => thread_choices a w h

/-- A necessary obstruction for the very law used by the standard
soundness theorem. Validity is only on runs. -/
theorem unif_obstruction (bad : ¬ (poolEqRuns 𝔸).Unif) : MarkedObstruction (poolEqRuns 𝔸) :=
  obstruction equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes bad

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {M : LTyR (thr 𝔸).parts Γ m} {M' : LTyR (thr 𝔸).parts Γ m'}
  {s : CTm (thr 𝔸) Γ ξ l (.lab k)} {h : CTm (thr 𝔸) Γ ξ m' (.lab m)}
  {t : CTm (thr 𝔸) Γ ξ (.prod k m) (.lab m)} {t' : CTm (thr 𝔸) Γ ξ (.prod k m') (.lab m')}

/-- Rule out either recurring exposure or a one-name separation of
the source. The choice can vary by parameter and obligation. -/
theorem fixUnif_runs_of_tests (hp : h.Pure)
    (hs : (scRuns (thr 𝔸)).ValidLab L s K) (ht : (scRuns (thr 𝔸)).ValidLab (.prod K M) t M)
    (ht' : (scRuns (thr 𝔸)).ValidLab (.prod K M') t' M') (hh : (scRuns (thr 𝔸)).ValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    (guard : ∀ (γ : (model 𝔸).env Γ) (o : Obs) (τ : (model 𝔸).lab m → (model 𝔸).lab m'),
      (∀ x, h.den γ x = Tree.ret (τ x)) →
      Pool.UniformSwap.Contact.Recurs (model 𝔸).Mt (thr 𝔸).sem (postD M γ o) (supp γ) (t.den γ) τ →
      ¬ SourceTest (thr 𝔸) (postD M γ o) (supp γ) (t.den γ) τ) :
    PoolRelRuns.Lab L (.fix s t) (h.ssubst (.fix s t')) M := by
  by_contra fail
  obtain ⟨γ, o, τ, map, src, live⟩ := label_failure equivariantD16 noInventD16 Heap.w1 localActD16
    finiteOutcomes hp hs ht ht' hh sq fail
  exact guard γ o τ map live src

end SSA.Designated.SC.Std
