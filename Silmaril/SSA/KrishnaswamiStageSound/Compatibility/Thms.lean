module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLocalFirst.Thms

/-!
# Specializing the stronger scheduling property

Silmaril comparison of two versions of Neel Krishnaswami's `RunsFirst`.
See `docs/ssa/ssa-v2/krishnaswami-stage-sound.md`.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {s : 𝔸} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {c : Tree (thrSigF 𝔸 Fml S).R Y}
  {k : Y → Tree (thrSigF 𝔸 Fml S).R X}

/-- The old finite-run tests are admissible because an empty pool has no model action.
The infinite-run clause is unchanged. -/
theorem RunsFirstNoAct.toRunsFirst (h : RunsFirstNoAct M sem E s D σ q c k) :
    RunsFirst M sem E s D σ q c k :=
  ⟨fun Φ d hΦ => h.1 Φ d (fun σ' q' hx => (hΦ σ' q' hx).imp Cfg.NoAct.of_empty id), h.2⟩

end SSA.Pool
