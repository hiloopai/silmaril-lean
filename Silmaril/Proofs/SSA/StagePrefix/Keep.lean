module

public import Silmaril.SSA.StagePrefix.Runs.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
import Silmaril.SSA.StageLink.Apart.Thms

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open StageLink (Apart)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {R : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

namespace Proofs

variable {ok : (Env.lazyOf M sem E G R F).Q → Prop} {u v : Point S E A}

/-- Preserve Krishnaswami's pre-collection invariant and either strength of
ID separation. The heap guard follows from `PreStart.free_of_part` at a
liberal entry. It is kept verbatim on a step and recovered on a move. -/
theorem keep (w1 : NomSepAlg.W1 𝔸 W) (ni : M.NoInvent) (pers : ∀ a, M.PersAct a)
    (named : E.Named G) (start : AtStart u) (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Reach u v) :
    let x := lzOf u.2.2.1
    let y := lzOf v.2.2.1
    PreStart M sem E G R F u.1 u.2.1 x.prod x.env x.seen →
    Disjoint (supp (𝔸 := 𝔸) x.prod.1) x.env.free →
    PreStart M sem E G R F v.1 v.2.1 y.prod y.env y.seen ∧
    Disjoint (supp (𝔸 := 𝔸) y.prod.1) y.env.free ∧
    (PreOut u.2.1 x.env → PreOut v.2.1 y.env) ∧ (Apart u.2.1 x.env → Apart v.2.1 y.env) := by
  intro x y pre free
  induction h with
  | refl => exact ⟨pre, free, id, id⟩
  | @tail a b path tr ih =>
    obtain ⟨prev, hg, out, apart⟩ := ih
    have sa := (reach (fun _ => ⊥) start path).1
    rcases tr with st | ⟨_, m⟩
    · have h := drop_step st
      unfold AtStart at sa
      rw [sa] at h
      obtain ⟨eq, next⟩ := PreStart.step_of_free w1 ni prev hg h
      change b.2.2.1 = _ at eq
      dsimp only [y]
      rw [eq]
      exact ⟨next, hg, fun k => PreOut.step prev (out k) h, fun k => Apart.step (apart k) prev h⟩
    · have sb := (move (fun _ => ⊥) sa m).1
      have h := drop_move m.1
      unfold AtStart at sa sb
      rw [sa] at h
      have next := PreStart.move w1 ni pers named prev h sb
      exact ⟨next, next.free_of_part named (PreStart.move_part h sb),
        fun k => PreOut.move prev (out k) h sb, fun k => Apart.move (apart k) prev h⟩

end Proofs

end SSA.Pool.StagePrefix
