module

public import Silmaril.SSA.ParallelAudit.Choice.Defs
public import Silmaril.SSA.Krishnaswami.Thread.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Total.Thms
public import Silmaril.SSA.Krishnaswami.Run.Op.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Choice

/-! **Neel Krishnaswami**, *ssa-v2*. New Silmaril results on the
choice in `lab-assertions-par.md` §10.1 and the greatest safety
relation in `lab-assertions-threads.md` §9.4. -/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} (s : M.Sched)

/-- The scheduler choice satisfies even the name bound of nonblocking. -/
theorem Sched.choice_nb (D : Finset 𝔸) (P : Set W) : M.Nb D (Tree.op s.ch) P :=
  ParallelProofs.choice_nb s D P

/-- With the reply retained, leaving the state alone does not imply
a unique outcome. Even restriction of names distinguishes the replies. -/
theorem Sched.choice_not_oneOut (w : W) : ¬ M.OneOut (Tree.op s.ch) w :=
  ParallelProofs.choice_not_oneOut s w

theorem Sched.choice_not_det {P : Set W} (hp : P.Nonempty) : ¬ M.Det (Tree.op s.ch) P := by
  obtain ⟨h, hh⟩ := hp
  exact fun hd => s.choice_not_oneOut h (hd h hh emp h (join_emp h))

/-- Correction to §10.1 under the pinned semantic definition of read-only. -/
theorem Sched.choice_not_ro {P : Set W} (hp : P.Nonempty) : ¬ M.Ro (Tree.op s.ch) P :=
  fun hr => s.choice_not_det hp hr.det

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

/-- This thread passes every coinductive safety check with the
total clauses, even for empty postconditions. -/
theorem Sched.repeat_safeT (Q : PostT 𝔸 W Fml 𝔸) (Sp : PostP 𝔸 W Fml) (D : Finset 𝔸)
    (p : Part 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeT True sem lvl Q Sp D (Tree.thr s.repeatChoice) p m O :=
  ParallelProofs.repeat_safeT s Q Sp D p m O

/-- The closed scheduler can take infinitely many completed turns. -/
theorem Sched.repeat_diverges (hE : M.Equivariant) (w : W) :
    M.withSched.Diverges (run (St.init (Tree.thr s.repeatChoice))) w :=
  ParallelProofs.repeat_diverges s hE w

/-- In particular this is a strict separation from the least relation. -/
theorem Sched.repeat_not_safeTot [Nonempty Fml] (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {𝒬 : Set (𝔸 × Part 𝔸 W Fml)} {D : Finset 𝔸} {k : W} (hk : supp k ⊆ D) :
    ¬ M.SafeTot True sem lvl (retPost True 𝒬) (fun _ _ => ∅) D (Tree.thr s.repeatChoice)
      ((k, emp) : Part 𝔸 W Fml) ⊤ ∅ := by
  rintro ⟨α, h⟩
  obtain ⟨_, hG⟩ := goodPool_init stages_safeTO (r₀ := α) h hk
  exact (hG.run_total stages_safeTO trivial wellFounded_lt hE hW (join_emp k)).1 (s.repeat_diverges hE k)

end SSA.Machine
