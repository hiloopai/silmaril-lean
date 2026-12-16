module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Thread.UnitOut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitOut.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# What a predicate of a unit says of a closed program
(notes/concurrent/theorems.md (T5), hiding.md (c1))

For a closed program the unit is the whole pool, beside the environment that does not move.  So
what the predicates of `Thread/UnitPred.lean` say of `out` of the scheduler follows from (P5) and
(P6).

* `Step.keeps_main`, `reach_still_main`: in a run beside the environment that does not move, a
  thread
  with no run token stays in the pool or has its result in the outbox, and the pool fits.
* `NbU.out_nonempty`: **`nb`**: `out` is not a fault and is not empty.  By (P5), from `nb` of the
  unit at
  the trace with no move.
* `DetU.out_eq`: **`det`**: `out` is the `out` of the scheduler on a tree `c₀` of the model that has
  `Ψ_det`.  By (P6).
* `RoU.out_eq`: **`ro`**: `out` is the `out` of the scheduler on one `ret x`, or on `⊥`.  By (P6).
* `out_sched_ret`, `out_sched_bot`, `RoU.out_one`: the scheduler on `ret x` has the one outcome
  `ν∅. (x, w)`, and on `⊥` the one outcome `⊥`; so for `ro` the `out` has one element.

Not here: that the scheduler on a tree with no thread node has the `out` of that tree in the
machine, for a tree other than `ret x` and `⊥`; so for `det` "one outcome" is not here.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {w : W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A thread with no run token stays in the pool, or has its result in the outbox, at a step. -/
theorem Step.keeps_main {σ σ' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (htok : σ.tok.val t₀ = none)
    (hm : t₀ ∈ σ.pool.dom ∨ t₀ ∈ σ.out.dom) :
    σ'.tok.val t₀ = none ∧ (t₀ ∈ σ'.pool.dom ∨ t₀ ∈ σ'.out.dom) :=
  Step.proof_keeps_main h htok hm

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- In a run beside the environment that does not move, the pool fits, and a thread with no run
token stays in the pool or has its result in the outbox. -/
theorem reach_still_main {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × PUnit.{u + 1}}
    (h : (sys M sem (Env.still X g)).Reach u u') (hF : Fits sem u.2.1 g)
    (htok : u.2.1.tok.val t₀ = none) (hm : t₀ ∈ u.2.1.pool.dom ∨ t₀ ∈ u.2.1.out.dom) :
    Fits sem u'.2.1 g ∧ u'.2.1.tok.val t₀ = none ∧
      (t₀ ∈ u'.2.1.pool.dom ∨ t₀ ∈ u'.2.1.out.dom) :=
  proof_reach_still_main h hF htok hm

/-- **(T5), `nb`.**  Let `c` be safe with the part `(h, ∅)`, and not stop its thread.  If the unit
of
`c` has `nb`, then from the state `h · g` the `out` of the scheduler on `c` is not a fault and is
not
empty: some run exits, or some run diverges.  By (P5), from `nb` at the trace with no move. -/
theorem NbU.out_nonempty [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hn : NbU M sem (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    ∃ O, M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧ O.Nonempty :=
  NbU.proof_out_nonempty hE hI hW1 hs hn hh hg hj

/-- **(T5), `det`.**  If the unit of `c` has `det` at the part `(h, ∅)`, then from the state `h ·
g` the
`out` of the scheduler on `c` is the `out` of the scheduler on a tree `c₀` of the model, with no
thread
node, that has `Ψ_det` at `h`; and it is not a fault.  By (P6). -/
theorem DetU.out_eq [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hd : DetU M sem (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    ∃ c₀ : Tree S.R X, Supports (↑D : Set 𝔸) c₀ ∧ M.psiDet X D c₀ h ∧
      M.withSched.out (run (St.init (Tree.forget c))) w =
        M.withSched.out (run (St.init (Tree.forget (Tree.thrF c₀ :
          Tree (thrSigF 𝔸 Fml S).R X)))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  obtain ⟨c₀, hc₀, hΨ, he⟩ := hd
  obtain ⟨h1, h2⟩ := EquivRev.out_closed hE hI hW1 he hh hg hj
  exact ⟨c₀, hc₀, hΨ, h1, h2⟩

/-- **(T5), `ro`.**  If the unit of `c` has `ro` at the part `(h, ∅)`, then from the state `h · g`
the
`out` of the scheduler on `c` is that of the scheduler on one `ret x`, or on `⊥`; and it is not a
fault.  By (P6). -/
theorem RoU.out_eq [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hr : RoU M sem (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    ((∃ x : X, M.withSched.out (run (St.init (Tree.forget c))) w =
        M.withSched.out (run (St.init (Tree.forget (Tree.ret x :
          Tree (thrSigF 𝔸 Fml S).R X)))) w) ∨
      M.withSched.out (run (St.init (Tree.forget c))) w =
        M.withSched.out (run (St.init (Tree.forget (⊥ : Tree (thrSigF 𝔸 Fml S).R X)))) w) ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w :=
  RoU.proof_out_eq hE hI hW1 hr hh hg hj

/-! ## One outcome, for `ro` -/

section One

variable {c₁ : Tree (thrSig 𝔸 S).R X} {σ' : St 𝔸 S X} {w' : W} {B : Finset 𝔸}

/-- The state of one thread that is not at a node, with no lock, has no step. -/
theorem not_poolStep_init (hc : HasSupp c₁) (hn : ∀ a κ, c₁ ≠ Tree.node a κ) :
    ¬ PoolStep M (St.init c₁) w B σ' w' :=
  proof_not_poolStep_init hc hn

/-- The state of one thread that is not at a node has no fault. -/
theorem not_poolFault_init (hc : HasSupp c₁) (hn : ∀ a κ, c₁ ≠ Tree.node a κ) :
    ¬ PoolFault M (St.init c₁) w :=
  proof_not_poolFault_init hc hn

/-- The scheduler on such a thread does not fault. -/
theorem not_faults_init (hE : M.Equivariant) (hc : HasSupp c₁)
    (hn : ∀ a κ, c₁ ≠ Tree.node a κ) : ¬ M.withSched.Faults (run (St.init c₁)) w :=
  proof_not_faults_init hE hc hn

/-- **The scheduler on `ret x`** has one outcome from `w`: the exit at `x`, in `w`, with no new
name. -/
theorem out_sched_ret (hE : M.Equivariant) (x : X) (w : W) :
    M.withSched.out (run (St.init (Tree.ret x : Tree (thrSig 𝔸 S).R X))) w =
      some {some (Res.mk ∅ (x, w))} :=
  proof_out_sched_ret hE x w

/-- **The scheduler on `⊥`** has one outcome from `w`: it diverges. -/
theorem out_sched_bot (hE : M.Equivariant) (w : W) :
    M.withSched.out (run (St.init (⊥ : Tree (thrSig 𝔸 S).R X))) w = some {none} :=
  proof_out_sched_bot hE w

/-- **(T5), `ro`, one outcome.**  If the unit of `c` has `ro` at the part `(h, ∅)`, then from the
state `h · g` the `out` of the scheduler on `c` has one element: the exit at one `x` in the same
state, with no new name, or the divergence. -/
theorem RoU.out_one [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hr : RoU M sem (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    (∃ x : X, M.withSched.out (run (St.init (Tree.forget c))) w =
        some {some (Res.mk ∅ (x, w))}) ∨
      M.withSched.out (run (St.init (Tree.forget c))) w = some {none} :=
  RoU.proof_out_one hE hI hW1 hr hh hg hj

end One

end Pool

end SSA
