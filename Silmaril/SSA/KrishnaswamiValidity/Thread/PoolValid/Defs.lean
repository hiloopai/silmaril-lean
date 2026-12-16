module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValid.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

/-!
# Valid on runs (invariant-safety.md 1.1; plan §9, decision 67)

In the partial mode a triple means (R): beside every environment with names, from every start
that fits, no state of a run has a fault of a thread, the results in the outbox are those of the
thread and are in the postcondition, and the thread is at `stop` only with a part that it may
leave.  The quantifiers are those of the order (`ShowsLeS`, `PoolEnv.lean`), and so are the runs.

See `PoolValidSafe.Thms` for the implication from safety with posts monotone in known names.

* `OkAt M sem Post Sp t D σ`: what is asked of a state of a run of the pool of the thread `t`.
* `ValidRuns M sem Post Sp D c p`: **(R)**.
* `StopOk.anti`, `ValidRuns.conseq`, `ValidRuns.mono`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

section Defs

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- What is asked of a state of a run of the pool of the thread `t`, when the names `D` are known:
no thread faults; a result in the outbox is one of `t`, in `Post`; and if `t` is at `stop`, its part
is in `Sp`. -/
structure OkAt (Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (t : 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop where
  /-- (R-f): no thread faults -/
  nofault : ¬ LFault M sem D σ
  /-- (R-r): the results are those of `t`, in the postcondition -/
  out : ∀ s x r, σ.out.val s = some (x, r) → s = t ∧ (x, r) ∈ Post D
  /-- (R-s): `t` is at `stop` only with a part that it may leave -/
  stop : ∀ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (r : Part 𝔸 W Fml), σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r) → r ∈ Sp D

/-- **(R), valid on runs.**  The tree `c` is valid with the part `p`, knowing `D`, for `Post` at `ret`
and `Sp` at `stop`: `D` supports it, and beside every environment with names that the pool of `c`
fits, from a state whose names are known, for every id, table and run token by which the thread
may stop with a part of `Sp`, every state of a run is as `OkAt` asks. -/
structure ValidRuns (Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop where
  /-- the names known support the tree -/
  sup : Supports (↑D : Set 𝔸) c
  /-- the states of the runs -/
  runs : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ D' σ' q',
      (sys M sem E).Reach (D₁, Cfg.one T t c p o, q) (D', σ', q') → OkAt M sem Post Sp t D' σ'

end Defs

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-! ## Valid on runs -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread that may stop with a part of `Sp'`, by its run token, may stop with a part of less. -/
theorem StopOk.anti (hSp : ∀ D, Sp D ⊆ Sp' D) {o : Option Fml} (h : StopOk sem Sp' o) :
    StopOk sem Sp o := by
  cases o with
  | some Q => exact fun D => (hSp D).trans (h D)
  | none => exact fun D => Set.eq_empty_of_subset_empty ((hSp D).trans (h D).subset)

end Pool

end SSA
