module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Defs
import Silmaril.Proofs.SSA.KrishnaswamiBridge.Thread.PoolStuck

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStuck.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A dead state and the names known: (X1) -/

section Names

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- **(X1).**  A state that is dead with the names `D'` known is dead with the names `D` known, if `D`
has the names of the state.  A transition with `D` known is, renamed, one with `D ∪ D'` known
(`more_sim`), and that is one with `D'` known (`fewer_sim`). -/
theorem dead_names (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (h : (sys M sem E).Dead (D', σ, q)) : (sys M sem E).Dead (D, σ, q) :=
  proof_dead_names hW hE hsem hK h

end Names

/-! ## A dead state and the roots of the trees: (X2) -/

section Roots

variable {E : Env 𝔸 W Fml X}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **(X2).**  Let `σ` and `τ` have the same table, rest, parts and results, and let the trees of each
thread have the same root.  If `τ` is dead beside `E`, so is `σ`: a step or a move of `σ` is one of `τ`
(`Step.rel`, `Move.rel`), and a tree with the root of another is not `⊥`. -/
theorem dead_rel {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
    {σ τ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸} {q : E.Q} (hR : PRel Rt Eq σ τ)
    (hh : ∀ s c c' p, σ.pool.val s = some (c, p) → τ.pool.val s = some (c', p) → Head Rt Eq c c')
    (h : (sys M sem E).Dead (D, τ, q)) : (sys M sem E).Dead (D, σ, q) :=
  proof_dead_rel hR hh h

end Roots

/-! ## A pool at rest, beside the environment that halts: (X3) -/

section Halt

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A halted state of `E.halt H` is dead, if no thread is at `⊥` and the pool has no step beside `E`. -/
theorem dead_of_step_free {H : E.Q → Prop} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (hb : ¬ σ.AtBot) (hns : ∀ s', ¬ (sys M sem E).step (D, σ, q) s') :
    (sys M sem (E.halt H)).Dead (D, σ, (q, true)) :=
  proof_dead_of_step_free hb hns

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **(X3).**  A run beside `E` to a state in `H`, with a pool that has a thread, none at `⊥`, and no
step, is a run to a stuck state beside `E.halt H`, the environment that may halt at the states in
`H`: whatever `E` could do from there. -/
theorem stuckAt_halt {H : E.Q → Prop} {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) (D', σ', q')) (hH : H q') (hne : σ'.pool.dom ≠ ∅)
    (hb : ¬ σ'.AtBot) (hns : ∀ s', ¬ (sys M sem E).step (D', σ', q') s') :
    ∃ b, (b = true → H q) ∧ StuckAt M sem (E.halt H) D σ (q, b) (q', true) := by
  obtain ⟨b, hb', hr'⟩ := halt_reach (H := H) hr hH
  exact ⟨b, hb', D', σ', hr', hne, dead_of_step_free hb hns⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A stuck state beside `E.halt H` is a run beside `E` to a pool that has a thread, none at `⊥`, and
no step. -/
theorem StuckAt.of_halt {H : E.Q → Prop} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {x x' : (E.halt H).Q} (h : StuckAt M sem (E.halt H) D σ x x') :
    ∃ D' σ', (sys M sem E).Reach (D, σ, x.1) (D', σ', x'.1) ∧ σ'.pool.dom ≠ ∅ ∧ ¬ σ'.AtBot ∧
      ∀ s', ¬ (sys M sem E).step (D', σ', x'.1) s' :=
  StuckAt.proof_of_halt h

end Halt

/-! ## One thread replaced: (P3) for the fifth clause -/

section Beside

variable {E : Env 𝔸 W Fml X} {F : E.Q → Prop}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 X] in
theorem dead_beside_iff :
    (sys M sem (E.beside M sem F)).Dead v ↔ ((W3 M sem E).apart fun v => F v.2.2.2.2).Dead v :=
  proof_dead_beside_iff

end Beside

section Replace

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D s : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- **(P3) for the fifth clause** (refinement.md 4.2).  Let `c ≤ c'` at `p`, and let the pool of `c'` be
stuck where the pool of `c` is.  Let the pool `σ`, with the thread `t` at `c` with the part `p`, be good
beside `E`, an environment with names, with the names of the state known.  Then where `σ` is stuck
beside `E`, the pool with `c'` for `t` is.

The stuck state of `σ` is a state of `{t ↦ c}` beside `E` with the other threads (`split_simRev`), and it is dead
there (`merge_sim`, a simulation back).  If `{t ↦ c}` has a thread there, it is stuck, and so is `{t ↦ c'}`.
If it has none, it has ended, and `{t ↦ c'}` has the same end; that state is dead, whatever names are
known (`dead_names`).  The run of `{t ↦ c'}` is a run of the pool with `c'` (`merge_sim`), and its last state is
dead (`split_simRev`, `dead_names`). -/
theorem LeSRev.replace_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeSRev M sem Sp s c c' p) (hst : ShowsStuckS M sem Sp s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : GoodRev M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D (σ.setThr t c' p) q q' :=
  LeSRev.proof_replace_stuck hW hM hE hI hsem h hst hsD ht hK hG hSp

/-- **(P3) for the fifth clause, for a thread that does not stop.** -/
theorem LeRev.replace_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeRev M sem s c c' p) (hst : ShowsStuckS M sem (fun _ => ∅) s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : GoodRev M sem D σ (E.part q)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D (σ.setThr t c' p) q q' :=
  LeSRev.replace_stuck hW hM hE hI hsem h hst hsD ht hK hG (stopOk_empty _)

end Replace

end Pool

end SSA
