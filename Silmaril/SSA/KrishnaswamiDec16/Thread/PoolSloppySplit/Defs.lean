module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyBeside.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppySplit.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The pool with exchanges, with one thread in front: apart

A state of the pool with exchanges beside `E` is a state of one of its threads, `s`, beside
`E.sloppy`: the other threads, with their exchanges, are in the environment.  While `s` is in its
first segment it makes no exchange, and a run of the pool with exchanges is a run of the first
segment of `s` beside `E.sloppy`.

* `safeD_base_local`: after a step at a node of the model, with any frame, a thread is safe
  knowing the names that it knew and the names that the step made.
* `UCore`: the relation of the two readings.  It keeps what the thread `s` knows: its tree is
  safe knowing the names of `s`, and the names of `s` that the rest of the state has are names
  known at the start.
* `split_until`: the relation is kept until `s` is at an end of its first segment.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## The relation of the two readings -/

section Rel

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable (M sem E F) in
/-- A state of the pool with exchanges beside `E`, and a state of its thread `s` beside
`E.sloppy`.  The pool is the pool of `s` and the pool of the environment side by side, the names
known are the same, and the names of a thread other than `s` are among those that it has in the
environment.  The tree of `s` is safe knowing the names of `s`, which have the names of its part.  The
names `U` support the state without the tree and the part of `s`, and those of them that are
names of `s` were known at the start, in `D₀`. -/
inductive UCore (s : 𝔸) (D₀ : Finset 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q → Prop
  | mk {D U : Finset 𝔸} {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml} {q : E.Q}
      {b : Option ℕ} {K K₂ : KMap 𝔸} {k : Tok 𝔸 Fml} :
      Split σ σ₁ σ₂ → BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ →
      GInv M sem E (D, σ, (b, K, q)) → σ₁.pool.dom = {s} →
      σ₂.pool.dom ∪ σ₂.out.dom ⊆ D → (∀ t, t ≠ s → K.get t ⊆ K₂.get t) →
      (∀ c p, σ₁.pool.val s = some (c, p) →
        M.SafeDRev sem (fun _ => Set.univ) (σ₁.stopPost sem s) (K.get s) c p ∧
          supp p ⊆ K.get s ∧ p.2 = k) →
      D₀ ⊆ U → U ⊆ D →
      Known (E.sloppy M sem F) U (σ₁.hole s k)
        ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q) →
      K.get s ∩ U ⊆ D₀ →
      UCore s D₀ (D, σ, (b, K, q)) (D, σ₁, (b, K₂, σ₂, g₁, q))

variable (M sem E F) in
/-- The first segment of the thread `s` beside `E.sloppy`, with its steps as moves, marked at
the states of `E` in `F`. -/
def segMark (s : 𝔸) : Sys (Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q) :=
  (segSys M sem (E.sloppy M sem F) s).mark fun v => F v.2.2.2.2.2.2

end Rel

end Pool

end SSA
