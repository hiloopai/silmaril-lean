module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppySplit.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyMerge.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The pool with exchanges, with one thread in front: together

A run of the first segment of a thread `s` beside `E.sloppy` is a run of the pool with exchanges
beside `E`: a step of `s` at a node of the model is a step with no exchange, which costs nothing,
and a move of `E.sloppy` is a step of another thread after its exchange, or a move of `E`.

* `SRel`: the relation of the two readings.  The pool with exchanges may know fewer names, and
  its threads may have more names.  The tree of `s` is safe knowing the names of `s`.
* `merge_sloppy`: the simulation.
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

section Rel

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable (M sem E F) in
/-- A state of the thread `s` beside `E.sloppy`, and a state of the pool with exchanges beside
`E`.  The pool is the pool of `s` and the pool of the environment side by side.  The pool with
exchanges knows names among those known beside `E.sloppy`, and a thread other than `s` has there
the names that it has in the environment.  The tree of `s` is safe knowing the names of `s`,
which have the names of its part. -/
inductive SRel (s : 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q → Prop
  | mk {D D₁ : Finset 𝔸} {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml} {q : E.Q}
      {b : Option ℕ} {K K₂ : KMap 𝔸} :
      Split σ σ₁ σ₂ → BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ →
      GInv M sem E (D, σ, (b, K, q)) → σ₁.pool.dom = {s} → D ⊆ D₁ →
      σ₂.pool.dom ∪ σ₂.out.dom ⊆ D₁ → (∀ t, t ≠ s → K₂.get t ⊆ K.get t) →
      (∀ c p, σ₁.pool.val s = some (c, p) →
        M.SafeDRev sem (fun _ => Set.univ) (σ₁.stopPost sem s) (K.get s) c p ∧ supp p ⊆ K.get s) →
      SRel s (D₁, σ₁, (b, K₂, σ₂, g₁, q)) (D, σ, (b, K, q))

end Rel

end Pool

end SSA
