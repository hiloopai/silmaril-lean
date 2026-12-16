module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridgeOrder.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

/-!
# The converse of the bridge, (P9) (b)
(notes/concurrent/theorems.md (P9) (b); proofs-pools.md (P9), "(b)")

For two trees of the model, as thread trees with no thread node, the order and the equality of
pools at a part with no tokens are refinement and agreement along frames at the state of the part.

* `ShowsLeS.refNom`: **(P9) (b), for the order.**  If the pool of `Tree.thrF c'` shows what the pool of
  `Tree.thrF c` shows, at the part `(h, ∅)`, then `c ⊑_∥ c'` on `{h}`.  It asks for a run token, or none,
  by which the thread may stop with a part of `Sp` (`StopOk sem Sp o`): the order compares the pools
  only with such a token, and with none it says nothing (`ShowsLeS.of_not_stopOk`).  It asks for
  no safety.
* `LeSRev.refNom`, `LeRev.refNom`: for `≤`; a thread that does not stop needs no token.
* `EquivSRev.agreeNom`, `EquivRev.agreeNom`: **(P9) (b).**  `c ≃ c'` at `(h, ∅)` gives `c ≈_∥ c'` on `{h}`.
* `equiv_thrF_iffRev`: (P9) (a) and (b): for two trees of the model that are safe as thread trees with
  `(h, ∅)`, `≃` at `(h, ∅)` is `≈_∥` on `{h}`.

The proof runs the pools of the one thread `t`, with the empty table, beside `E.pool` for an
environment along frames `E` (`Thread/PoolUnbridge.lean`, `Thread/PoolUnbridgeRun.lean`).  For the
outcomes `E` has a log of the names that its moves made: the end of a run of the pool shows the
state of the environment, the result and its state, and so the names that the moves made.  The
names that the run made and the result forgets are not shown; two runs to the same result, state
and log have the same outcome (`res_eq_of_exits`).  The id `t` is any name: it is known in the
proof, and forgotten at the end (`RefNom.forget`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c c' : Tree S.R X} {h : W}

/-- **(P9) (b), for `≤`** of a thread that may stop with a part of `Sp`, by the run token `o`. -/
theorem LeSRev.refNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (o : Option Fml) (ho : StopOk sem Sp o) (hQ : ∀ Q, o = some Q → supp Q ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (hle : LeSRev M sem Sp D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    M.RefNom D c c' h :=
  hle.shows.refNom hW hE hI hsem o ho hQ hc hc' hh

/-- **(P9) (b), for `≤`** of a thread that does not stop: `c ≤ c'` at `(h, ∅)` gives `c ⊑_∥ c'` on
`{h}`. -/
theorem LeRev.refNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (hle : LeRev M sem D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    M.RefNom D c c' h :=
  hle.shows.refNom hW hE hI hsem none (stopOk_empty none) (fun _ e => nomatch e) hc hc' hh

/-- **(P9) (b)**, for a thread that may stop with a part of `Sp`, by the run token `o`: `c ≃ c'` at
`(h, ∅)` gives `c ≈_∥ c'` on `{h}`. -/
theorem EquivSRev.agreeNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (o : Option Fml) (ho : StopOk sem Sp o) (hQ : ∀ Q, o = some Q → supp Q ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (heq : EquivSRev M sem Sp D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    M.AgreeNom D c c' h :=
  agreeNom_iff.2 ⟨heq.1.shows.refNom hW hE hI hsem o ho hQ hc hc' hh,
    heq.2.shows.refNom hW hE hI hsem o ho hQ hc' hc hh⟩

/-- **The converse of the bridge, (P9) (b).**  Two trees of the model that show the same as
pools, at a part `(h, ∅)` with no tokens, agree along frames at `h`: `c ≃ c'` at `(h, ∅)` gives
`c ≈_∥ c'` on `{h}`. -/
theorem EquivRev.agreeNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (heq : EquivRev M sem D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    M.AgreeNom D c c' h :=
  EquivSRev.agreeNom hW hE hI hsem none (stopOk_empty none) (fun _ e => nomatch e) hc hc' hh heq

/-- **(P9), (a) and (b).**  For two trees of the model that are safe as thread trees with the part
`(h, ∅)`, `≃` at `(h, ∅)` is `≈_∥` on `{h}`. -/
theorem equiv_thrF_iffRev (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (hs : SafeRetRev M sem D (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    EquivRev M sem D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml) ↔
      M.AgreeNom D c c' h :=
  ⟨fun heq => EquivRev.agreeNom hW hE hI hsem hc hc' hh heq,
    fun hag => EquivRev.of_agreeNom hW hE hI hsem
      (by rw [supp_prod, supp_emp, Finset.union_empty]; exact hh) hc hc' hs hs' hag⟩

end Pool

end SSA
