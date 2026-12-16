module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridgeOrder.lean
   Adapted from revision dc2923236a7349a66e9b3a9670d6590f23c112b5.
   See NOTICES/KrishnaswamiSSA for attribution. -/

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
* `LeS.refNom`, `Le.refNom`: for `≤`; a thread that does not stop needs no token.
* `EquivS.agreeNom`, `Equiv.agreeNom`: **(P9) (b).**  `c ≃ c'` at `(h, ∅)` gives `c ≈_∥ c'` on `{h}`.
* `equiv_thrF_iff`: (P9) (a) and (b): for two trees of the model that are safe as thread trees with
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

/-- Two runs beside `E` that exit with the same result and the same state, with `E` having made
the same names, have the same outcome: the names of the result that are forgotten are those
that are not known at the start and that `E` did not make. -/
theorem res_eq_of_exits (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : SSA.Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {h' : W} {q q'' : E.Q} {B B' N : Finset 𝔸} {x : X}
    (k : AKnown E D c h q) (k' : AKnown E D c' h q) (e : M.AExits E D c h q B N x h' q'')
    (e' : M.AExits E D c' h q B' N x h' q'') :
    Res.mk B ((x, h') : X × W) = Res.mk B' (x, h') :=
  proof_res_eq_of_exits hI hW k k' e e'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- With no run token, and not none, by which the thread may stop with a part of `Sp`, the order
of what the pools show says nothing. -/
theorem ShowsLeS.of_not_stopOk
    (hno : ∀ o, ¬ StopOk sem Sp o) (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : ShowsLeS M sem Sp D c c' p :=
  ⟨fun _ _ _ _ _ _ o _ _ ho => (hno o ho).elim, fun _ _ _ _ _ _ o _ _ ho => (hno o ho).elim,
    fun _ _ _ _ _ _ o _ _ ho => (hno o ho).elim, fun _ _ _ _ _ _ o _ _ ho => (hno o ho).elim⟩

/-- **(P9) (b), for the order.**  If the pool of `Tree.thrF c'` shows what the pool of `Tree.thrF c`
shows, at the part `(h, ∅)`, knowing `D`, then `c ⊑_∥ c'` on `{h}`, knowing `D`.  `o` is a run token, or
none, by which the thread may stop with a part of `Sp`.  `D` supports the two trees and has the
names of `h` and of the formula of the token. -/
theorem ShowsLeS.refNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (o : Option Fml) (ho : StopOk sem Sp o) (hQ : ∀ Q, o = some Q → supp Q ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (hS : ShowsLeS M sem Sp D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    M.RefNom D c c' h :=
  ShowsLeS.proof_refNom hW hE hI hsem o ho hQ hc hc' hh hS

/-- **(P9) (b), for `≤`** of a thread that may stop with a part of `Sp`, by the run token `o`. -/
theorem LeS.refNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (o : Option Fml) (ho : StopOk sem Sp o) (hQ : ∀ Q, o = some Q → supp Q ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (hle : LeS M sem Sp D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    M.RefNom D c c' h :=
  hle.shows.refNom hW hE hI hsem o ho hQ hc hc' hh

/-- **(P9) (b), for `≤`** of a thread that does not stop: `c ≤ c'` at `(h, ∅)` gives `c ⊑_∥ c'` on
`{h}`. -/
theorem Le.refNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (hle : Le M sem D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    M.RefNom D c c' h :=
  hle.shows.refNom hW hE hI hsem none (stopOk_empty none) (fun _ e => nomatch e) hc hc' hh

/-- **(P9) (b)**, for a thread that may stop with a part of `Sp`, by the run token `o`: `c ≃ c'` at
`(h, ∅)` gives `c ≈_∥ c'` on `{h}`. -/
theorem EquivS.agreeNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (o : Option Fml) (ho : StopOk sem Sp o) (hQ : ∀ Q, o = some Q → supp Q ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (heq : EquivS M sem Sp D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    M.AgreeNom D c c' h :=
  agreeNom_iff.2 ⟨heq.1.shows.refNom hW hE hI hsem o ho hQ hc hc' hh,
    heq.2.shows.refNom hW hE hI hsem o ho hQ hc' hc hh⟩

/-- **The converse of the bridge, (P9) (b).**  Two trees of the model that show the same as
pools, at a part `(h, ∅)` with no tokens, agree along frames at `h`: `c ≃ c'` at `(h, ∅)` gives
`c ≈_∥ c'` on `{h}`. -/
theorem Equiv.agreeNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (heq : Equiv M sem D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    M.AgreeNom D c c' h :=
  EquivS.agreeNom hW hE hI hsem none (stopOk_empty none) (fun _ e => nomatch e) hc hc' hh heq

/-- **(P9), (a) and (b).**  For two trees of the model that are safe as thread trees with the part
`(h, ∅)`, `≃` at `(h, ∅)` is `≈_∥` on `{h}`. -/
theorem equiv_thrF_iff (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hh : supp h ⊆ D)
    (hs : SafeRet M sem D (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRet M sem D (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml)) :
    Equiv M sem D (Tree.thrF c) (Tree.thrF c') ((h, emp) : Part 𝔸 W Fml) ↔
      M.AgreeNom D c c' h :=
  ⟨fun heq => Equiv.agreeNom hW hE hI hsem hc hc' hh heq,
    fun hag => Equiv.of_agreeNom hW hE hI hsem
      (by rw [supp_prod, supp_emp, Finset.union_empty]; exact hh) hc hc' hs hs' hag⟩

end Pool

end SSA
