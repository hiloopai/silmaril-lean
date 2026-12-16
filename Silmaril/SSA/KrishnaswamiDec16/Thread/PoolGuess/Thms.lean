module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong3.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnif.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Choice.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolGuess

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolGuess.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# An environment that goes on with a tree that it chooses (for (P4), loops, and uniformity)

The environment that goes on (`Env.resume`) takes a result `z` of the first pool and goes on with the
tree `d z`.  For two loops whose states are related by maps into a common type, the tree to go on with
is not a function of the result: the environment chooses it.

* `Sys.AgreeM`: the steps of `U` are those of `V`, and its moves too, but the moves in `Tk`.  A run of
  `U` is a run of `V`, or it has a first move in `Tk`.
* `Sys.XLe`: what one system shows from a state, another shows from another state: the infinite
  runs, the states of the environment that the finite runs come to, and those at which a run diverges.
* `Env.guess`: the environment that takes a result `z` with the part `r`, and goes on with a tree `u`
  such that `Rs z r u`.  `Env.Named.guess`: it has names, if `Rs` is equivariant and the names of `u` are
  among those of `z` and `r` and those that the environment has for good.
* `sim_rel`: two pools with the same parts and trees in a relation that keeps the roots, beside two
  environments whose moves correspond, do the same.  `gate_sim_rel`: the same beside two gates.
* `Img`: a tree, with a map at the states of its results.
* `Take`, `guess_agree`: beside a gate, the environment that chooses and the one that goes on with `d`
  agree, but at the moves that take a result on the right.
* `BRel.take`: the reading of a first pool whose one result is taken, for a tree that is not the one of
  the reading: the pool that goes on has that tree for the thread.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' X X' Y Z Z' : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Z'] {M : Machine 𝔸 S W}

/-- A pool whose thread `t` is gone, with no result: its threads do not return. -/
theorem KeptRev.gone {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} (h : KeptRev M sem t Q D σ g)
    (hp : σ.pool.val t = none) (ho : ∀ s, σ.out.val s = none) :
    KeptRev M sem t (fun _ => ∅) D σ g :=
  KeptRev.proof_gone h hp ho

/-! ## The moves that take a result on the right -/

section Take

variable {E : Env 𝔸 W Fml Y}

/-- **Where no result is in the outbox and none comes, the environment that chooses is the one that
goes on with `d`.** -/
theorem guess_sim_goneD16 {Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : ∀ y r u, Rs (Sum.inl y) r u → u = d (Sum.inl y)) (F : E.Q → Prop)
    (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop) (t : 𝔸) :
    Sys.Sim
      (sys M sem ((E.guess M sem Rs F).gate ok) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem ((E.resume M sem d F).gate ok))
      (fun u v => v = u ∧ KeptRev M sem t (fun _ => ∅) u.1 u.2.1 u.2.2.1.2.1) :=
  proof_guess_sim_goneD16 hd F ok t

end Take

end Pool

end SSA
