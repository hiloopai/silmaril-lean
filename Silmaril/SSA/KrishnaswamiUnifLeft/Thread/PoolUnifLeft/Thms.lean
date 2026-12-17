module

public import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Defs
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms
public import Silmaril.SSA.KrishnaswamiSysSeq.Run.SysSeq.Thms
public import Silmaril.SSA.KrishnaswamiRenameRun.Run.SysRename.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft

/-!
# Infinite marked moves after a loop thread leaves the pool

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2* at
`1eb1e67f1527e94652b69e5cc936b85c4a3e0011`, `lean/SSA/SC/Thread/PoolUnifLeft.lean`.
See the [guide to (F0)](../../../../../docs/ssa/ssa-v2/krishnaswami-unif-left.md) for scope and provenance.
-/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Sys

variable {St : Type*} {S : Sys St} {P : St → Prop}

/-- A finite run to a state with an infinite run, from a state reached from `s₀`, is a run into `P`,
if each state reached from `s₀` with an infinite run is in `P`. -/
theorem Reach.into_of_inf {s₀ u w : St} (hP : ∀ v, S.Reach s₀ v → S.Inf v → P v)
    (hu : S.Reach s₀ u) (hr : S.Reach u w) (hw : S.Inf w) : (S.into P).Reach u w :=
  Reach.proof_into_of_inf hP hu hr hw

/-- **An infinite run all of whose states with an infinite run are in `P` is a run into `P`.** -/
theorem Inf.into_of {s₀ : St} (hP : ∀ v, S.Reach s₀ v → S.Inf v → P v) (h : S.Inf s₀) :
    (S.into P).Inf s₀ :=
  Inf.proof_into_of hP h

end Sys

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

/-- The runs beside `E₀` of the pools in `I`, which the steps and the moves keep and which have no
result on the right in the outbox, are runs beside `E₀.leftOnly`. -/
theorem leftOnly_of_inv [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
    (E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ A))
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × E₀.Q → Prop}
    (hstep : ∀ u u', I u → (sys M sem E₀).step u u' → I u')
    (hmove : ∀ u acc u', I u → (sys M sem E₀).move u acc u' → I u')
    (hout : ∀ u, I u → ∀ s a r, u.2.1.out.val s ≠ some (Sum.inr a, r)) :
    Sys.Sim (sys M sem E₀) (sys M sem E₀.leftOnly) (fun u v => I u ∧ u = v) :=
  proof_leftOnly_of_inv E₀ hstep hmove hout

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

/-- **Beside the environment that goes on, and takes no result on the right, the continuation on the
right does not matter.** -/
theorem leftOnly_resume [Nominal 𝔸 Y] (E : SSA.Pool.Env 𝔸 W Fml Y) {k k' : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (F : E.Q → Prop) (hk : ∀ y, k (Sum.inl y) = k' (Sum.inl y)) :
    Sys.Sim (sys M sem (E.resume M sem k F).leftOnly) (sys M sem (E.resume M sem k' F))
      (fun u v => u = v) :=
  proof_leftOnly_resume E F hk

end SC.Pool

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

/-- **A finite run of a pool that goes on with the loop of `c`, from a first pool whose thread `t` is at
a result on the right, is a run of the first pool with some rounds of `c` for `t`, beside the environment
that goes on with the loop and takes no result on the right**: to a first pool that, with the state of
the environment that goes on, is the pool at the end.  As `loop_prefix`, with `Env.leftOnly` for the
gate. -/
theorem loop_prefix_left (hW : NomSepAlg.W1 𝔸 W) {E : SSA.Pool.Env 𝔸 W Fml Y}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A}
    {r : Part 𝔸 W Fml} {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {t : 𝔸}
    (hthr : σ₁.pool.val t = some (Tree.ret (Sum.inr a), r))
    (hleft : FRelOf sem E (Sound M sem E) (Tree.go c) (D, σc, qc) (D, σ₁, x))
    (F : E.Q → Prop)
    (hval : Valid M sem (E.resume M sem (Tree.go c) F) leftPost (fun _ => ∅) t
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x))
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach (D, σc, qc) u₁) :
    ∃ (n : ℕ) (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q),
      (sys M sem (E.resume M sem (Tree.go c) F).leftOnly).Reach
        (D, σ₁.setThr t (Tree.rounds c n a) r, x) (D₁, τ₁, x₁) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, τ₁, x₁) :=
  proof_loop_prefix_left hW hthr hleft F hval hr

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem Cfg.one_tok [Nominal 𝔸 Y] (T : Tbl 𝔸 W Fml) (t : 𝔸) (w : Tree (thrSigF 𝔸 Fml S).R Y)
    (p : Part 𝔸 W Fml) (o : Option Fml) : (Cfg.one T t w p o).tok.val t = o :=
  Cfg.proof_one_tok T t w p o

section OneLoop

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

/-- **A run of the pool of `c† a` with infinitely many marked moves, in which the thread `t` leaves the
pool, is a run of the pool of the loop cut off** after some `n` rounds, and then `d`, for any `d` with the
names of the loop.  The body `c` is valid on runs from each part of its invariant `J`, for `J` again
where it does not exit.  The run comes to the state `u`, in which `t` is not a thread of the pool, and
from `u` it has infinitely many marked moves. -/
theorem infs_cutOff_of_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
    (hds : FunSupports (↑sd : Set 𝔸) d)
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) u)
    (ht : t ∉ u.2.1.pool.dom) (hi : (sys M sem E).Inf u) :
    ∃ n : ℕ, Infs M sem E D (Cfg.one T t (Tree.cutOff c d n a) p o) q :=
  proof_infs_cutOff_of_left hW hM hE hI hsem hJ hcs hds hc hsd ha hm hK hF hr ht hi

/-- **A run of the pool of `c† a` with infinitely many marked moves is a run of the pool of the loop cut
off, or `t` is a thread of the pool in each of its states.**  The second case is said by the system with
the transitions into such states only (`Sys.into`). -/
theorem infs_dagger_split (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
    (hds : FunSupports (↑sd : Set 𝔸) d)
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    (∃ n : ℕ, Infs M sem E D (Cfg.one T t (Tree.cutOff c d n a) p o) q) ∨
      ((sys M sem E).into fun u => t ∈ u.2.1.pool.dom).Inf
        (D, Cfg.one T t (Tree.dagger c a) p o, q) :=
  proof_infs_dagger_split hW hM hE hI hsem hJ hcs hds hc hsd ha hm hK hF hi

end OneLoop

section Unif

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- The loop of `c'` from the image of a state has the names of the loops. -/
theorem unif_dagger_supports (H : UnifHypR M sem J J' sd c c' τ) :
    FunSupports (↑sd : Set 𝔸) (fun x => Tree.dagger c' (τ x)) :=
  proof_unif_dagger_supports H

/-- **Uniformity on runs, the clause `infs`, for a run in which the thread of the loop leaves the
pool.**  With the hypotheses of uniformity on runs and the premise `c a ; (id + τ) ≤ c' (τ a)`, and with
no condition on the names of `τ`: if a run of the pool of `c† a` beside an environment with names comes
to a state in which `t` is not a thread of the pool, and has infinitely many marked moves from there, the
pool of `c'† (τ a)` has a run with infinitely many marked moves.  By `infs_cutOff_of_left` and
`LeRet.unif_cutOff_runs`. -/
theorem LeRet.unif_infs_of_left (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D D₁ : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D₁, Cfg.one T t (Tree.dagger c a) p o, q) u)
    (ht : t ∉ u.2.1.pool.dom) (hi : (sys M sem E).Inf u) :
    Infs M sem E D₁ (Cfg.one T t (Tree.dagger c' (τ a)) p o) q :=
  LeRet.proof_unif_infs_of_left H hle hsd ha hm hD hK hF hr ht hi

/-- **Uniformity on runs, the clause `infs`: what is left.**  With the hypotheses of uniformity on runs
and the premise, and with no condition on the names of `τ`: if the pool of `c† a` has a run with
infinitely many marked moves beside an environment with names, then the pool of `c'† (τ a)` has one, or
the pool of `c† a` has one in every state of which `t` is a thread of the pool. -/
theorem LeRet.unif_infs_split (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D D₁ : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D₁ (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D₁ (Cfg.one T t (Tree.dagger c' (τ a)) p o) q ∨
      ((sys M sem E).into fun u => t ∈ u.2.1.pool.dom).Inf
        (D₁, Cfg.one T t (Tree.dagger c a) p o, q) :=
  LeRet.proof_unif_infs_split H hle hsd ha hm hD hK hF hi

end Unif

end SC.Pool

end SSA
