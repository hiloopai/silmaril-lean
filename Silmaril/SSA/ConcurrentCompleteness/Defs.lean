module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.PoolTraces.Contexts.Thms

/-!
# Closed observations of Neel Krishnaswami's concurrent SSA

New definitions for the converse of P6 in *ssa-v2*, concurrent notes §6.4.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md) and [the guide](README.md).
-/

@[expose] public section

namespace SSA.ConcurrentCompleteness

open Nom SepAlg Ref Pool
open scoped ProdAlg

universe u

/-- The closed observer of §5.12 for safe recursive trees with hole nodes.
Each context can bring its own fixed names. The initial part has no tokens.
The observation is exactly the original scheduler's `out`. -/
def TreeCtxEq {𝔸 Fml W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
    [Nominal 𝔸 Fml] {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
    (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.Has M sem ty s r ∧ Fill.Has M sem ty s r' ∧
    ∀ (X A : Type u) [Nominal 𝔸 X] [Nominal 𝔸 A] (Φ : A → PoolTraces.Head 𝔸 Fml S H X A)
      (J : PoolTraces.Inv 𝔸 W Fml X A) (Q : PoolTraces.Post 𝔸 W Fml X)
      (G D : Finset 𝔸) (a : A) (h g w : W),
      s ⊆ G → PoolTraces.Typed M sem ty J G Φ → J Q (fun _ => ∅) D a (h, emp) →
      supp h ⊆ D → supp g ⊆ D → Join h g w →
      M.withSched.out (run (St.init (Tree.forget (PoolTraces.plug Φ r a)))) w =
        M.withSched.out (run (St.init (Tree.forget (PoolTraces.plug Φ r' a)))) w

/-- An annotated allocation whose only exit returns the fresh lock. -/
noncomputable def allocate {𝔸 Fml : Type u} {S : ActSig.{u}} (R : Fml) :
    Tree (thrSigF 𝔸 Fml S).R 𝔸 :=
  Tree.node ⟨.inr .newlock, R⟩ Tree.ret

noncomputable section

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The empty invariant at level `n`. The level is part of the formula stored in the pool. -/
def invariant (n : ℕ) : FmlIn (Std.thr 𝔸) [] := Std.BodyIn.emp.fml n

/-- A closed standard-model region. -/
def region (n : ℕ) : CTm (Std.thr 𝔸) [] (.arr (.base Std.SBase.lck)) .reg :=
  .newlock (invariant 𝔸 n) (.app .stoup (.var .z))

/-- The main thread starts with an empty lockset and no heap or pool tokens. -/
def pre : CAssn (Std.thr 𝔸) [] := Ref.obsA (Std.thr 𝔸) [] ⊤ ∅

/-- The thread owns the whole unheld lock it returns and keeps the observation token. -/
def exitAt (n : ℕ) : CAssn (Std.thr 𝔸) [.base Std.SBase.lck] :=
  (lockA 1 one_pos (le_refl 1) (.var .z) (invariant 𝔸 n).wk).star (pre 𝔸).wk

/-- Both allocations have this label contract, which allows exactly the two levels. -/
def label (n m : ℕ) : LTyR (Std.thr 𝔸).parts [] (.arr (.base Std.SBase.lck)) :=
  .arr _ ((exitAt 𝔸 n).or (exitAt 𝔸 m)) Fx.one

end

end SSA.ConcurrentCompleteness
