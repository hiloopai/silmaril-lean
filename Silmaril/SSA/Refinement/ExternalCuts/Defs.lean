module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Gen.Thms

/-!
# Cuts at external thread nodes

A reading of Neel Krishnaswami's ssa-v2, concurrent `hiding.md` §§1.1, 1.3 and (N1).
We test reached roots, including waits. A holding is a *slot*, so two equal parts
in distinct slots still count twice. These tests add no clause to the pool order.
-/

@[expose] public section

universe u

namespace SSA.ExternalCuts

open Nom Pool SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-- The least closure of the unit's holdings. A finite subproduct can supply a
whole lock cell or a handle. Run tokens have separate slots in the SC machine. -/
inductive Inside (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Slot 𝔸 → Prop
  | thread (t) : t ∈ σ.pool.dom → Inside σ g (.thr t)
  | run (t) : t ∈ σ.tok.dom → Inside σ g (.tok t)
  | out (t) : t ∈ σ.out.dom → Inside σ g (.out t)
  | lock {ℓ R r I z} : σ.lk.val ℓ = some (R, .free r) →
      (∀ i ∈ I, Inside σ g i) → BigJoin (σ.part g) I z →
      z.2.2.1.val ℓ = some (LCell.full false R) → Inside σ g (.lock ℓ)
  | stopped {a Q p I z} : σ.th.val a = some (Q, .stopped p) →
      (∀ i ∈ I, Inside σ g i) → BigJoin (σ.part g) I z →
      z.2.1.val a = some ⟨Q⟩ → Inside σ g (.ent a)

/-- Some holding outside the unit's closure has a token satisfying the test. -/
def Outside (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) (has : Part 𝔸 W Fml → Prop) : Prop :=
  ∃ i ∈ σ.slots, ¬ Inside σ g i ∧ has (σ.part g i)

/-- External roots of thread `t`. A stop with no handle is internal. -/
def External (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) (t : 𝔸) :
    (thrSigF 𝔸 Fml S).Act → Prop
  | ⟨.inr .acquire, ℓ⟩ | ⟨.inr .release, ℓ⟩ => Outside σ g (fun p => ℓ ∈ p.2.2.1.dom)
  | ⟨.inr .join, a⟩ => Outside σ g (fun p => a ∈ p.2.1.dom ∨ a ∈ p.2.2.2.dom)
  | ⟨.inr .stop, _⟩ => Outside σ g (fun p => t ∈ p.2.1.dom)
  | _ => False

variable [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
  (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)

/-- Check every external root of every thread, with exactly the starting tests
of `ShowsStuckS`. The thread may be a descendant and need not be enabled. -/
def AllCuts (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml)
    (test : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop) : Prop :=
  ∀ (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ D' σ q',
      (sys M sem E).Reach (D, Cfg.one T t c p o, q) (D', σ, q') →
      ∀ u a κ r, σ.pool.val u = some (Tree.node a κ, r) → External σ (E.part q') u a → test a r

/-- (N1)'s generator requirement at external cuts for the specified predicate. -/
def Generators (π : Pred) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  AllCuts M sem Sp s c p (thrGen π)

/-- Absence of the fifth observation in every permitted test. -/
def NeverStuck (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q', ¬ StuckAt M sem E D (Cfg.one T t c p o) q q'

end SSA.ExternalCuts
