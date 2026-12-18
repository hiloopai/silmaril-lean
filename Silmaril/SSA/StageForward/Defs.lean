module

public import Silmaril.SSA.StageLink.Defs
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Defs
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Defs

/-! Guarded responses for a pair of real and lazy pool states.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-forward.md`. -/

@[expose] public section

universe u

namespace SSA.Pool.StageForward

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]

open SSA.Ve2a996fe.SC.Pool (BkGh LzSt SafeActs)
open SSA.SC.Pool (LibSt)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Ve2a996fe.SC.Pool.Env (lazyOf)
open SSA.Vf590ad4c.SC.Pool (FwdAtW)

variable [Nominal 𝔸 X]

open SSA.SC.Pool.Env (liberal)

abbrev Real (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) (Z : Type u) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
abbrev Full (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q

abbrev RealSt (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) (A : Type u) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q
abbrev RestSt (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)
abbrev LazySt (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) (X : Type u) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (RestSt S E ⊕ (RestSt S E × Part 𝔸 W Fml))
abbrev Rel (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) (A X : Type u) :=
  FinPerm 𝔸 → List (𝔸 × 𝔸) → BkGh 𝔸 → RestSt S E → RealSt S E A → LazySt S E X → Prop

/-- The guarded one-step and move responses of the split FwdRunOk
for the observer of this stage. The weak endpoints suffice. -/
structure Responses (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (τ : A → X) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (R : Rel S E A X) : Prop where
  weak : ∀ θ pre gh x r l, R θ pre gh x r l →
    FwdAtW M sem E own G Rs (fun _ => False) (Sum.map id τ) (Tree.go c) θ pre gh x r l
  step : ∀ θ pre gh x r r' l, R θ pre gh x r l →
    (sys M sem (goOn M sem E (fun _ => False) (Tree.go c))).step r r' → SafeActs M l.2.1 →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    ∃ θ' gh' l', (sys M sem (lazyOf M sem E G Rs (fun _ => False))).step l l' ∧ R θ' pre gh' x r' l'
  move : ∀ θ pre gh x r r' l b, R θ pre gh x r l →
    (sys M sem (goOn M sem E (fun _ => False) (Tree.go c))).move r b r' →
    (∀ s z p, r.2.1.out.val s = some (z, p) → Jr z p) →
    r'.2.2.1.out = FMap.empty →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.2.1.pool ≠ FMap.empty) →
    (r'.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    ∃ (θ' : FinPerm 𝔸), ∃ pre' gh' x' s l',
      (sys M sem (lazyOf M sem E G Rs (fun _ => False))).move l b s ∧
      Relation.ReflTransGen (fun v w => (sys M sem (lazyOf M sem E G Rs (fun _ => False))).move v false w) s l' ∧
      (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧ R θ' pre' gh' x' r' l'

/-- Body comparison, at exactly the invariant inputs of UnifHypR. -/
abbrev Compare (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) (τ : A → X) : Prop :=
  ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ J D → LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (b (τ a)) p

/-- One pair of singleton starts, with a guarded simulation. This condition
does not mention infinite runs or their transfer. -/
def Launch (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (G : Finset 𝔸) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → X)
    (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml)
    (tk : Option Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (n : ℕ) : Prop :=
  let g := (liberal M sem E (fun _ => False)).part o
  let x := LzSt.start S Y g o D
  let body := Tree.rounds c n a
  ∃ R, Responses M sem E own G (StageLink.Rs G J c τ) τ c (StageLink.Jr G J) R ∧
    R 1 [] ⟨∅⟩ x (D, Cfg.one T t body p tk, (x.pool, g, o))
      (D, Cfg.one T t (Tree.bind body (Tree.rmap τ)) p tk, .inl x)

/-- The public batch with its actual liberal observer. Validity is ungated.
The infinite run starts with the strict gate shut. -/
def PublicBatch (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (G : Finset 𝔸) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) (τ : A → X)
    (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml)
    (tk : Option Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (n : ℕ) : Prop :=
  let L := lazyOf M sem E G (StageLink.Rs G J c τ) (fun _ => False)
  let x := LzSt.start S Y ((liberal M sem E (fun _ => False)).part o) o D
  let σ := Cfg.one T t (Tree.rounds b n (τ a)) p tk
  Valid M sem L (fun K => sumPost Set.univ (J' K)) (fun _ => ∅) t (D, σ, .inl x) ∧
    Infs M sem (L.gate fun _ => False) D σ (.inl x, false)

/-- Activity is tested only at reachable endpoints with a marked infinite suffix.
A pending, uncollected result is already outside the active pool. -/
def Active (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (t : 𝔸) (u : Full S E) : Prop :=
  ∀ v, (sys M sem E).Reach u v → (sys M sem E).Inf v → t ∈ v.2.1.pool.dom

end SSA.Pool.StageForward
