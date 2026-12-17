module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLiberalJoinOk.Thms
public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms

/-! Guards for the pool step and inherited observer branches of (S5).
Independent Silmaril extension of Neel Krishnaswami's ssa-v2, refinement §4.15.
See NOTICES/KrishnaswamiSSA and tests/ssa/guarded-liberal-join/README.md. -/

@[expose] public section

universe u

namespace SSA.GuardedLiberalJoin

open Pool Nom SepAlg
open V6807f849.SC.Pool
open SC.Pool (stripTok LibSt)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The whole has this run token, but the thread table has no entry for its key. -/
def Orphan (T : Tbl 𝔸 W Fml) (z : Part 𝔸 W Fml) (a : 𝔸) (Q : Fml) : Prop :=
  T.th.val a = none ∧ z.2.2.2.val a = some ⟨Q⟩

/-- A running entry whose formula admits only empty parts. A detach also needs a handle. -/
def RunningEmpty (sem : Fml → Set (Part 𝔸 W Fml)) (T : Tbl 𝔸 W Fml) (a : 𝔸) (Q : Fml) : Prop :=
  T.th.val a = some (Q, .running) ∧ ∀ p ∈ sem Q, p = emp

/-- Thread, pending result and run-token slot keys. A result may have no token. -/
def slotIds (σ : Cfg 𝔸 S W Fml X) : Finset 𝔸 := σ.pool.dom ∪ σ.out.dom ∪ σ.tok.dom

/-- The syntactic test. In the proposal, A consists of private and unmade keys. -/
def Fresh (A : Finset 𝔸) (Q : Fml) : Prop := Disjoint (supp (𝔸 := 𝔸) Q) A

/-- Check freshness unless every part admitted by the formula is empty. -/
def FreshOrEmpty (sem : Fml → Set (Part 𝔸 W Fml)) (A : Finset 𝔸) (Q : Fml) : Prop :=
  Fresh A Q ∨ ∀ p ∈ sem Q, p = emp

/-- Stripping the indicated keys preserves every admitted payload. -/
def Visible (sem : Fml → Set (Part 𝔸 W Fml)) (A : Finset 𝔸) (Q : Fml) : Prop :=
  ∀ p ∈ sem Q, stripTok A p = p

/-- Stripping the indicated keys never erases an entire nonempty payload. -/
def ReflectsEmpty (sem : Fml → Set (Part 𝔸 W Fml)) (A : Finset 𝔸) (Q : Fml) : Prop :=
  ∀ p ∈ sem Q, stripTok A p = emp → p = emp

/-- State beside the liberal observer. -/
abbrev Source (S : ActSig.{u}) (E : Pool.Env 𝔸 W Fml X) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q

/-- State beside the base observer. -/
abbrev Target (S : ActSig.{u}) (E : Pool.Env 𝔸 W Fml X) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

/-- Both BsEnv constructors, with the actual displayed move, fits and freshness of EMove.
The permission does not depend on the predicate for marking inner thread steps. -/
def Inherited (sem : Fml → Set (Part 𝔸 W Fml)) (E : Pool.Env 𝔸 W Fml X)
    (v : Source S E) (acc : Bool) (v' : Source S E) : Prop :=
  EMove sem (fun o => stripTok o.priv o.prod)
    (fun o B N l o' => BsEnv sem E (o.pool, o.prod, o.env) B N l acc (o'.pool, o'.prod, o'.env) ∧
      o'.free = o.free ∧ o'.priv = o.priv) v v'

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- Krishnaswami's relation with separation of slot IDs and a test on orphan formulas.
The token comes from the whole *before* renaming. A public key has the same entry
in the outside and merged tables. The quantifier over products is inhabited by `rel.base.fitM`. -/
structure Guarded (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q]
    (G : Finset 𝔸) (good : Fml → Prop) (π : FinPerm 𝔸)
    (v : Source S E) (u : Target S E) (m : Cfg 𝔸 S W Fml X) : Prop where
  rel : LibJoinX M sem E G π v u m
  apart : Disjoint (slotIds v.2.1) (slotIds v.2.2.pool)
  orphan : ∀ {z a Q}, BigJoin (m.part (E.part v.2.2.env)) m.slots z →
    a ∉ v.2.2.priv → Orphan v.2.1.toTbl z a Q → good Q

end SSA.GuardedLiberalJoin
