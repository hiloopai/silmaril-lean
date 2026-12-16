module

public import Silmaril.SSA.PoolTraces.Uniformity.Ledger.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms

/-! A new model of concurrent loops using Neel Krishnaswami's nominal
resources, actions, thread trees and pools. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Uniformity

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

/-- The invariant restricts the original algebra of exclusive cells. -/
def validInv : StInv ℤ Ledger where
  carrier := {w | Valid w}
  emp_mem := fun _ _ _ _ _ h => by cases h
  down h hw := fun _ _ _ _ _ hx hy => hw _ _ _ _ _ (extendsMap h hx) (extendsMap h hy)
  smul_mem π _ h := validSmul π h

abbrev World := validInv.St
abbrev Share := Part ℤ World ℤ
scoped instance tokens : SepAlg (Tok ℤ ℤ) := (inferInstance : NomSepAlg ℤ (Tok ℤ ℤ)).toSepAlg
scoped instance worldAlg : SepAlg World := (inferInstance : NomSepAlg ℤ World).toSepAlg
scoped instance shareAlg : SepAlg Share := (inferInstance : NomSepAlg ℤ Share).toSepAlg

/-- A single cell. -/
def ticket (a : ℤ) (v : Credit) : World :=
  ⟨FMap.single a ⟨v⟩, validSingle a v⟩

/-- A fork gives the child exactly the cell at the supplied key. -/
def sem (a : ℤ) : Set Share := {p | ∃ v, p = (ticket a v, emp)}

/-- The action at an index allocates a cell. With no index it blocks.
An argument on the right additionally enables using a predecessor. -/
abbrev sig : ActSig := ⟨Option ℕ, fun _ => Unit ⊕ ℤ, fun _ => ℤ⟩

/-- A rank can always be requested. A link requires the actual name. -/
def allowed (arg : Unit ⊕ ℤ) : Rank ⊕ ℤ → Prop
  | .inl _ => True
  | .inr prev => arg = .inr prev

/-- A fresh key is bound in the result as well as in the world. -/
def machine : Machine ℤ sig World where
  step a w := some {o | ∃ i k v w', a.kind = some i ∧ allowed a.arg v ∧
    k ∉ supp a ∧ k ∉ supp w ∧ Join (ticket k (i, v)) w w' ∧ o = Res.mk {k} (k, w')}

/-- Thread results are parameterized so the same code can be used in a
round and in the whole loop. -/
abbrev Code (X : Type) := Tree (thrSigF ℤ ℤ sig).R X

/-- This child cannot step and is not bottom. -/
noncomputable def waiting {X} : Code X :=
  Tree.node ⟨.inl none, .inl ()⟩ fun _ => ⊥

/-- Hand the cell to a waiting child and keep its handle. -/
noncomputable def park {X} (k : ℤ) (next : Code X) : Code X :=
  Tree.node ⟨.inr .fork, (k, 0)⟩ (Sum.elim (fun _ => next) (fun _ => waiting))

/-- Obtain a fresh cell before forking. -/
noncomputable def issue {X} (i : ℕ) (arg : Unit ⊕ ℤ) (next : ℤ → Code X) : Code X :=
  Tree.node ⟨.inl (some i), arg⟩ fun k => park k (next k)

/-- The next round can use the private key of the previous cell. -/
noncomputable def linked (x : ℕ × ℤ) : Code (Unit ⊕ (ℕ × ℤ)) :=
  issue x.1 (.inr x.2) fun k => Tree.ret (.inr (x.1 + 1, k))

/-- This round has only its index and must choose a rank. -/
noncomputable def ranked (i : ℕ) : Code (Unit ⊕ ℕ) :=
  issue i (.inl ()) fun _ => Tree.ret (.inr (i + 1))

/-- The pure feedback map drops the key. -/
def forgetKey (x : ℕ × ℤ) : ℕ := x.1

/-- The left side of the uniformity square. -/
noncomputable def projected (x : ℕ × ℤ) : Code (Unit ⊕ ℕ) :=
  Tree.bind (linked x) (Sum.elim (fun y => Tree.ret (.inl y))
    fun x' => Tree.ret (.inr (forgetKey x')))

/-- The parent's world part is empty at loop entries. It may own handles. -/
def entries (X : Type) : Set (X × Share) := {e | e.2.1 = emp}

end SSA.Pool.PoolTraces.Uniformity
