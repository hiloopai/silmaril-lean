module

public import Silmaril.SSA.LocalPoolUniformity.Machine.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Thms

/-! New local counterexample for the pool order of **Neel Krishnaswami**,
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `docs/projects/ssa-local-pool-uniformity.md`. -/

@[expose] public section

namespace SSA.LocalPoolUniformity

open Nom SepAlg Pool.PoolTraces.Uniformity
open scoped ProdAlg

abbrev Formula := Unit ⊕ ℤ
abbrev done : Formula := .inl ()
abbrev Share := Part ℤ World Formula
scoped instance tokens : SepAlg (Tok ℤ Formula) := (inferInstance : NomSepAlg ℤ (Tok ℤ Formula)).toSepAlg
scoped instance shareAlg : SepAlg Share := (inferInstance : NomSepAlg ℤ Share).toSepAlg

/-- The child receives only the exclusive cell. Its postcondition is empty. -/
def sem : Formula → Set Share
  | .inr k => {p | ∃ v, p = (ticket k v none, emp)}
  | .inl _ => ∅

abbrev Code (X : Type) := Tree (thrSigF ℤ Formula sig).R X

/-- A node with no possible result. A blocked child is not at bottom. -/
noncomputable def waiting {X} : Code X :=
  Tree.node ⟨.inl (.inl Op.wait), ()⟩ fun e : PEmpty => e.elim

noncomputable def park {X} (k : ℤ) (next : Code X) : Code X :=
  Tree.node ⟨.inr .fork, (Sum.inr k, done)⟩ (Sum.elim (fun _ => next) (fun _ => waiting))

noncomputable def issue {X} (a : Arg) (next : ℤ → Code X) : Code X :=
  Tree.node ⟨.inl (.inl Op.issue), a⟩ fun k => park k (next k)

/-- The fresh cell key is the only feedback value. -/
noncomputable def linked (l : ℤ) : Code (Unit ⊕ ℤ) :=
  issue (.inr l) fun k => Tree.ret (.inr k)

/-- With no key the allocator must issue a ranked cell. -/
noncomputable def ranked (_ : Unit) : Code (Unit ⊕ Unit) :=
  issue (.inl ()) fun _ => Tree.ret (.inr ())

def forget (_ : ℤ) : Unit := ()

noncomputable def projected (l : ℤ) : Code (Unit ⊕ Unit) :=
  Tree.bind (linked l) (Tree.rmap forget)

/-- The parent owns exactly the counter in the base world, with arbitrary thread tokens. -/
def entries (X : Type) : Set (X × Share) := {x | ∃ i, x.2.1 = clock i}

/-- Every quiet move increases the checkpoint by one and is marked. -/
def observer : Pool.Env ℤ World Formula Unit where
  Q := ℕ
  part j := (checkAt j, emp)
  move j B N l b j' := B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ b = true ∧ j' = j + 1

scoped instance : Nominal ℤ observer.Q := Nominal.discrete _ _

abbrev initial : Share := (clock 0, emp)

abbrev start (c : Code Unit) := Pool.Cfg.one Pool.Tbl.nil (0 : ℤ) c initial none

end SSA.LocalPoolUniformity
