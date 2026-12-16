module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Signatures
public import Silmaril.SSA.IndexedLambdaSSA.Flat.Substitution.Thms
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Table

/-!
# Indexed and mixed native flat λSSA

New Silmaril constructions following **Jad Ghalayini and Neel Krishnaswami**,
*The Denotational Semantics of SSA*, and **Neel Krishnaswami**,
*λ_SSA, ordinary SSA, and the label calculus*.

See `docs/ssa/guides/indexed-lambda-ssa-flat.md` for the precise
relation to the native ordered entry institution and the role of the quotient.
-/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Entry

open Silmaril.Isotope
open LambdaSSA.Semantics.Interaction.Typed.Ordered

universe u v w x

/-- Independent finite paths describe exactly the exits of the expanded
table before packing, even when both label families are empty. -/
theorem Table.eval_iff {κ : Type (u + 1)} {P : FlatInstitution.Signature.{u,v} κ} {n e : Nat}
    {β : BoundCtx (Ty κ) n} {D : Fin e → Ty κ} {p : Profile} (a : Table p P β D)
    {α : Type w} {σ : Type x} {instr : P.Instr → Value α → σ → Value α → σ → Prop}
    {env : LambdaSSA.Semantics.Env α} {s t : σ} {out : Nat} {z : Value α} :
    LambdaSSA.Semantics.Region.Eval instr env a.expand.code.erase s out z t ↔
      ∃ i, out = i.val ∧ FiniteCFG.Eval instr env a.code s i z t :=
  Proofs.SSA.IndexedLambdaSSA.Flat.table_eval a

end Silmaril.SSA.IndexedLambdaSSA.Flat.Entry
