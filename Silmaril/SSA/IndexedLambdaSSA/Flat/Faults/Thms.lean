module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Terminal
public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Thms

/-!
# Padded flat λSSA runs and packed dispatcher paths

New Silmaril proofs for **Neel Krishnaswami**'s *λ_SSA, ordinary SSA,
and the label calculus* and the λSSA semantics of **Jad Ghalayini and
Neel Krishnaswami**. See `docs/projects/compilers/indexed-lambda-ssa-flat-faults.md`.
-/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Entry.Table

open Silmaril.Isotope Flat.Infinite Flat.Faults
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction.Typed.Ordered

universe u v w x
variable {κ : Type (u + 1)} {P : FlatInstitution.Signature.{u,v} κ} {n e : Nat}
  {β : BoundCtx (Ty κ) n} {D : Fin e → Ty κ} {p : Profile} (a : Table p P β D)
  {α : Type w} {σ : Type x} {instr : P.Instr → Value α → σ → Value α → σ → Prop}
  {faults : P.Instr → Value α → σ → σ → Prop} {env : Env α} {s t : σ} {f : P.Instr} {v : Value α}

theorem fault_iff :
    LambdaSSA.Semantics.Region.Fault instr faults env a.expand.code.erase s t ↔
      Fails instr faults env a.code s t :=
  a.padding.fault_iff

theorem requests_iff :
    Requests instr env a.expand.code.erase s f v t ↔ Invokes instr env a.code s f v t :=
  a.padding.requests_iff

theorem packed_path_unique (trace : Nat → Point α σ) :
    IsPath (Packed.transfer instr env a.expand.typed s) trace ↔
      ∃! path, IsPath (Transfer instr env a.code s) path ∧ Packed.encode ∘ path = trace :=
  a.padding.packed_path_unique a.expand.typed trace

end Silmaril.SSA.IndexedLambdaSSA.Flat.Entry.Table
