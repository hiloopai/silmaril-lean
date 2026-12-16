module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Outcomes
public import Silmaril.SSA.IndexedLambdaSSA.Flat.Entry.Thms

/-! # Infinite paths of the table used by the ordered entry institution -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Entry.Table

open Silmaril.Isotope Flat.Infinite
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction.Typed.Ordered

universe u v w x
variable {κ : Type (u + 1)} {P : FlatInstitution.Signature.{u,v} κ} {n e : Nat}
  {β : BoundCtx (Ty κ) n} {D : Fin e → Ty κ} {p : Profile}
  {α : Type w} {σ : Type x} {instr : P.Instr → Value α → σ → Value α → σ → Prop}
  {prim : P.Instr → Value α → σ → Prop} {env : Env α} {s : σ}

/-- Covers the three cases in the actual typed translation, including no labels. -/
def padding : {e : Nat} → {D : Fin e → Ty κ} → (a : Table p P β D) → Padding a.code a.expand.code
  | 0, _, ⟨0, _, g, _⟩ => Padding.pad g
  | 0, _, ⟨_ + 1, _, g, _⟩ => Padding.expand g 0
  | _ + 1, _, a => Padding.expand a.code 0

theorem path_iff (a : Table p P β D) (path : Nat → Point α σ) :
    IsPath (NativeTransfer instr env a.expand.code s) path ↔
      IsPath (Transfer instr env a.code s) path :=
  a.padding.path_iff path

theorem internal_iff (a : Table p P β D) :
    LambdaSSA.Semantics.Diverges instr (.region env a.expand.code.erase s) ↔
      RunsForever instr env a.code s :=
  a.padding.internal_iff

theorem external_iff (a : Table p P β D) :
    LambdaSSA.Semantics.External.Diverges instr prim (.region env a.expand.code.erase s) ↔
      RunsForever instr env a.code s ∨ ReachesPrimitive instr prim env a.code s :=
  a.padding.external_iff

end Silmaril.SSA.IndexedLambdaSSA.Flat.Entry.Table
