module

public import Silmaril.SSA.BasePreservation.Expansion.Value.Defs
import Silmaril.Proofs.SSA.BasePreservation.Expansion.Value.Uniform

/-! Adapt the uniform side-condition argument from Silmaril's
`ConcurrentSyntax` to Neel Krishnaswami’s pinned base judgment (S7). -/

public section

namespace SSA.BasePreservation.Expansion.Value

open Nom Ref BaseStructure SSA.Std SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {l : sig.LTy} {X : sig.CTy} {T : Specs (model N)} {E : EffAlg (model N)}

/-- The ambiguity is confined to environments where the test bit is right. -/
theorem functional_iff (v : Tm sig .pure Γ bit) (γ : (model N).env Γ) :
    ((test N v).fam γ).Functional ↔
      (model N).val v γ ≠ (model N).val (.inr .unit : Tm sig .pure Γ bit) γ :=
  Proofs.functional_iff v γ

variable (N)

/-- Contract one value let immediately below another. -/
theorem under_let : Contract (expanded N) (reduced N) :=
  Proofs.under_let N

/-- Testing the constant left bit has a regular total typing with all effect guarantees. -/
theorem reduced_total :
    On (specs N) (HeapTypicality.effects N) Regular
      (.reg .tot (.arr .unit .top .one) (reduced N) .emp Fx.one) :=
  Proofs.reduced_total N

/-- With a variable in place of that constant the global functionality check fails.
No mode, grade, contracts or exit type can type the expansion on inhabited inputs. -/
theorem no_typing (m : Mode) (L : LTyR (model N) [] (.arr .unit)) (P : Assn (model N) [])
    (h : ∃ γ w, w ∈ P.sat γ) (ε : E.E []) :
    ¬ Der T E (.reg m L (expanded N) P ε) :=
  Proofs.no_typing (N := N) m L P h ε

end SSA.BasePreservation.Expansion.Value
