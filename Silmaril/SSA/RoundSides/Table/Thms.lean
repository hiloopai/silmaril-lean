module

public import Silmaril.SSA.RoundSides.Table.Defs
import Silmaril.Proofs.SSA.RoundSides.Table

/-! Table actions in Neel Krishnaswami's SC model. Independent separation proof. -/

public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {D₀ : Finset A} {m : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {T U : Tbl A W F} {p q r : Part A W F} {a : A} {Q : F} {l : Lbl A W F}

/-- Key restrictions apply to a join exactly when they apply to both summands. -/
theorem holds_join (h : Join p q r) :
    m.holds sym i r ↔ m.holds sym i p ∧ m.holds sym i q :=
  Proofs.holds_join h

/-- Store a satisfying stopped part under the id and transfer conditions. -/
theorem stop_table (named : NamedKeys sem) (sep : m.Separate D₀) (h : Table sem D₀ m sym T)
    (e : T.th.val a = some (Q, .running)) (sat : p ∈ sem Q) (hp : m.holds sym i p)
    (ok : m.canStop sym i (.stop a p)) : Table sem D₀ m sym (T.thIns a (Q, .stopped p)) :=
  Proofs.stop_table named sep h e sat hp ok

/-- Preserve the table and acting part through any of the eight native actions. -/
theorem action (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (sep : m.Separate D₀) (h : Table sem D₀ m sym T)
    (act : TAct sem T p l U q) (src : m.holds sym i p)
    (alloc : m.assigned i l) (stop : m.canStop sym i l) :
    Table sem D₀ m sym U ∧ m.holds sym i q :=
  Proofs.action named fixed sep h act src alloc stop

end SSA.Pool.RoundSides
