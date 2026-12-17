module

public import Silmaril.SSA.RoundDisclosure.Defs
public import Silmaril.SSA.RoundDisclosure.Chain.Thms
public import Silmaril.SSA.RoundDisclosure.Gate.Thms
import Silmaril.Proofs.SSA.RoundDisclosure.Square

/-! The boundary of (E2) in Neel Krishnaswami's third reading of uniformity.
See `docs/ssa/guides/ssa-round-disclosure.md`. -/

public section
namespace SSA.Pool.RoundDisclosure
open _root_.SSA Nom Pool RoundNames RoundNames.Receipt PoolTraces.History
open scoped Pointwise ProdAlg

variable {A X Y Z : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y] [Nominal A Z]
  {sc D : Finset A} {Q : Set (Y × Resource A)} {J : Set (X × Resource A)} {K : Set (Z × Resource A)}
  {c : X → Code A (Y ⊕ X)} {b : Z → Code A (Y ⊕ Z)} {τ : X → Z}
  {x : X} {t w : A} {p : Resource A} {o : Option (Std.Fml A)} {T : Tbl A (Heap A) (Std.Fml A)}

/-- The standard round premise gives the target's private support bound,
independently of the table and outside frame. -/
theorem Square.apart (h : Square sc Q J K c b τ)
    (off : w ∉ insert t (sc ∪ supp (τ x) ∪ supp p)) (tok : ∀ R, o = some R → w ∉ supp R) :
    Apart w (Cfg.one T t (b (τ x)) p o) :=
  Proofs.apart h off tok

/-- A public receipt needs an initial payload or strictly earlier outside
deposit. Potential access at any finite cut needs supply by that cut.
Neither conclusion attributes the supply to a selected thread. -/
theorem Square.observations {E : Env A (Heap A) (Std.Fml A) (Y ⊕ Z)} [MulAction (FinPerm A) E.Q]
    {q : E.Q} {es : List (Event E)} {cut : PoolScripts.Whole (sig A) E}
    (h : Square sc Q J K c b τ) (sub : sc ⊆ D)
    (state : Supports (↑D : Set A) (Tree.ret x : Code A X)) (part : (x, p) ∈ Machine.namesPost J D)
    (secret : w ∈ supp x) (off : w ∉ insert t (sc ∪ supp (τ x) ∪ supp p))
    (tok : ∀ R, o = some R → w ∉ supp R)
    (start : Start E D T t p o q) (fit : Fits Std.Fml.sem (Cfg.one T t (mapped c τ x) p o) (E.part q))
    (path : Along (machine A) Std.Fml.sem E es (D, Cfg.one T t (mapped c τ x) p o, q) cut) :
    PriorSource w T es ∧ (Access Std.Fml.sem w cut.2.1.toTbl (E.part cut.2.2) → Supplied w T es) :=
  Proofs.observations h sub state part secret off tok start fit path

end SSA.Pool.RoundDisclosure
