module

public import Silmaril.SSA.RoundDisclosure.Chain.Defs
public import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundDisclosure.Chain.Tokens
import Silmaril.Proofs.SSA.RoundDisclosure.Chain.Transport
import Silmaril.Proofs.SSA.RoundDisclosure.Chain.Order

/-! Outside acquire/join chains on Neel Krishnaswami's SC heap. -/

public section
namespace SSA.Pool.RoundDisclosure
open _root_.SSA Nom Pool RoundNames RoundNames.Receipt
open scoped Pointwise ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {sem : F → Set (Part A (Heap A) F)} {T U : Tbl A (Heap A) F}
  {r g g' : Part A (Heap A) F} {w : A} {keys : Set (Slot A)} {i : Slot A}

/-- Hiding the terminal slot and part gives the existing accessibility test. -/
theorem access_iff : Access sem w T g ↔ ∃ i r, Takes sem T g i r ∧ w ∈ supp r :=
  Proofs.access_iff

/-- Under Krishnaswami's token law, an arbitrary chain introduces no name
in its terminal tokens that wasn't in the observer's tokens to begin with.
This includes formula support but places no bound on cached heap values. -/
theorem Takes.tokens (read : Takes sem T g i r) (named : TokNamed sem) (good : T.Good sem) :
    supp (𝔸 := A) r.2 ⊆ supp g.2 :=
  Proofs.tokens read named good

/-- The same terminal slot is reachable after a layout-preserving patch.
Only the terminal slot needs exemption to recover the exact payload. -/
theorem Takes.transport (h : Takes sem T g i r) (edit : Patch sem w keys T U) (frame : SameLayout g g') :
    ∃ s, Takes sem U g' i s ∧ SameLayout r s ∧ (i ∉ keys → s = r) :=
  Proofs.transport h edit frame

variable {X : Type} {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S (Heap A)} {E H : Env A (Heap A) F X} [MulAction (FinPerm A) E.Q] [MulAction (FinPerm A) H.Q]
  {f : E.Q → H.Q} {q : E.Q} {y : PoolScripts.Whole S E}
  {es : List (PoolTraces.History.Event E)} {ts : List (Turn A S F X)}
  {D d : Finset A} {tid : A} {p : Part A (Heap A) F} {o : Option F}
  {c b : Tree (thrSigF A F S).R X} {Sp : Finset A → Set (Part A (Heap A) F)}

/-- Apply the order at a second supported start with earlier supplies of
the name removed. Either the given source schedule contains a receipt, or
*every* accessible occurrence is in an editable terminal slot and can be
removed without changing its addresses or tokens. -/
theorem receipt_or_edit (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
    (ord : LeR M sem Sp d c b p) (more : d ⊆ D) (mem : w ∈ D)
    (start : Start E D T tid p o q) (fit : Fits sem (Cfg.one T tid c p o) (E.part q))
    (stop : StopOk sem Sp o) (apart : Apart w (Cfg.one T tid b p o))
    (path : Logged M sem E es ts (D, Cfg.one T tid c p o, q) y)
    (edit : Patch sem w keys T U) (clear : ¬ Stored w U)
    (second : Start H D U tid p o (f q)) (frame : SameLayout (E.part q) (H.part (f q)))
    (outside : ∀ e ∈ es, Outside sem w keys S H f e) :
    (∃ t ∈ ts, t.took sem w) ∨
      ∀ i r, Takes sem y.2.1.toTbl (E.part y.2.2) i r → w ∈ supp r →
        i ∈ keys ∧ ∃ s, SameLayout r s ∧ w ∉ supp s :=
  Proofs.receipt_or_edit pers invent ord more mem start fit stop apart path edit clear second frame outside

end SSA.Pool.RoundDisclosure
