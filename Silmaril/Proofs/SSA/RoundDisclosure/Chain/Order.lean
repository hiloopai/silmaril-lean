module

public import Silmaril.SSA.RoundDisclosure.Chain.Defs
import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundDisclosure.Chain.Tokens
import Silmaril.Proofs.SSA.RoundDisclosure.Chain.Transport

namespace SSA.Pool.RoundDisclosure.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt
open scoped Pointwise ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {sem : F → Set (Part A (Heap A) F)} {T U : Tbl A (Heap A) F}
  {r g g' : Part A (Heap A) F} {w : A} {keys : Set (Slot A)} {i : Slot A}

variable {X : Type} {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S (Heap A)} {E H : Env A (Heap A) F X} [MulAction (FinPerm A) E.Q] [MulAction (FinPerm A) H.Q]
  {f : E.Q → H.Q} {q : E.Q} {y : PoolScripts.Whole S E}
  {es : List (PoolTraces.History.Event E)} {ts : List (Turn A S F X)}
  {D d : Finset A} {tid : A} {p : Part A (Heap A) F} {o : Option F}
  {c b : Tree (thrSigF A F S).R X} {Sp : Finset A → Set (Part A (Heap A) F)}

public theorem receipt_or_edit (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
    (ord : LeR M sem Sp d c b p) (more : d ⊆ D) (mem : w ∈ D)
    (start : Start E D T tid p o q) (fit : Fits sem (Cfg.one T tid c p o) (E.part q))
    (stop : StopOk sem Sp o) (apart : Apart w (Cfg.one T tid b p o))
    (path : Logged M sem E es ts (D, Cfg.one T tid c p o, q) y)
    (edit : Patch sem w keys T U) (clear : ¬ Stored w U)
    (second : Start H D U tid p o (f q)) (frame : SameLayout (E.part q) (H.part (f q)))
    (outside : ∀ e ∈ es, Outside sem w keys S H f e) :
    (∃ t ∈ ts, t.took sem w) ∨
      ∀ i r, Takes sem y.2.1.toTbl (E.part y.2.2) i r → w ∈ supp r →
        i ∈ keys ∧ ∃ s, SameLayout r s ∧ w ∉ supp s := by
  by_cases someReceipt : ∃ t ∈ ts, t.took sem w
  · exact .inl someReceipt
  right
  have tree := ord.valid.sup.mono (Finset.coe_subset.mpr more)
  have safe := ord.valid.runs E D q tid T o more start stop fit
  obtain ⟨V, word, run, rel, shape, _, clean⟩ :=
    path.replay pers edit frame (start.known tree) (second.known tree) fit
      (fun v hv => (safe _ _ _ hv).nofault) outside (fun t ht h => someReceipt ⟨t, ht, h⟩)
  obtain ⟨_, full⟩ := fit
  obtain ⟨_, init, _⟩ := Patch.fits (σ := Cfg.one T tid c p o) edit frame full
  have inaccessible : ¬ Access sem w V (H.part (f y.2.2)) := by
    intro hit
    rcases leR_access Heap.w1 pers invent ord more second stop ⟨_, init⟩ apart mem run hit with
      old | ⟨e, used, sent⟩
    · exact clear old
    · exact clean e used sent
  intro site part read hw
  obtain ⟨s, take, same, exempt⟩ := transport read rel shape
  have off : w ∉ supp s := fun h => inaccessible (access_iff.mpr ⟨_, _, take, h⟩)
  refine ⟨?_, s, same, off⟩
  by_contra outsideKeys
  exact off ((exempt outsideKeys).symm ▸ hw)

end SSA.Pool.RoundDisclosure.Proofs
