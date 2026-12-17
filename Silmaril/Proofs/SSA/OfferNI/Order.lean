module

public import Silmaril.SSA.OfferNI.Defs
import Silmaril.Proofs.SSA.OfferNI.Cut
import Silmaril.SSA.RoundDisclosure.Thms

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {w : A} {K : Set (Slot A)} {es : List (Event E)} {vs : List (Visit A S X)}
  {D d : Finset A} {t : A} {T : Table A} {p : Payload A} {o : Option (Std.Fml A)}
  {Sp : Finset A → Set (Payload A)} {c b : Tree (thrSigF A (Std.Fml A) S).R X}

public theorem order [MulAction (FinPerm A) E.Q] {q : E.Q} {y : PoolScripts.Whole S E}
    (pers : ∀ a, M.PersAct a) (invent : M.NoInvent) (ord : LeR M Std.Fml.sem Sp d c b p)
    (more : d ⊆ D) (mem : w ∈ D) (start : Start E D T t p o q)
    (fit : Fits Std.Fml.sem (Cfg.one T t c p o) (E.part q)) (stop : StopOk Std.Fml.sem Sp o)
    (apart : Apart w (Cfg.one T t b p o)) (path : Trail M E es vs (D, Cfg.one T t c p o, q) y K) :
    (∃ s ∈ vs, s.input w) ∨ Protected w K y.2.1 (E.part y.2.2) := by
  by_cases input : ∃ s ∈ vs, s.input w
  · exact .inl input
  push Not at input
  exact .inr (protected_cut (front pers invent ord more mem start fit stop apart path input))

open RoundDisclosure

variable {Y Z : Type} [Nominal A Y] [Nominal A Z] {sc : Finset A}
  {Q : Set (Y × Resource A)} {J : Set (X × Resource A)} {J' : Set (Z × Resource A)}
  {body : X → Code A (Y ⊕ X)} {target : Z → Code A (Y ⊕ Z)} {τ : X → Z} {x : X}

public theorem round {H : Env A (Heap A) (Std.Fml A) (Y ⊕ Z)} [MulAction (FinPerm A) H.Q]
    {q : H.Q} {word : List (Event H)} {visits : List (Visit A (sig A) (Y ⊕ Z))} {y : PoolScripts.Whole (sig A) H}
    (h : Square sc Q J J' body target τ) (sub : sc ⊆ D)
    (state : Supports (↑D : Set A) (Tree.ret x : Code A X)) (part : (x, p) ∈ Machine.namesPost J D)
    (mem : w ∈ D) (off : w ∉ insert t (sc ∪ supp (τ x) ∪ supp p)) (tok : ∀ R, o = some R → w ∉ supp R)
    (start : Start H D T t p o q) (fit : Fits Std.Fml.sem (Cfg.one T t (mapped body τ x) p o) (H.part q))
    (path : Trail (machine A) H word visits (D, Cfg.one T t (mapped body τ x) p o, q) y K) :
    (∃ s ∈ visits, s.input w) ∨ Protected w K y.2.1 (H.part y.2.2) := by
  have pers := Designated.Ref.Model.mt_persAct (I := Designated.SC.Std.model A) Std.localActD16 Heap.w1
  have hi := Designated.Ref.Model.mt_noInvent (I := Designated.SC.Std.model A) Std.noInventD16 Heap.w1
  have stop : StopOk Std.Fml.sem (fun _ => ∅) o := by cases o <;> simp [StopOk]
  exact order pers hi (h.round D x p sub state part).2.2.1 (Finset.Subset.refl _) mem
    start fit stop (h.apart off tok) path

end SSA.Pool.OfferNI.Proofs
