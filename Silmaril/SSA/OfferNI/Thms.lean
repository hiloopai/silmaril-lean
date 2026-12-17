module

public import Silmaril.SSA.OfferNI.Defs
public import Silmaril.SSA.RoundDisclosure.Chain.Thms
import Silmaril.Proofs.SSA.OfferNI.Cut
import Silmaril.Proofs.SSA.OfferNI.Order
import Silmaril.Proofs.SSA.OfferNI.Origin
import Silmaril.Proofs.SSA.OfferNI.Agreement

/-! Disclosure at an arbitrary cut of Neel Krishnaswami's SC pool.
See docs/ssa/guides/ssa-offer-ni.md for the boundary with (E2). -/

public section

namespace SSA.Pool.OfferNI
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {w : A} {K : Set (Slot A)} {T : Table A} {i : Slot A} {R : Std.Fml A} {r : Payload A}
  {es : List (Event E)} {vs : List (Visit A S X)} {x₀ y : PoolScripts.Whole S E}

omit [DecidableEq A] [Infinite A] in
theorem writers_held (b : Bool) (hit : Holds T i R r) : i ∈ writers b K T ↔ i ∈ K :=
  Proofs.written b hit

omit [DecidableEq A] [Infinite A] in
theorem writers_vacant (b : Bool) (off : ¬ ∃ Q r, Holds T i Q r) : i ∈ writers b K T ↔ b = true :=
  Proofs.vacant b off

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Forget only the origin marks. Both event lists remain literal. -/
theorem Trail.logged (path : Trail M E es vs x₀ y K) :
    Logged M Std.Fml.sem E es (vs.map Visit.turn) x₀ y :=
  Proofs.forget path

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Every logged execution admits origin marks. -/
theorem record {ts} (path : Logged M Std.Fml.sem E es ts x₀ y) :
    ∃ vs K, Trail M E es vs x₀ y K ∧ vs.map Visit.turn = ts :=
  Proofs.record path

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- In particular the receiving actor holds the name by Turn.received. -/
theorem Visit.took {s : Visit A S X} (h : s.input w) : s.turn.took Std.Fml.sem w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, atT, node, act, eq, _, _, _, _, has⟩ := h
  exact ⟨_, _, _, _, _, _, atT, node, act, eq, has⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Recover the exact holding's provenance at a cut. Reuse of a key
after an acquire or join starts a new holding. -/
theorem Trail.origin (path : Trail M E es vs x₀ y K) (hit : Holds y.2.1.toTbl i R r) :
    (i ∈ K → ∃ s ∈ vs, (¬ ∃ P p, Holds s.turn.src.toTbl i P p) ∧ Holds s.turn.dst.toTbl i R r) ∧
    (i ∉ K → Holds x₀.2.1.toTbl i R r ∨ ∃ e ∈ es, Carries e.label i r) :=
  Proofs.origin path hit

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- At a cut just after a release, stop, or return, an input witness
lies strictly before that turn. -/
theorem before_send {last : Visit A S X} (input : ∃ s ∈ vs ++ [last], s.input w)
    (send : last.turn.learnt ⊆ last.turn.made) : ∃ s ∈ vs, s.input w :=
  Proofs.before_send input send

variable {D d : Finset A} {t : A} {p : Payload A} {o : Option (Std.Fml A)}
  {Sp : Finset A → Set (Payload A)} {c b : Tree (thrSigF A (Std.Fml A) S).R X}

/-- Uniform coverage and run validity suffice. The source may already
have w in its code. The table and the outside history are unrestricted. -/
theorem leR_protected [MulAction (FinPerm A) E.Q] {q : E.Q} {y : PoolScripts.Whole S E}
    (pers : ∀ a, M.PersAct a) (invent : M.NoInvent) (ord : LeR M Std.Fml.sem Sp d c b p)
    (more : d ⊆ D) (mem : w ∈ D) (start : Start E D T t p o q)
    (fit : Fits Std.Fml.sem (Cfg.one T t c p o) (E.part q)) (stop : StopOk Std.Fml.sem Sp o)
    (apart : Apart w (Cfg.one T t b p o)) (path : Trail M E es vs (D, Cfg.one T t c p o, q) y K) :
    (∃ s ∈ vs, s.input w) ∨ Protected w K y.2.1 (E.part y.2.2) :=
  Proofs.order pers invent ord more mem start fit stop apart path

open RoundDisclosure

variable {Y Z : Type} [Nominal A Y] [Nominal A Z] {sc : Finset A}
  {Q : Set (Y × Resource A)} {J : Set (X × Resource A)} {J' : Set (Z × Resource A)}
  {body : X → Code A (Y ⊕ X)} {target : Z → Code A (Y ⊕ Z)} {τ : X → Z} {x : X}

/-- Apply the actual round premise. This holds at each finite cut,
also after results and in the presence of live children. -/
theorem round_protected {H : Env A (Heap A) (Std.Fml A) (Y ⊕ Z)} [MulAction (FinPerm A) H.Q]
    {q : H.Q} {word : List (Event H)} {visits : List (Visit A (sig A) (Y ⊕ Z))} {y : PoolScripts.Whole (sig A) H}
    (h : Square sc Q J J' body target τ) (sub : sc ⊆ D)
    (state : Supports (↑D : Set A) (Tree.ret x : Code A X)) (part : (x, p) ∈ Machine.namesPost J D)
    (mem : w ∈ D) (off : w ∉ insert t (sc ∪ supp (τ x) ∪ supp p)) (tok : ∀ R, o = some R → w ∉ supp R)
    (start : Start H D T t p o q) (fit : Fits Std.Fml.sem (Cfg.one T t (mapped body τ x) p o) (H.part q))
    (path : Trail (machine A) H word visits (D, Cfg.one T t (mapped body τ x) p o, q) y K) :
    (∃ s ∈ visits, s.input w) ∨ Protected w K y.2.1 (H.part y.2.2) :=
  Proofs.round h sub state part mem off tok start fit path

variable {g g' : Payload A} {σ σ' : Cfg A S (Heap A) (Std.Fml A) X}
  {G U : Finset A} {π ρ : FinPerm A}

/-- Agree on nonsecrets, actual inputs and current token support.
Then both renamings give the same accessible pool-written part. -/
theorem payload_agree (names : Supports (↑G : Set A) σ)
    (casesAt : ∀ w ∈ U, (∃ s ∈ vs, s.input w) ∨ Protected w K σ g)
    (agree : ∀ w ∈ G, (w ∉ U ∨ (∃ s ∈ vs, s.input w) ∨ w ∈ supp g.2) → π w = ρ w)
    (read : RoundDisclosure.Takes Std.Fml.sem σ.toTbl g i r) (own : i ∈ K) :
    π • r = ρ • r :=
  Proofs.payload_agree names casesAt agree read own

/-- For an entire result label the token-support exception is unnecessary. -/
theorem result_agree (names : Supports (↑G : Set A) σ)
    (casesAt : ∀ w ∈ U, (∃ s ∈ vs, s.input w) ∨ Protected w K σ g)
    (agree : ∀ w ∈ G, (w ∉ U ∨ ∃ s ∈ vs, s.input w) → π w = ρ w)
    (read : Move Std.Fml.sem σ g (.cont t x r o) σ' g') (fit : Fits Std.Fml.sem σ' g') :
    π • MvLbl.cont t x r o = ρ • MvLbl.cont t x r o :=
  Proofs.result_agree names casesAt agree read fit

end SSA.Pool.OfferNI
