module

public import Silmaril.SSA.RoundDisclosure.Defs
public import Silmaril.SSA.RoundDisclosure.Chain.Defs
public import Silmaril.SSA.RoundNames.PayloadSwap.Defs

/-! Who last put a transferable payload in Neel Krishnaswami's SC table?
Original Silmaril definitions for *ssa-v2*, notes/concurrent/refinement.md
§4.15, third reading at 6c4d10a5. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Pool.OfferNI
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

/-- Mark a new holding with its writer. A free or stopped entry cannot
be overwritten in one native step. Marks are consulted only on holdings. -/
def writers (pool : Bool) (K : Set (Slot A)) (T : Table A) : Set (Slot A) :=
  {i | (∃ Q r, Holds T i Q r) ∧ i ∈ K ∨ (¬ ∃ Q r, Holds T i Q r) ∧ pool = true}

/-- The pool's actual turn and the origin of the holdings just before it. -/
structure Visit (A : Type) (S : ActSig) (X : Type) where
  turn : Turn A S (Std.Fml A) X
  written : Set (Slot A)

/-- A finite native run. Initially all stored parts are external. A turn
marks fresh holdings as pool-written. A move marks them as external.
Forked descendants stay on the pool side. -/
inductive Trail (M : Machine A S (Heap A)) (E : Env A (Heap A) (Std.Fml A) X) :
    List (Event E) → List (Visit A S X) → PoolScripts.Whole S E → PoolScripts.Whole S E →
    Set (Slot A) → Prop where
  | refl (x) : Trail M E [] [] x x ∅
  | step {es vs x D σ q t B N τ z K} :
      Trail M E es vs x (D, σ, q) K → FitsAt Std.Fml.sem σ (E.part q) z →
      Step M Std.Fml.sem σ (E.part q) t B N τ → Disjoint B (D ∪ supp z.1) →
      Trail M E es (vs ++ [⟨⟨σ, t, B, N, τ⟩, K⟩]) x (D ∪ N ∪ supp z.1, τ, q)
        (writers true K σ.toTbl)
  | move {es vs x y u K} (e : Event E) :
      Trail M E es vs x y K →
      EMove Std.Fml.sem E.part (fun q B N l q' =>
        E.move q B N l e.mark q' ∧ e = ⟨q, B, l, e.mark, q'⟩) y u →
      Trail M E (es ++ [e]) vs x u (writers false K y.2.1.toTbl)

/-- The unique slot consumed by a node that takes a part. -/
def readSlot : Lbl A (Heap A) (Std.Fml A) → Option (Slot A)
  | .acquire a _ | .destroy a _ => some (.lock a)
  | .join a _ => some (.ent a)
  | _ => none

/-- The actor really takes the name in a flexible, externally written
payload. Reacquiring a private deposit never counts. -/
def Visit.input (s : Visit A S X) (w : A) : Prop :=
  ∃ c p l c' U p' i Q r, s.turn.src.pool.val s.turn.actor = some (c, p) ∧
    NodeOf c l s.turn.made s.turn.learnt c' ∧
    TAct Std.Fml.sem s.turn.src.toTbl p l U p' ∧
    s.turn.dst = (s.turn.src.withTbl U).setThr s.turn.actor c' p' ∧
    readSlot l = some i ∧ i ∉ s.written ∧ Holds s.turn.src.toTbl i Q r ∧
    w ∉ supp Q ∧ w ∈ l.given

/-- A result or an outside read of a pool-written payload whose formula
does not already name w. Test at the instant of transfer. -/
def Output (w : A) (K : Set (Slot A)) (T : Table A) (l : MvLbl A (Heap A) (Std.Fml A) X) : Prop :=
  w ∈ l.given ∧ match l with
    | .quiet => False
    | .cont .. => True
    | .node m => ∃ i Q r, readSlot m = some i ∧ i ∈ K ∧ Holds T i Q r ∧ w ∉ supp Q

/-- Everything a fitting observer could take now, without a further
pool step. A chain ending in a private holding can contain w only
if the formula and the observer's current tokens already mention w. -/
structure Protected (w : A) (K : Set (Slot A)) (σ : Cfg A S (Heap A) (Std.Fml A) X)
    (g : Payload A) : Prop where
  move : ∀ {l σ' g'}, Move Std.Fml.sem σ g l σ' g' → Fits Std.Fml.sem σ' g' → ¬ Output w K σ.toTbl l
  chain : ∀ {i r}, RoundDisclosure.Takes Std.Fml.sem σ.toTbl g i r →
    ∃ Q, Holds σ.toTbl i Q r ∧ supp (𝔸 := A) Q ⊆ supp g.2 ∧
      (i ∈ K → w ∈ supp r → w ∈ supp Q)

/-- An outside letter carrying the exact payload for this slot. A
detached stop alone need not store its payload. -/
def Carries (l : MvLbl A (Heap A) (Std.Fml A) X) (i : Slot A) (r : Payload A) : Prop :=
  match l with
  | .node (.stop a p) => i = .ent a ∧ p = r
  | .node (.newlock a _ p) | .node (.release a p) => i = .lock a ∧ p = r
  | _ => False

end SSA.Pool.OfferNI
