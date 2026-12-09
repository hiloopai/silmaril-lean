module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Norm.Defs

/-! # Reifying a finite paired machine as a table over related label pairs

**Finite paired machines** (`PMachine le D P`). There are finitely many states
`Fin m`. Each state is a node (`PNode`):
- an exit `exit k v`, with exit index `k` and typed payload `v : D k`;
- a request `req φ a s`. It asks the related label pair `φ : LePair le` at a
  typed operand `a`, and moves to the successor `s y` at each typed reply `y`.
The initial state depends on the typed entry argument (`init`).

**Realization** (`Realizes M rd τ`). A family of trees `τ` realizes the
machine at the reading `rd` (`LePair.lo` or `LePair.hi`) when:
- each exit node's tree returns its packed payload;
- each request node's tree requests `rd φ` at the operand, and continues at
  every typed reply `y` exactly as the tree of the state `s y`.

**The reified table** (`reify`). It uses the shared formal `p` for every
block and the labels `lab : Slot m → K`:
- `dispatch(p)`: an exhaustive pure case tree on the entry argument `p`.
  It jumps to `prep (init p)`.
- `prep i(p)`: call-free code that builds the node's typed constant, the
  operand or the exit payload, with injections bound to the per-type names
  `tname T`. Then it jumps to `req i` with the operand, or to the exit
  label with the payload.
- `req i(p)`: `p := φ(p)`, the one request, then an exhaustive pure case
  tree on the reply that jumps to `prep (s y)`.

Constants and case trees are over finite sums of units (`IsSum`).
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom)
open LambdaSSA.Semantics.Interaction (Event)
open LambdaSSA.Region (packedExitValue)
open Silmaril.Elgot.ITree (Tree vis)
open Silmaril.Isotope.Semantics (encodeValue)

/-- Finite sums of units. -/
inductive IsSum {α : Type} : Ty α → Prop
  | unit : IsSum .unit
  | coprod {A B : Ty α} : IsSum A → IsSum B → IsSum (.coprod A B)

/-- The slots of a reified table with `m` states. -/
inductive Slot (m : Nat) : Type
  | dispatch
  | prep (i : Fin m)
  | req (i : Fin m)
  deriving DecidableEq

/-- An injective numbering of slots. -/
def Slot.code {m : Nat} : Slot m → Nat
  | .dispatch => 0
  | .prep i => 2 * i.val + 1
  | .req i => 2 * i.val + 2

/-- Every slot, in table order. -/
def Slot.all (m : Nat) : List (Slot m) :=
  .dispatch :: ((List.finRange m).map .prep ++ (List.finRange m).map .req)

section Syntax

universe w

variable {α F : Type} {V K : Type w} {G : Type}

/-- **The value of a typed constant**: the name its outermost injection is
bound to, or `()`. -/
def constVal (tname : Ty α → V) : (T : Ty α) → CVal α F T → Val V
  | .coprod A B, _ => .var (tname (.coprod A B))
  | _, _ => .unit

/-- **A typed constant**, as let-bound injections, innermost first. The
injection of type `T` is bound to `tname T`. -/
def constLets (tname : Ty α → V) : (T : Ty α) → CVal α F T → List (V × Op V G)
  | .coprod A B, .inl v => constLets tname A v ++ [(tname (.coprod A B), .inl (constVal tname A v))]
  | .coprod A B, .inr v => constLets tname B v ++ [(tname (.coprod A B), .inr (constVal tname B v))]
  | _, _ => []

/-- Prefix a body with let-bound operations. -/
def prefixLets (ls : List (V × Op V G)) (β : CFG.Body V K G) : CFG.Body V K G :=
  ls.foldr (fun l β => .let1 l.1 l.2 β) β

/-- **An exhaustive case tree** on `z : T`, rebinding `z` to each payload. -/
def caseTerm (z : V) (dflt : CFG.Term V K G) : (T : Ty α) → (CVal α F T → CFG.Term V K G) → CFG.Term V K G
  | .unit, leaf => leaf PUnit.unit
  | .coprod A B, leaf =>
      .case (.val (.var z)) z (caseTerm z dflt A fun v => leaf (.inl v)) z (caseTerm z dflt B fun v => leaf (.inr v))
  | _, _ => dflt

end Syntax

section Machine

variable {α F : Type} [HasTy F (Ty α)]

/-- A node of a finite paired machine with `m` states. -/
inductive PNode (le : F → F → Bool) (m : Nat) {n : Nat} (D : Fin n → Ty α) : Type
  | exit (k : Fin n) (v : CVal α F (D k))
  | req (φ : LePair le) (a : CVal α F (instrSrc (τ := Ty α) φ.lo))
      (s : CVal α F (instrTrg (τ := Ty α) φ.lo) → Fin m)

/-- **A finite paired machine**, with the initial state chosen by the typed
entry argument. -/
structure PMachine (le : F → F → Bool) {n : Nat} (D : Fin n → Ty α) (P : Ty α) where
  m : Nat
  node : Fin m → PNode le m D
  init : CVal α F P → Fin m

variable {le : F → F → Bool} {m n : Nat} {D : Fin n → Ty α}

/-- A tree realizes a node at the reading `rd`, with successors realized by
`τ`. -/
def PNode.Realizes (rd : LePair le → F) (τ : Fin m → RTree α F) (t : RTree α F) : PNode le m D → Prop
  | .exit k v => t = pure (packedExitValue k.val (encodeValue _ (D k) v))
  | .req φ a s => ∃ k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F,
      t = vis (Event.call (rd φ) (encodeValue _ _ a)) k ∧ ∀ y, k (encodeValue _ _ y) = τ (s y)

/-- **Realization of a machine** at the reading `rd`. -/
def Realizes {P : Ty α} (M : PMachine le D P) (rd : LePair le → F) (τ : Fin M.m → RTree α F) : Prop :=
  ∀ i, (M.node i).Realizes rd τ (τ i)

universe w

variable {V K : Type w}

/-- The call-free row of state `i`: the operand or exit payload. -/
def prepBlock (p : V) (lab : Slot m → K) (tname : Ty α → V) (exits : List K) {D : Fin exits.length → Ty α}
    (i : Fin m) : PNode le m D → CFG.Block V K (LePair le)
  | .exit k v => ⟨p, prefixLets (constLets tname (D k) v) (.term (.br (exits.get k) (constVal tname (D k) v)))⟩
  | .req φ a _ =>
      ⟨p, prefixLets (constLets tname (instrSrc (τ := Ty α) φ.lo) a)
        (.term (.br (lab (.req i)) (constVal tname (instrSrc (τ := Ty α) φ.lo) a)))⟩

/-- The request row of state `i`: one request, then a case tree on the
reply. -/
def reqBlock (p : V) (lab : Slot m → K) (i : Fin m) : PNode le m D → CFG.Block V K (LePair le)
  | .exit _ _ => ⟨p, .term (.br (lab (.prep i)) .unit)⟩
  | .req φ _ s =>
      ⟨p, .let1 p (.app φ (.var p)) (.term (caseTerm p (.br (lab .dispatch) (.var p)) (instrTrg (τ := Ty α) φ.lo)
        fun y => .br (lab (.prep (s y))) .unit))⟩

/-- The block of a slot. -/
def slotBlock {P : Ty α} (p : V) (exits : List K) {D : Fin exits.length → Ty α} (M : PMachine le D P)
    (lab : Slot M.m → K) (tname : Ty α → V) : Slot M.m → CFG.Block V K (LePair le)
  | .dispatch => ⟨p, .term (caseTerm p (.br (lab .dispatch) (.var p)) P fun v => .br (lab (.prep (M.init v))) .unit)⟩
  | .prep i => prepBlock p lab tname exits i (M.node i)
  | .req i => reqBlock p lab i (M.node i)

/-- **The reified table over related label pairs.** -/
def reify {P : Ty α} (p : V) (exits : List K) {D : Fin exits.length → Ty α} (M : PMachine le D P)
    (lab : Slot M.m → K) (tname : Ty α → V) : CFG V K (LePair le) :=
  ⟨.term (.br (lab .dispatch) (.var p)), (Slot.all M.m).map fun s => (lab s, slotBlock p exits M lab tname s)⟩

variable (F) in
/-- **The fragment of the projection theorem**: a fully visible signature,
injective slot labels disjoint from the duplicate-free exits, and finite sums
of units for the entry argument, the exit payloads, the operands and the
replies. -/
structure ReifyHyps {ε : Type} [HasEff F ε] (pe : ε) {K : Type w} (exits : List K) (D : Fin exits.length → Ty α)
    (P : Ty α) {m : Nat} (lab : Slot m → K) : Prop where
  hvis : ∀ f : F, ¬ IsPure pe f
  hlab : Function.Injective lab
  hex : ∀ s k, lab s ≠ exits.get k
  hnd : exits.Nodup
  hP : IsSum P
  hD : ∀ k, IsSum (D k)
  hsrc : ∀ f : F, IsSum (instrSrc (τ := Ty α) f)
  htrg : ∀ f : F, IsSum (instrTrg (τ := Ty α) f)

end Machine

section Checked

variable {α F : Type} [HasTy F (Ty α)] [DecidableEq α] {V K : Type 1} [DecidableEq V] [DecidableEq K]

open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LambdaSSA.Acyclic.FlatLetCase (isUC)

/-- The actual lowered tree whose typed weak observations are `choiceObs`. -/
noncomputable def choiceTree {ε : Type} [HasEff F ε] (pe : ε) (ch : Choice α F) (G : CFG V K F) (exits : List K)
    (store : V → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F))) : RTree α F :=
  ((choiceRun pe ch G exits store >>= fun out => pure (packedExitValue out.1 out.2)) :
    Tree (Event F (RAtom α F)) (_root_.Silmaril.Isotope.Value (RAtom α F)))

/-- The choice that answers nothing. Over a fully visible signature it is
never consulted. -/
def noChoice : Choice α F := fun _ _ => none

/-- The canonical store of entry argument `v`: every name holds `v`. -/
def entryStore {P : Ty α} (v : CVal α F P) : V → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F)) :=
  fun _ => (encodeValue _ P v).map ULift.up

/-- **The decidable checks on one table**, in the register-free fragment of
the equality converse: a ranked silent-exit source shape, argument types
that are finite sums, the entry argument type, typing, and acceptance by the
compiler. -/
def TableChecked (p : V) (exits : List K) (D : Fin exits.length → Ty α) (P : Ty α) (ptys : K → Ty α)
    (G : CFG V K F) : Prop :=
  ∃ (rk : K → Nat) (E : K → Bool) (S : SilentExitSource V K F G ([] : List (V × Ty α)) p rk E)
    (ann : V → Option (Ty α)), (∀ item ∈ G.blocks, isUC (ptys item.1) = true) ∧ ptys S.entryLabel = P ∧
    argsTypedD G exits [] ptys D ann = true ∧
    (compile G exits (fun i : Fin ((entryIns p P ([] : List (V × Ty α))).map Prod.fst).length =>
      ((entryIns p P ([] : List (V × Ty α))).map Prod.fst)[i])).isSome = true

/-- **The reifier's checks for a machine**: some slot labels and binder names
in the projection fragment for which both readings pass `TableChecked`. -/
def ReifyChecked {ε : Type} [HasEff F ε] {le : F → F → Bool} (pe : ε) (p : V) (exits : List K)
    {D : Fin exits.length → Ty α} {P : Ty α} (ptys : K → Ty α) (M : PMachine le D P) : Prop :=
  ∃ (lab : Slot M.m → K) (tname : Ty α → V), ReifyHyps F pe exits D P lab ∧
    TableChecked p exits D P ptys ((reify p exits M lab tname).mapOp LePair.lo) ∧
    TableChecked p exits D P ptys ((reify p exits M lab tname).mapOp LePair.hi)

end Checked

end Silmaril.Isotope.Bridge.NamedFlat
