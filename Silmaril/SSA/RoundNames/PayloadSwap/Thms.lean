module

public import Silmaril.SSA.RoundNames.PayloadSwap.Defs
public import Silmaril.SSA.KrishnaswamiTokNamed.Thms
public import Silmaril.SSA.RoundNames.Guard.Thms
public import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.Support
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.Table
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.Routes
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.History
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.Publication

/-! Finite payload substitutions on Neel Krishnaswami's standard SC heap.
These original results apply (F) and (V) from his `ssa-v2` to the (NI)
question in §4.15. See `docs/ssa/guides/ssa-payload-swap.md`. -/

public section
namespace SSA.Pool.RoundNames.PayloadSwap
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {w v : A} {Q : Std.Fml A} {p r : Payload A}

/-! ## Single holdings and finite products -/

/-- Satisfaction of a standard body determines every owned heap address. -/
theorem domain_eq (φ : Std.Body A) (h : p ∈ φ.sem) (k : r ∈ φ.sem) :
    p.1.dom = r.1.dom :=
  Proofs.domain_eq φ h k

/-- Formula support is computable directly from the standard body syntax. -/
theorem formula_names (Q : Std.Fml A) : supp Q = Q.body.names :=
  Proofs.formula_names Q

/-- Each such address occurs in the support of the formula. -/
theorem domain_support (h : r ∈ Q.sem) : r.1.dom ⊆ supp Q :=
  Proofs.domain_support h

/-- Every name in the formula is forced in every satisfying part. -/
theorem formula_support (sat : r ∈ Q.sem) : supp (𝔸 := A) Q ⊆ supp r :=
  Proofs.formula_support sat

/-- The formula and the stored pointer values account for all names of a satisfying part. -/
theorem payload_support (sat : r ∈ Q.sem) : supp r = supp Q ∪ r.1.rng :=
  Proofs.payload_support sat

/-- An extra name occurs exactly when some heap cell stores it as a value. -/
theorem value_iff (sat : r ∈ Q.sem) (off : w ∉ supp Q) :
    w ∈ supp r ↔ ∃ a, r.1.val a = some (.name w) :=
  Proofs.value_iff sat off

/-- Fixing formula support suffices for satisfaction, unchanged tokens and addresses,
and heap compatibility with the same frame. Uses (F) and (V). -/
theorem permute (sat : r ∈ Q.sem) (π : FinPerm A) (fix : ∀ a ∈ supp Q, π a = a) :
    SameLayout r (π • r) ∧ π • r ∈ Q.sem ∧
      ∀ h z : Heap A, Join h r.1 z → ∃ z', Join h (π • r.1) z' :=
  Proofs.permute sat π fix

/-- A conditional swap preserves satisfaction and layout and removes the secret. -/
theorem replace_spec (sat : r ∈ Q.sem) (ok : Admissible w v Q r) :
    SameLayout r (replace w v r) ∧ replace w v r ∈ Q.sem ∧ w ∉ supp (replace w v r) :=
  Proofs.replace_spec sat ok

/-- Exact cell contents after removal, including absent cells and all unchanged values. -/
theorem replace_val (sat : r ∈ Q.sem) (ok : Admissible w v Q r) (a : A) :
    (replace w v r).1.val a = (r.1.val a).map (fun x => if x = .name w then .name v else x) :=
  Proofs.replace_val sat ok a

/-- At most the stand-in can be added to support. -/
theorem replace_bound (w v : A) (r : Payload A) :
    supp (𝔸 := A) (replace w v r) ⊆ insert v (supp r) :=
  Proofs.replace_bound w v r

/-- An alternative satisfying part of the same layout exists exactly when the formula omits w. -/
theorem removable_iff (sat : r ∈ Q.sem) :
    (∃ p : Payload A, SameLayout r p ∧ p ∈ Q.sem ∧ w ∉ supp p) ↔ w ∉ supp Q :=
  Proofs.removable_iff sat

variable {ι : Type*} {s : Finset ι} {parts : ι → Payload A} {z : Payload A}

/-- One common stand-in suffices even when asked to avoid an arbitrary additional finite set. -/
theorem fresh_family {qs : ι → Std.Fml A} (off : ∀ i ∈ s, w ∉ supp (qs i)) (avoid : Finset A) :
    ∃ v ∉ avoid, ∀ i ∈ s, Admissible w v (qs i) (parts i) :=
  Proofs.fresh_family off avoid

variable [DecidableEq ι]

/-- The entire edited product omits w, preserves layout, and still joins every old frame.
Frames need not omit w or the stand-in. -/
theorem family {qs : ι → Std.Fml A} (j : BigJoin parts s z)
    (sat : ∀ i ∈ s, parts i ∈ (qs i).sem) (ok : ∀ i ∈ s, Admissible w v (qs i) (parts i)) :
    ∃ z', BigJoin (fun i => replace w v (parts i)) s z' ∧ SameLayout z z' ∧ w ∉ supp z' ∧
      ∀ f u, Join z f u → ∃ u', Join z' f u' ∧ SameLayout u u' :=
  Proofs.family j sat ok

/-! ## Simultaneous edits of free and stopped slots -/

variable {K : Finset (Slot A)} {T U : Table A} {i : Slot A} {D : Finset A}

/-- Membership counts occurrences in transferable payloads. -/
theorem mem_sources : i ∈ sources w T ↔ ∃ Q r, Holds T i Q r ∧ w ∈ supp r :=
  Proofs.mem_sources

/-- Relate the finite set to the conservative supply predicate. -/
theorem stored_iff : Stored w T ↔ (sources w T).Nonempty :=
  Proofs.stored_iff

/-- A transferable payload of a good table satisfies its invariant or stop formula. -/
theorem holds_good (good : T.Good Std.Fml.sem) (held : Holds T i Q r) : r ∈ Q.sem :=
  Proofs.holds_good good held

/-- Exact correspondence of transferable entries at the same key and formula. -/
theorem holds_table :
    Holds (table w v K T) i Q p ↔ ∃ r, Holds T i Q r ∧ atSlot w v K i r = p :=
  Proofs.holds_table

/-- The simultaneous edit meets the receipt API’s patch obligations.
Use `Receipt.Patch.fits` for compatibility with a pool and frame. -/
theorem patch (good : T.Good Std.Fml.sem) (ok : Eligible w v K T) :
    Receipt.Patch Std.Fml.sem w K T (table w v K T) :=
  Proofs.patch good ok

/-- No selected source remains and no unselected source changes. -/
theorem sources_table (good : T.Good Std.Fml.sem) (ok : Eligible w v K T) :
    sources w (table w v K T) = sources w T \ K :=
  Proofs.sources_table good ok

/-- Clearance of the specific edited table is equivalent to selecting every source. -/
theorem clear_iff (good : T.Good Std.Fml.sem) (ok : Eligible w v K T) :
    ¬ Stored w (table w v K T) ↔ sources w T ⊆ K :=
  Proofs.clear_iff good ok

/-- A stand-in outside a finite table support is eligible at any set of keys. -/
theorem eligible_fresh (flex : Flexible w T) (old : Supports (↑D : Set A) T) (fresh : v ∉ D) :
    Eligible w v K T :=
  Proofs.eligible_fresh flex old fresh

/-- A reservation supporting the original table and containing v supports the edited table. -/
theorem supported (old : Supports (↑D : Set A) T) (added : v ∈ D) :
    Supports (↑D : Set A) (table w v K T) :=
  Proofs.supported old added

/-- Necessary and sufficient for *some* admissible patch clearing the table.
The witness may require a larger reservation. -/
theorem clearable_iff (good : T.Good Std.Fml.sem) (old : Supports (↑D : Set A) T) :
    (∃ U, Receipt.Patch Std.Fml.sem w K T U ∧ ¬ Stored w U) ↔ sources w T ⊆ K ∧ Flexible w T :=
  Proofs.clearable_iff good old

/-! ## Reversible routes and live lock edits -/

variable {X : Type} {S : ActSig} {σ : Cfg A S (Heap A) (Std.Fml A) X} {g g' : Payload A}

section Routes
variable {K : Set (Slot A)} {a : A}

/-- Unchanged token layouts preserve all edges of the free-lock guard graph. -/
theorem guards_eq (edit : Receipt.Patch Std.Fml.sem w K T U) : Guards U = Guards T :=
  Proofs.guards_eq edit

/-- A patch preserves and reflects access to a share along a route from the acting frame. -/
theorem path_iff (edit : Receipt.Patch Std.Fml.sem w K σ.toTbl U)
    (fit : Fits Std.Fml.sem σ g) (frame : SameLayout g p) :
    LockPath Std.Fml.sem a U p ↔ LockPath Std.Fml.sem a σ.toTbl g :=
  Proofs.path_iff edit fit frame

variable [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] {s : Finset A}

/-- Realize the simultaneous edit of finitely many free locks by unmarked editor moves.
Check all routes at the original table. Each edit restores the same acting part. -/
theorem repair_locks (fit : Fits Std.Fml.sem σ g)
    (ks : Supports (↑D : Set A) σ) (kg : supp g ⊆ D) (added : v ∈ D)
    (ok : Eligible w v (s.image Slot.lock) σ.toTbl)
    (paths : ∀ a ∈ s, LockPath Std.Fml.sem a σ.toTbl g ∧ ∃ Q r, σ.lk.val a = some (Q, .free r)) :
    let done := σ.withTbl (table w v (s.image Slot.lock) σ.toTbl)
    Edits Std.Fml.sem {v} D σ g done g ∧ Known (editor {v} (Std.Fml A) X) D done g ∧
      Fits Std.Fml.sem done g :=
  Proofs.repair_locks fit ks kg added ok paths

end Routes

open Receipt PoolTraces.History

/-- An exempt publication remains observable even through guards in the edited set. -/
theorem access {keys : Set (Slot A)} (fit : Fits Std.Fml.sem σ g)
    (edit : Patch Std.Fml.sem w keys σ.toTbl U) (same : SameLayout g g')
    (hold : Holds σ.toTbl i Q r) (off : i ∉ keys) (read : Readable σ.toTbl g i) (mem : w ∈ supp r) :
    Access Std.Fml.sem w U g' :=
  Proofs.access fit edit same hold off read mem

/-! ## Lifetime of a holding and finite scheduler reservations -/

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S (Heap A)}
  {E H : Env A (Heap A) (Std.Fml A) X} {x y z : PoolScripts.Whole S E}
  {es fs : List (Event E)} {ts us : List (Turn A S (Std.Fml A) X)}

/-- A secret-bearing entry stays literally unchanged if neither side receives w.
This allows outside deposits and arbitrary selected forks. -/
theorem persists [Nominal A X] (path : Logged M Std.Fml.sem E es ts x y)
    (outside : ∀ e ∈ es, w ∉ e.label.given) (none : ∀ t ∈ ts, ¬ t.took Std.Fml.sem w)
    (hold : Holds x.2.1.toTbl i Q r) (mem : w ∈ supp r) : Holds y.2.1.toTbl i Q r :=
  Proofs.persists path outside none hold mem

/-- Under the same hypotheses the set of transferable sources can only grow. -/
theorem sources_mono [Nominal A X] (path : Logged M Std.Fml.sem E es ts x y)
    (outside : ∀ e ∈ es, w ∉ e.label.given) (none : ∀ t ∈ ts, ¬ t.took Std.Fml.sem w) :
    sources w x.2.1.toTbl ⊆ sources w y.2.1.toTbl :=
  Proofs.sources_mono path outside none

/-- Enlarge the scheduler reservation in the literal log. Neither side may mint v. -/
theorem reserve (path : Logged M Std.Fml.sem E es ts x y)
    (outer : ∀ e ∈ es, v ∉ e.made) (inner : ∀ t ∈ ts, v ∉ t.made) :
    Logged M Std.Fml.sem E es ts (insert v x.1, x.2) (insert v y.1, y.2) :=
  Proofs.reserve path outer inner

/-- For this finite prefix there is always a fresh stand-in preserving the displayed schedule. -/
theorem fresh_reserve (path : Logged M Std.Fml.sem E es ts x y) (avoid : Finset A) :
    ∃ v ∉ avoid, v ∉ x.1 ∧ Logged M Std.Fml.sem E es ts (insert v x.1, x.2) (insert v y.1, y.2) :=
  Proofs.fresh_reserve path avoid

variable [Nominal A X]

/-- Changing or removing a previously secret-bearing entry forces receipt on the
selected side unless an outside move was given w. No order or validity premise. -/
theorem changed_took (path : Logged M Std.Fml.sem E es ts x y)
    (outside : ∀ e ∈ es, w ∉ e.label.given) (hold : Holds x.2.1.toTbl i Q r)
    (mem : w ∈ supp r) (changed : ¬ Holds y.2.1.toTbl i Q r) :
    ∃ t ∈ ts, t.took Std.Fml.sem w :=
  Proofs.changed_took path outside hold mem changed

variable [MulAction (FinPerm A) E.Q] {d : Finset A} {q : E.Q} {tid : A}
  {c c' : Tree (thrSigF A (Std.Fml A) S).R X} {o : Option (Std.Fml A)} {Sp : Finset A → Set (Payload A)}

/-- Obtain both the original schedule at the larger reservation and a fitting,
cleared second start. This alone does not replay the log at that second start. -/
theorem alternative (start : Start E D T tid p o q) (fit : Fits Std.Fml.sem (Cfg.one T tid c p o) (E.part q))
    (path : Logged M Std.Fml.sem E es ts (D, Cfg.one T tid c p o, q) y)
    (all : sources w T ⊆ K) (flex : Flexible w T) (avoid : Finset A) :
    ∃ v ∉ avoid, v ∉ D ∧
      let U := table w v K T
      Logged M Std.Fml.sem E es ts (insert v D, Cfg.one T tid c p o, q) (insert v y.1, y.2) ∧
      Start E (insert v D) U tid p o q ∧ Fits Std.Fml.sem (Cfg.one U tid c p o) (E.part q) ∧
      Patch Std.Fml.sem w K T U ∧ ¬ Stored w U :=
  Proofs.alternative start fit path all flex avoid

/-! ## Source receipts from observable publications -/

variable [∀ k, Nominal A (S.Arg k)] [MulAction (FinPerm A) H.Q] {f : E.Q → H.Q}

/-- A supplied second start and local observer substitutions suffice, including for
publications reached through guards. The final slot must be outside the edit set. -/
theorem alternate_took {keys : Set (Slot A)} (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
    (ord : LeR M Std.Fml.sem Sp d c c' p) (more : d ⊆ D) (mem : w ∈ D)
    (start : Start E D T tid p o q) (fit : Fits Std.Fml.sem (Cfg.one T tid c p o) (E.part q))
    (stop : StopOk Std.Fml.sem Sp o) (apart : Apart w (Cfg.one T tid c' p o))
    (path : Logged M Std.Fml.sem E es ts (D, Cfg.one T tid c p o, q) y)
    (hold : Holds y.2.1.toTbl i Q r) (off : i ∉ keys) (read : Readable y.2.1.toTbl (E.part y.2.2) i)
    (hit : w ∈ supp r) (edit : Patch Std.Fml.sem w keys T U) (clear : ¬ Stored w U)
    (second : Start H D U tid p o (f q)) (frame : SameLayout (E.part q) (H.part (f q)))
    (outside : ∀ e ∈ es, Outside Std.Fml.sem w keys S H f e) :
    ∃ t ∈ ts, t.took Std.Fml.sem w :=
  Proofs.alternate_took pers invent ord more mem start fit stop apart path hold off read hit
    edit clear second frame outside

/-- Construct the second start automatically for a finite prefix with no outside
transfer of w. At some earlier cursor the exact final holding must be absent.
Keys may be reused. For a gap at the start take `first := .refl _`. -/
theorem publication_took (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
    (ord : LeR M Std.Fml.sem Sp d c c' p) (more : d ⊆ D) (mem : w ∈ D)
    (start : Start E D T tid p o q) (fit : Fits Std.Fml.sem (Cfg.one T tid c p o) (E.part q))
    (stop : StopOk Std.Fml.sem Sp o) (apart : Apart w (Cfg.one T tid c' p o)) (flex : Flexible w T)
    (first : Logged M Std.Fml.sem E es ts (D, Cfg.one T tid c p o, q) y)
    (last : Logged M Std.Fml.sem E fs us y z)
    (outside : ∀ e ∈ es ++ fs, w ∉ e.label.given ∧ w ∉ deposited e.label)
    (gap : ¬ Holds y.2.1.toTbl i Q r) (hold : Holds z.2.1.toTbl i Q r)
    (read : Readable z.2.1.toTbl (E.part z.2.2) i) (hit : w ∈ supp r) :
    ∃ t ∈ ts ++ us, t.took Std.Fml.sem w :=
  Proofs.publication_took pers invent ord more mem start fit stop apart flex first last outside gap hold read hit

end SSA.Pool.RoundNames.PayloadSwap
