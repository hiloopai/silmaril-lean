module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Read

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source

theorem HeadBounds.copyBind : HeadBounds CopyBindHead :=
  ⟨fun step => step, Or.inl⟩

theorem HeadBounds.envelope : HeadBounds HeadEnvelope :=
  ⟨Or.inl, fun step => step⟩

/-- Primitive steps cannot start at a literal value or place. -/
theorem prim_step_result_stuck {head : HeadRelation} (bounds : HeadBounds head)
    {e e' : Expr} {s next : Sparse.State} {spawned : List Expr}
    (step : PrimStep head e s e' next spawned) : e.toResult = none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.prim_step_stuck_result bounds step

/-- The archive's recursive lookup and the sparse copy's heap scan agree. -/
theorem read_mem_locations (heap : Sparse.Heap) (p : Sparse.Place) :
    readMem heap p.location.1 p.location.2 p.size = p.locations.mapM heap :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.read_mem_locations heap p

/-- `read_reorder.v:prim_step_copy_inv`, in both directions, with the heap and
borrow premises combined in `Sparse.State.copy`. The spawn list is arbitrary. -/
theorem prim_step_copy_iff {head : HeadRelation} (bounds : HeadBounds head)
    (p : Sparse.Place) (s next : Sparse.State) (e' : Expr) (spawned : List Expr) :
    PrimStep head (.copy (.place p)) s e' next spawned ↔
      ∃ v, s.copy p = some (v, next) ∧ e' = .val v ∧ spawned = [] :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.prim_step_copy_iff bounds p s next e' spawned

/-- Explicit entries are well formed, and a lazy default cannot be Active. -/
theorem effective_wf {item : Sparse.Item} (valid : item.Valid) (off : Int) :
    (item.effective off).WellFormed :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.effective_wf valid off

/-- The Sparse copy instance of `steps_wf.v:read_step_wf`, including the zero-size
case and permission-changing reads. All fields of the physical `StateWF` survive. -/
theorem copy_preserves_wf {s next : Sparse.State} {p : Sparse.Place} {v : Sparse.Value}
    (wf : StateWF s) (step : s.copy p = some (v, next)) : StateWF next :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.copy_preserves_wf wf step

/-- `read_reorder.v:prim_step_let_inv`, in both directions, for any RHS and spawn list. -/
theorem prim_step_let_iff {head : HeadRelation} (bounds : HeadBounds head)
    (x : Option String) (rhs body e' : Expr) (s next : Sparse.State) (spawned : List Expr) :
    PrimStep head (.letE x rhs body) s e' next spawned ↔
      (∃ r, rhs.toResult = some r ∧ e' = body.bindResult x r ∧ next = s ∧ spawned = []) ∨
      (∃ rhs', rhs.toResult = none ∧ PrimStep head rhs s rhs' next spawned ∧
        e' = .letE x rhs' body) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.prim_step_let_iff bounds x rhs body e' s next spawned

/-- Exact reachability through the four primitive steps. The endpoint expression
contains the original numeric tags in the copied values. -/
theorem adjacentReads_four_steps_iff {head : HeadRelation} (bounds : HeadBounds head)
    (x y : String) (a b : Sparse.Place) (body last : Expr) (s final : Sparse.State)
    (distinct : x ≠ y) :
    Steps head 4 (adjacentReads x y a b body) s last final ↔
      ∃ va mid vb, s.copy a = some (va, mid) ∧ mid.copy b = some (vb, final) ∧
        (body.subst x (.val va)).subst y (.val vb) = last :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.four_steps_iff bounds x y a b body last s final distinct

/-- Witness four for `read_reorder.v:read_reorder` in any primitive semantics
whose head steps satisfy the two source rule bounds. The equality includes
blocked prefixes, which have no endpoint. -/
theorem read_reorder_four_of_head_bounds {head : HeadRelation} (bounds : HeadBounds head)
    (x y : String) (a b : Sparse.Place) (body : Expr) (distinct : x ≠ y) :
    EventuallyEqualAt head (adjacentReads x y a b body) (adjacentReads y x b a body) 4 :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.read_reorder_four bounds x y a b body distinct

/-- The four-step equality holds for the concrete envelope of all source head
patterns. Its instance on the executable copy/bind rules uses `HeadBounds.copyBind`. -/
theorem read_reorder_four (x y : String) (a b : Sparse.Place) (body : Expr) (distinct : x ≠ y) :
    EventuallyEqualAt HeadEnvelope (adjacentReads x y a b body) (adjacentReads y x b a body) 4 :=
  read_reorder_four_of_head_bounds .envelope x y a b body distinct

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source
