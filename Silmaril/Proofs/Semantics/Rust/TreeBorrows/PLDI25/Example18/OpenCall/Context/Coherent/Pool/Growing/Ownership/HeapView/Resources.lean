module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel overwrite)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic (Plan WithPlans)
open Example18.Entry.Interleaved.FinitePools
open Iris Iris.Algebra Iris.Std Iris.Std.PartialMap Iris.BI ProofMode

private theorem projects_write {m : Map} {s : Sparse.State}
    {block : Block} {tag : Sparse.NumericTag} {old value : Sparse.Scalar}
    (projects : Projects m s) (lookup : get? m (tag, block) = some (byte old)) :
    Projects (writeByte m block tag value) (overwrite s (block, 0) value) := by
  have original {k : Key} {bytes : Contents}
      (found : get? (writeByte m block tag value) k = some bytes) :
      ∃ content, get? m k = some content := by
    by_cases same : (tag, block) = k
    · subst k
      exact ⟨_, lookup⟩
    · exact ⟨bytes, (get?_insert_ne same).symm.trans found⟩
  constructor
  · intro seen b bytes off v found atOffset
    by_cases same : (tag, block) = (seen, b)
    · cases same
      have eqBytes := Option.some.inj ((get?_insert_eq rfl).symm.trans found)
      subst bytes
      by_cases zero : (0 : Int) = off
      · subst off
        have eqValue := Option.some.inj ((get?_insert_eq rfl).symm.trans atOffset)
        simp [overwrite, eqValue]
      · rw [byte, get?_insert_ne zero, get?_empty] at atOffset
        contradiction
    · have before : get? m (seen, b) = some bytes := (get?_insert_ne same).symm.trans found
      have apart : b ≠ block := by
        intro eq
        subst b
        exact same (congrArg (·, block) (projects.unique lookup before))
      simpa [overwrite, apart] using projects.scalar before atOffset
  · intro first second b xs ys x y
    obtain ⟨_, beforeX⟩ := original x
    obtain ⟨_, beforeY⟩ := original y
    exact projects.unique beforeX beforeY

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [Resource GF]

local bi (IProp GF)

variable {γ : GName} {m : Map} {view : HeapletView} {assigned : Assignment}
variable {s : Sparse.State} {i : Nat} {block : Block} {tag : Sparse.NumericTag}
variable {old value : Sparse.Scalar}

theorem write (frame : IProp GF) :
    let back := overwrite s (block, 0) value;
    ⊢ Interpreted γ m s ∗ OwnByte γ view assigned i block tag old s ∗ frame ==∗
      Interpreted γ (writeByte m block tag value) back ∗
      OwnByte γ view assigned i block tag value back ∗ frame := by
  intro back
  unfold Interpreted OwnByte writeByte
  iintro ⟨⟨%projects, auth⟩, ⟨%owned, frag⟩, frame⟩
  icombine auth frag gives %lookup
  imod ghost_map_update (byte value) $$ auth frag with ⟨auth, frag⟩
  imodintro
  have next := projects_write (value := value) projects lookup
  have updated := written_byte owned value
  iframe auth frag frame %updated
  ipureintro
  exact next

theorem fragment_valid {key : Key} {bytes : Contents} {dq : DFrac} :
    ⊢ ghost_map_elem γ dq key bytes ∗ Interpreted γ m s -∗
      ⌜get? m key = some bytes ∧ ∀ off v, get? bytes off = some v →
        s.heap (key.2, off) = some v⌝ ∗ ghost_map_elem γ dq key bytes ∗ Interpreted γ m s := by
  unfold Interpreted
  iintro ⟨frag, ⟨%projects, auth⟩⟩
  icombine auth frag gives %lookup
  have valid : get? m key = some bytes ∧ ∀ off v, get? bytes off = some v →
      s.heap (key.2, off) = some v := by
    obtain ⟨tag, block⟩ := key
    exact ⟨lookup, fun _ _ found => projects.scalar lookup found⟩
  iframe frag auth %projects %valid

theorem excludes_duplicate {j : Nat} {bytes : Contents} {dq : DFrac} :
    ⊢ OwnByte γ view assigned j block tag old s -∗ ghost_map_elem γ dq (tag, block) bytes -∗ ⌜False⌝ := by
  unfold OwnByte
  iintro ⟨_, first⟩ second
  ihave %apart := ghost_map_elem_ne γ (tag, block) (tag, block) dq (byte old) bytes $$ first second
  ipureintro
  exact apart rfl

theorem reassign {parent fresh j : Nat} {transfer : Block → Bool} :
    ⊢ OwnByte γ view assigned j block tag old s -∗
      OwnByte γ view (split assigned parent fresh transfer)
        (if j = parent ∧ transfer block = true then fresh else j) block tag old s := by
  unfold OwnByte
  iintro ⟨%owned, frag⟩
  have next : LocalByte view (split assigned parent fresh transfer)
      (if j = parent ∧ transfer block = true then fresh else j) block tag old s := by
    by_cases atParent : j = parent
    · subst j
      simpa using (split_byte (fresh := fresh) (child := transfer) owned)
    · simpa [atParent] using (split_sibling (fresh := fresh) (child := transfer) atParent owned)
  iframe frag %next

theorem frame_sibling {j : Nat} {s' : Sparse.State}
    (apart : j ≠ i) (unchanged : SiblingFrame assigned i s s') :
    ⊢ OwnByte γ view assigned j block tag old s -∗ OwnByte γ view assigned j block tag old s' := by
  unfold OwnByte
  iintro ⟨%held, frag⟩
  obtain ⟨tree, heap⟩ := unchanged j block apart held.owned
  have next : LocalByte view assigned j block tag old s' :=
    { held with byte := (heap 0).trans held.byte, root := tree.trans held.root }
  iframe frag %next

section Physical

variable {rel : ScalarRel} {owners : CallMap} {plans : List Plan}
variable {t src t' : Example18.Pool} {target source : Program}

theorem store_step {tail : Plan} {spawned : List Source.Expr}
    (held : WithPlans rel view owners assigned plans t src)
    (found : plans[i]? = some (.store block tag value tail))
    (actual : Fork.Step target t i spawned t') (frame : IProp GF) :
    let back := src.replace i (tail.thread false) (overwrite src.state (block, 0) value);
    ⊢ Interpreted γ m src.state ∗ OwnByte γ view assigned i block tag old src.state ∗ frame ==∗
      ⌜spawned = [] ∧ Concurrent.PoolSteps (Entry.Scheduled.Step source) src [i, i] back ∧
        WithPlans rel view owners assigned (plans.set i tail) t' back ∧
        SiblingFrame assigned i src.state back.state⌝ ∗
      Interpreted γ (writeByte m block tag value) back.state ∗
      OwnByte γ view assigned i block tag value back.state ∗ frame := by
  intro back
  obtain ⟨spawns, replay, next, _, siblings⟩ := Dynamic.store_step (source := source) held found actual
  dsimp only [back, Concurrent.Pool.replace]
  iintro ⟨auth, frag, frame⟩
  imod write (value := value) frame $$ [$auth $frag $frame] with ⟨auth, frag, frame⟩
  imodintro
  have physical : spawned = [] ∧ Concurrent.PoolSteps (Entry.Scheduled.Step source) src [i, i] back ∧
      WithPlans rel view owners assigned (plans.set i tail) t' back ∧
      SiblingFrame assigned i src.state back.state := ⟨spawns, replay, next, siblings⟩
  iframe auth frag frame
  ipureintro
  exact physical

theorem fork_step {j : Nat} {parent child : Plan} {spawned : List Source.Expr}
    (held : WithPlans rel view owners assigned plans t src)
    (found : plans[i]? = some (.fork parent child))
    (actual : Fork.Step target t i spawned t') (frame : IProp GF) :
    let fresh := t.threads.length
    let tail := Plan.discard (.val [.poison]) parent
    let back := Fork.replaceAndAppend src i (tail.thread false) src.state [child.code false]
    let next := split assigned i fresh child.transfer;
    ⊢ Interpreted γ m src.state ∗ OwnByte γ view assigned j block tag old src.state ∗ frame -∗
      ⌜spawned = [child.code true] ∧ Fork.Step source src i [child.code false] back ∧
        WithPlans rel view owners next (plans.set i tail ++ [child]) t' back ∧
        back.threads[fresh]? = some (child.thread false)⌝ ∗
      Interpreted γ m back.state ∗
      OwnByte γ view next (if j = i ∧ child.transfer block = true then fresh else j)
        block tag old back.state ∗ frame := by
  intro fresh tail back next
  dsimp only [back, Fork.replaceAndAppend, Concurrent.Pool.replace, next]
  obtain ⟨spawns, birth, related⟩ := Dynamic.fork_step (source := source) held found actual
  have size : fresh = plans.length := by simp [fresh, held.targetCode]
  have atChild : back.threads[fresh]? = some (child.thread false) := by
    rw [related.sourceCode, List.getElem?_map, size]
    simp
  have physical : spawned = [child.code true] ∧ Fork.Step source src i [child.code false] back ∧
      WithPlans rel view owners next (plans.set i tail ++ [child]) t' back ∧
      back.threads[fresh]? = some (child.thread false) := ⟨spawns, birth, related, atChild⟩
  iintro ⟨auth, frag, frame⟩
  ihave moved := reassign (parent := i) (fresh := fresh) (transfer := child.transfer) $$ frag
  iframe auth moved frame
  ipureintro
  exact physical

end Physical

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView
