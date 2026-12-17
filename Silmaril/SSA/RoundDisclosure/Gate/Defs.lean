module

public import Silmaril.SSA.RoundDisclosure.Defs
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Defs

/-! A stopped thread behind a held lock on Neel Krishnaswami's standard
SC heap. The example and round are original to Silmaril. -/

@[expose] public section
namespace SSA.Pool.RoundDisclosure.Gate
open _root_.SSA Nom SepAlg Pool RoundNames.Receipt
open scoped Pointwise ProdAlg

/-- No parameter, token or lock formula mentions the cached value. -/
def parameters : Finset Nat := {1, 2, 3}
def reserve : Finset Nat := {0, 1, 2, 3, 4, 5}
def result : Std.Fml Nat := ⟨.ptAny 2, 0⟩
def guard : Std.Fml Nat := ⟨.hdl 1 (.ptAny 2) 0, 1⟩

def payload (v : Val Nat) : Resource Nat := Std.statePart (Heap.single 2 v)
def handle : Resource Nat := hdl (Heap Nat) 1 result
def share (held : Bool) : Resource Nat := cell (Heap Nat) 3 (halfCell held guard)

/-- The holder owns the handle and a held half of the lock. -/
def holder : Resource Nat := (handle.1, handle.2.1, (share true).2.2)

/-- After collecting the stopped payload the outside retains its held half. -/
def collected (v : Val Nat) : Resource Nat := ((payload v).1, (share true).2)

def table (v : Val Nat) : Tbl Nat (Heap Nat) (Std.Fml Nat) :=
  (Tbl.nil.thIns 1 (result, .stopped (payload v))).lkIns 3 (guard, .held)

def opened (v : Val Nat) := (table v).lkIns 3 (guard, .free handle)

/-- Every backedge restores the same holding. -/
def inv (X : Type) : Set (X × Resource Nat) := {p | p.2 = holder}

/-- The unmapped body returns its actual state. The lock protects exactly
the handle, and the round can block when trying to take it back. -/
noncomputable def cycle {X : Type} (x : X) : Code Nat (PUnit ⊕ X) :=
  releaseN 3 (acquireN 3 (Tree.ret (.inr x)))

def erase (_ : Val Nat) : PUnit := .unit

abbrev Reply := PUnit.{1} ⊕ PUnit.{1}
noncomputable def waiting : Code Nat Reply := acquireN 3 (Tree.ret (.inr PUnit.unit))
noncomputable def initial (v : Val Nat) := Cfg.one (table v) 0 (cycle PUnit.unit) holder none
noncomputable def cut (v : Val Nat) := Cfg.one (opened v) 0 waiting (share false) none

noncomputable def release (v : Val Nat) : Turn Nat (sig Nat) (Std.Fml Nat) Reply :=
  ⟨initial v, 0, ∅, ∅, cut v⟩

/-- Two marked outside moves. No result, allocation or earlier deposit. -/
def reader (v : Val Nat) : PoolScripts.Script Nat (Heap Nat) (Std.Fml Nat) Reply where
  frame i := if i = 0 then share false else if i = 1 then holder else collected v
  line i := if i = 0 then ⟨∅, ∅, .node (.acquire 3 handle), some true⟩
    else ⟨∅, ∅, .node (.join 1 (payload v)), some true⟩
  active i := i < 2

abbrev observer (v : Val Nat) := (reader v).test reserve
noncomputable abbrev cursor (v : Val Nat) := (reader v).atPos reserve
noncomputable abbrev letter (v : Val Nat) := (reader v).readEvent reserve (fun π => ∀ a ∈ reserve, π a = a)

end SSA.Pool.RoundDisclosure.Gate
