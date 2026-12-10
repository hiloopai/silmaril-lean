module

public import Silmaril.Calculi.ForspControlCategory.Thms
public import Silmaril.Calculi.ForspCategory.Category.Thms

/-! # Multi-entry, multi-exit programs and their calling convention -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory

open CategoryTheory ForspControl
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {α Φ W : Type} {m n : Nat}

abbrev Entries (Φ : Type) (m : Nat) := Fin m → Region Φ

/-- Only successful external labels need fit the output interface. -/
def Bounded (input : Env α) (instr : Instr α Φ W) (r : Entries Φ m) (n : Nat) : Prop :=
  ∀ i x s k v t, Eval instr (extend input x) (r i) s k v t → k < n

def wire (m : Nat) : Entries Φ m := fun i => .br i.val (.var 0)

/-- Keep parameter zero, skip the old parameter and lift the outgoing
labels past the CFG's local table. This prevents accidental back edges. -/
def handlers (b : Entries Φ n) : Entries Φ n := fun j =>
  ((b j).renameVars (DeBruijn.lift Nat.succ)).renameLabels (n + ·)

def link (a : Entries Φ m) (b : Entries Φ n) : Entries Φ m :=
  fun i => .cfg (a i) n (handlers b)

abbrev Program (α Φ : Type) := ForspCategory.Program Name.quote (Data α Φ) Prim

theorem scope_balanced (a : Code α Φ) : ForspCategory.Balanced .quote (scope a) :=
  .word (by cases a <;> intro h <;> cases h) (.word (by simp) .nil)

def compileEntry (r : Region Φ) : Program α Φ := ⟨entry r, scope_balanced _⟩

/-- Strip one right injection per skipped port. The selected entry
consumes the unwrapped payload. Invalid port numbers have no contract. -/
def compile : {m : Nat} → Entries Φ m → Program α Φ
  | 0, _ => .skip
  | _ + 1, a =>
      ⟨casesOnSum (entry (a 0)) (compile (fun i => a i.succ)).val, scope_balanced _⟩

abbrev Port (α W : Type) (m : Nat) : RelCat := Fin m × Value α × W
abbrev Arrow (α W : Type) (m n : Nat) := Port α W m ⟶ Port α W n

def sourceRel (input : Env α) (instr : Instr α Φ W) (a : Entries Φ m) (n : Nat) : Arrow α W m n :=
  .ofRel {io | Eval instr (extend input io.1.2.1) (a io.1.1) io.1.2.2 io.2.1.val io.2.2.1 io.2.2.2}

def frame (xs : Code α Φ) (i : Port α W m) : Store α Φ W :=
  ⟨library, box (transfer i.1.val i.2.1) :: xs, i.2.2⟩

/-- Uniform over suffixes. *Every* successful output must be in frame,
including for code written directly in Forsp. -/
def Realizes (rel : Spec α Φ W) (p : Program α Φ) (f : Arrow α W m n) : Prop :=
  ∀ xs i out, ForspCategory.denote rules rel p (frame xs i) (.ok out) ↔
    ∃ j, (i, j) ∈ f.rel ∧ out = frame xs j

/-- Observe the shared Forsp semantic functor at a boxed interface. -/
def targetRel (rel : Spec α Φ W) (p : Program α Φ) (m n : Nat) : Arrow α W m n :=
  .ofRel {io | (.ok (frame [] io.1), .ok (frame [] io.2)) ∈
    ((ForspCategory.semantics rules rel).map p.arrow).rel}

end Silmaril.Calculi.ForspControlCategory
