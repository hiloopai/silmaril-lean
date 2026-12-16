module

public import Silmaril.SSA.Krishnaswami.Model.Node.Thms
public import Silmaril.SSA.Krishnaswami.Model.RARefine.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNomIter.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNomSmul.Thms

/-!
# Moving frames for Neel Krishnaswami's release/acquire machine

New extensions of *ssa-v2*, §§9.5–9.6. See [README.md](README.md).
-/

@[expose] public section

namespace Silmaril.SSA.RAMovingFrame

open _root_.SSA RA Nom

/-- A per-location embedding of the implementation timeline into the specification.
At marked locations a matching view can be earlier than the embedded time. -/
structure Clock (A : Type) where
  time : A → ℕ → ℕ
  strict : ∀ x, StrictMono (time x)
  zero : ∀ x, time x 0 = 0
  loose : A → Prop

variable {A V : Type}

/-- Identity timelines. Mark all keys to compare stores up to forward movement of views. -/
def unshifted (loose : A → Prop) : Clock A where
  time _ t := t
  strict _ := strictMono_id
  zero _ := rfl
  loose := loose

/-- Carry a timestamp through two successive embeddings. -/
def compose (C D : Clock A) : Clock A where
  time x t := D.time x (C.time x t)
  strict x := (D.strict x).comp (C.strict x)
  zero x := by rw [C.zero, D.zero]
  loose x := C.loose x ∨ D.loose x

/-- The specification never starts ahead of the embedded implementation. -/
def Behind (C : Clock A) (U U' : View A) : Prop :=
  ∀ x, U'.ts x ≤ C.time x (U.ts x) ∧ (¬ C.loose x → U'.ts x = C.time x (U.ts x))

variable [DecidableEq A] [Infinite A] [Nominal A V]

/-- The specification retains every message, can have extra messages in gaps,
and preserves all vacant slots of the implementation at their embedded times. -/
structure History (C : Clock A) (x : A) (H K : Hist A V) : Prop where
  hit : ∀ {t v U}, H.msg t = some (v, U) →
    ∃ U', K.msg (C.time x t) = some (v, U') ∧ Behind C U U'
  vacant : ∀ {t}, H.msg t = none → K.msg (C.time x t) = none
  /-- A successful CAS writes at a free successor. Only occupied successors may stretch. -/
  succ : ∀ t, H.msg (t + 1) = none → C.time x (t + 1) = C.time x t + 1
  /-- Extra messages introduce no fresh names or unmatched remote dependencies. -/
  cover : ∀ {s v U'}, K.msg s = some (v, U') →
    ∃ t b U, H.msg t = some (b, U) ∧ supp (𝔸 := A) v ⊆ insert x (supp b) ∧ Behind C U U'

/-- Clocks can stretch only at owned histories. -/
inductive Cells (C : Clock A) (x : A) : Option (Cell A V) → Option (Cell A V) → Prop
  | absent (plain : ∀ t, C.time x t = t) : Cells C x none none
  | view {U U'} (plain : ∀ t, C.time x t = t) (behind : Behind C U U') :
      Cells C x (some (.view U)) (some (.view U'))
  | hist {H K} (histories : History C x H K) : Cells C x (some (.hist H)) (some (.hist K))

/-- Relate two actual stores, pointwise on the same cell keys. -/
def Tracks (C : Clock A) (w u : Store A V) : Prop :=
  ∀ x, Cells C x (w.val x) (u.val x)

/-- Agreement of the frame with the clock. All its views (also those in
messages) use unchanged timestamps. Its histories are outside the loose set. -/
def Visible (C : Clock A) (g : Store A V) : Prop :=
  (∀ a c U, g.val a = some c → c.HasView U → ∀ x, C.time x (U.ts x) = U.ts x) ∧
  ∀ x H, g.val x = some (.hist H) → ¬ C.loose x

/-- Insert one slot immediately after n at x. Other timelines are unchanged. -/
def gap (x : A) (n : ℕ) : Clock A where
  time y t := if y = x ∧ n < t then t + 1 else t
  strict := by
    intro y a b lt
    dsimp only; split <;> split <;> simp_all <;> omega
  zero := by simp
  loose y := y = x

/-- The writing thread has seen the last message of this one location. -/
def AtLast (w : Store A V) (τ x : A) : Prop :=
  ∃ U H, w.val τ = some (.view U) ∧ w.val x = some (.hist H) ∧ H.Last (U.ts x)

variable {X : Type}

/-- Write to x and continue. The reply is Unit. -/
noncomputable def storeThen (τ x : A) (v : V) (c : Tree (raSig A V).R X) : Tree (raSig A V).R X :=
  Tree.node (⟨.write, (τ, x, v)⟩ : (raSig A V).Act) (fun _ => c)

/-- A gap is invisible to frames that can only refer to the initial log of x. -/
def SeesOld (x : A) (w g : Store A V) : Prop :=
  g.val x = none ∧ ∀ a c U H, g.val a = some c → c.HasView U →
    w.val x = some (.hist H) → H.msg (U.ts x) ≠ none

/-- Compare individual runs before taking the quotient by private names.
Even a faulting specification must match exits and may-divergence. -/
structure Replay [Nominal A X] (c : Tree (raSig A V).R X) (h : WStore A V)
    (d : Tree (raSig A V).R X) (k : WStore A V) : Prop where
  faults : (raW A V).Faults c h → (raW A V).Faults d k
  exits : ∀ {B z l}, (raW A V).Exits c h B z l →
    ∃ C m, (raW A V).Exits d k B z m ∧ Tracks C l.val m.val
  diverges : (raW A V).Diverges c h → (raW A V).Diverges d k

end Silmaril.SSA.RAMovingFrame
