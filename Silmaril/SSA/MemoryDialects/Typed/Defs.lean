module

public import Silmaril.SSA.MemoryDialects.Ladder.Thms
public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms

/-!
# Scheduling Neel Krishnaswami's standard SSA regions on whole cells

This is a new client of the pinned port of *SSA v2*. See
[the notice](../../../../NOTICES/KrishnaswamiSSA/README.md) and
[the guide](../../../../docs/ssa/guides/ssa-typed-memory.md).
-/

@[expose] public section

namespace Silmaril.SSA.MemoryDialects.Typed

open _root_.SSA _root_.SSA.Nom
open scoped Pointwise SSA.ProdAlg

noncomputable section

abbrev I := SSA.Std.model Nat
abbrev T := SSA.Std.thr Nat
abbrev State (X : Type) [Nominal Nat X] := St Nat I.sig X
abbrev Code (X : Type) := SSA.Tree (thrSig Nat I.sig).R X
abbrev Value := Val Nat
abbrev Store := SSA.Heap Nat

/-- A fresh main thread holds its heap and the top-level obligation. -/
def mainPart (h : Store) : LPart Nat Store T.Fml := ((h, (FMap.empty, FMap.empty, FMap.empty)), Obs.obs ⊤ ∅)

/-- A mapped cell contains a value or a tombstone. An unmapped cell is fresh. -/
abbrev Slot := Option Value

/-- Thread zero is the main thread. Source name zero can still denote a child. -/
def number : Thr Nat → Nat
  | .inr _ => 0
  | .inl a => a + 1

/-- Hide reserved atomic cells and collapse a tombstone to an absent source cell. -/
def decode (aux : Nat → Bool) (s : World Slot) (a : Nat) : Option Value :=
  if aux a then none else (s.heap a).join

def start (h : Store) : World Slot := World.initial fun a => (h.val a).map some

/-- Private source names generated at issue. Children use one-based dialect IDs. -/
def made : Event Slot → Finset Nat
  | .cell _ a (.alloc _) | .sync _ (.newLock a) => {a}
  | .sync _ (.fork a) => {a - 1}
  | _ => ∅

def privateNames : List (Event Slot) → Finset Nat
  | [] => ∅
  | e :: es => made e ∪ privateNames es

/-- A successful ordinary load never returns a tombstone. -/
def Genuine : Event Slot → Prop
  | .cell _ _ (.read r) => r ≠ none
  | _ => True

/-- The base and completion policy vary independently. -/
inductive Base where
  | sc | tso | ra

def Base.obs (s : World Slot) : Base → Observations Slot (World Slot)
  | .sc => scObs s
  | .tso => tsoObs s
  | .ra => raObs s

def Base.observe (b : Base) (policy : Option RacePolicy) (s : World Slot) :
    List (Event Slot) → World Slot → Prop :=
  match policy with
  | none => (b.obs s).result
  | some p => (b.obs s).completed p

variable {X : Type} [Nominal Nat X]

/-- Issue from the current source tree. The shadow store records writes and name
choices for nominal freshness. It never supplies or validates a load reply.
A tombstone reply has a total decoding for request admission. Typed SC replay
will exclude it. Finish and auxiliary CAS leave the source pool unchanged. -/
inductive Issue (aux : Nat → Bool) : State X → Store → Event Slot → State X → Store → Prop
  | read {σ h i} {a : Nat} {r : Slot} {κ : Value → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inl (.inl .read), a⟩ κ) →
      Issue aux σ h (.cell (number i) a (.read r)) (σ.setTree i (κ (r.getD (.num 0)))) h
  | write {σ h i} {a : Nat} {v : Value} {κ : PUnit → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inl (.inl .write), (a, v)⟩ κ) →
      Issue aux σ h (.cell (number i) a (.write (some v))) (σ.setTree i (κ .unit)) (h.set a v)
  | alloc {σ h i} {a : Nat} {v : Value} {κ : Nat → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inl (.inl .alloc), v⟩ κ) →
      aux a = false → a ∉ supp σ → a ∉ supp h → a ∉ supp (𝔸 := Nat) v →
      Issue aux σ h (.cell (number i) a (.alloc (some v))) (σ.setTree i (κ a)) (h.set a v)
  | free {σ h i} {a : Nat} {κ : PUnit → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inl (.inl .free), a⟩ κ) →
      Issue aux σ h (.cell (number i) a (.write none)) (σ.setTree i (κ .unit)) (h.erase a)
  | choice {σ h i b} {κ : PUnit ⊕ PUnit → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inl (.inl .ch), PUnit.unit⟩ κ) →
      Issue aux σ h (.sync (number i) .fence) (σ.setTree i (κ b)) h
  | fork {σ h i} {a : Nat} {κ : Nat ⊕ PUnit → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) → a ∉ supp σ → a ∉ supp h →
      Issue aux σ h (.sync (number i) (.fork (a + 1)))
        ((σ.setTree i (κ (.inl a))).addThr a (κ (.inr .unit))) h
  | finish {σ h i c} : σ.tree i = some c → Ended c →
      Issue aux σ h (.sync (number i) .finish) σ h
  | join {σ h i} {a : Nat} {κ : PUnit → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inr .join, a⟩ κ) → σ.JoinReady a →
      Issue aux σ h (.sync (number i) (.join (a + 1))) ((σ.setTree i (κ .unit)).dropThr a) h
  | detach {σ h i} {a : Nat} {κ : PUnit → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inr .detach, a⟩ κ) → σ.Joinable a →
      Issue aux σ h (.sync (number i) (.detach (a + 1))) ((σ.setTree i (κ .unit)).detach a) h
  | newLock {σ h i} {l : Nat} {κ : Nat → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ) → l ∉ supp σ → l ∉ supp h →
      Issue aux σ h (.sync (number i) (.newLock l)) ((σ.setTree i (κ l)).setLock l .free) h
  | acquire {σ h i} {l : Nat} {κ : PUnit → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inr .acquire, l⟩ κ) → σ.lk.val l = some .free →
      Issue aux σ h (.sync (number i) (.acquire l)) ((σ.setTree i (κ .unit)).setLock l .held) h
  | release {σ h i} {l : Nat} {κ : PUnit → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inr .release, l⟩ κ) → σ.lk.val l = some .held →
      Issue aux σ h (.sync (number i) (.release l)) ((σ.setTree i (κ .unit)).setLock l .free) h
  | destroy {σ h i} {l : Nat} {κ : PUnit → Code X} :
      σ.tree i = some (SSA.Tree.node ⟨.inr .destroy, l⟩ κ) → σ.lk.val l = some .free →
      Issue aux σ h (.sync (number i) (.destroy l)) ((σ.setTree i (κ .unit)).dropLock l) h
  | cas {σ h t a x y ok} : aux a = true →
      Issue aux σ h (.cell t a (.cas x y ok)) σ h

/-- Finite schedules. The dialect separately checks the trace and observes the endpoint. -/
inductive Schedule (aux : Nat → Bool) :
    State X → Store → List (Event Slot) → State X → Store → Prop
  | nil {σ h} : Schedule aux σ h [] σ h
  | cons {σ h e σ₁ h₁ es σ' h'} : Issue aux σ h e σ₁ h₁ → Schedule aux σ₁ h₁ es σ' h' →
      Schedule aux σ h (e :: es) σ' h'

def prefixes (aux : Nat → Bool) (σ : State X) (h : Store) (es : List (Event Slot)) : Prop :=
  ∃ σ' h', Schedule aux σ h es σ' h'

/-- Check only finite SC-feasible request prefixes, including incomplete runs. -/
def DRF (aux : Nat → Bool) (σ : State X) (h : Store) (s : World Slot) : Prop :=
  ∀ es, prefixes aux σ h es → (scObs s).feasible es → ¬ Race .conflicts es

/-- What transfers at a finite endpoint. The postcondition uses the source's
nominal result equality and preserves the disjoint heap frame. -/
structure Guarantee (σ : State X) (w g : Store) (Q : Set (X × Store))
    (aux : Nat → Bool) (es : List (Event Slot)) (σ' : State X) (w' : Store)
    (s' : World Slot) : Prop where
  heap : w'.val = decode aux s'
  replies : ∀ e ∈ es, Genuine e
  reaches : I.M.PoolReaches σ w σ' w'
  safe : ¬ I.M.PoolFault σ' w'
  exits : ∀ x, σ'.Done x → I.M.withSched.Exits (SSA.run σ) w (privateNames es) x w'
  post : ∀ x, σ'.Done x →
    ∃ B y h' v, Res.mk (privateNames es) (x, w') = Res.mk B (y, v) ∧
      Disjoint B (supp g) ∧ Avoids B Q ∧ SepAlg.Join h' g v ∧ (y, h') ∈ Q

/-- Per-word partial correctness, including the source scheduler at every
observable prefix. Program-wide use discharges the last premise via SC DRF. -/
def Sound (σ : State X) (h : Store) (Q : Set (X × Store)) : Prop :=
  ∀ {g w aux s es σ' w' s'} {b : Base} {p : Option RacePolicy}, SepAlg.Join h g w →
    w.val = decode aux s → Schedule aux σ w es σ' w' → b.observe p s es s' →
    ¬ Race .conflicts es → Guarantee σ w g Q aux es σ' w' s'

end

end Silmaril.SSA.MemoryDialects.Typed
