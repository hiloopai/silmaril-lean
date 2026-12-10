module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.Forward.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Defs

/-! Denotations of the order-relevant installed clauses. Indices are
source ranks after reindexing, never inferred from model clocks. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder

open Cat

structure Layers (n : Nat) where
  sb : Matrix n
  sw : Matrix n
  hb : Matrix n
  mo : Matrix n
  fr : Matrix n
  eco : Matrix n

variable {n : Nat} (x : Fixed n) (z : Choices n) (d : Layers n)

/-- Rank 0 is Create, rank 1 the explicit initializer. Later stores can
be guarded. Only co-active pairs require order and location agreement. -/
def Profile (tid : Nat) : Prop :=
  2 ≤ n ∧ (∀ i, (x.event i).thread = (if i.val = 0 then .initial else .ordinary tid) ∧
    ((x.event i).form = .store .na ∨ (x.event i).form = .load .na) ∧
    (i.val < 2 → x.active i = true ∧ (x.kind i).isWrite = true)) ∧
  ∀ i j, x.active i = true → x.active j = true →
    x.sameLoc i j = true ∧ x.structural .asw i j = false ∧
    x.structural .po i j = (decide (i.val ≠ 0) && decide (i < j))

/-- Active pivot, as in GenericModel's composition. -/
def via (f g : Matrix n) (i j : Fin n) :=
  (vertices n).any fun k => x.active k && f i k && g k j

def step (i j : Fin n) := d.sb i j || d.sw i j

/-- Full guarded cells, including the left step of the hb recurrence.
The non-atomic, disjoint-role profile has only memory events. The fr
equation vanishes on non-read heads by the definition of raw RF. -/
def Cells (i j : Fin n) : Prop :=
  let w := x.witness z
  let live := x.active i && x.active j
  d.sb i j = (live && (x.structural .po i j || (x.initial i && !x.initial j))) ∧
  d.hb i j = (live && (step d i j || via x (step d) d.hb i j)) ∧
  d.mo i j = (live && w.co i j) ∧
  d.fr i j = (live && decide (i ≠ j) && via x (fun a b => w.rf b a) d.mo i j) ∧
  d.eco i j = (live && (w.rf i j || d.mo i j || d.fr i j ||
    via x d.mo w.rf i j || via x d.fr w.rf i j))

/-- Order projection of well-formed RF, clocks and coherence. The
selected-payload condition is separate. No assumption of least hb,
acyclicity, forward RF, or successful local checking. -/
def Equations : Prop :=
  (∀ i, (x.active i = true → (x.kind i).isRead = true →
      (x.kind (z.rf i)).isWrite = true ∧ x.sameLoc i (z.rf i) = true ∧ x.active (z.rf i) = true) ∧
    (if x.initial i then z.clock i = 0 else 0 < z.clock i) ∧
    (x.active i = true → via x d.hb d.eco i i = false)) ∧
  ∀ i j, Cells x z d i j ∧
    ((x.kind i).isWrite = true → (x.kind j).isWrite = true →
      x.active i = true → x.active j = true → i ≠ j → x.sameLoc i j = true →
      z.clock i ≠ z.clock j)

instance (tid : Nat) : Decidable (Profile x tid) := by unfold Profile; infer_instance
instance (i j : Fin n) : Decidable (Cells x z d i j) := by unfold Cells; dsimp only; infer_instance
instance : Decidable (Equations x z d) := by unfold Equations; infer_instance

end Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder
