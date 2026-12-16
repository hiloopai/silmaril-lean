module

public import Silmaril.Proofs.SSA.EntryExchange.Mask
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-! Two reversible operations on the selected cell. -/

@[expose] public noncomputable section
namespace SSA.EntryExchange.Proofs

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty}

def key (γ : (model N).env Γ) (s : Var Γ (.base .loc)) : N := (model N).val (.var s) γ

theorem keys_cons (γ : (model N).env Γ) (s : Var Γ (.base .loc)) (ss : List (Var Γ (.base .loc))) :
    keys γ (s :: ss) = insert (key γ s) (keys γ ss) := by
  simp only [keys, List.map_cons, List.toFinset_cons, key]

theorem enabled (e : Exchange N Γ A B) {P : Assn (model N) (A :: Γ)}
    (total : ∀ γ u, ∃ v, e.graph γ u v)
    (own : ∀ γ x w, w ∈ P.sat (γ, x) → e.address γ ∈ w.dom) : e.Enabled P := by
  intro γ x w hw
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((w.hdom _).mp (own γ x w hw))
  obtain ⟨⟨y, b⟩, h⟩ := total γ (x, a)
  let k := e.address γ
  have v : (w.set k b).val k = some b := by simp [Heap.set_val]
  have j := join_erase_single v
  rw [erase_set_eq] at j
  exact ⟨y, w.set k b, a, b, w.erase k, h, join_comm (join_erase_single ha), join_comm j⟩

theorem update {e : Exchange N Γ A B} {γ x w y u} (m : e.Moves γ x w y u) :
    ∃ a b, w.val (key γ e.slot) = some a ∧ e.graph γ (x, a) (y, b) ∧ u = w.set (key γ e.slot) b := by
  obtain ⟨a, b, f, h, i, j⟩ := m
  obtain ⟨v, _, g, _⟩ := of_join_single (join_comm i)
  exact ⟨a, b, v, h, (of_join_single (join_comm j)).2.2.1.trans (by rw [g]; exact (set_set f _ a b).symm)⟩

abbrev Code (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A B : sig.Ty) :=
  Mask N ((model N).env Γ) ((model N).ty A) ((model N).ty B)

/-- Erase occurrences of the old word, keeping the cell unchanged. -/
def readMask (s : Var Γ (.base .loc)) (c : Code N Γ A B) : Exchange N Γ A B where
  slot := s
  graph _ u v := v = (c.hide u.2 u.1, u.2)
  equivariant π _ u _ h := by rw [h]; exact Prod.ext (c.rename π _ _).symm rfl
  forward h g := h.trans g.symm
  backward := by
    rintro γ ⟨x, a⟩ ⟨x', b⟩ v h g
    obtain ⟨i, rfl⟩ := Prod.mk.inj (h.symm.trans g)
    exact congrArg (·, a) (c.inj a i)

abbrev Carrier (A B : sig.Ty) : sig.Ty := .sum A (.prod (.base .val) B)

/-- Borrow a usable cell, passing its old contents with the masked
argument. On an unusable cell take the other tag and do nothing. -/
def fill (c : Code N Γ A B) (γ : (model N).env Γ) (x : (model N).ty A) (a : Val N) :
    (model N).ty (Carrier A B) × Val N :=
  if supp (𝔸 := N) a ⊆ supp γ then
    (.inr (a, c.hide (c.pick γ x) x), c.pick γ x)
  else (.inl x, a)

def writeMask (s : Var Γ (.base .loc)) (c : Code N Γ A B) : Exchange N Γ A (Carrier A B) where
  slot := s
  graph γ u v := v = fill c γ u.1 u.2
  equivariant π γ u _ h := by
    rw [h]
    change π • fill c γ u.1 u.2 = fill c (π • γ) (π • u.1) (π • u.2)
    simp only [fill, seen_smul, c.pick_smul, c.rename]
    split <;> rfl
  forward h g := h.trans g.symm
  backward := by
    rintro γ ⟨x, a⟩ ⟨x', b⟩ v h g
    have t := h.symm.trans g
    simp only [fill] at t
    split at t <;> split at t
    · obtain ⟨h, e⟩ := Prod.mk.inj t
      obtain ⟨rfl, i⟩ := Prod.mk.inj (Sum.inr.inj h)
      rw [e] at i
      exact congrArg (·, a) (c.inj _ i)
    · cases (Prod.mk.inj t).1
    · cases (Prod.mk.inj t).1
    · exact Prod.ext (Sum.inl.inj (Prod.mk.inj t).1) (Prod.mk.inj t).2

end SSA.EntryExchange.Proofs
