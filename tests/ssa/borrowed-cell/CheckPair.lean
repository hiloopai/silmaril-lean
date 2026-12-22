module

public import Silmaril.SSA.BorrowedCell.Thms

/-! # A two-address argument and two compatible private witnesses

Independent proofs about Neel Krishnaswami's SSA-v2 base label equations,
§4.11. Based on the Silmaril contributors' heap rules, argument recovery
and witness elimination. Developed with OpenAI Codex.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/borrowed-cell.md`. -/

@[expose] public noncomputable section

namespace SSA.BorrowedCell.PairTest

open Ref SSA.Std Nom SepAlg RuleCorrespondence HeapTypicality BaseRuleRepair
open WitnessViews (Reads)
open RecordSaturation (hidden)

abbrev I := model ℕ
abbrev Pair := Ty.prod Loc Loc
abbrev Roots : sig.Ty := .prod (.base .tid) (.base .tid)
def key (γ : I.env [Roots]) (i : Fin 2) : ℕ := if i.val = 0 then γ.2.1 else γ.2.2

theorem perm (π : FinPerm ℕ) (γ : I.env [Roots]) (i : Fin 2) : key (π • γ) i = π (key γ i) := by
  unfold key
  split <;> rfl

def guide (i : Fin 2) : Assn I [Operand, Roots] where
  sat δ := {_w | δ.2 = (key δ.1 i, Val.num 0)}
  smul_mem π δ _ h := by
    change π • δ.2 = (key (π • δ.1) i, Val.num 0)
    rw [perm, show δ.2 = _ from h]
    rfl

theorem read (i : Fin 2) : Reads (guide i) := fun _ _ _ _ _ _ _ _ _ _ h k => h.trans k.symm

-- The witness can be any third owned zero cell. The argument consists of
-- two arbitrary atom names. There is no functional choice assumption.
def joint : Assn I [Pair, Loc, Roots] where
  sat δ := {w | Function.Injective (key δ.1.1) ∧ w.val δ.1.2 = some (.num 0) ∧
    ∀ i, δ.1.2 ≠ key δ.1.1 i ∧ w.val (key δ.1.1 i) = some (.num 0)}
  smul_mem π δ w h := by
    have keep (k : ℕ) (m : w.val k = some (.num 0)) : (π • w).val (π k) = some (.num 0) := by
      rw [Heap.smul_val, FinPerm.inv_apply_self, m]
      rfl
    refine ⟨?_, keep _ h.2.1, ?_⟩
    · intro i j e
      change key (π • δ.1.1) i = key (π • δ.1.1) j at e
      rw [perm, perm] at e
      exact h.1 (π.injective e)
    · intro i
      change π δ.1.2 ≠ key (π • δ.1.1) i ∧ (π • w).val (key (π • δ.1.1) i) = some (.num 0)
      rw [perm]
      exact ⟨fun e => (h.2.2 i).1 (π.injective e), keep _ (h.2.2 i).2⟩

theorem both : Encodable (hidden joint) := by
  apply of_width (A := Pair) guide read
  change Available (n := 2) guide (hidden joint)
  rintro γ _ w ⟨_, inj, _, hw⟩
  exact ⟨emp, w, key γ, fun _ => .num 0, join_comm (join_emp w), inj,
    fun i => ⟨rfl, by change _ ∉ (∅ : Finset ℕ); simp, (hw i).2⟩⟩

def cells : Heap ℕ := (((Heap.single 0 (.num 0)).set 1 (.num 0)).set 2 (.num 0)).set 3 (.num 0)

theorem sample (y : ℕ) (h : y = 2 ∨ y = 3) (a b : ℕ) : cells ∈ joint.sat ((((), (0, 1)), y), (a, b)) := by
  have k (i : Fin 2) : key ((), (0, 1)) i = i.val := by
    unfold key
    change (if i.val = 0 then 0 else 1) = i.val
    split <;> omega
  refine ⟨fun i j eq => Fin.ext ((k i).symm.trans (eq.trans (k j))), ?_, ?_⟩
  · rcases h with rfl|rfl <;> simp [cells, Heap.set_val]
  · intro i
    change y ≠ key ((), (0, 1)) i ∧ cells.val (key ((), (0, 1)) i) = some (.num 0)
    rw [k]
    have r : i.val = 0 ∨ i.val = 1 := by omega
    exact ⟨by omega, by rcases r with l|l <;> simp [l, cells, Heap.set_val, Heap.single_val]⟩

theorem ambiguous : ¬ Reads joint ∧ ¬ Reads (WitnessPackets.swap joint) := by
  have p := sample 2 (.inl rfl) 4 5
  have e := join_comm (join_emp cells)
  constructor
  · intro f
    have q := sample 2 (.inl rfl) 4 6
    have eq : ((4, 5) : ℕ × ℕ) = (4, 6) := f (((), (0, 1)), 2) e e p q
    cases eq
  · intro f
    have q := sample 3 (.inr rfl) 4 5
    have eq : (2:ℕ) = 3 := f (((), (0, 1)), (4, 5)) e e p q
    cases eq

/-- The argument does not fit the released fresh-singleton API.
Adapted from Silmaril contributors' twoNames in the #13315 limits client. -/
theorem twoNames : ¬ Nonempty (WitnessPackets.Fresh.Code ℕ Pair) := by
  rintro ⟨c⟩
  let x : I.ty Pair := (4, 5)
  have s : supp (𝔸 := ℕ) x ⊆ supp (c.word x) := supp_subset (by
    intro π h
    apply c.inj
    rw [c.perm, smul_eq_of_fixes_supp h])
  have k := Finset.card_le_card s
  change (supp (𝔸 := ℕ) ((4:ℕ), (5:ℕ))).card ≤ (supp (𝔸 := ℕ) (c.word x)).card at k
  cases e : c.word x <;> simp [supp_prod, supp_name, e, Val.supp_num, Val.supp_name] at k

theorem printed {l : sig.LTy} {L : LTyR I [Roots] l}
    {t u : RTm I [Roots] l (.lab (.arr Pair))} {φ : Fx}
    (d : TypedEquation (baseSpecs ℕ) (effects ℕ) L.wk t.wk u.wk (.arr Pair joint φ)) :
    TypedEquation (baseSpecs ℕ) (effects ℕ) L t u (.arr Pair (hidden joint) φ) :=
  ex_entries (T := .arr Pair joint φ) both d

end SSA.BorrowedCell.PairTest
