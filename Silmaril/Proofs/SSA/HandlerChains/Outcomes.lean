module

public import Silmaril.SSA.HandlerChains.Thms
public import Silmaril.SSA.HandlerChains.Examples.Defs
public import Silmaril.SSA.RecordEntailment.Thms
import Silmaril.Proofs.SSA.HandlerChains.Cells

/-! # Incompatibility of the old cuts and ordinary returns of the clients

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains.Cells.Proofs
open SSA.Std Ref BaseStructure SepAlg Nom RecordDerivations
open RecordBasis.Example (Loc)
local notation "C" => SSA.RecordBasis.Example.cell
local notation "I" => model ℕ
local notation "St" => specs ℕ

/-- A front guard faults on a singleton with the wrong contents. -/
private theorem requires {i j : ℕ} {K : LTyR I [] (.arr Loc)}
    (d : D St (.lab .part K (.lam (guard (C i) relay)) (port (C j)))) : i = j := by
  by_contra ne
  let w : Heap ℕ := Heap.single 1 (.num j)
  let test := (C i).wk (A := .unit)
  let arg : (model ℕ).env [Loc] := ((), 0)
  have empty : observeSet (test.fam arg) w = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨_, f, _, hj, ⟨k, rfl⟩, _⟩
    have v := Heap.join_val (join_comm hj) (single_val_self k (.num i))
    unfold w at v
    rw [Heap.single_val] at v
    split at v
    · exact ne (Val.num.inj (Option.some.inj v.symm))
    · contradiction
  have safe := ((ValidLab.typ ((standard ℕ).valid d) () 0) w ⟨1, rfl⟩ _ _ (join_emp w)).1
  let a : (model ℕ).sig.Act := ⟨.inr (.observe .unit), test.fam arg⟩
  apply safe
  change (model ℕ).M.Faults ((RTm.observe .unit test relay.wk).den arg) w
  refine ⟨_, w, a, fun y => relay.wk.den (arg, y), .refl _ _, ?_, ?_⟩
  · rw [RTm.den, Tree.node_eq_bind]; rfl
  · change orFault (observeSet (test.fam arg) w) = none
    exact ite_eq_left empty

/-- No original derivation can reuse either of the supplied middle
programs at the union, even by choosing new exits, effects or modes. -/
theorem no_reuse (i : ℕ) (L : LTyR I [] Stop) (m : Mode) (φ : Fx) :
    ¬ D St (.lab m L (label (middle i)) (.arr Loc both φ)) := by
  intro d
  obtain ⟨_, _, g⟩ := RecordEntailment.split d
  have a : i = 0 := requires (g.subLab (.arr (fun _ _ h => Or.inl h) (Fx.le_refl _)))
  have b : i = 1 := requires (g.subLab (.arr (fun _ _ h => Or.inr h) (Fx.le_refl _)))
  exact Nat.zero_ne_one (a.symm.trans b)

theorem distinct (i : ℕ) (h : D St (.lab .part Out mixed (port both))) :
    mixed ≠ label (middle i) ∧ mixed ≠ label left ∧ mixed ≠ label right := by
  constructor
  · intro e
    exact no_reuse i Out .part .none (e ▸ h)
  constructor <;> intro e
  · have a := eq_of_heq (RTm.slet.inj e).2.1
    have b := eq_of_heq (RTm.slet.inj a).2.2
    cases RTm.lam.inj b
  · have a := eq_of_heq (RTm.slet.inj e).2.2
    cases RTm.lam.inj a

private theorem singleton_color {m n : ℕ} (h : Heap.single 9 (.num m) ∈ (C n).sat ((), 0)) : m = n := by
  obtain ⟨k, h⟩ := h
  have v := congrArg (fun t : Heap ℕ => t.val 9) h
  rw [single_val_self, Heap.single_val] at v
  split at v
  · exact Val.num.inj (Option.some.inj v)
  · contradiction

theorem incomparable {i : ℕ} (h : i = 0 ∨ i = 1) :
    ¬ (interface i 2).Entails (interface i 3) ∧ ¬ (interface i 3).Entails (interface i 2) := by
  constructor
  · intro e
    rcases e ((), 0) (a := Heap.single 9 (.num 2)) (.inr ⟨9, rfl⟩) with x | x
    all_goals have := singleton_color x; omega
  · intro e
    rcases e ((), 0) (a := Heap.single 9 (.num 3)) (.inr ⟨9, rfl⟩) with x | x
    all_goals have := singleton_color x; omega

private theorem plain_run {w : Heap ℕ} {a : ℕ} (h : a ∉ w.dom) :
    (model ℕ).M.Exits ((label plain).den () a) w ∅ () (w.set a (.num 8)) := by
  have j := Heap.join_single h (.num 8)
  have take := noPrivate.acquire (γ := ((), a)) (x := ()) (r := leave) rfl j
  have run := Machine.Exits.step take (Machine.Exits.ret () (w.set a (.num 8)))
  have code : (label plain).den () a = put.den ((), a) := by
    simp only [label, plain, relay, leave, RTm.den, Model.val_var, Tree.ret_bind]
    change Tree.bind (put.den ((), a)) Tree.ret = _
    exact Tree.bind_ret _
  rw [code]
  rw [Finset.empty_union] at run
  exact run

/-- Ordinary, uninstrumented returns. Varying the location varies
the key *added* to the very same owned heap. -/
theorem returns {i : ℕ} (h : i = 0 ∨ i = 1) {w : Heap ℕ} {a : ℕ}
    (hw : w ∈ (C i).sat ((), a)) (room : a ∉ w.dom) :
    let o := Res.mk ∅ ((), w.set a (.num 8))
    (model ℕ).M.ExitsTo ((label left).den () a) w o ∧
      (model ℕ).M.ExitsTo ((label right).den () a) w o := by
  have run := plain_run room
  have go (q : Stages) (d : D St (.eqLab Out (label plain) (label q) (port (C i)))) :
      (model ℕ).M.ExitsTo ((label q).den () a) w (Res.mk ∅ ((), w.set a (.num 8))) := by
    have t := (standard ℕ).valid d
    have nf := (ValidLab.typ t.1 () a _ hw _ _ (join_emp w)).1
    have eq := t.2.2 () a _ hw _ _ (join_emp w)
    exact (((Machine.out_eq_iff.mp eq).2 nf).1 _).mp ⟨_, _, _, run, rfl⟩
  exact ⟨go left (via_plain h).derive, go right ((via_plain h).derive.transLab (side h).derive)⟩

end SSA.HandlerChains.Cells.Proofs
