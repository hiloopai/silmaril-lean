module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Weakening.Typed
public import Silmaril.SSA.BaseInsertion.Signature.VectorRules.Thms
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Conflict
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine
import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms

/-! # A visible argument separates the redirected code from every closed return

Neel Krishnaswami’s *ssa-v2* machine and nominal outcomes.
See `NOTICES/KrishnaswamiSSA`. No test follows a pointer into a freed cell.
-/

public section
noncomputable section
namespace SSA.BaseInsertion.Signature.Weakening.Proofs
open Nom Ref SepAlg Conservativity.Sequential
open Signature.Proofs (withReserve val_ptr result result_iff)
open scoped Pointwise
variable {N : Type} [DecidableEq N] [Infinite N]
local notation "Md" => model N
local notation "Aimed" => redirect (N := N) (Γ := [loc]) Var.z (embed (model N) indirect)
local notation "Base" => embed (model N) (direct (Γ := []))

private theorem aimed_valid : ValidReg .tot (.arr value (result N) .one) Aimed .emp Fx.detNb := by
  apply Signature.Proofs.exact_sound (j := .reg .tot (.arr value (result N) .one) Aimed .emp Fx.detNb)
  apply copy_type Std.allocSpec _ (.s (.s .z)) .unit (fun _ => rfl)
  rintro ⟨_, a⟩ b c w _ h
  rw [val_ptr] at h
  exact ⟨.name a, h, (result_iff a _ _).mpr ⟨rfl, rfl⟩⟩

/-- The redirected call returns the visible name on an empty heap, with
no live private name in this outcome. -/
theorem visible (a : N) :
    (Md).M.ExitsTo ((Aimed).den (PUnit.unit, a)) emp (Res.mk ∅ (Val.name a, emp)) := by
  let γ : (Md).env [loc] := (PUnit.unit, a)
  have ht := aimed_valid γ
  have j := join_emp (emp : Heap N)
  have hn := (ht.1.1 emp rfl emp emp j).1
  obtain ⟨hd, hb⟩ := ht.1.2 emp rfl emp emp j
  obtain ⟨_, _, _, he⟩ := Machine.exists_exit (Machine.withGhost_noInvent Signature.Proofs.noInvent Heap.w1)
    ((Aimed).supports_den γ) hn hb hd
  obtain ⟨B, x, w, hx, _, hB⟩ := he.exists_rep_disjoint
    (Machine.withGhost_equivariant Signature.Proofs.equivariant) (supp γ)
  obtain ⟨p, hj, hp⟩ := ht.triple.exits ((LTyR.arr value (result N) Fx.one).supports_post γ) rfl j hx
    (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hB)
  obtain ⟨rfl, rfl⟩ := (result_iff a x p).mp hp
  obtain rfl := join_func hj j
  refine ⟨B, Val.name a, emp, hx, ?_⟩
  have h : Disjoint B (supp (𝔸 := N) (Val.name a, (emp : Heap N))) := by
    change Disjoint B (supp (𝔸 := N) (PUnit.unit, a)) at hB
    simpa only [supp_prod, SSA.Std.supp_punit, supp_name, Val.supp_name, NomSepAlg.supp_emp,
      Finset.empty_union, Finset.union_empty] using hB
  exact (Res.mk_eq_empty h).symm

theorem invisible (r : RTm Md [] (.arr value) .reg) (a : N) :
    ¬ (Md).M.ExitsTo (r.den PUnit.unit) emp (Res.mk ∅ (Val.name a, emp)) := by
  rintro ⟨B, x, w, hx, he⟩
  have sub := Machine.Exits.supp_subset (Machine.withGhost_noInvent Signature.Proofs.noInvent Heap.w1)
    hx (r.supports_den PUnit.unit)
  rw [← he, Signature.Proofs.empty_support, NomSepAlg.supp_emp, Finset.union_empty,
    Res.supp_mk, supp_prod, Val.supp_name, Finset.sdiff_empty] at sub
  exact Finset.notMem_empty a (sub (Finset.mem_union_left _ (Finset.mem_singleton_self a)))

theorem separates (r : RTm Md [] (.arr value) .reg) (a : N) :
    (Md).M.out ((Aimed).den (PUnit.unit, a)) emp ≠ (Md).M.out (r.den PUnit.unit) emp := by
  intro h
  have hn := ((aimed_valid (N := N) (PUnit.unit, a)).1.1 emp rfl emp emp (join_emp emp)).1
  exact invisible r a (((Machine.out_eq_iff.mp h).2 hn).1 _ |>.mp (visible a))

theorem no_equation : ¬ WithVectors (BaseStructure.wk loc (equation N)) := by
  intro h
  obtain ⟨a⟩ := Infinite.nonempty N
  have u := (h.valid_redirect .z).2.2 (PUnit.unit, a) emp rfl emp emp (join_emp emp)
  change (Md).M.out ((Aimed).den (PUnit.unit, a)) emp = (Md).M.out (((Base).wk (A := loc)).den (PUnit.unit, a)) emp at u
  rw [RTm.den_wk] at u
  exact separates Base a u

theorem no_labels (φ : Fx) : ¬ WithVectors (BaseStructure.wk loc (labelEquation N φ)) := by
  intro h
  obtain ⟨a⟩ := Infinite.nonempty N
  have u := (h.valid_redirect .z).2.2 (PUnit.unit, a) () emp rfl emp emp (join_emp emp)
  change (Md).M.out (((Aimed).wk (A := .unit)).den ((PUnit.unit, a), ())) emp =
    (Md).M.out ((((Base).wk (A := loc)).wk (A := .unit)).den ((PUnit.unit, a), ())) emp at u
  rw [RTm.den_wk, RTm.den_wk, RTm.den_wk] at u
  exact separates Base a u

local notation "Test" => redirect (N := N) (Γ := [loc]) Var.z (embed (model N) scheduled)

private abbrev branch (r s : RTm Md [loc] (.arr value) .reg) : RTm Md [loc] (.arr value) .reg :=
  .op (.builtin .ch) .unit (.case (.var .z) r.wk.wk s.wk.wk)

/-- The two replies of the real scheduler leave the heap unchanged. -/
private theorem choose (r s : RTm Md [loc] (.arr value) .reg) (a : N) (b : Sum Unit Unit) :
    (Md).M.Step ((branch r s).den (PUnit.unit, a)) emp ∅
      (b.elim (fun _ => r.den (PUnit.unit, a)) (fun _ => s.den (PUnit.unit, a))) emp := by
  let γ : (Md).env [loc] := (PUnit.unit, a)
  let ch : (Md).sig.Act := ⟨.inl (.builtin .ch), PUnit.unit⟩
  let k : Sum Unit Unit → (Md).T (Val N) :=
    fun t => t.elim (fun _ => r.den γ) (fun _ => s.den (PUnit.unit, a))
  have ht : (branch r s).den γ = Tree.node ch k := by
    unfold branch
    rw [RTm.den]
    simp only [Model.val, Model.act, actT, Tree.op]
    erw [Tree.bind_node]
    apply congrArg (Tree.node ch)
    funext z
    erw [Tree.ret_bind]
    cases z <;> simp only [RTm.den, Model.val, Model.var, k, Sum.elim] <;> erw [RTm.den_wk, RTm.den_wk]
  refine ⟨ch, k, _, b, ht, Std.step_ch PUnit.unit emp, ?_, Finset.empty_subset _,
    ⟨_, (branch r s).supports_den γ, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl⟩
  cases b with
  | inl _ => exact Or.inl rfl
  | inr _ => exact Or.inr rfl

private theorem branch_step (a : N) (b : Sum Unit Unit) :
    (Md).M.Step ((Test).den (PUnit.unit, a)) emp ∅
      (b.elim (fun _ => (Aimed).den (PUnit.unit, a)) (fun _ => (Base).den PUnit.unit)) emp := by
  have h := choose Aimed ((Base).wk (A := loc)) a b
  rw [RTm.den_wk] at h
  exact h

theorem two_outcomes (a : N) :
    ∃ o, o ≠ Res.mk ∅ (Val.name a, emp) ∧
      (Md).M.ExitsTo ((Test).den (PUnit.unit, a)) emp o ∧
      (Md).M.ExitsTo ((Test).den (PUnit.unit, a)) emp (Res.mk ∅ (Val.name a, emp)) := by
  have h := Signature.Proofs.exact_sound (direct_fresh (Γ := []) (N := N) Std.allocSpec)
  have j := join_emp (emp : Heap N)
  obtain ⟨hd, hb⟩ := (h PUnit.unit).1.2 emp rfl emp emp j
  obtain ⟨B, x, w, hx⟩ := Machine.exists_exit (Machine.withGhost_noInvent Signature.Proofs.noInvent Heap.w1)
    ((Base).supports_den PUnit.unit) ((h PUnit.unit).1.1 emp rfl emp emp j).1 hb hd
  refine ⟨Res.mk B (x, w), fun he => invisible Base a ⟨B, x, w, hx, he.symm⟩, ?_, ?_⟩
  · exact ⟨∅ ∪ B, x, w, .step (branch_step a (.inr ())) hx, by rw [Finset.empty_union]⟩
  · obtain ⟨C, y, u, hy, he⟩ := visible a
    exact ⟨∅ ∪ C, y, u, .step (branch_step a (.inl ())) hy, by rwa [Finset.empty_union]⟩

private theorem not_one (a : N) : ¬ (Md).M.OneOut ((Test).den (PUnit.unit, a)) emp := by
  intro h
  obtain ⟨_, hn, ⟨_, _, _, x, e⟩, ⟨_, _, _, y, f⟩⟩ := two_outcomes a
  exact hn (e.trans ((h.exits_eq x y).trans f.symm))

theorem no_region (m : Mode) (ε : Fx) (hd : ε.det) :
    ¬ WithVectors (BaseStructure.wk loc (regionTyping N m ε)) := by
  intro d
  obtain ⟨a⟩ := Infinite.nonempty N
  have h := (d.valid_redirect .z (PUnit.unit, a)).2 .det hd
  exact not_one a (h.1 emp rfl emp emp (join_emp emp))

theorem no_label (m : Mode) (ε : Fx) (hd : ε.det) :
    ¬ WithVectors (BaseStructure.wk loc (labelTyping N m ε)) := by
  intro d
  obtain ⟨a⟩ := Infinite.nonempty N
  have h := (d.valid_redirect .z (PUnit.unit, a) ()).2 .det hd
  have u := h.1 emp rfl emp emp (join_emp emp)
  change (Md).M.OneOut (((Test).wk (A := .unit)).den ((PUnit.unit, a), ())) emp at u
  rw [RTm.den_wk] at u
  exact not_one a u

end SSA.BaseInsertion.Signature.Weakening.Proofs
