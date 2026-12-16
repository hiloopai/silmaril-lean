module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.CompareCell
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Conflict
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine

/-!
# Two redirected allocations leave a live cell

Use the exact contracts only to analyze the modified program on
Krishnaswami's machine. The nonderivability test uses the weaker contracts.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Total.Proofs

open Nom Ref SepAlg BaseStructure
open Signature.Proofs (redirect withReserve result result_iff val_ptr aimed exact_left)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

private def occupied : Assn (model N) [] :=
  ⟨fun _ => {w | w ≠ emp}, fun π _ _ h e =>
    h (smul_left_cancel π (e.trans (NomSepAlg.smul_emp π).symm))⟩

/-- The redirected second allocation stores the same pointer returned by the first. -/
private abbrev second (N : Type) [DecidableEq N] [Infinite N] : RTm (model N) [value, loc] finish .reg :=
  .op .reserve (ptr (.s .z)) (compareCell N (.var .z) (.var (.s .z)))

private theorem second_type :
    Der (withReserve Std.allocSpec) (effects N)
      (.reg .tot (target occupied) (second N) (result N) allocFx) := by
  let v := ptr (Γ := [value, loc]) (.s .z)
  refine .conseq (.op (𝓔 := effects N) (Sg := withReserve Std.allocSpec) (f := .reserve)
    (F := result N) (ε := compareFx) v .unit ?_) (fun _ w h => ⟨emp, w, rfl, h, join_comm (join_emp _)⟩)
  refine compare_type Std.allocSpec (.var .z) (.var (.s .z)) (.var (.s .z)) _ occupied ?_
  rintro ⟨⟨⟨γ, a⟩, b⟩, c⟩ w ⟨p, q, hp, hq, hj⟩
  obtain ⟨rfl, rfl⟩ := (result_iff a b q).mp hq
  rw [join_func hj (join_emp p)]
  change p = Heap.single c ((model N).val v ((γ, a), Val.name a)) at hp
  dsimp only [v] at hp
  rw [val_ptr] at hp
  simp only [Model.var] at hp
  constructor
  · simpa only [pt, Set.mem_ofPred_eq, Model.val, Model.var] using hp
  · simp only [ite_true]
    intro e
    have ha := Std.mem_dom_single c (Val.name a)
    rw [← hp, e] at ha
    exact Finset.notMem_empty _ ha

private theorem second_valid :
    ValidReg .tot (target occupied) (second N) (result N) allocFx :=
  Signature.Proofs.exact_sound second_type

private theorem exits_post {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}
    {r : RTm (model N) Γ l .reg} (d : ValidReg .tot L r P ε) (γ : (model N).env Γ)
    (hp : emp ∈ P.sat γ) :
    ∃ B x w, (model N).M.ExitsTo (r.den γ) emp (Res.mk B (x, w)) ∧ Disjoint B (supp γ) ∧
      w ∈ L.at γ x := by
  have h := d γ
  have hj := join_emp (emp : Heap N)
  have hn := (h.1.1 emp hp emp emp hj).1
  obtain ⟨hd, hb⟩ := h.1.2 emp hp emp emp hj
  obtain ⟨_, _, _, hx⟩ := Machine.exists_exit (Machine.withGhost_noInvent Signature.Proofs.noInvent Heap.w1)
    (r.supports_den γ) hn hb hd
  obtain ⟨B, x, w, he, _, hB⟩ := hx.exists_rep_disjoint (Machine.withGhost_equivariant Signature.Proofs.equivariant) (supp γ)
  obtain ⟨p, j, hq⟩ := h.triple.exits (L.supports_post γ) hp hj he
    (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hB)
  obtain rfl := join_func j (join_emp p)
  exact ⟨B, x, _, ⟨B, x, _, he, rfl⟩, hB, hq⟩

private theorem redirect_trip :
    redirect .z ((Total.trip N).wk (A := loc)) =
      .slet (.lam (.app .stoup .unit)) (.slet (.lam (second N)) (aimed N)) := by
  simp only [Total.trip, allocate, RTm.wk, RTm.ren, compare_ren]
  rfl

private theorem redirected_exit (a : N) :
    ∃ B u, (model N).M.ExitsTo ((redirect .z ((Total.trip N).wk (A := loc))).den (PUnit.unit, a))
      emp (Res.mk B ((), u)) ∧ u ≠ emp := by
  let γ : (model N).env [loc] := (PUnit.unit, a)
  have d := exact_left (N := N)
  obtain ⟨B, x, w, hx, hb, hw⟩ := exits_post d γ rfl
  obtain ⟨rfl, rfl⟩ := (result_iff a x w).mp hw
  obtain ⟨C, y, u, hy, _, hu⟩ := exits_post second_valid (γ, Val.name a) ((result_iff a _ _).mpr ⟨rfl, rfl⟩)
  have he := Machine.ExitsTo.bind (Machine.withGhost_equivariant Signature.Proofs.equivariant)
    (Machine.withGhost_noInvent Signature.Proofs.noInvent Heap.w1) (funSupports_cont (second N) γ id (fun _ _ => rfl))
    hx hb hy
  refine ⟨B ∪ C, u, ?_, hu⟩
  rw [redirect_trip]
  change (model N).M.ExitsTo
    (Tree.bind (Tree.bind ((aimed N).den γ) fun v => (second N).den (γ, v)) Tree.ret) emp _
  rw [Tree.bind_ret]
  exact he

theorem watch_conflict (a : N) :
    ¬ (model N).M.RoOut ((redirect .z ((Total.inserted N).wk (A := loc))).den (PUnit.unit, a) ()) emp := by
  let γ : (model N).env [.unit, loc] := ((PUnit.unit, a), ())
  let r : RTm (model N) [.unit, .unit, loc] finish .reg := (redirect .z ((Total.trip N).wk (A := loc))).wk.wk
  have hx : (model N).M.ExitsTo ((model N).observe .unit (Assn.top.fam γ)) emp (Res.mk ∅ ((), emp)) :=
    Machine.exitsTo_op_iff.mpr ⟨_, Signature.Proofs.observation γ emp, rfl⟩
  obtain ⟨B, u, hy, hu⟩ := redirected_exit a
  have h : (model N).M.ExitsTo (r.den (γ, ())) emp (Res.mk B ((), u)) := by
    unfold r γ
    rwa [RTm.den_wk, RTm.den_wk]
  have he := Machine.ExitsTo.bind (Machine.withGhost_equivariant Signature.Proofs.equivariant)
    (Machine.withGhost_noInvent Signature.Proofs.noInvent Heap.w1) (funSupports_cont r γ id (fun _ _ => rfl))
    hx (Finset.disjoint_empty_left _) h
  rw [Res.nu_empty] at he
  rintro ⟨_, ⟨_, hn⟩ | ⟨_, _, _, hall⟩⟩
  · exact hn _ he
  · exact hu (congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty (hall _ he)).1)

end SSA.BaseInsertion.Signature.Total.Proofs
