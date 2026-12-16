module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Redirect
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Reserve

/-!
# The conflicting frame

The redirected producer returns an address provided by its context. On
a frame owning that address the borrow can neither exit nor diverge.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref SepAlg BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
  {X Y : Type} [Nominal N X] [Nominal N Y]

private def Stuck (c : (model N).T X) (w : Heap N) :=
  ¬ (model N).M.Diverges c w ∧ ∀ B x u, ¬ (model N).M.Exits c w B x u

private theorem Stuck.not_ro {c : (model N).T X} {w : Heap N} (h : Stuck c w) :
    ¬ (model N).M.RoOut c w := by
  rintro ⟨_, ⟨hd, _⟩ | ⟨_, ⟨B, x, u, he, _⟩, _⟩⟩
  · exact h.1 hd
  · exact h.2 B x u he

private theorem stuck_bind {c : (model N).T X} {d : X → (model N).T Y} {w : Heap N} {s : Finset N}
    (hs : Supports (↑s : Set N) c) (hn : ¬ (model N).M.Diverges c w)
    (D : Finset N) (h : ∀ B x u, (model N).M.Exits c w B x u → Disjoint B D → Stuck (d x) u) :
    Stuck (Tree.bind c d) w := by
  have he : (model N).M.Equivariant := Machine.withGhost_equivariant equivariant
  constructor
  · intro hd
    rcases Machine.Diverges.of_bind he hs hd D with hd | ⟨B, x, u, hx, hb, hd⟩
    · exact hn hd
    · exact (h B x u hx hb).1 hd
  · intro _ _ _ hx
    obtain ⟨B, x, u, C, y, v, hx, hy, hb, _⟩ := Machine.Exits.of_bind he hs hx D
    exact (h B x u hx (hb.mono_left Finset.subset_union_left)).2 C y v hy

private theorem borrow_conflict (a : N) (γ : (model N).env Γ) (v : Tm sig .pure Γ value)
    (hv : (model N).val v γ = Val.name a) :
    Stuck ((borrow N v).den γ) (Heap.single a (.num 0)) := by
  let Q := (pointed N v).wk (A := .unit)
  refine stuck_bind (supports_inhale Q γ) Machine.not_diverges_op ∅ ?_
  intro B x u hx _
  obtain ⟨O, hO, ho, _⟩ := Machine.exits_op_iff.mp hx
  change some (inhaleSet (Q.fam γ) (Heap.single a (.num 0))) = some O at hO
  obtain rfl := Option.some.inj hO
  obtain ⟨_, _, _, ⟨b, he, rfl⟩, hj, _⟩ := ho
  obtain rfl := Val.name.inj (hv.symm.trans he)
  exact (Finset.disjoint_left.mp hj.1 (Finset.mem_singleton_self a) (Finset.mem_singleton_self a)).elim

/-- A sharper, still valid specification used to reason only about the
machine behavior of the redirected producer. -/
private abbrev exactSpecs (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  withReserve Std.allocSpec

abbrev aimed (N : Type) [DecidableEq N] [Infinite N] : RTm (model N) [loc] (.arr value) .reg :=
  redirect .z ((code N).wk (A := loc))

private theorem exact_type : Der (exactSpecs N) (effects N) (.reg .tot (.arr value (result N) .one)
    (aimed N) .emp (Fx.detNb.both produceFx)) := by
  simp only [aimed, code, produce, redirect, RTm.wk, RTm.ren, contents_ren, input, Tm.ren, Ren.lift]
  refine .new (𝓔 := effects N) (ε := produceFx) (.conseq
    (.op (Sg := exactSpecs N) (𝓔 := effects N) (f := .reserve) (F := .emp) (ε := takeFx) (ptr (.s .z)) .unit ?_)
    (fun _ w hw => ⟨emp, w, rfl, hw.1, join_comm (join_emp w)⟩))
  refine take_type .z _ _ ?_
  rintro ⟨⟨⟨γ, a⟩, b⟩, c⟩ w ⟨p, _, hp, rfl, hj⟩
  rw [join_func hj (join_emp p)]
  refine ⟨Val.name a, ?_, ?_⟩
  · change p = Heap.single c ((model N).val (ptr (.s .z)) ((γ, a), b)) at hp
    rw [val_ptr] at hp
    simpa only [Model.var] using hp
  · exact ⟨(val_ptr (Γ := [loc]) .z (γ, a)).symm, rfl⟩

theorem exact_sound {j : Judg (model N) (effects N)}
    (d : Der (withReserve Std.allocSpec) (effects N) j) : j.Valid := by
  refine Der.sound (Sg := withReserve (N := N) Std.allocSpec) equivariant noInvent Heap.w1 Std.w2 ?_ (fun _ _ _ _ h => h.elim) d
  intro f
  cases f with
  | builtin g => exact Std.specs_valid g
  | reserve => exact Std.specs_valid (𝔸 := N) .alloc

theorem exact_left : ValidReg .tot (.arr value (result N) .one)
    (aimed N) .emp (Fx.detNb.both produceFx) :=
  exact_sound exact_type

private theorem trip_conflict (a : N) :
    Stuck ((redirect .z ((trip N).wk (A := loc))).den (PUnit.unit, a)) (Heap.single a (.num 0)) := by
  let γ : (model N).env [loc] := (PUnit.unit, a)
  let f := Heap.single a (.num 0)
  let t : RTm (model N) [] finish (.lab (.arr value)) := .lam (borrow N (.var .z))
  change Stuck (Tree.bind ((aimed N).den γ) (t.wk.den γ)) f
  have ht := exact_left (N := N)
  have hj := join_comm (join_emp f)
  refine stuck_bind ((aimed N).supports_den γ) ((ht γ).1.2 emp rfl f f hj).1 (supp f ∪ supp γ) ?_
  intro B x u hx hb
  obtain ⟨p, j, hp⟩ := (ht γ).triple.exits ((LTyR.arr value (result N) Fx.one).supports_post γ)
    rfl hj hx hb
  have hv : x = Val.name a := hp.1.trans (val_ptr .z γ)
  have hw : p = emp := hp.2
  subst x; subst p
  rw [join_func j hj, show t.wk.den γ = t.den PUnit.unit from RTm.den_wk (A := loc) t _ a]
  exact borrow_conflict a (Γ := [value]) (PUnit.unit, Val.name a) (.var .z) (by simp only [Model.val, Model.var])

/-- An observation of unit at the universal assertion has one outcome. -/
theorem observation (γ : (model N).env Γ) (w : Heap N) :
    (model N).M.step (obsA (actSigOf sig (model N).base) .unit (Assn.top.fam γ)) w =
      some {Res.mk ∅ (PUnit.unit, w)} := by
  change orFault (observeSet ((Assn.top (Γ := .unit :: Γ)).fam γ) w) = _
  rw [observeSet_eq (e := PUnit.unit) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) (join_emp w) trivial Heap.w1]
  exact orFault_singleton _

theorem watch_conflict (a : N) :
    ¬ (model N).M.RoOut
      ((redirect .z ((inserted N).wk (A := loc))).den (PUnit.unit, a) ()) (Heap.single a (.num 0)) := by
  let γ : (model N).env [.unit, loc] := ((PUnit.unit, a), ())
  let f := Heap.single a (.num 0)
  let r := redirect .z ((trip N).wk (A := loc))
  change ¬ (model N).M.RoOut
    (Tree.bind ((model N).observe .unit (Assn.top.fam γ)) (fun b => r.wk.wk.den (γ, b))) f
  apply Stuck.not_ro
  refine stuck_bind (supports_observe .top γ) Machine.not_diverges_op ∅ ?_
  intro B x u hx _
  obtain ⟨O, hO, ho, _⟩ := Machine.exits_op_iff.mp hx
  obtain rfl := Option.some.inj ((observation γ f).symm.trans hO)
  have hu : u = f := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty ho).1
  rw [hu, RTm.den_wk, show r.wk.den γ = r.den (PUnit.unit, a) from RTm.den_wk (A := .unit) r _ ()]
  exact trip_conflict a

end SSA.BaseInsertion.Signature.Proofs
