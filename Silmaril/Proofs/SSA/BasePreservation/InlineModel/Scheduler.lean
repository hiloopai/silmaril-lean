module

public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Separation
public import Silmaril.SSA.BasePreservation.Abstraction.Thms

/-! # Determinism for the scheduler would identify the two translated branches

New consequences for Neel Krishnaswami’s *ssa-v2*. The scheduler argument
generalizes Silmaril’s `BaseStructure.Weakening` to arbitrary returns.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

public section
noncomputable section
namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits ObservedBlock.Example
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
local notation "Md" => model N

namespace Proofs

variable (k : ℕ)

theorem label_comparison (φ : Fx) : Proven (labelEquation N k φ) := by
  obtain ⟨h, u⟩ := endpoints N k
  exact (Abstraction.constant_eq (S := specs N) (fun _ _ _ _ t => t)
    (ProducerTest.before (ProtectedNames.original (inline_trial N k)))).mpr
      ⟨.subEffectReg (.forgetReg h) (Fx.le_none _), u⟩

private abbrev U : sig.Ty := .unit
private abbrev Bit : sig.Ty := .sum U U
variable {r s : RTm (model N) Γ l .reg} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}

theorem schedule_type (h : Proven (.reg .tot L r P Fx.nbOnly)) (g : Proven (.reg .tot L s P Fx.nbOnly)) :
    Proven (.reg .tot L (schedule (N := N) r s) P Fx.nbOnly) := by
  have bit (b : (Md).ty Bit) : supp (𝔸 := N) b = ∅ :=
    Finset.subset_empty.mp (supp_subset (by intro π _; cases b <;> rfl))
  have unit (x : (Md).ty U) : supp (𝔸 := N) x = ∅ :=
    Finset.subset_empty.mp (supp_subset (fun _ _ => Subsingleton.elim _ _))
  have d := weaken_nameFree (heapSubst N) (weaken_nameFree (heapSubst N) h Bit bit) U unit
  have e := weaken_nameFree (heapSubst N) (weaken_nameFree (heapSubst N) g Bit bit) U unit
  refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := (Std.actFx .ch).both (Fx.nbOnly.both .nbOnly)) ?_
    ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial, trivial⟩⟩
  refine .conseq (.op (f := .ch) (𝓔 := HeapTypicality.effects N) (F := P)
    (ε := Fx.nbOnly.both .nbOnly) .unit .unit ?_) (fun _ w i => ⟨emp, w, rfl, i, join_comm (join_emp w)⟩)
  refine .conseq (.case (𝓔 := HeapTypicality.effects N) (ε := Fx.nbOnly) (ε' := Fx.nbOnly)
    (P := P.wk) (.conseq d (fun _ _ i => i.1)) (.conseq e (fun _ _ i => i.1))) ?_
  rintro γ w ⟨_, q, rfl, hq, j⟩
  rwa [join_func (join_comm j) (join_emp q)]

theorem direct_type : On (specs N) (HeapTypicality.effects N) (fun b => b ≠ Rule.replace)
    (.reg .tot (.arr .unit (freshExit (output N k)) .one) (direct N k) (input N) Fx.detNb) := by
  let Z := ((freshExit (output N k)).subst .unit).wk (A := Addr)
  let y : Tm sig .pure (Addr :: Params) Addr := .var (.s .z)
  let E := HeapTypicality.effects N
  refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both (Fx.detNb.both .one)) (by decide) ?_
    ⟨False.elim, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩⟩
  refine .conseq (by decide) (.opFresh (𝓔 := E) (ε := Fx.detNb.both .one) (f := SEOp.alloc)
    (F := input N) (by decide) (numT k) .unit rfl ?_)
    (fun _ w i => ⟨emp, w, rfl, i, join_comm (join_emp w)⟩)
  refine .conseq (by decide) (.op (𝓔 := E) (ε := Fx.one) (f := SEOp.free) (F := Z)
    (by decide) y .unit ?_) ?_
  · rw [free_postAt]
    refine .conseq (by decide) (.app (by decide) (.stoup (by decide)) .unit (Fx.le_refl _)) ?_
    rintro _ _ ⟨_, q, rfl, hq, j⟩
    rwa [join_func (join_comm j) (join_emp q)]
  · rw [free_preAt]
    rintro ⟨γ, a⟩ _ ⟨⟨p, q, hp, hq, j⟩, hz⟩
    refine ⟨q, p, ?_, ⟨a, hp, hz⟩, join_comm j⟩
    change q = Heap.single ((Md).val (.var .z) γ) ((Md).val (numT 0) γ) at hq
    refine ⟨(Md).val (numT 0) γ, ?_⟩
    simpa only [y, Model.val_var, Model.var] using hq

theorem region_total : Proven (regionTyping N k .tot .detNb) := by
  let p := inlined N k
  have d := toDer (direct_type (N := N) k)
  have h := schedule_type (ProtectedNames.original (inline_trial N k))
    (.subEffectReg d ⟨False.elim, False.elim, id⟩)
  have eq := Der.transReg (ProducerTest.normalize p.exactPre p.uniquePost trivial h)
    (.symmReg (ProducerTest.normalize p.exactPre p.uniquePost trivial d))
  exact .eqEffectReg (.narrowReg h (.arr (fun _ _ _ => trivial) (Fx.le_refl _))) eq
    (.forgetReg (.narrowReg d (.arr (fun _ _ _ => trivial) (Fx.le_refl _))))

theorem shifted_direct : Proven (wk Addr (.reg .tot (.arr .unit .top .one) (direct N k) (input N) Fx.detNb)) :=
  .narrowReg (toDer (BaseStructure.weaken (heapSubst N) (by decide) (fun _ => by decide) (by decide)
    (direct_type k) Addr)) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))

theorem shifted_program : (program N k).wk (A := Addr) = schedule (inlined N k).c.wk (direct N k).wk := by
  rfl

theorem region_nb : Proven (wk Addr (regionTyping N k .tot .nbOnly)) := by
  change Proven (.reg .tot _ (program N k).wk _ _)
  rw [shifted_program]
  exact schedule_type (endpoints N k).1 (.subEffectReg (shifted_direct k) ⟨False.elim, False.elim, id⟩)

theorem label_total : Proven (labelTyping N k .tot .detNb) :=
  (Abstraction.constant (region_total k)).mpr (.subEffectReg (region_nb k) (Fx.le_none _))

/-! ## One physical step exposes either branch without binding any name -/
private theorem schedule_step (r s : RTm Md Γ l .reg)
    (γ : (Md).env Γ) (w : Heap N) (b : Sum Unit Unit) :
    (Md).M.Step ((schedule r s).den γ) w ∅
      (b.elim (fun _ => r.den γ) (fun _ => s.den γ)) w := by
  let a : (Md).sig.Act := ⟨.inl SEOp.ch, PUnit.unit⟩
  let cont : Sum Unit Unit → (Md).T ((Md).lab l) :=
    fun t => t.elim (fun _ => r.den γ) (fun _ => s.den γ)
  have he : (schedule r s).den γ = Tree.node a cont := by
    unfold schedule
    rw [RTm.den]
    simp only [Model.val, Model.act, actT, Tree.op]
    erw [Tree.bind_node]
    apply congrArg (Tree.node a)
    funext z
    erw [Tree.ret_bind]
    cases z <;> simp only [RTm.den, Model.val, Model.var, cont, Sum.elim] <;> erw [RTm.den_wk, RTm.den_wk]
  refine ⟨a, cont, _, b, he, Std.step_ch PUnit.unit w, ?_, Finset.empty_subset _,
    ⟨_, (schedule r s).supports_den γ, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl⟩
  cases b with
  | inl _ => exact Or.inl rfl
  | inr _ => exact Or.inr rfl

variable {K M : LTyR (model N) Γ l} {m : Mode} {ε φ ψ : Fx}

private theorem schedule_same (hr : ValidReg .tot L r P φ) (hs : ValidReg .tot K s P ψ)
    (g : ValidReg m M (schedule r s) P ε) (e : ε.det) : AgreeReg r s P := by
  intro γ p hp f w j
  have a := ((hr γ).1.1 p hp f w j).1
  have b := ((hs γ).1.1 p hp f w j).1
  obtain ⟨dr, br⟩ := (hr γ).1.2 p hp f w j
  obtain ⟨ds, bs⟩ := (hs γ).1.2 p hp f w j
  have hi : (Md).M.NoInvent := Machine.withGhost_noInvent Std.noInvent Heap.w1
  obtain ⟨A, x, u, ea⟩ := Machine.exists_exit hi (r.supports_den γ) a br dr
  obtain ⟨B, y, v, eb⟩ := Machine.exists_exit hi (s.supports_den γ) b bs ds
  have det := ((g γ).2 .det e).1 p hp f w j
  have e1 := schedule_step r s γ w (.inl ())
  have e2 := schedule_step r s γ w (.inr ())
  refine Machine.out_eq_iff.mpr ⟨iff_of_false a b, fun _ => ⟨?_, iff_of_false dr ds⟩⟩
  intro o
  constructor
  · rintro ⟨D, _, _, hex, rfl⟩
    refine ⟨B, y, v, eb, ?_⟩
    simpa only [Finset.empty_union] using det.exits_eq (.step e1 hex) (.step e2 eb)
  · rintro ⟨D, _, _, hex, rfl⟩
    refine ⟨A, x, u, ea, ?_⟩
    simpa only [Finset.empty_union] using det.exits_eq (.step e2 hex) (.step e1 ea)

theorem schedule_agree (hr : Proven (.reg .tot L r P φ)) (hs : Proven (.reg .tot K s P ψ))
    (h : Proven (.reg m M (schedule r s) P ε)) (hd : ε.det) (a : Keys Γ) :
    AgreeReg (instrument a r) (instrument a s) (P.star (a.cells none)) := by
  have d := sound h a none Keys.permit
  have e : instrument a (schedule r s) = schedule (instrument a r) (instrument a s) := by
    simp only [schedule, instrument, instrumentOp, instrument_wk]
  rw [e] at d
  exact schedule_same (sound hr a _ Keys.permit) (sound hs a _ Keys.permit) d hd

theorem no_region_det (m : Mode) (ε : Fx) (hd : ε.det) :
    ¬ Proven (wk Addr (regionTyping N k m ε)) := by
  intro h
  change Proven (.reg m _ (program N k).wk _ ε) at h
  rw [shifted_program] at h
  have d := shifted_direct (N := N) k
  have eq := schedule_agree (endpoints N k).1 d h hd keys
  have e : (entry N).Entails (input N).wk := fun _ _ v => v.1
  let L : LTyR (model N) (Addr :: Params) (.arr .unit) := .arr .unit .top .one
  have t : ValidReg .tot (L.star (keys.cells (some 0))) (instrument keys (direct N k).wk)
      ((entry N).star (keys.cells (some 0))) (Fx.detNb.both .detNb) := by
    refine record (ValidReg.frame Heap.w1 (valid (Der.conseq d e)) (keys.cells (some 0))) ?_
    intro γ _ _ _ ⟨S, g⟩
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
    cases g x hx
  obtain ⟨γ, p⟩ := inhabited_entry (N := N)
  exact distinguish keys (changed k) t.forget p
    (eq.conseq (fun γ _ ⟨x, y, u, v, j⟩ => ⟨x, y, e γ u, v, j⟩))

end Proofs
end SSA.BasePreservation.InlineModel
