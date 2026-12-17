module

public import Silmaril.Proofs.SSA.HeapGhostLowering.Inputs
import Silmaril.SSA.RuleCorrespondence.Derived
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! Refill a cell with arbitrary contents and immediately free it.
Use a word selector for the old contents, including pointers. -/

public section
namespace SSA.HeapGhostLowering.Example.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Standard BasePreservation Escape AllocationCongruence ObservationRelay
open Silmaril.SSA.SpawnLaws (NoInhale)

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig}
local notation "S" => RuleCorrespondence.baseSpecs N
local notation "E" => HeapTypicality.effects N

private theorem dispose {l : sig.LTy} {L : LTyR (model N) Δ l} {t : RTm (model N) Δ l .reg}
    (a : Tm sig .pure Δ Addr) (d : WithHeap (.reg .tot L t .emp Fx.nbOnly)) :
    WithHeap (.reg .tot L (RTm.havoc (ptAny a) (.op .free a t.wk)) (ptAny a) Fx.nbOnly) := by
  let U := ptAny (𝔸 := N) a
  let r := RTm.op (I := model N) .free a t.wk
  have x : WithHeap (.reg .tot L r (U.star .emp) (Fx.detNb.both Fx.nbOnly)) := by
    refine .op (𝓔 := E) (Sg := S) (f := .free) (ε := Fx.nbOnly) a .unit ?_
    change WithHeap (.reg .tot L.wk t.wk (Assn.emp.star Assn.emp) Fx.nbOnly)
    rw [emp_star]
    exact weaken_nameFree (heapSubst N) d .unit supp_punit
  have b := weaken_nameFree (heapSubst N) (weaken_nameFree (heapSubst N) x .unit supp_punit) .unit supp_punit
  have y : WithHeap (.reg .tot L (RTm.havoc U r) (U.star .emp) Fx.none) := by
    refine HeapGhostLowering.Proofs.dropFlags (.refillTotal (𝓔 := E) (ε := Fx.detNb.both Fx.nbOnly)
      .unit (fun γ => ptAnyF_determinate ((model N).val a γ)) ?_ (.conseq b (fun _ _ w => w.1)))
    exact fun _ p hp _ u j => ⟨(), p, hp, u, j⟩
  have e := RuleCorrespondence.derive (.havocFree a t) y x
  have h := Der.eqEffectReg y e (.forgetReg x)
  rw [star_emp] at h
  exact .subEffectReg h ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩

private theorem disposeSub {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Δ l}
    (σ : Subst Γ Δ) (a : Tm sig .pure Γ Addr) (t : RTm (model N) Γ l .reg)
    (d : WithHeap (.reg .tot L (t.subst σ) .emp Fx.nbOnly)) :
    WithHeap (.reg .tot L ((RTm.havoc (ptAny a) (.op .free a t.wk)).subst σ)
      ((ptAny a).substS σ) Fx.nbOnly) := by
  rw [subst_havoc, ptAny_substS, RTm.subst, subst_wk]
  exact dispose _ d

variable (N : Type) [DecidableEq N] [Infinite N]

theorem reduction : Lowers (program N) (body N) :=
  .single (.head (.exchange (.free _ _)))

theorem plain : NoInhale (body N) := by trivial

theorem typed (σ : Subst [Addr] Δ) :
    WithHeap (.reg .tot (.arr .unit (freshExit ((code N).Q.substS σ.lift.lift)) .one)
      ((program N).subst σ) ((input N).substS σ) Fx.nbOnly) := by
  let p := HeapWeakening.Example.code N
  have x := (HeapWeakening.Checked.of_noReplace (HeapWeakening.Example.typing N)).substitute σ
  simp only [Parameters.Code.typing, subst, ctx, csubst] at x
  have d := HeapWeakening.strong (p := p) σ (fun _ _ k => k) (.inl (relayed_of_noInhale (by trivial))) x
  rw [relay_subst] at d
  exact disposeSub σ (.var .z) (relay true p.c) d

theorem sliceTyping (σ : Subst [Addr] Δ) : WithHeap (subst (heapSubst N) (code N).typing σ) := by
  simp only [Parameters.Code.typing, subst, ctx, csubst]
  refine .conseq (.narrowReg (typed N σ) (.arr (target_subset σ) (Fx.le_refl _))) ?_
  exact fun _ _ h => ⟨_, h⟩

theorem rejected : ¬ Ready (code N) (relay true (program N)) := by
  rintro (h | ⟨_, no⟩)
  · cases h.1
  · let a : N := Classical.choice inferInstance
    exact no ((), a) ⟨_, rfl⟩ (HeapWeakening.Example.isolated N ((), a))

theorem not_exact : ¬ HeapTypicality.Exact (input N) := by
  intro h
  let γ : (model N).env [Addr] := ((), Classical.choice (inferInstance : Nonempty N))
  let a := (model N).val (.var .z) γ
  have e : Heap.single a (.num 0) = Heap.single a (.num 1) := h γ ⟨.num 0, rfl⟩ ⟨.num 1, rfl⟩
  have v := congrArg (fun w : Heap N => w.val a) e
  simp [Heap.single, Heap.set] at v

theorem unconfined : ¬ Footprints.Known (((input N).wk (A := .unit)).wk (A := .unit)) := by
  intro h
  let a : N := Classical.choice inferInstance
  let δ : (model N).env [.unit, Addr] := (((), a), ())
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) δ)
  apply hb ((h δ () (Heap.single ((model N).val (.var .z) δ.1) (.name b)) ⟨_, rfl⟩).2 ?_)
  rw [Heap.supp_single, Val.supp_name]
  simp

private abbrev Word : sig.Ty := .base .val

-- One word is enough to describe the entire owned singleton.
private noncomputable def slice : Assn (model N) [Word, Addr] :=
  pt ((Tm.var .z : Tm sig .pure [Addr] Addr).wk) (.var .z)

private theorem covers : (slice N).ex = input N := by
  ext γ w
  change (∃ y, w ∈ (slice N).sat (γ, y)) ↔ _
  simp only [input, mem_ptAny, slice, mem_pt]
  apply exists_congr
  intro y
  erw [Ref.val_var_z, Model.val_wk']

theorem comparison (σ : Subst [Addr] Δ) :
    WithHeap (.eqReg (.arr .unit .top .one) ((program N).subst σ)
      (RTm.specTm ((input N).substS σ) ((code N).Q.substS σ.lift.lift)) ((input N).substS σ)) := by
  let τ := Subst.ofRen (Ren.wk (Γ := [Addr]) (A := Word))
  let Q := (code N).Q.ren (Ren.wk (A := Word)).lift.lift
  have q : (code N).Q.substS (τ.comp σ.lift).lift.lift = Q.substS σ.lift.lift.lift := by
    simp only [Subst.lift_comp, ← Assn.substS_substS, τ, Subst.lift_ofRen, Assn.substS_ofRen, Q]
  have d := typed N (τ.comp σ.lift)
  erw [q, ← subst_subst, ← Assn.substS_substS, ← wk_eq_subst, subst_wk,
    Assn.substS_ofRen, ← Assn.wk_eq_ren] at d
  refine HeapGhostLowering.Proofs.indexed σ (covers N) (fun _ _ a _ b => a.trans b.symm)
    (fun γ => ptAnyF_determinate ((model N).val (.var .z) γ)) (code N).uniquePost (reduction N) (plain N)
    (.conseq (.narrowReg d (.arr (target_subset σ.lift) (Fx.le_refl _))) ?_)
  rw [← covers]
  exact fun γ _ k => ⟨((model N).substEnv σ.lift γ).2, k⟩

end SSA.HeapGhostLowering.Example.Proofs
