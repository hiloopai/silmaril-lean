module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Draw
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Conflict
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Redirect

/-!
# The redirected producer returns exactly the hidden address

Use an exact contract only to analyze the redirected computation on
Neel Krishnaswami's heap machine.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.RecordTests.Proofs

open Nom Ref SepAlg
open Signature.Proofs (val_ptr takeFx produceFx withReserve exact_sound)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

theorem suspend (r : RTm (model N) Γ finish .reg) :
    external (.lam r.wk : RTm (model N) Γ finish (.lab finish)) = .lam (external r).wk := by
  change RTm.lam (redirect (.s .z) (r.wk.ren Ren.wk.lift)) = _
  rw [← BaseStructure.subst_ofRen, ← Subst.lift_ofRen, BaseStructure.subst_wk,
    BaseStructure.subst_ofRen, Signature.Proofs.redirect_wk]
  rfl

private abbrev dropTarget : Ren (loc :: loc :: loc :: Γ) (loc :: loc :: loc :: loc :: Γ) :=
  Ren.wk.lift.lift.lift

private theorem skip (γ : (model N).env Γ) (a b c y : N) :
    (model N).renEnv dropTarget ((((γ, a), b), c), y) = (((γ, b), c), y) := by
  unfold dropTarget
  rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk]

private theorem det_drop : ∀ δ : (model N).env (loc :: loc :: loc :: Γ),
    ((release.ren dropTarget).fam δ).Determinate := by
  rintro ⟨⟨⟨γ, a⟩, b⟩, c⟩ w p q p' q' x y j k hx hy
  simp only [Assn.ren, Assn.map, Assn.fam] at hx hy
  rw [skip] at hx hy
  exact determinate ((γ, b), c) j k hx hy

/-- Both redirected computations still type in the original weak table.
No freshness promise is needed for the endpoint typings. -/
theorem external_draw (s : Source) :
    Der (specs N) (effects N) (.reg .part (.arr loc .top .none)
      (external (draw (Γ := Γ) s)) .emp Fx.none) := by
  cases s with
  | direct =>
    refine .subEffectReg (.new (𝓔 := effects N) (ε := Fx.none) ?_) (Fx.le_none _)
    exact .conseq (.app .stoup (.var .z) (Fx.le_refl _)) (fun _ _ _ => trivial)
  | «opaque» =>
    have hr : Der (specs N) (effects N) (.reg .tot (.arr loc .top .one)
        (external (draw (Γ := Γ) .opaque)) .emp (Fx.detNb.both produceFx)) := by
      refine .new (𝓔 := effects N) (ε := produceFx) (.conseq
        (.op (Sg := specs N) (𝓔 := effects N) (f := .reserve) (F := .emp)
          (ε := takeFx) (ptr (.s .z)) .unit ?_)
        (fun _ w hw => ⟨emp, w, rfl, hw.1, join_comm (join_emp w)⟩))
      refine release_type (release.ren dropTarget) det_drop _ _ ?_
      rintro ⟨⟨⟨γ, a⟩, b⟩, c⟩ w ⟨p, _, hp, rfl, hj⟩
      rw [join_func hj (join_emp p)]
      have he : ∃ y, p = Heap.single c (Val.name y) := hp.elim
        (fun h => ⟨a, by rw [val_ptr] at h; simpa only [Model.var] using h⟩) id
      obtain ⟨y, hy⟩ := he
      let z := if y ∈ supp γ then b else y
      refine ⟨z, ?_, trivial⟩
      change p ∈ release.sat ((model N).renEnv dropTarget ((((γ, a), b), c), z))
      rw [skip]
      exact ⟨y, hy, rfl⟩
    refine .subEffectReg (.forgetReg (.narrowReg (hr.thenReg Fx.none)
      (.arr (fun _ _ _ => trivial) ?_))) (Fx.le_none _)
    exact ⟨fun g => g.2, fun g => g.2, fun g => g.2⟩

private theorem exact_type :
    Der (withReserve Std.allocSpec) (effects N)
      (.reg .tot (.arr loc (result (Γ := Γ)) .one)
        (external (draw .opaque)) (.and .emp .fresh) (Fx.detNb.both produceFx)) := by
  let F := (Assn.and .emp .fresh : Assn (model N) (loc :: Γ))
  refine .new (𝓔 := effects N) (ε := produceFx) (.conseq
    (.op (Sg := withReserve Std.allocSpec) (𝓔 := effects N) (f := .reserve)
      (F := F.wk) (ε := takeFx) (ptr (.s .z)) .unit ?_)
    (fun _ w hw => ⟨emp, w, rfl, hw.1, join_comm (join_emp w)⟩))
  refine release_type (release.ren dropTarget) det_drop _ _ ?_
  rintro ⟨⟨⟨γ, a⟩, b⟩, c⟩ w ⟨p, _, hp, ⟨rfl, ha⟩, hj⟩
  rw [join_func hj (join_emp p)]
  change Disjoint (supp (𝔸 := N) (a : N)) (supp γ) at ha
  rw [Nom.supp_name, Finset.disjoint_singleton_left] at ha
  refine ⟨a, ?_, ?_⟩
  · change p ∈ release.sat ((model N).renEnv dropTarget ((((γ, a), b), c), a))
    rw [skip]
    refine ⟨a, ?_, (ite_eq_right ha).symm⟩
    change p = Heap.single c ((model N).val (ptr (.s .z)) ((γ, a), b)) at hp
    rw [val_ptr] at hp
    simpa only [Model.var] using hp
  · refine ⟨?_, rfl⟩
    change a = (model N).val (Γ := loc :: Γ) (.var .z) (γ, a)
    simp only [Model.val, Model.var]

/-- Against *any* frame, the producer cannot diverge. For each
representative fresh for the parameters and frame the heap is unchanged. -/
theorem aimed (γ : (model N).env Γ) (a : N) (ha : a ∉ supp γ) (w : Heap N) :
    let c := (external (draw .opaque)).den (γ, a)
    ¬ (model N).M.Diverges c w ∧
      ∀ B x u, (model N).M.Exits c w B x u → Disjoint B (supp w ∪ supp (γ, a)) → x = a ∧ u = w := by
  have d := exact_sound (exact_type (N := N) (Γ := Γ))
  have h := d (γ, a)
  have hp : emp ∈ (Assn.and .emp .fresh : Assn (model N) (loc :: Γ)).sat (γ, a) :=
    ⟨rfl, by change Disjoint (supp (𝔸 := N) a) (supp γ); rwa [Nom.supp_name, Finset.disjoint_singleton_left]⟩
  have j := join_comm (join_emp w)
  refine ⟨(h.1.2 emp hp w w j).1, ?_⟩
  intro B x u he hb
  obtain ⟨p, k, eq, rfl⟩ := h.triple.exits ((LTyR.arr loc result Fx.one).supports_post (γ, a))
    hp j he hb
  refine ⟨?_, join_func k j⟩
  change x = (model N).val (Γ := loc :: Γ) (.var .z) (γ, a) at eq
  simpa only [Model.val, Model.var] using eq

end SSA.BaseInsertion.Signature.RecordTests.Proofs
