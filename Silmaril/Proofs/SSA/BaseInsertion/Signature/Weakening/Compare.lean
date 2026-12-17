module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Weakening.Typed

/-! # Replace the producers and the scheduler at one private return

For Neel Krishnaswami’s *ssa-v2*, §4.10. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section
namespace SSA.BaseInsertion.Signature.Weakening.Proofs
open Ref Nom SepAlg BaseStructure Conservativity.Sequential
open Signature.Proofs (withReserve)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {sp : Spec (Std.model N) .alloc}
local notation "Md" => model N
local notation "Ef" => effects N
local notation "D" => Der (withReserve sp) Ef
local notation "Exit" => LTyR.arr (I := model N) (Γ := Γ) value Assn.emp Fx.one
local notation "Fresh" => LTyR.arr (I := model N) (Γ := Γ) value (privateReturn N) Fx.one
variable {c : RTm (model N) Γ (.arr value) .reg} {ε : Fx}

private theorem relax (d : D (.reg .tot Fresh c .emp ε)) : D (.reg .tot Exit c .emp ε) :=
  .narrowReg d (.arr (fun _ _ ⟨_, h, _⟩ => h.2) (Fx.le_refl _))

private theorem id_stoup {l : sig.LTy} {i : sig.CTy} (r : RTm Md Γ l i) : r.ssubst .stoup = r := by
  induction r <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private theorem normalize (d : D (.reg .tot Fresh c .emp ε)) (hn : ε.nb) :
    D (.eqReg Exit c (RTm.specTm .emp (chosen N)) .emp) := by
  let u := RTm.exit (I := Md) (Γ := value :: Γ) (.var .z)
  have eta : D (.lab .part Exit (.lam u) Exit) :=
    .lam (𝓔 := Ef) (ε := Fx.one) (.app .stoup (.var .z) (Fx.le_refl _))
  have t := Der.forgetReg (relax d)
  have a := Der.congSletReg (Der.arrEta (t := .stoup) eta .stoup) t.reflReg
  have b := Der.stoupBetaReg (Der.sletReg .stoup t) ((id_stoup c).symm ▸ t)
  rw [id_stoup] at b
  have s : D (.reg .part Exit (RTm.specTm .emp (chosen N (Γ := Γ))) (.star .emp .emp)
      (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one)))) := by
    refine .exhale (𝓔 := Ef) (ε := Fx.detNb.both (Fx.none.both Fx.one)) .unit ?_ ?_
    · rintro γ w p q p' q' a b j k rfl rfl
      exact ⟨rfl, join_cancel j k⟩
    · refine .new (𝓔 := Ef) (ε := Fx.none.both Fx.one) (.inhale (𝓔 := Ef) (ε := Fx.one) ?_)
      refine .conseq (.app .stoup (.var .z) (Fx.le_refl _)) ?_
      rintro _ w ⟨_, _, ⟨_, rfl⟩, ⟨⟨rfl, _⟩, _⟩, hj⟩
      exact join_func hj (join_emp _)
  have e := Der.replace (F := .emp) (Q := chosen N) u d hn
    (fun _ _ ha _ hb => ha.trans hb.symm)
    ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm, fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩
    (fun x => ⟨x, rfl⟩) (ε := ε) (by rw [Std.star_emp]; exact .sletReg eta t) s
  rw [Std.star_emp] at e
  exact .transReg (.symmReg (.transReg a b)) e

variable (d : Der (withReserve sp) (effects N) (.reg (Γ := Γ) .tot (.arr value (privateReturn N) .one)
  (embed (model N) indirect) .emp Fx.detNb))

include d in
theorem compare : D (.eqReg (Γ := Γ) Exit (embed Md indirect) (embed Md direct) .emp) :=
  .transReg (normalize d trivial) (.symmReg (normalize (direct_fresh sp) trivial))

private abbrev branchFx := (Std.actFx .ch).both (Fx.detNb.both Fx.detNb)

private theorem schedule_type {L : LTyR Md Γ (.arr value)}
    (di : D (.reg .tot L (embed Md indirect) .emp Fx.detNb))
    (dd : D (.reg .tot L (embed Md direct) .emp Fx.detNb)) :
    D (.reg .tot L (embed Md scheduled) .emp branchFx) := by
  let B : sig.Ty := .sum .unit .unit
  have bit (b : (Md).ty B) : supp (𝔸 := N) b = ∅ :=
    Finset.subset_empty.mp (supp_subset (by intro π _; cases b <;> rfl))
  have lift (r : RTm Md Γ (.arr value) .reg) (p : D (.reg .tot L r .emp Fx.detNb)) :=
    weaken_nameFree (effectSubst N) (weaken_nameFree (effectSubst N) p B bit) .unit (fun _ => SSA.Std.supp_punit _)
  refine .conseq (.op (Sg := withReserve sp) (𝓔 := Ef) (f := .builtin .ch)
    (F := .emp) (ε := Fx.detNb.both Fx.detNb) .unit .unit ?_) ?_
  · refine .conseq (.case (𝓔 := Ef) (ε := Fx.detNb) (ε' := Fx.detNb) (P := .emp) ?_ ?_) ?_
    · exact .conseq (lift _ di) (fun _ _ h => h.1)
    · exact .conseq (lift _ dd) (fun _ _ h => h.1)
    · rintro γ w ⟨p, q, rfl, rfl, j⟩
      exact join_func j (join_emp _)
  · exact fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩

include d in
theorem deterministic : D (.reg (Γ := Γ) .tot Exit (embed Md scheduled) .emp Fx.detNb) := by
  have h := schedule_type d (direct_fresh sp)
  have e := Der.transReg (normalize h ⟨trivial, trivial, trivial⟩) (.symmReg (normalize d trivial))
  exact .eqEffectReg (relax h) e (.forgetReg (relax d))

include d in
theorem compare_labels (φ : Fx) :
    D (.eqLab (Γ := Γ) Exit (.lam (embed Md indirect)) (.lam (embed Md direct)) (.arr .unit .emp φ)) :=
  .congLam (weaken_nameFree (effectSubst N) (compare d) .unit (fun _ => SSA.Std.supp_punit _))

include d in
theorem deterministic_label :
    D (.lab (Γ := Γ) .tot Exit (.lam (embed Md scheduled)) (.arr .unit .emp Fx.detNb)) :=
  .lam (𝓔 := Ef) (ε := Fx.detNb) (weaken_nameFree (effectSubst N) (deterministic d) .unit (fun _ => SSA.Std.supp_punit _))

/-- The old exit can always be met. The hidden witness need only be
fresh for the empty source context. -/
theorem indirect_emp :
    Der (specs N) Ef (.reg (Γ := Γ) .tot Exit (embed Md indirect) .emp Fx.detNb) := by
  apply copy_type BaseStructure.Weakening.alloc _ (.s .z) .unit (fun _ => rfl)
  rintro γ a b w _ (h | ⟨c, h⟩) <;> exact ⟨_, h, rfl⟩

theorem direct_emp : Der (specs N) Ef (.reg (Γ := Γ) .tot Exit (embed Md direct) .emp Fx.detNb) :=
  relax (direct_fresh BaseStructure.Weakening.alloc)

theorem weakened_nb (A : sig.Ty) :
    Der (specs N) Ef (wk A (regionTyping N .tot Fx.nbOnly)) ∧
    Der (specs N) Ef (wk A (labelTyping N .tot Fx.nbOnly)) := by
  have d' := schedule_type (sp := BaseStructure.Weakening.alloc) (Γ := [A])
    (indirect_emp (N := N)) direct_emp
  have t := Der.subEffectReg (ε' := Fx.nbOnly) d' ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial, trivial⟩⟩
  exact ⟨t, .lam (𝓔 := Ef) (ε := Fx.nbOnly) (weaken_nameFree (effectSubst N) t .unit (fun _ => SSA.Std.supp_punit _))⟩

theorem exact_repair (A : sig.Ty) (φ : Fx) :
    Der (exactSpecs N) Ef (wk A (equation N)) ∧
    Der (exactSpecs N) Ef (wk A (labelEquation N φ)) ∧
    Der (exactSpecs N) Ef (wk A (regionTyping N .tot Fx.detNb)) ∧
    Der (exactSpecs N) Ef (wk A (labelTyping N .tot Fx.detNb)) := by
  rw [← exact_sg]
  have t := indirect_exact (Γ := [A]) (N := N)
  exact ⟨compare t, compare_labels t φ, deterministic t, deterministic_label t⟩

end SSA.BaseInsertion.Signature.Weakening.Proofs
