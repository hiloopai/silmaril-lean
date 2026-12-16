module

public import Silmaril.SSA.BasePreservation.FixBeta.Defs
import Silmaril.SSA.BasePreservation.Coarse.Thms
import Silmaril.Proofs.SSA.BasePreservation.Invariant.RoundTrip

/-! Adapt the release argument of `BasePreservation.Invariant` to
a projected exit. No typing premise is required for the unused back edge. -/

public section
noncomputable section

namespace SSA.BasePreservation.FixBeta.Proofs

open Nom Ref BaseStructure SepAlg Escape
open SSA.Std (model specs sig)
open Invariant renaming cell → owned
open Invariant (loc finish dispose entry emptyExit)
open Invariant.Proofs (drop_type cell_at unique dispose_wk)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}

private abbrev U : LTyR (model N) Γ finish := .arr .unit .top .one
private abbrev done : RTm (model N) Γ finish .reg := .app .stoup .unit
private abbrev drop (P : Assn (model N) Γ) : RTm (model N) Γ finish .reg :=
  .exhale .unit P.wk done
private abbrev see (P : Assn (model N) Γ) : RTm (model N) Γ finish .reg :=
  .observe .unit .top (drop P.wk)

private theorem dispose_type : Proven (.lab .tot U (dispose N (Γ := Γ)) (.arr loc (owned N) .detNb)) := by
  let P := owned N (Γ := Γ)
  have d : Proven (.reg .tot U (see P) P (Fx.one.both (Fx.detNb.both Fx.one))) := by
    refine .conseq (.observe (𝓔 := HeapTypicality.effects N) (L := U) (F := P) (ε := Fx.detNb.both Fx.one)
      .unit (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ?_) (fun _ w hw => ⟨emp, w, trivial, hw, join_comm (join_emp w)⟩)
    refine .conseq (drop_type (P := P.wk) (fun γ => unique γ.1)) ?_
    rintro _ _ ⟨⟨p, q, _, hq, hj⟩, _⟩
    exact ⟨q, p, hq, trivial, join_comm hj⟩
  exact .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb) (.subEffectReg d
    ⟨False.elim, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩⟩)

private theorem specialized :
    (see (owned N (Γ := loc :: Γ))).subst₁ (.var .z) = see (owned N) := by
  simp only [see, drop, done, RTm.subst₁, RTm.subst, Tm.subst]
  congr 2
  refine Assn.ext fun ⟨⟨⟨γ, a⟩, b⟩, c⟩ => ?_
  simp only [Assn.substS, Assn.map]
  rw [Model.substEnv_lift, Model.substEnv_lift, Model.substEnv_cons]
  simp only [Model.val, Model.var]
  ext w
  exact (cell_at _ a w).trans (cell_at γ a w).symm

private abbrev call (z : RTm (model N) (loc :: Γ) finish (.lab k)) :=
  RTm.app (.fst (.pair (dispose N) z)) (.var .z)

private theorem run (z : RTm (model N) (loc :: Γ) finish (.lab k)) :
    Proven (.reg .tot U (call z) (owned N) Fx.detNb) ∧ Proven (.eqReg U (call z) (drop (owned N)) (owned N)) := by
  let v : Tm sig .pure (loc :: Γ) loc := .var .z
  have hp : (owned N (Γ := Γ)).Entails ((owned N (Γ := loc :: Γ)).subst v) := by
    rintro ⟨γ, a⟩ w hw
    change w ∈ (owned N (Γ := loc :: Γ)).sat ((γ, a), (model N).val v (γ, a))
    simp only [v, Model.val, Model.var]
    exact (cell_at (N := N) _ a w).mpr ((cell_at γ a w).mp hw)
  have t := dispose_type (N := N) (Γ := loc :: Γ)
  obtain ⟨d, e⟩ := RootBeta.expand (.fst (dispose N) z) trivial t
  refine ⟨.conseq (.app d v (Fx.le_refl _)) hp, ?_⟩
  have h : Proven (.reg .tot U (.app (dispose N) v) (owned N) Fx.detNb) :=
    .conseq (.app t v (Fx.le_refl _)) hp
  obtain ⟨a, b⟩ := RootBeta.ValueStep.contract (.arrow (see (owned N)) v) h
  rw [specialized] at a b
  have c := (Coarse.contract_unit a).2
  have eq : (drop ((owned N (Γ := Γ)).wk (A := .unit))).subst₁ .unit = drop (owned N) := by
    simp only [drop, done, RTm.subst₁, RTm.subst, Tm.subst]
    congr 1
    refine Assn.ext fun ⟨γ, x⟩ => ?_
    simp only [Assn.substS, Assn.map]
    rw [Model.substEnv_lift, Model.substEnv_cons, Model.substEnv_id]
    rfl
  rw [eq] at c
  exact .transReg (.conseqEq (.congApp e (fun _ => rfl)) hp) (.transReg b c)

private theorem determinate : ∀ γ, (((owned N (Γ := Γ)).wk (A := .unit)).fam γ).Determinate := by
  intro γ w p u q v x y hj hk hu hv
  obtain rfl := unique γ hu hv
  exact ⟨rfl, join_cancel hj hk⟩

private theorem round_trip (z : RTm (model N) (loc :: Γ) finish (.lab k)) :
    Proven (.reg .tot (emptyExit N) (.inhale loc (owned N) (call z)) .emp Fx.one) := by
  have avail : (owned N (Γ := Γ)).Avail := by
    intro γ w
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset w.dom
    exact ⟨a, _, (cell_at γ a _).mpr rfl, _, Heap.join_single ha _⟩
  obtain ⟨enter, eq⟩ := run z
  have h : ((owned N (Γ := Γ)).star .emp).Entails (owned N) := by
    rw [Std.star_emp]
    exact fun _ _ hw => hw
  have e := Der.congInhale (L := U) (F := .emp) (.conseqEq eq h)
  have d := Der.inhaleTotal (𝓔 := HeapTypicality.effects N) (L := U) (F := .emp)
    (ε := Fx.detNb) avail (.conseq enter h)
  have hd := Der.forgetReg (drop_type (unique (N := N) (Γ := Γ)))
  have out : Proven (.reg .part (U (N := N) (Γ := Γ)) done .emp Fx.one) :=
    .conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial)
  have q := Der.inhale (𝓔 := HeapTypicality.effects N) (L := U) (F := .emp)
    (ε := Fx.detNb.both Fx.one) (P := owned N (Γ := Γ))
    (.conseq hd (fun _ _ ⟨p, f, hp, _, hj⟩ => ⟨p, f, hp, trivial, hj⟩))
  have cancel := Der.inhaleExhale done avail determinate q out
  have trip := Der.eqEffectReg d (.transReg e cancel) out
  have keep := Der.roInv trip trivial .emp .emp Fx.one
  refine .subEffectReg (.narrowReg (.conseq keep (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩))
    (.arr ?_ (Fx.one_le _))) (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))
  rintro _ w ⟨p, q, ⟨_, rfl⟩, rfl, hj⟩
  exact join_func hj (join_emp _)

theorem projected (z : RTm (model N) Γ finish (.lab k)) :
    Proven (.lab .tot (emptyExit N) ((entry N).ssubst (.fst (.pair (dispose N) z)))
      (.arr loc (owned N) Fx.detNb)) := by
  simp only [entry, Invariant.receiver, RTm.ssubst, RTm.wk, RTm.ren]
  refine .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb) ?_
  have h := round_trip (((z.wk (A := loc)).wk (A := .unit)).wk (A := loc))
  have d := Der.exhale (𝓔 := HeapTypicality.effects N) (L := emptyExit N) (F := .emp) (ε := Fx.one)
    .unit (determinate (Γ := Γ)) (.conseq h (fun _ _ hw => hw.1))
  have ed : (((dispose N (Γ := Γ)).wk (A := loc)).wk (A := .unit)).wk (A := loc) = dispose N := by
    rw [dispose_wk, dispose_wk, dispose_wk]
  unfold RTm.wk at ed
  rw [ed]
  exact .subEffectReg (.conseq d (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩))
    ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

end SSA.BasePreservation.FixBeta.Proofs
