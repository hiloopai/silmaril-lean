module

public import Silmaril.SSA.ResetSeparation.Defs

/-!
# A separating signature for defined M9

Neel Krishnaswami, ssa-v2 (80df7eaef18731316a51ccf036a32b6eb662b033),
base §4.9 and theory §3.12. See NOTICES/KrishnaswamiSSA.
New construction. The extra equation concerns only a single finite round.
-/

@[expose] public section

namespace SSA.ResetSeparation
open Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

noncomputable section
variable {Γ : Ctx sig}

theorem precise : Silmaril.SSA.FixIgnores.Precise (Q (Γ := Γ)) := by
  intro γ w a p b q x y h k hp hq
  exact ⟨rfl, (occupied h hp).1.trans (occupied k hq).1.symm⟩

theorem unavailable (A : sig.Ty) (γ : I.env Γ) : ¬ (Q (Γ := A :: Γ)).Avail := by
  intro h
  obtain ⟨_, _, hp, _, hj⟩ := h γ .red
  cases (occupied hj hp).1

theorem room (A : sig.Ty) (x : I.ty A) : (Q (Γ := Γ)).Room (Q (Γ := A :: Γ)) :=
  fun _ p h _ w j => ⟨x, p, h, w, j⟩

private theorem arg (x : I.ty .unit) : supp (𝔸 := ℕ) x = ∅ :=
  Std.supp_punit x

private theorem id_subst {B : sig.CTy} {l : sig.LTy} (r : RTm I Γ l B) :
    r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all [RTm.subst, Subst.lift_id, Assn.substS_id, Tm.subst_id]

theorem premise : Der sg E (.eqLab (R (Γ := [])) (onBack Q t) (hv Q (onBack Q t)) M) := by
  apply Der.congLam
  have e := Der.ax (Sg := sg) (𝓔 := E) (Subst.id [.unit]) .emp Schema.round
  simpa only [LTyR.substS_id, Assn.substS_id, id_subst, Std.star_emp,
    LTyR.star_emp, after] using e

variable (Sg : Specs I)

private theorem body (u : RTm I Γ (.prod L L) (.lab (.prod L L)))
    (hu : Der Sg E (.lab .part R u R)) :
    Der Sg E (.reg .part R (code.ssubst u) (Assn.emp.star Q) Fx.none) := by
  unfold code
  rw [RTm.ssubst]
  rw [Std.emp_star]
  refine Der.subEffectReg (ε := E.seq E.exhale (E.seq E.inhale (E.join Fx.none Fx.none)))
    ?_ (Fx.le_none _)
  apply Der.conseq (P := ((Q (Γ := .unit :: Γ)).subst .unit).star .emp)
  · apply Der.exhale .unit precise
    apply Der.conseq (P := Assn.emp)
    · rw [RTm.ssubst]
      apply Der.inhale
      rw [RTm.ssubst]
      have h₁ := BaseStructure.weaken_nameFree substEff hu .unit arg
      have h₂ := BaseStructure.weaken_nameFree substEff h₁ Bit Std.supp_choice
      have h₃ := BaseStructure.weaken_nameFree substEff h₂ .unit arg
      change Der Sg E (.lab .part R.wk.wk.wk u.wk.wk.wk (.prod M M)) at h₃
      apply Der.case
      · exact (Der.app h₃.fst .unit (Fx.le_none _)).conseq fun _ _ h => by
          obtain ⟨q,f,hq,hf,hj⟩ := h.1
          exact ⟨f,q,hf,hq,join_comm hj⟩
      · exact (Der.app h₃.snd .unit (Fx.le_none _)).conseq fun _ _ h => by
          obtain ⟨q,f,hq,hf,hj⟩ := h.1
          exact ⟨f,q,hf,hq,join_comm hj⟩
    · exact fun _ _ h => h.1
  · rw [Std.star_emp]
    exact fun _ _ h => h

theorem typed_round : Der Sg E (.lab .part (R (Γ := Γ)) t M) :=
  Der.lam (Sg := Sg) (𝓔 := E) (L := R) (A := .unit) (ε := Fx.none)
    (body Sg .stoup Der.stoup)

theorem typed_back : Der Sg E (.lab .part (R (Γ := Γ)) (onBack Q t) M) := by
  have h : Der Sg E (.lab .part (R (Γ := Γ))
      (.pair (.fst .stoup) (hv Q (.snd .stoup))) R) :=
    .pair Der.stoup.fst (ResourceLaws.hv_of_typed substEff precise arg Der.stoup.snd)
  exact Der.lam (Sg := Sg) (𝓔 := E) (L := R) (A := .unit) (ε := Fx.none)
    (body Sg _ (BaseStructure.weaken_nameFree substEff h .unit arg))

theorem defined :
    Der Sg E (.lab .part (M (Γ := Γ)) loop M) ∧
    Der Sg E (.lab .part (M (Γ := Γ)) (hv Q loop) M) := by
  have d : Der Sg E (.lab .part (M (Γ := Γ)) loop M) := .fix .stoup (typed_round Sg)
  exact ⟨d, ResourceLaws.hv_of_typed substEff precise arg d⟩

private theorem supp_token (w : Token) : supp (𝔸 := ℕ) w = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))

theorem w1 : NomSepAlg.W1 ℕ Token := by
  intro h g w _
  simp only [supp_token, Finset.empty_union]

theorem w2 : NomSepAlg.W2 ℕ Token := fun _ _ _ _ _ h _ _ _ _ => h

private theorem res_empty (o : Res ℕ (I.ty Bit × Token)) : supp (𝔸 := ℕ) o = ∅ := by
  obtain ⟨B, ⟨y, h⟩, rfl, _⟩ := Res.exists_rep_disjoint o ∅
  rw [Res.supp_mk, supp_prod, Std.supp_choice, supp_token, Finset.empty_union, Finset.empty_sdiff]

theorem noInvent : machine.NoInvent := by
  rintro ⟨_, _⟩ w O _ o _
  exact (res_empty o).subset.trans (Finset.empty_subset _)

theorem equivariant : machine.Equivariant := by
  rintro π ⟨f, x⟩ w
  change machine.step ⟨f, x⟩ w = (machine.step ⟨f, x⟩ w).map _
  cases machine.step ⟨f, x⟩ w with
  | none => rfl
  | some O =>
    change some O = some ((π • ·) '' O)
    have hh (o : Res ℕ ((actSigOf sig base).Ret f × Token)) : π • o = o := by
      apply smul_eq_of_fixes_supp
      intro a ha
      exact (Finset.notMem_empty a ((res_empty o).subset ha)).elim
    exact congrArg some ((Set.image_id O).symm.trans (congrArg (· '' O) (funext hh).symm))

/-- Use a separate, equation-free signature for the validity check. -/
def bare : Specs I := { sg with ax := fun _ _ _ _ => False }

theorem bare_sound {j : Judg I E} (d : Der bare E j) : j.Valid :=
  Der.sound (Sg := bare) equivariant noInvent w1 w2 (fun _ _ _ _ h => False.elim h)
    (fun _ _ _ _ h => False.elim h) d

private theorem valid_body {r : RTm I [.unit] (.prod L L) .reg}
    (d : Der bare E (.lab .part (R (Γ := [])) (.lam r) M)) :
    ValidReg .part R.wk r (Assn.emp.star Q) Fx.none := by
  apply validReg_none_iff.mpr
  have h : ValidLab .part R (.lam r) M := bare_sound d
  rintro ⟨γ,u⟩
  rw [LTyR.post_wk]
  exact h.typ γ u

private theorem agrees :
    AgreeReg after (RTm.havoc Q (.app (onBack Q t).wk (.var .z))) (Assn.emp.star Q) := by
  rw [Std.emp_star]
  rintro ⟨γ,u⟩
  rw [RTm.den_havoc, Model.havocT, Tree.bind_assoc]
  have eq : (RTm.app (onBack Q t).wk (.var .z)).den (γ,u) = after.den (γ,u) := by
    rw [RTm.den, RTm.den_wk]
    rfl
  rw [eq]
  let tail : RTm I [.unit, .unit] (.prod L L) .reg :=
    (RTm.inhale Bit Q (.case (.var .z) (.app (.fst .stoup) .unit)
      (.app (.snd .stoup) .unit))).ssubst
      (RTm.pair (.fst .stoup) (hv Q (.snd .stoup)) :
        RTm I [] (.prod L L) (.lab (.prod L L))).wk.wk
  have start : after.den (γ,u) = (I.exhale .unit (((Q (Γ := [.unit])).wk (A := .unit)).fam (γ,u))).bind
      (fun _ => tail.den ((γ,u),.unit)) := by rfl
  rw [start]
  exact (ResourceLaws.discard_refill (I := I) (Γ := [.unit]) (P := Q) (Q := Q) (R := Q)
    equivariant noInvent w1 w2 (γ,u) precise precise (fun _ _ h => h)
    (room .unit .unit) (tail.supports_den ((γ,u),.unit))).symm

theorem schema_valid {l : sig.LTy} {J : LTyR I Γ l} {r u : RTm I Γ l .reg} {P : Assn I Γ}
    (h : Schema J r u P) : EqReg J r u P := by
  cases h
  have d := typed_back bare (Γ := [])
  exact ⟨valid_body d, valid_body (ResourceLaws.hv_of_typed substEff precise arg d), agrees⟩

theorem nominal_sound {j : Judg I E} (d : Der sg E j) : j.Valid :=
  Der.sound (Sg := sg) equivariant noInvent w1 w2 (fun _ _ _ _ h => False.elim h)
    (fun _ _ _ _ h => schema_valid h) d

end
end SSA.ResetSeparation
