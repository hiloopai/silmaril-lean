module

public import Silmaril.SSA.AddressSimulation.Insert.Thms
import Silmaril.Proofs.SSA.AddressSimulation.Insert

/-! Factor the entry havoc in Neel Krishnaswami's base proof system.
The two factors have different entry invariants. -/

public section

namespace SSA.AddressSimulation.Proofs

open ResetSimulation Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := N) x = ∅)

private theorem swap {P Q : Assn I Γ} : (P.star Q).Entails (Q.star P) :=
  fun _ _ ⟨p, q, hp, hq, j⟩ => ⟨q, p, hq, hp, join_comm j⟩

private theorem apply_top {m : Mode} {φ : Fx} {ε : E.E (A :: Γ)}
    (d : Der Sg E (.lab m (L.wk (A := A)) u.wk (LTyR.arr A P φ).wk)) (h : φ.le (E.fx ε)) :
    Der Sg E (.reg m L.wk (.app u.wk (.var .z)) P ε) := by
  refine (Der.app d (.var .z) h).conseq ?_
  rintro ⟨γ, x⟩ w h'
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using h'

include g hA in
theorem jump {m : Mode} (d : Der Sg E (.lab m L u (rest P))) :
    Der Sg E (.reg m L.wk (.app u.wk (.var .z)) P E.inhale) := by
  exact apply_top (weaken_nameFree g d A hA) ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩

include g in
theorem drop_part {m : Mode} {V U : Assn I Γ} (hp : Silmaril.SSA.FixIgnores.Precise U)
    {ε : E.E Γ} {r : RTm I Γ l .reg} (d : Der Sg E (.reg m L r V ε)) :
    Der Sg E (.reg m L (.exhale .unit U.wk r.wk) (V.star U) (E.seq E.exhale ε)) := by
  have h : Der Sg E (.reg m (L.wk (A := .unit)) r.wk V.wk (E.wk ε)) :=
    weaken_nameFree g d .unit Std.supp_punit
  exact (Der.exhale (F := V) .unit hp (h.conseq (fun _ _ hx => hx.1))).conseq swap

include g hq hA in
theorem remove_typed {m : Mode} (d : Der Sg E (.lab m L u (rest P))) :
    Der Sg E (.lab m L (remove Q u) (inv P Q)) := by
  exact (Der.lam (drop_part g hq (jump g hA d))).subLab (.arr (fun _ _ h => h) (Fx.le_none _))

include g hA in
private theorem add_part (d : Der Sg E (.lab .part L u (inv P Q))) :
    Der Sg E (.reg .part L.wk (.inhale .unit Q.wk (RTm.app u.wk (.var .z)).wk)
      P (E.seq E.inhale E.inhale)) := by
  have h := (jump g hA (P := P.star Q) d).conseq swap
  exact Der.inhale (weaken_nameFree g h .unit Std.supp_punit)

include g hA in
theorem refill_typed (d : Der Sg E (.lab .part L u (inv P Q))) :
    Der Sg E (.lab .part L (refill Q u) (rest P)) := by
  exact (Der.lam (add_part g hA d)).subLab (.arr (fun _ _ h => h) (Fx.le_none _))

private theorem argument_beta (r : RTm I (A :: Γ) l .reg) :
    (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
  rw [RTm.subst₁, ← subst_ofRen, subst_subst, ← Subst.lift_ofRen, Subst.lift_comp_cons, Subst.comp_id]
  have h : (Subst.ofRen (Ren.wk (Γ := Γ) (A := A))).cons (.var .z) = Subst.id (A :: Γ) := by
    funext B x
    cases x <;> rfl
  rw [h, RuleCorrespondence.subst_identity]

theorem contract_of_type {r : RTm I (A :: Γ) l .reg} {ε : E.E (A :: Γ)}
    (j : Der Sg E (.reg .part L.wk (.app (RTm.lam r).wk (.var .z)) P E.inhale))
    (d : Der Sg E (.reg .part L.wk r P ε)) :
    Der Sg E (.eqReg L.wk (.app (RTm.lam r).wk (.var .z)) r P) := by
  rw [← argument_beta r] at d
  have eq := Der.arrBeta (r := r.ren Ren.wk.lift) j d
  rwa [argument_beta] at eq

include g hq in
theorem factor_of_beta
    (b : Der Sg E (.eqReg L.wk (.app (refill Q u).wk (.var .z))
      (.inhale .unit Q.wk (RTm.app u.wk (.var .z)).wk) P)) :
    Der Sg E (.eqLab L (remove Q (refill Q u)) (hv Q u) (inv P Q)) := by
  let r := RTm.app u.wk (.var .z)
  have h := weaken_nameFree g b .unit Std.supp_punit
  change Der Sg E (.eqReg (L.wk (A := A) |>.wk (A := .unit))
    (RTm.app (refill Q u).wk (.var .z)).wk (RTm.inhale .unit Q.wk r.wk).wk P.wk) at h
  have e : (RTm.inhale .unit Q.wk r.wk).wk (A := .unit) = .inhale .unit Q.wk.wk r.wk.wk := by
    rw [wk_eq_subst, RTm.subst, subst_wk, Assn.substS_wk, Assn.substS_ofRen, ← Assn.wk_eq_ren, ← wk_eq_subst]
  rw [e] at h
  exact Der.congLam ((Der.congExhale (F := P) .unit hq (h.conseqEq (fun _ _ h' => h'.1))).conseqEq swap)

include g hq in
/-- Lift cancellation at a single jump to the removal label. Only
the identity stoup crosses the argument binder. -/
theorem absorb_of_jump
    (e : Der Sg E (.eqReg (rest P).wk
      (RTm.havoc Q (.exhale .unit Q.wk (RTm.app .stoup (.var .z)).wk))
      (.exhale .unit Q.wk (RTm.app .stoup (.var .z)).wk) (P.star Q))) :
    Der Sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) := by
  have h : On Sg E WithoutReplaceInv (.lab .part (rest P) .stoup (rest P)) := .stoup (by decide)
  have st := toDer (call (P := P.star Q) g (remove_insert g hq h))
  have b := contract_of_type st (drop_part g hq (toDer (call g h)))
  exact Der.congLam ((havoc_cong g hq b).transReg e)

end SSA.AddressSimulation.Proofs
