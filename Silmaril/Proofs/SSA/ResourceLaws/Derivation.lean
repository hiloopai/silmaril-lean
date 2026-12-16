module

public import Silmaril.SSA.BaseStructure.Thms
public import Silmaril.SSA.FixIgnores.Thms

/-! Neel Krishnaswami's λ_lab with assertions, theory §5.5 (M9).
New derivations in his original rule system. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Proofs

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode}

private theorem swap {P Q : Assn I Γ} : (P.star Q).Entails (Q.star P) :=
  fun _ _ ⟨p, q, hp, hq, j⟩ => ⟨q, p, hq, hp, join_comm j⟩

private theorem units (g : EffectSubst 𝓔) {j : Judg I 𝓔} (d : Der Sg 𝓔 j) :
    Der Sg 𝓔 (wk .unit (wk .unit j)) :=
  weaken_nameFree g (weaken_nameFree g d .unit Std.supp_punit) .unit Std.supp_punit

/-- Havoc preserves both modes, including totality without global availability. -/
theorem havoc_typed (g : EffectSubst 𝓔) {P Q : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ}
    (hq : Silmaril.SSA.FixIgnores.Precise Q) (d : Der Sg 𝓔 (.reg m L r (P.star Q) ε)) :
    Der Sg 𝓔 (.reg m L (RTm.havoc Q r) (P.star Q)
      (𝓔.seq 𝓔.exhale (𝓔.seq 𝓔.inhale ε))) := by
  have h : Der Sg 𝓔 (.reg m (L.wk (A := .unit) |>.wk (A := .unit)) r.wk.wk
      (Q.wk.wk.star P.wk.wk) (𝓔.wk (𝓔.wk ε))) := units g (d.conseq swap)
  cases m with
  | part =>
    have u := Der.inhale (F := P.wk) h
    rw [← wk_inhale_seq g] at u
    exact (Der.exhale (F := P) .unit hq (u.conseq (fun _ _ h => h.1))).conseq swap
  | tot =>
    have room : Assn.Room (Q.wk (A := .unit)) (Q.wk.wk (A := .unit)) :=
      fun _ p hp _ w j => ⟨.unit, p, hp, w, j⟩
    exact (Der.refillTotal (F := P) .unit hq room (h.conseq (fun _ _ h => h.1))).conseq swap

/-- A region equation lifts through both ghost steps with the same precise part. -/
theorem havoc_cong (g : EffectSubst 𝓔) {P Q : Assn I Γ} {r u : RTm I Γ l .reg}
    (hq : Silmaril.SSA.FixIgnores.Precise Q) (d : Der Sg 𝓔 (.eqReg L r u (P.star Q))) :
    Der Sg 𝓔 (.eqReg L (RTm.havoc Q r) (RTm.havoc Q u) (P.star Q)) := by
  have h : Der Sg 𝓔 (.eqReg (L.wk (A := .unit) |>.wk (A := .unit)) r.wk.wk u.wk.wk
      (Q.wk.wk.star P.wk.wk)) := units g (d.conseqEq swap)
  have v := Der.congInhale (F := P.wk) h
  exact (Der.congExhale (F := P) .unit hq (v.conseqEq (fun _ _ h => h.1))).conseqEq swap

/-- A single continuation typing suffices for the base idempotence rule. -/
theorem havoc_idem (g : EffectSubst 𝓔) {P Q : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ}
    (hq : Silmaril.SSA.FixIgnores.Precise Q) (d : Der Sg 𝓔 (.reg .part L r (P.star Q) ε)) :
    Der Sg 𝓔 (.eqReg L (RTm.havoc Q (RTm.havoc Q r)) (RTm.havoc Q r) (P.star Q)) := by
  have h := havoc_typed g hq d
  exact Der.havocIdem hq (havoc_typed g hq h) h

/-- A single continuation typing gives both endpoint typings of new-inhale.
The continuation need not ignore the returned location. -/
theorem derive_new_inhale (surj : Function.Surjective I.ofName)
    {r : RTm I (.base I.loc :: Γ) l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (d : Der Sg 𝓔 (.reg .part L.wk r P.wk (𝓔.wk ε))) :
    Der Sg 𝓔 (.eqReg L (.new r) (.inhale (.base I.loc) .emp r) P) := by
  have h := Der.new (ε := ε) (P := P) (d.conseq (fun _ _ h => h.1))
  have k := Der.inhale (P := .emp) (F := P) (ε := ε) (d.conseq (by
    rintro _ _ ⟨_, u, rfl, hu, j⟩
    rwa [join_func (join_comm j) (join_emp u)]))
  exact Der.newInhale r surj h k

variable {P Q : Assn I (A :: Γ)} {t u : RTm I Γ l (.lab (.arr A))}

/-- M9(a) with the argument-context typing explicit. Only effects are forgotten. -/
theorem hv_typed (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (ht : Der Sg 𝓔 (.lab m (L.wk (A := A)) t.wk (inv P Q).wk)) :
    Der Sg 𝓔 (.lab m L (hv Q t) (inv P Q)) := by
  have hr : Der Sg 𝓔 (.reg m (L.wk (A := A)) (.app t.wk (.var .z)) (P.star Q) 𝓔.inhale) :=
    (Der.app ht (.var .z) (ε := 𝓔.inhale) ⟨𝓔.not_inhale _, 𝓔.not_inhale _, 𝓔.not_inhale _⟩).conseq
      (by intro ⟨γ, x⟩ w h; simpa only [Assn.subst, Assn.map, Model.val, Model.var] using h)
  exact (Der.lam (havoc_typed g hq hr)).subLab (.arr (fun _ _ h => h) (Fx.le_none _))

/-- No weakening of an equation at the argument type is required for this cut. -/
theorem hv_cong (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (ht : Der Sg 𝓔 (.lab .part L t (inv P Q))) (hu : Der Sg 𝓔 (.lab .part L u (inv P Q)))
    (ht' : Der Sg 𝓔 (.lab .part L (hv Q t) (inv P Q)))
    (hu' : Der Sg 𝓔 (.lab .part L (hv Q u) (inv P Q)))
    (d : Der Sg 𝓔 (.eqLab L t u (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (hv Q t) (hv Q u) (inv P Q)) := by
  have he : Der Sg 𝓔 (.lab .part (inv P Q) (entry Q) (inv P Q)) :=
    hv_typed g hq Der.stoup
  have e := Der.congSletLab d he.reflLab
  have et := Der.stoupBetaLab (Der.sletLab ht he) ht'
  have eu := Der.stoupBetaLab (Der.sletLab hu he) hu'
  exact et.symmLab.transLab (e.transLab eu)

end SSA.ResourceLaws.Proofs
