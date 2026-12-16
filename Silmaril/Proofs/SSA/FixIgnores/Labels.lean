module

public import Silmaril.Proofs.SSA.FixIgnores.Havoc

@[expose] public section

namespace Silmaril.SSA.FixIgnores.Proofs

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}

variable {P Q : Assn I (A :: Γ)} {L : LTyR I Γ l} {K : LTyR I Γ k}
    {u v : RTm I Γ l (.lab (.arr A))} {s : RTm I Γ l (.lab k)}
    {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
include hE hI hW1 hW2

theorem entry_total (hd : Precise Q) (γ : I.env Γ) (x : I.ty A) :
    I.M.TripleTotal ((entry Q).den γ x) ((inv P Q).at γ x) ((inv P Q).post γ) := by
  have hh : ValidLab .tot ((inv P Q).set Fx.one) (entry Q) ((inv P Q).set Fx.none) :=
    valid_hv hE hI hW1 hW2 hd (ValidLab.stoup .tot ((inv P Q).set Fx.one))
  exact (validLab_one_iff.mp hh γ x).1

theorem hv_congr (hd : Precise Q) (e : AgreeLab u v (inv P Q)) :
    AgreeLab (hv Q u) (hv Q v) (inv P Q) := by
  intro γ x
  rw [den_hv, den_hv]
  have h := ((entry Q).funSupports_den γ).apply x
  exact Machine.Agree.bind (Machine.withGhost_equivariant (El := TyDen I.base) hE)
    (Machine.withGhost_noInvent (El := TyDen I.base) hI hW1) h h (u.funSupports_den γ)
    (v.funSupports_den γ) ((inv P Q).supports_post γ) (entry_total hE hI hW1 hW2 hd γ x).1
    (Machine.Agree.refl _ _) (e γ)

theorem hv_idem (hd : Precise Q) (hu : TypLab L u (inv P Q)) :
    AgreeLab (hv Q (hv Q u)) (hv Q u) (inv P Q) := by
  let r : RTm I (A :: Γ) l .reg := .app u.wk (.var .z)
  have hr : ValidReg .part L.wk r (P.star Q) Fx.none := by
    apply validReg_none_iff.mpr
    rintro ⟨γ, x⟩
    have eq : r.den (γ, x) = u.den γ x := congrFun (RTm.den_lam_eta u γ) x
    rw [eq, LTyR.post_wk]
    exact hu γ x
  have hc := valid_havoc hE hI hW1 hW2 hd (valid_havoc hE hI hW1 hW2 hd hr)
  intro γ x
  have h := AgreeReg.havocIdem hE hI hW1 hW2 hd hc (γ, x)
  rw [RTm.den_havoc] at h
  rw [den_hv']
  exact h

omit hW2 in
theorem typ_fix (hs : TypLab L s K) (ht : TypLab (.prod K (inv P Q)) t (inv P Q)) :
    TypLab L (.fix s t) (inv P Q) := by
  have hu := validLab_none_iff.mpr hs
  have hv := (validLab_none_set_iff Fx.none).mpr (validLab_none_iff.mpr ht)
  exact (ValidLab.fix hE hI hW1 hu hv).typ

theorem valid_back (m : Mode) (hd : Precise Q) :
    ValidLab m (.prod K (inv P Q)) (.pair (.fst .stoup) (hv Q (.snd .stoup)))
      (.prod K (inv P Q)) := by
  have h := ValidLab.stoup m (.prod K (inv P Q))
  exact ValidLab.pair h.fst (valid_hv hE hI hW1 hW2 hd h.snd)

theorem typ_onBack (hd : Precise Q) (ht : TypLab (.prod K (inv P Q)) t (inv P Q)) :
    TypLab (.prod K (inv P Q)) (onBack Q t) (inv P Q) := by
  have h := (ValidLab.slet hE hI hW1 (valid_back hE hI hW1 hW2 .part hd)
    (validLab_none_iff.mpr ht)).typ
  intro γ x
  unfold onBack
  rw [← RTm.den_slet_beta]
  exact h γ x

theorem premise_hv (hd : Precise Q) (ht : TypLab (.prod K (inv P Q)) t (inv P Q)) :
    AgreeLab (onBack Q (hv Q t)) (hv Q (onBack Q (hv Q t))) (inv P Q) := by
  intro γ x
  have dy : (onBack Q (hv Q t)).den γ = (hv Q (onBack Q t)).den γ := by
    funext y
    rw [den_onBack, den_hv, den_onBack]
    simp only [den_hv, Tree.bind_assoc]
  have idem := hv_idem hE hI hW1 hW2 hd (typ_onBack hE hI hW1 hW2 hd ht) γ x
  rw [den_hv, dy, ← den_hv]
  exact idem.symm

end Silmaril.SSA.FixIgnores.Proofs
