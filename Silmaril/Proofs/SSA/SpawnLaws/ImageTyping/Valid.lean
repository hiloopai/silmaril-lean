module

public import Silmaril.SSA.SpawnLaws.Loops.Thms

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}
  {Sg : Specs I} {𝓔 : EffAlg I} {m : Mode} {L : LTyR I Γ l}

theorem serial_clean (t : RTm I Γ l T) : NoInhale (serial t) ↔ NoInhale t := by
  induction t <;> simp_all only [NoInhale, serial, ordered, RTm.wk, noInhale_ren]
  tauto

theorem serialS_clean {s : STm I Γ l} (n : LocalThreads s) : NoInhale (serialS s) := by
  induction s <;> simp_all only [LocalThreads, serialS, NoInhale, ordered, RTm.wk,
    noInhale_ren, serial_clean, and_self]

variable (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (progress : Progress I)

include hE hW in
private theorem forward {c d : I.T (I.lab l)} {P : Set W} {Q : Set (I.lab l × W)}
    {D : Finset 𝔸} {e : I.lab l → Fx} {δ : Fx}
    (a : I.M.Agree c d P) (nb : ∀ w, ¬ I.M.Blocked d w) (hc : I.M.HoldsL m δ D c P Q e) :
    I.M.HoldsL m δ D d P Q e := by
  have tm : I.M.TripleM m d P Q := by
    cases m with
    | part => exact hc.triple.of_agree a
    | tot =>
      refine ⟨hc.triple.of_agree a, fun h hh g w hj => ?_⟩
      have nd := (hc.1.2 h hh g w hj).1
      have nf := (hc.triple h hh g w hj).1
      exact ⟨mt ((out_eq_iff.mp (a h hh g w hj)).2 nf).2.mpr nd, nb w⟩
  exact HoldsL.of_agree (withGhost_equivariant hE) hW
    ((holdsL_none_iff (e := e)).mpr tm) a.symm hc.forget

variable {P : Assn I Γ} {s : STm I Γ l} {δ : Fx}

include hE hW progress in
theorem closed_valid_iff (n : LocalThreads s) (agree : ClosedAgreement s P) :
    (∀ γ, I.M.HoldsL m δ (supp γ) (Sched.close (s.den γ)) (P.sat γ) (L.post γ) L.fx) ↔
      ValidReg m L (serialS s) P δ := by
  constructor
  · exact fun h γ => forward hE hW (agree γ) (unblocked_reg progress (serialS_clean n) γ) (h γ)
  · exact fun h γ => forward hE hW (agree γ).symm (unblocked_local progress (all_local n γ)) (h γ)

variable (hI : I.mach.NoInvent) (hW2 : NomSepAlg.W2 𝔸 W)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
    Sg.ax L r r' P → EqReg L r r' P)

include hE hI hW hW2 progress hSg hAx

theorem image_valid_reg {r : RTm I Γ l .reg} {ε : 𝓔.E Γ}
    (d : Der Sg 𝓔 (.reg m L r P ε)) (n : NoInhale r) :
    ValidReg m L (serial r) P (𝓔.fx ε) := by
  intro γ
  exact forward hE hW (serial_reg hE hI hW hW2 progress hSg hAx d n γ)
    (unblocked_reg progress ((serial_clean r).mpr n) γ) (d.sound hE hI hW hW2 hSg hAx γ)

theorem image_valid_lab {k : S.LTy} {t : RTm I Γ l (.lab k)} {K : LTyR I Γ k}
    (d : Der Sg 𝓔 (.lab m L t K)) (n : NoInhale t) : ValidLab m L (serial t) K := by
  intro γ x
  exact forward hE hW (serial_lab hE hI hW hW2 progress hSg hAx d n γ x)
    (unblocked_lab progress ((serial_clean t).mpr n) γ x) (d.sound hE hI hW hW2 hSg hAx γ x)

theorem image_valid_spawn (d : DerS Sg 𝓔 L s P) (n : LocalThreads s) :
    ValidReg .part L (serialS s) P Fx.none := by
  apply (closed_valid_iff hE hW progress n (serial_spawn hE hI hW progress hW2 hSg hAx d n)).mp
  exact fun γ => holdsL_none_iff.mpr (d.close_triple hE hI hW hW2 hSg hAx γ)

end Silmaril.SSA.SpawnLaws.Proofs
