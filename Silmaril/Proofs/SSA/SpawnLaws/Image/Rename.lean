module

public import Silmaril.SSA.SpawnLaws.Image.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

theorem den_ordered {A B : S.Ty} (a : RTm I Γ (.arr A) .reg) (b : RTm I Γ (.arr B) .reg)
    (k : RTm I (B :: A :: Γ) l .reg) (γ : I.env Γ) :
    (ordered a b k).den γ =
      (a.den γ).bind (fun x => (b.den γ).bind fun y => k.den ((γ, x), y)) := by
  simp only [ordered, RTm.den, RTm.den_wk]

theorem noInhale_ren (t : RTm I Γ l T) {Δ : Ctx S} (ρ : Ren Γ Δ) :
    NoInhale (t.ren ρ) ↔ NoInhale t := by
  induction t generalizing Δ <;> simp_all only [RTm.ren, NoInhale]

theorem serial_ren (t : RTm I Γ l T) {Δ : Ctx S} (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (serial (t.ren ρ)).den δ = (serial t).den (I.renEnv ρ δ) := by
  induction t generalizing Δ with
  | @slet _ _ _ P t u iht ihu => cases P <;> simp only [RTm.ren, serial, RTm.den, iht, ihu]
  | letpair v r ih =>
    simp only [RTm.ren, serial, RTm.den, ih, Model.val_ren]
    rw [I.renEnv_lift, I.renEnv_lift]
  | new r ih =>
    simp only [RTm.ren, serial, RTm.den, ih]
    congr 1
    funext a
    rw [I.renEnv_lift]
  | par a b k ha hb hk =>
    simp only [RTm.ren, serial, den_ordered, ha, hb, hk]
    congr 1
    funext x
    congr 1
    funext y
    rw [I.renEnv_lift, I.renEnv_lift]
  | abort v => exact (I.val v (I.renEnv ρ δ)).elim
  | _ => simp_all only [RTm.ren, serial, RTm.den, Model.val_ren,
      Model.renEnv_lift, RTm.fam_ren]

private theorem sequential_ren (t : RTm I Γ l T) {Δ : Ctx S} (ρ : Ren Γ Δ) :
    Sequential (t.ren ρ) ↔ Sequential t := by
  induction t generalizing Δ <;> simp_all only [RTm.ren, Sequential]

theorem serial_sequential (t : RTm I Γ l T) : Sequential (serial t) := by
  induction t <;> simp_all only [serial, Sequential, ordered, RTm.wk, sequential_ren, and_self]

theorem serialS_sequential (t : STm I Γ l) : Sequential (serialS t) := by
  induction t <;> simp_all only [serialS, Sequential, ordered, RTm.wk, sequential_ren,
    serial_sequential, and_self]

theorem serial_identity (t : RTm I Γ l T) (ht : Sequential t) : serial t = t := by
  induction t <;> simp_all only [serial, Sequential]

end Silmaril.SSA.SpawnLaws.Proofs
