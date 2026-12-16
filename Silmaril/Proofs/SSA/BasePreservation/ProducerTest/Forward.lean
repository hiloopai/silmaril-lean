module

public import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Split

/-! An unrestricted forwarding call imposes no additional endpoint
obligations. Stoup β and arrow η eliminate the forwarder exactly. -/

public section
namespace SSA.BasePreservation.ProducerTest.Proofs
open Ref Nom SSA.Std BaseStructure Escape RecordSaturation SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}
  {t : RTm (model N) Γ l (.lab (.arr A))} {c : RTm (model N) Γ (.arr A) .reg}
  {r : RTm (model N) Γ l .reg} {P R F : Assn (model N) Γ} {i : Nat}
  {L : LTyR (model N) Γ l} {m : Mode} {ε : Fx}

open Standard Parameters
variable {Q : Assn (model N) (A :: Addr :: Γ)}
local notation "E" => HeapTypicality.effects N

private theorem id_stoup {i : sig.CTy} (r : RTm (model N) Γ l i) : r.ssubst .stoup = r := by
  induction r <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private theorem eta : Proven (.lab .part (.arr A .top .one)
    (.lam (RTm.exit (I := model N) (Γ := A :: Γ) (.var .z))) (.arr A .top .one)) :=
  .lam (𝓔 := E) (ε := Fx.one) (.app .stoup (.var .z) (Fx.le_refl _))

theorem identity_call (d : Proven (.reg .part (.arr A .top .one) c P Fx.none)) :
    Proven (.eqReg (.arr A .top .one) (.slet (.lam (RTm.exit (.var .z))) c) c P) := by
  have e := Der.congSletReg (Der.arrEta (t := .stoup) eta .stoup) d.reflReg
  have h := Der.stoupBetaReg (Der.sletReg .stoup d) ((id_stoup c).symm ▸ d)
  rw [id_stoup] at h
  exact .transReg e h

theorem spec (hp : HeapTypicality.Exact P) :
    Proven (.reg .part (.arr A .top .one) (RTm.specTm P Q) P Fx.none) := by
  have hd (γ : (model N).env Γ) : ((P.wk (A := .unit)).fam γ).Determinate := by
    intro w w₁ p₁ w₂ p₂ a₁ a₂ hj hj' h₁ h₂
    obtain rfl := hp γ h₁ h₂
    exact ⟨rfl, join_cancel hj hj'⟩
  apply Der.conseq (P := P.star .emp) _ (fun _ w h => ⟨w, emp, h, rfl, join_emp w⟩)
  refine loose (m := .part) (.exhale (𝓔 := E) (ε := Fx.none) .unit hd ?_)
  refine loose (m := .part) (.new (𝓔 := E) (ε := Fx.none) ?_)
  refine loose (m := .part) (.inhale (𝓔 := E) (ε := Fx.one) ?_)
  exact .conseq (.app .stoup (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial)

theorem normalize (hp : HeapTypicality.Exact P) (hq : NoChoice Q) (hn : ε.nb)
    (d : Proven (.reg .tot (.arr A (freshExit Q) .one) c P ε)) :
    Proven (.eqReg (.arr A .top .one) c (RTm.specTm P Q) P) := by
  have a := identity_call ((loose d).narrowReg (allow _))
  have b := (Endpoints.region (fun _ _ _ _ h => h) a).1
  have e := Der.replace (F := .emp) (RTm.exit (.var .z)) d hn hp hq (fun x => ⟨x, rfl⟩)
    ((Std.star_emp P).symm ▸ b) (.conseq (spec (Q := Q) hp) (by rw [Std.star_emp]; exact fun _ _ h => h))
  rw [Std.star_emp] at e
  exact .transReg a.symmReg e

theorem before {p : Code N Γ} (h : Proven p.typing) : Proven (equation p) :=
  normalize p.exactPre p.uniquePost p.nb h

end SSA.BasePreservation.ProducerTest.Proofs
