module

public import Silmaril.SSA.ResetSimulation.Defs
import Silmaril.Proofs.SSA.ResetSimulation.Labels

public section

namespace SSA.ResetSimulation.Proofs

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {P Q : Assn I (A :: Γ)}

local macro "ok" : term => `(by unfold NoReplace; decide)

variable (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  {u : RTm I Γ l (.lab (.arr A))}

include g in
private theorem liftJump (h : On Sg 𝓔 NoReplace (.lab .part L u (rest P))) :
    On Sg 𝓔 NoReplace (.reg .part L.wk (.app u.wk (.var .z)) P 𝓔.inhale) := by
  have w := weaken g ok (fun _ => ok) (by simp [NoReplace]) h A
  exact .conseq ok (.app ok w (.var .z) coarse)
    (by intro ⟨γ,x⟩ z b; simpa only [Assn.subst, Assn.map, Model.val, Model.var] using b)

include g hq in
private theorem onRemove (h : On Sg 𝓔 NoReplace (.lab .part L u (rest P))) :
    On Sg 𝓔 NoReplace (.lab .part L (remove Q u) (inv P Q)) := by
  have z := weaken g ok (fun _ => ok) (by simp [NoReplace]) (liftJump g h) .unit
  have r := On.exhale (F := P) ok .unit hq (On.conseq ok z (fun _ _ b => b.1))
  exact .subLab ok (.lam ok (.conseq ok r swap)) (.arr (fun _ _ b => b) (Fx.le_none _))

include g hq in
private theorem onReset (h : On Sg 𝓔 NoReplace (.lab .part L u (inv P Q))) :
    On Sg 𝓔 NoReplace (.lab .part L (hv Q u) (inv P Q)) := by
  have r := On.conseq ok (liftJump g h) swap
  have w := weaken g ok (fun _ => ok) (by simp [NoReplace]) r .unit
  have z := weaken g ok (fun _ => ok) (by simp [NoReplace]) w .unit
  have b := On.inhale (rules := NoReplace) (F := P.wk (A := .unit)) (P := Q.wk.wk) ok z
  rw [← wk_inhale_seq g] at b
  have v := On.exhale (F := P) ok .unit hq (On.conseq ok b (fun _ _ e => e.1))
  exact .subLab ok (.lam ok (.conseq ok v swap)) (.arr (fun _ _ e => e) (Fx.le_none _))

variable {K : LTyR I Γ k} {s : RTm I Γ l (.lab k)}
  {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}

include hq in
theorem cuts (a : Structural 𝓔)
    (ht : Scoped Sg 𝓔 True (.lab .part (.prod K (inv P Q)) t (inv P Q))) :
    Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)) ∧
    Der Sg 𝓔 (.lab .part (.prod K (rest P)) (t.ssubst (back Q)) (inv P Q)) ∧
    Der Sg 𝓔 (.lab .part (.prod K (rest P)) ((onBack Q t).ssubst (back Q)) (inv P Q)) := by
  have m := On.stoup (Sg := Sg) (𝓔 := 𝓔) (rules := NoReplace) (m := .part) (L := .prod K (inv P Q)) ok
  have n := On.stoup (Sg := Sg) (𝓔 := 𝓔) (rules := NoReplace) (m := .part) (L := .prod K (rest P)) ok
  have b := On.pair ok (On.fst ok n) (onRemove a.values hq (On.snd ok n))
  have sub {j : S.LTy} {Z : LTyR I Γ j} {z : RTm I Γ j (.lab (.prod k (.arr A)))}
      (hz : On Sg 𝓔 NoReplace (.lab .part Z z (.prod K (inv P Q)))) :=
    ssubst_lab a.values a.frame a.sequencing a.represents ht (Mode.Below.refl _) hz
  refine ⟨sub (.pair ok (.fst ok m) (onReset a.values hq (.snd ok m))), sub b, ?_⟩
  simp only [onBack, assoc, RTm.ssubst, ResourceLaws.hv_cut]
  exact sub (.pair ok (.fst ok b) (onReset a.values hq (.snd ok b)))

end SSA.ResetSimulation.Proofs
