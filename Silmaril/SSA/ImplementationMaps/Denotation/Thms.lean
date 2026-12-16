module

public import Silmaril.SSA.ImplementationMaps.Denotation.Defs

import Silmaril.Proofs.SSA.ImplementationMaps.Denotation

/-! H4 on refined syntax, including loops and stoup substitution. -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom Silmaril.SSA.SpawnLaws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}
  (F : Syntax I) (keep : F.body I.sched.ch.kind = none)

theorem red_val (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (reduct F keep).val v γ = I.val v γ := Proofs.red_val F keep v γ

theorem exits_at (L : LTyR I Γ l) (γ : I.env Γ) (x : I.lab l) :
    (exits F keep L).at γ x = (F.label L).at γ x :=
  Proofs.exits_at F keep L γ x

theorem call_den {f : S.EOp} (v : Tm S .pure Γ (S.esrc f))
    (r : RTm I (S.etrg f :: Γ) l .reg) (γ : I.env Γ) :
    (call (F.body f) v r).den γ = Tree.bind (F.code ⟨f, I.val v γ⟩) fun a => r.den (γ, a) :=
  Proofs.call_den F v r γ

theorem region_den (r : RTm I Γ l .reg) (hr : Sequential r) (γ : I.env Γ) :
    expand F.fullCode ((represent F keep r).den γ) = (F.term r).den γ :=
  Proofs.region_den F keep r hr γ

theorem label_den (t : RTm I Γ l (.lab k)) (ht : Sequential t) (γ : I.env Γ) (e : I.lab k) :
    expand F.fullCode ((represent F keep t).den γ e) = (F.term t).den γ e :=
  Proofs.label_den F keep t ht γ e

theorem noInhale_subst {p : S.CTy} {Δ : Ctx S} (t : RTm I Γ l p) (σ : Subst Γ Δ) :
    NoInhale (t.subst σ) ↔ NoInhale t :=
  Proofs.noInhale_subst t σ

theorem noInhale_term (bodies : ∀ f t, F.body f = some t → NoInhale t)
    {p : S.CTy} (t : RTm I Γ l p) : NoInhale (F.term t) ↔ NoInhale t :=
  Proofs.noInhale_term F bodies t

theorem region_out (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (r : RTm I Γ l .reg) (hr : Sequential r) (γ : I.env Γ) {w}
    (safe : ¬ (reduct F keep).M.Faults ((represent F keep r).den γ) w) :
    (reduct F keep).M.out ((represent F keep r).den γ) w = I.M.out ((F.term r).den γ) w :=
  Proofs.region_out F keep he hi hw r hr γ safe

theorem label_out (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (t : RTm I Γ l (.lab k)) (ht : Sequential t) (γ : I.env Γ) (e : I.lab k) {w}
    (safe : ¬ (reduct F keep).M.Faults ((represent F keep t).den γ e) w) :
    (reduct F keep).M.out ((represent F keep t).den γ e) w = I.M.out ((F.term t).den γ e) w :=
  Proofs.label_out F keep he hi hw t ht γ e safe

end SSA.Ref.ImplementationMaps
