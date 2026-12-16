module

public import Silmaril.SSA.SpawnLaws.Image.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Image.Actions
import Silmaril.Proofs.SSA.SpawnLaws.Image.Rename
import Silmaril.Proofs.SSA.SpawnLaws.Image.Parallel
import Silmaril.Proofs.SSA.SpawnLaws.Image.Typed

/-! # The sequential image in Neel Krishnaswami’s refined calculus -/

public section

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

/-- Stoup substitution runs the two regions in order. -/
theorem den_ordered {A B : S.Ty} (a : RTm I Γ (.arr A) .reg) (b : RTm I Γ (.arr B) .reg)
    (k : RTm I (B :: A :: Γ) l .reg) (γ : I.env Γ) :
    (ordered a b k).den γ =
      (a.den γ).bind (fun x => (b.den γ).bind fun y => k.den ((γ, x), y)) :=
  Proofs.den_ordered a b k γ

/-- Renaming preserves and reflects the syntactic side condition. -/
theorem noInhale_ren (t : RTm I Γ l T) {Δ : Ctx S} (ρ : Ren Γ Δ) :
    NoInhale (t.ren ρ) ↔ NoInhale t :=
  Proofs.noInhale_ren t ρ

/-- Serialization commutes with a change of environment. -/
theorem serial_ren (t : RTm I Γ l T) {Δ : Ctx S} (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (serial (t.ren ρ)).den δ = (serial t).den (I.renEnv ρ δ) :=
  Proofs.serial_ren t ρ δ

/-- No join survives, including inside labels. -/
theorem serial_sequential (t : RTm I Γ l T) : Sequential (serial t) :=
  Proofs.serial_sequential t

/-- No join or spawn survives the second-layer translation. -/
theorem serialS_sequential (t : STm I Γ l) : Sequential (serialS t) :=
  Proofs.serialS_sequential t

/-- The image is the identity on sequential syntax. -/
theorem serial_identity (t : RTm I Γ l T) (ht : Sequential t) : serial t = t :=
  Proofs.serial_identity t ht

theorem serial_idempotent (t : RTm I Γ l T) : serial (serial t) = serial t :=
  serial_identity _ (serial_sequential t)

/-- The thread premise and absence of inhale suffice for locality. -/
theorem local_of_noInhale {r : RTm I Γ l .reg} (hn : NoInhale r) (ht : r.Thr) (γ : I.env Γ) :
    Machine.Acts (fun a => Machine.GLocal (TyDen I.base) I.mach a ∨ a = I.sch.ch) (r.den γ) :=
  Proofs.local_of_noInhale hn ht γ

/-- Progress excludes blocking for trees of local actions and scheduler choices. -/
theorem unblocked_local (p : Progress I) {c : I.T (I.lab l)}
    (h : Machine.Acts (fun a => Machine.GLocal (TyDen I.base) I.mach a ∨ a = I.sch.ch) c)
    (w : W) : ¬ I.M.Blocked c w :=
  Proofs.unblocked_local p h w

/-- Without inhale, progress of base actions excludes every reachable blocked step. -/
theorem unblocked_reg (p : Progress I) {r : RTm I Γ l .reg}
    (n : NoInhale r) (γ : I.env Γ) (w : W) : ¬ I.M.Blocked (r.den γ) w :=
  Proofs.unblocked_reg p n γ w

/-- The same conclusion holds for every input of a label. -/
theorem unblocked_lab (p : Progress I) {k : S.LTy} {t : RTm I Γ l (.lab k)}
    (n : NoInhale t) (γ : I.env Γ) (x : I.lab k) (w : W) : ¬ I.M.Blocked (t.den γ x) w :=
  Proofs.unblocked_lab p n γ x w

section Parallel

variable {A B : S.Ty}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W) (progress : Progress I)
  {a a' : RTm I Γ (.arr A) .reg} {b b' : RTm I Γ (.arr B) .reg}
  {k k' : RTm I (B :: A :: Γ) l .reg}
  {P₁ P₂ F : Assn I Γ} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
  {φ₁ φ₂ : Fx}

include hE hI hW progress in
/-- Serialize a join, substituting agreeing regions and an agreeing continuation. -/
theorem agree_ordered {m₁ m₂ : Mode} {ε₁ ε₂ : Fx}
    (va : ValidReg m₁ (.arr A Q₁ φ₁) a P₁ ε₁) (vb : ValidReg m₂ (.arr B Q₂ φ₂) b P₂ ε₂)
    (na : NoInhale a) (ta : a.Thr) (tb : b.Thr)
    (ha : AgreeReg a a' P₁) (hb : AgreeReg b b' P₂)
    (hk : AgreeReg k k' ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)) :
    AgreeReg (.par a b k) (ordered a' b' k') ((P₁.star P₂).star F) :=
  Proofs.agree_ordered hE hI hW progress va vb na ta tb ha hb hk

include hE hI hW progress in
/-- Swap the children and transpose the continuation variables. -/
theorem par_comm {m₁ m₂ : Mode} {ε₁ ε₂ : Fx}
    (va : ValidReg m₁ (.arr A Q₁ φ₁) a P₁ ε₁) (vb : ValidReg m₂ (.arr B Q₂ φ₂) b P₂ ε₂)
    (nb : NoInhale b) (ta : a.Thr) (tb : b.Thr) (k : RTm I (B :: A :: Γ) l .reg) (F : Assn I Γ) :
    AgreeReg (.par a b k) (.par b a (k.ren Ren.swap)) ((P₁.star P₂).star F) :=
  Proofs.par_comm hE hI hW progress va vb nb ta tb k F

include hE hI hW progress in
/-- Total validity without a fairness premise. -/
theorem par_total {L : LTyR I Γ l} {ε₁ ε₂ ε : Fx}
    (va : ValidReg .tot (.arr A Q₁ φ₁) a P₁ ε₁) (vb : ValidReg .tot (.arr B Q₂ φ₂) b P₂ ε₂)
    (na : NoInhale a) (nb : NoInhale b) (ta : a.Thr) (tb : b.Thr)
    (vk : ValidReg .tot L.wk.wk k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε) :
    ValidReg .tot L (.par a b k) ((P₁.star P₂).star F) Fx.none :=
  Proofs.par_total hE hI hW progress va vb na nb ta tb vk

include hE hI hW in
/-- The sequential image combines the semantic effects and preserves the mode. -/
theorem ordered_valid {m : Mode} {L : LTyR I Γ l} {ε₁ ε₂ ε : Fx}
    (va : ValidReg m (.arr A Q₁ φ₁) a P₁ ε₁) (vb : ValidReg m (.arr B Q₂ φ₂) b P₂ ε₂)
    (vk : ValidReg m L.wk.wk k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε) :
    ValidReg m L (ordered a b k) ((P₁.star P₂).star F) (ε₁.both (ε₂.both ε)) :=
  Proofs.ordered_valid hE hI hW va vb vk

include hE hI hW progress in
/-- A parallel rule in either mode with the conjunction of the three effects. -/
theorem par_valid {m : Mode} {L : LTyR I Γ l} {ε₁ ε₂ ε : Fx}
    (va : ValidReg m (.arr A Q₁ φ₁) a P₁ ε₁) (vb : ValidReg m (.arr B Q₂ φ₂) b P₂ ε₂)
    (na : NoInhale a) (nb : NoInhale b) (ta : a.Thr) (tb : b.Thr)
    (vk : ValidReg m L.wk.wk k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε) :
    ValidReg m L (.par a b k) ((P₁.star P₂).star F) (ε₁.both (ε₂.both ε)) :=
  Proofs.par_valid hE hI hW progress va vb na nb ta tb vk

end Parallel

variable {Sg : Specs I} {𝓔 : EffAlg I}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (progress : Progress I)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
    Sg.ax L r r' P → EqReg L r r' P)

include hE hI hW hW2 progress hSg hAx

/-- §10.12. A derivable region without inhale agrees with its recursive image in every frame. -/
theorem serial_reg {m : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : Der Sg 𝓔 (.reg m L r P ε)) (hn : NoInhale r) :
    AgreeReg r (serial r) P :=
  Proofs.serial_reg hE hI hW hW2 progress hSg hAx h hn

/-- Label version, for every input admitted by the label type. -/
theorem serial_lab {m : Mode} {k : S.LTy} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)}
    {M : LTyR I Γ k} (h : Der Sg 𝓔 (.lab m L t M)) (hn : NoInhale t) :
    AgreeLab t (serial t) M :=
  Proofs.serial_lab hE hI hW hW2 progress hSg hAx h hn

/-- Agreement of the images suffices for agreement of the original terms. -/
theorem agree_of_serial {m : Mode} {L : LTyR I Γ l} {r s : RTm I Γ l .reg} {P : Assn I Γ}
    {ε ε' : 𝓔.E Γ} (hr : Der Sg 𝓔 (.reg m L r P ε)) (hs : Der Sg 𝓔 (.reg m L s P ε'))
    (nr : NoInhale r) (ns : NoInhale s) (h : AgreeReg (serial r) (serial s) P) :
    AgreeReg r s P :=
  (serial_reg hE hI hW hW2 progress hSg hAx hr nr).trans
    (h.trans (serial_reg hE hI hW hW2 progress hSg hAx hs ns).symm)

/-- Transfer an effect of the image while retaining the original mode. -/
theorem effect_of_serial {m : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} {δ : Fx} (hr : Der Sg 𝓔 (.reg m L r P ε)) (nr : NoInhale r)
    (hs : ValidReg .part L (serial r) P δ) : ValidReg m L r P δ :=
  ValidReg.eqEffect hE hW (Der.sound hE hI hW hW2 hSg hAx hr)
    (serial_reg hE hI hW hW2 progress hSg hAx hr nr) hs

end Silmaril.SSA.SpawnLaws
