module

public import Silmaril.SSA.SpawnLaws.Loops.Thms
public import Silmaril.SSA.SpawnLaws.Havoc.Defs
import Silmaril.Proofs.SSA.SpawnLaws.ImageTyping.Rules
import Silmaril.Proofs.SSA.SpawnLaws.ImageTyping.Valid
import Silmaril.Proofs.SSA.SpawnLaws.ImageTyping.Examples

/-! # Typing and validity of Neel Krishnaswami’s sequential image -/

public section

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}
  {Sg : Specs I} {𝓔 : EffAlg I} {m : Mode} {L : LTyR I Γ l}

section Derivation

variable {A B : S.Ty} {P P₁ P₂ F : Assn I Γ} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
  {e e₁ e₂ : 𝓔.E Γ}

/-- Frame a region and substitute a label whose effect covers the continuation. -/
theorem derive_then {a : RTm I Γ (.arr A) .reg} {b : RTm I (A :: Γ) l .reg}
    {e' : 𝓔.E (A :: Γ)} (h : (𝓔.fx e').le (𝓔.fx e₂))
    (ha : Der Sg 𝓔 (.reg m (.arr A Q₁ Fx.one) a P e₁))
    (hb : Der Sg 𝓔 (.reg m L.wk b (Q₁.star F.wk) e')) :
    Der Sg 𝓔 (.reg m L (.slet (.lam b) a) (P.star F) (𝓔.seq e₁ e₂)) :=
  Proofs.derive_then h ha hb

/-- §1.3. A child with an empty exit can precede the weakened parent, in either mode. -/
theorem derive_spawn_image {a : RTm I Γ (.arr .unit) .reg} {b : RTm I Γ l .reg}
    (ha : Der Sg 𝓔 (.reg m (.arr .unit .emp Fx.one) a P e₁))
    (hb : Der Sg 𝓔 (.reg m (L.wk (A := .unit)) b.wk F.wk (𝓔.wk e₂))) :
    Der Sg 𝓔 (.reg m L (.slet (.lam b.wk) a) (P.star F) (𝓔.seq e₁ e₂)) :=
  Proofs.derive_spawn_image ha hb

/-- §1.3. Derive the two stoup substitutions with the right-associated product effect. -/
theorem derive_ordered {a : RTm I Γ (.arr A) .reg} {b : RTm I Γ (.arr B) .reg}
    {k : RTm I (B :: A :: Γ) l .reg}
    (wk : (𝓔.fx (𝓔.seq (𝓔.wk (A := A) e₂) (𝓔.wk e))).le (𝓔.fx (𝓔.seq e₂ e)))
    (ha : Der Sg 𝓔 (.reg m (.arr A Q₁ Fx.one) a P₁ e₁))
    (hb : Der Sg 𝓔 (.reg m (.arr B (Q₂.ren Ren.wk.lift) Fx.one)
      (b.wk (A := A)) P₂.wk (𝓔.wk e₂)))
    (hk : Der Sg 𝓔 (.reg m L.wk.wk k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)
      (𝓔.wk (𝓔.wk e)))) :
    Der Sg 𝓔 (.reg m L (ordered a b k) ((P₁.star P₂).star F) (𝓔.seq e₁ (𝓔.seq e₂ e))) :=
  Proofs.derive_ordered wk ha hb hk

end Derivation

/-- Elimination of parallel joins preserves and reflects absence of inhale. -/
theorem serial_clean (t : RTm I Γ l T) : NoInhale (serial t) ↔ NoInhale t :=
  Proofs.serial_clean t

/-- The sequential image of a local spawn term contains no inhale. -/
theorem serialS_clean {s : STm I Γ l} (n : LocalThreads s) : NoInhale (serialS s) :=
  Proofs.serialS_clean n

section Semantics

variable (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (progress : Progress I)
  {P : Assn I Γ} {s : STm I Γ l} {δ : Fx}

include hE hW progress in
/-- Closed agreement transports total or partial validity when neither side can block. -/
theorem closed_valid_iff (n : LocalThreads s) (agree : ClosedAgreement s P) :
    (∀ γ, I.M.HoldsL m δ (supp γ) (Sched.close (s.den γ)) (P.sat γ) (L.post γ) L.fx) ↔
      ValidReg m L (serialS s) P δ :=
  Proofs.closed_valid_iff hE hW progress n agree

variable (hI : I.mach.NoInvent) (hW2 : NomSepAlg.W2 𝔸 W)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
    Sg.ax L r r' P → EqReg L r r' P)

include hE hI hW hW2 progress hSg hAx

/-- The image preserves the exact mode, postcondition and semantic effect of a derived region. -/
theorem image_valid_reg {r : RTm I Γ l .reg} {ε : 𝓔.E Γ}
    (d : Der Sg 𝓔 (.reg m L r P ε)) (n : NoInhale r) :
    ValidReg m L (serial r) P (𝓔.fx ε) :=
  Proofs.image_valid_reg hE hW progress hI hW2 hSg hAx d n

/-- The image preserves validity of a derived label at every input and its prescribed effect. -/
theorem image_valid_lab {k : S.LTy} {t : RTm I Γ l (.lab k)} {K : LTyR I Γ k}
    (d : Der Sg 𝓔 (.lab m L t K)) (n : NoInhale t) : ValidLab m L (serial t) K :=
  Proofs.image_valid_lab hE hW progress hI hW2 hSg hAx d n

/-- The image satisfies the postcondition of every derived local spawn region. -/
theorem image_valid_spawn (d : DerS Sg 𝓔 L s P) (n : LocalThreads s) :
    ValidReg .part L (serialS s) P Fx.none :=
  Proofs.image_valid_spawn hE hW progress hI hW2 hSg hAx d n

/-- A derived local region and its image satisfy exactly the same closed judgments,
including total correctness and arbitrary semantic effects. -/
theorem serial_spawn_valid_iff (d : DerS Sg 𝓔 L s P) (n : LocalThreads s) :
    (∀ γ, I.M.HoldsL m δ (supp γ) (Sched.close (s.den γ)) (P.sat γ) (L.post γ) L.fx) ↔
      ValidReg m L (serialS s) P δ :=
  closed_valid_iff hE hW progress n (serial_spawn hE hI hW progress hW2 hSg hAx d n)

end Semantics

/-- The image of the spawning reader has a derivation with the read-only effect. -/
theorem read_image_typed (P : Assn I Γ) (sg : Specs I) :
    Der sg (observationEffects I)
      (.reg .part (.arr .unit .emp Fx.one) (serialS (startLoop P)) P (observationEffects I).one) :=
  Proofs.read_image_typed P sg

open Std Havoc

/-- The havoc/free image has the same precondition and postcondition despite unequal outcomes. -/
theorem havoc_image_typed : ∃ ε, Der (specs 𝔸) (observationEffects (model 𝔸))
    (.reg .part (.arr .unit (alternatives 𝔸).wk Fx.one) (serial (program 𝔸)) (pre 𝔸) ε) :=
  Proofs.havoc_image_typed

end Silmaril.SSA.SpawnLaws
