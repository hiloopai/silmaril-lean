module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Spawn.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Spawn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Spawn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

attribute [local instance] Machine.instNominalPUnit

namespace STmD16

/-- The denotation is equivariant in the environment. -/
theorem den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → (s : STmD16 I Γ l) →
    (γ : I.env Γ) → π • s.den γ = s.den (π • γ) :=
  @proof_den_smul 𝔸 _ _ S W _ I π

theorem supports_den {l : S.LTy} (s : STmD16 I Γ l) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (s.den γ) :=
  proof_supports_den s γ

theorem funSupports_den {l : S.LTy} {A : S.Ty} (s : STmD16 I (A :: Γ) l) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun a : I.ty A => s.den (γ, a) :=
  proof_funSupports_den s γ

theorem funSupports_den₂ {l : S.LTy} {A B : S.Ty} (s : STmD16 I (B :: A :: Γ) l) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun p : I.ty A × I.ty B =>
      s.den ((γ, p.1), p.2) :=
  proof_funSupports_den₂ s γ

/-- A region `lift r` is joined: the thread that it returns has ended. -/
theorem joined_lift {l : S.LTy} (r : RTmD16 I Γ l .reg) (γ : I.env Γ) :
    Machine.Sched.Joined ((STmD16.lift r).den γ) := ⟨r.den γ, rfl⟩

end STmD16

section Rules

variable {l : S.LTy} {L : LTyRD16 I Γ l}

/-- A typed region of the note whose actions are those of a thread. -/
theorem ValidSD16.lift (hW1 : NomSepAlg.W1 𝔸 W) {m : Mode} {ε : Fx} {r : RTmD16 I Γ l .reg}
    {P : AssnD16 I Γ} (h : ValidRegD16 m L r P ε) (hr : r.Thr) : ValidSD16 L (.lift r) P :=
  ValidSD16.proof_lift hW1 h hr

/-- The rule `spawn` of 1.2.  The thread takes `P` and ends with `emp`. -/
theorem ValidSD16.spawn {P F : AssnD16 I Γ} {φ : Fx} {e : STmD16 I Γ (.arr .unit)} {s : STmD16 I Γ l}
    (he : ValidSD16 (.arr .unit .emp φ) e P) (hs : ValidSD16 L s F) :
    ValidSD16 L (.spawn e s) (P.star F) :=
  ValidSD16.proof_spawn he hs

/-- Sequencing: the threads of the first region run beside the second. -/
theorem ValidSD16.seq {A : S.Ty} {Q : AssnD16 I (A :: Γ)} {P : AssnD16 I Γ} {φ : Fx}
    {s₁ : STmD16 I Γ (.arr A)}
    {s₂ : STmD16 I (A :: Γ) l} (h₁ : ValidSD16 (.arr A Q φ) s₁ P) (h₂ : ValidSD16 L.wk s₂ Q) :
    ValidSD16 L (.seq s₁ s₂) P :=
  ValidSD16.proof_seq h₁ h₂

/-- The rule `par` of 1.2, for regions that spawn.  The threads that the two regions started
run beside what follows. -/
theorem ValidSD16.par {A B : S.Ty} {Q₁ : AssnD16 I (A :: Γ)} {Q₂ : AssnD16 I (B :: Γ)}
    {P₁ P₂ F : AssnD16 I Γ} {s₁ : STmD16 I Γ (.arr A)} {s₂ : STmD16 I Γ (.arr B)}
    {s : STmD16 I (B :: A :: Γ) l} {φ₁ φ₂ : Fx} (h₁ : ValidSD16 (.arr A Q₁ φ₁) s₁ P₁)
    (h₂ : ValidSD16 (.arr B Q₂ φ₂) s₂ P₂)
    (h : ValidSD16 L.wk.wk s ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)) :
    ValidSD16 L (.par s₁ s₂ s) ((P₁.star P₂).star F) :=
  ValidSD16.proof_par h₁ h₂ h

theorem ValidSD16.case {A B : S.Ty} {P : AssnD16 I Γ} {v : Tm S .pure Γ (.sum A B)}
    {s₁ : STmD16 I (A :: Γ) l} {s₂ : STmD16 I (B :: Γ) l}
    (h₁ : ValidSD16 L.wk s₁ (P.wk.and (AssnD16.inlTop v)))
    (h₂ : ValidSD16 L.wk s₂ (P.wk.and (AssnD16.inrTop v))) : ValidSD16 L (.case v s₁ s₂) P :=
  ValidSD16.proof_case h₁ h₂

/-- The loop whose body spawns (10.9 (f)).  The invariant `J` is about the value of a turn;
the threads of the turns so far have the rest. -/
theorem ValidSD16.iter {A : S.Ty} {J : AssnD16 I (A :: Γ)} {φ : Fx} {v : Tm S .pure Γ A}
    {s : STmD16 I (A :: Γ) (.prod l (.arr A))}
    (h : ValidSD16 (.prod L.wk (.arr A (J.ren Ren.wk.lift) φ)) s J) :
    ValidSD16 L (.iter v s) (J.subst v) :=
  ValidSD16.proof_iter h

theorem ValidSD16.conseq {P P' : AssnD16 I Γ} {s : STmD16 I Γ l} (h : ValidSD16 L s P)
    (hP : P'.Entails P) : ValidSD16 L s P' :=
  ValidSD16.proof_conseq h hP

theorem ValidSD16.narrow {L' : LTyRD16 I Γ l} {P : AssnD16 I Γ} {s : STmD16 I Γ l} (h : ValidSD16 L s P)
    (hL : L'.Sub L) : ValidSD16 L' s P :=
  ValidSD16.proof_narrow h hL

/-- The frame rule: the frame goes to the result. -/
theorem ValidSD16.frame {P : AssnD16 I Γ} {s : STmD16 I Γ l} (h : ValidSD16 L s P) (F : AssnD16 I Γ) :
    ValidSD16 (L.star F) s (P.star F) :=
  ValidSD16.proof_frame h F

theorem ValidSD16.or {P P' : AssnD16 I Γ} {s : STmD16 I Γ l} (h : ValidSD16 L s P) (h' : ValidSD16 L s P') :
    ValidSD16 L s (P.or P') :=
  ValidSD16.proof_or h h'

theorem ValidSD16.bot {s : STmD16 I Γ l} : ValidSD16 L s .bot :=
  ValidSD16.proof_bot

/-- A closed program: the threads run to their end, and the tree of the note that is left
has the triple of the judgement.  So it does not fault. -/
theorem ValidSD16.close (hE : I.mach.Equivariant) {P : AssnD16 I Γ} {s : STmD16 I Γ l}
    (h : ValidSD16 L s P) (γ : I.env Γ) :
    I.M.Triple (Machine.Sched.close (s.den γ)) (P.sat γ) (L.post γ) :=
  Machine.Safe.triple₀ (Machine.withGhost_equivariant (El := TyDen I.base) hE)
    (L.supports_post γ) fun k hk => ⟨supp γ, (h γ k hk _ subset_rfl).close monotone_const⟩

end Rules

/-- Soundness: a derivable judgement for a region that may spawn is valid. -/
theorem DerSD16.sound {Sg : SpecsD16 I} {𝓔 : EffAlgD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 I Γ l) (r r' : RTmD16 I Γ l .reg) (P : AssnD16 I Γ),
      Sg.ax L r r' P → EqRegD16 L r r' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {s : STmD16 I Γ l} {P : AssnD16 I Γ}
    (h : DerSD16 Sg 𝓔 L s P) : ValidSD16 L s P :=
  DerSD16.proof_sound hE hI hW1 hW2 hSg hAx h

/-- A closed program that is derivable has its triple: it does not fault, and its exits,
when all its threads have ended, are in the postcondition. -/
theorem DerSD16.close_triple {Sg : SpecsD16 I} {𝓔 : EffAlgD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 I Γ l) (r r' : RTmD16 I Γ l .reg) (P : AssnD16 I Γ),
      Sg.ax L r r' P → EqRegD16 L r r' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 I Γ l} {s : STmD16 I Γ l} {P : AssnD16 I Γ}
    (h : DerSD16 Sg 𝓔 L s P) (γ : I.env Γ) :
    I.M.Triple (Machine.Sched.close (s.den γ)) (P.sat γ) (L.post γ) :=
  (h.sound hE hI hW1 hW2 hSg hAx).close hE γ

/-- `ro-inv` for a region that is joined: it is the rule of the note, under `lift`, with nothing
done after the exits (`L ≤ L · 1`). -/
theorem DerSD16.roInv {Sg : SpecsD16 I} {𝓔 : EffAlgD16 I} {m : Mode} {l : S.LTy} {L : LTyRD16 I Γ l}
    {r : RTmD16 I Γ l .reg} {P : AssnD16 I Γ} {ε : 𝓔.E Γ} (d : DerD16 Sg 𝓔 (.reg m L r P ε))
    (hro : 𝓔.pred .ro ε) (hr : r.Thr) (F' F : AssnD16 I Γ) :
    DerSD16 Sg 𝓔 ((L.and F').star F) (.lift r) ((P.and F').star F) :=
  .narrow (.lift (.roInv d hro F' F 𝓔.one) hr) (SubDD16.seq _ _)

end Ref

end SSA
