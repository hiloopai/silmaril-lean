module

public import Silmaril.SSA.Krishnaswami.Ref.Par.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Ren.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Par.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

/-- The actions of a thread: the actions of a typed term, and the choice. -/
def ModelD16.TAct (I : ModelD16 𝔸 S W) (a : I.sig.Act) : Prop :=
  Machine.GAct (TyDen I.base) I.mach a ∨ a = I.sch.ch

/-- Every action of the tree of `r` is an action of a thread. -/
def RTmD16.Thr {l : S.LTy} (r : RTmD16 I Γ l .reg) : Prop :=
  ∀ γ, Machine.Acts I.TAct (r.den γ)

/-- The same for a label term. -/
def RTmD16.ThrLab {l k : S.LTy} (t : RTmD16 I Γ l (.lab k)) : Prop :=
  ∀ γ e, Machine.Acts I.TAct (t.den γ e)

theorem ModelD16.tAct_persAct (I : ModelD16 𝔸 S W) (hW1 : NomSepAlg.W1 𝔸 W) (a : I.sig.Act)
    (h : I.TAct a) : I.M.PersAct a :=
  I.sch.ghost_persAct hW1 a h

/-- A typed region whose actions are those of a thread is a thread (`Par/Nest.lean`). -/
theorem ValidRegD16.thread {m : Mode} {ε : Fx} {l : S.LTy} {L : LTyRD16 I Γ l} {r : RTmD16 I Γ l .reg}
    {P : AssnD16 I Γ} (h : ValidRegD16 m L r P ε) (hr : r.Thr) (γ : I.env Γ) :
    I.M.Thread I.TAct (r.den γ) (P.sat γ) (L.post γ) :=
  ⟨hr γ, (h γ).triple, ⟨supp γ, r.supports_den γ⟩, ⟨supp γ, L.supports_post γ⟩⟩

/-! ### A condition on the syntax -/

/-- Every action of a denotation is an action of a thread. -/
@[reducible]
def SemActsD16 (I : ModelD16 𝔸 S W) (l : S.LTy) : (P : S.CTy) → SemD16 I l P → Prop
  | .lab _, f => ∀ e, Machine.Acts I.TAct (f e)
  | .reg, c => Machine.Acts I.TAct c

/-- Every `exhale` of the term is of a determinate assertion, and every `observe` of a
functional one: the side conditions of the two typing rules. -/
def RTmD16.Wf : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → RTmD16 I Γ l P → Prop
  | _, _, _, .stoup => True
  | _, _, _, .fst t => t.Wf
  | _, _, _, .snd t => t.Wf
  | _, _, _, .pair t s => t.Wf ∧ s.Wf
  | _, _, _, .top => True
  | _, _, _, .lam r => r.Wf
  | _, _, _, .fix s t => s.Wf ∧ t.Wf
  | _, _, _, .app t _ => t.Wf
  | _, _, _, .let_ _ r => r.Wf
  | _, _, _, .op _ _ r => r.Wf
  | _, _, _, .letpair _ r => r.Wf
  | _, _, _, .case _ r₁ r₂ => r₁.Wf ∧ r₂.Wf
  | _, _, _, .abort _ => True
  | _, _, _, .slet t u => t.Wf ∧ u.Wf
  | _, _, _, .inhale _ _ r => r.Wf
  | _, _, _, .exhale _ P r => (∀ γ, (P.fam γ).Determinate) ∧ r.Wf
  | _, _, _, .observe _ P r => (∀ γ, (P.fam γ).Functional) ∧ r.Wf
  | _, _, _, .new r => r.Wf
  | _, _, _, .par r₁ r₂ r => r₁.Wf ∧ r₂.Wf ∧ r.Wf

end Ref

end SSA
