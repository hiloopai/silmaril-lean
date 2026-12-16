module

public import Silmaril.SSA.Krishnaswami.Ref.Ren.Thms
public import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Par.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rule of `par` (lab-assertions-par.md 1.2, 10.3 (d), 10.11)

* `Model.TAct`: the actions of a thread: those of a typed term (`GAct`), and the choice of the
  scheduler.
* `RTm.Thr r`: every action of the tree of `r` is one of these.  It is a premise of the rule:
  a triple fixes the frame at the start of a run, and a thread of a `par` runs in a frame that
  the other thread changes, so the triple of a thread is of use only for actions that do not
  consult the frame beyond what an `inhale` does (`PersAct`).
* `ValidReg.par`: the rule, in the partial mode.  Its effect has no predicate.
* `RTm.thr_par`: a `par` of threads is a thread.
* `RTm.Wf`: the side conditions of the rules `exhale` and `observe`, on every `exhale` and
  `observe` of a term.  `RTm.Wf.thr`: if every action of the model is local ((I9)), a term with
  `Wf` has `Thr`.  A typed term need not have `Wf`: the rule `⊥` types every term.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

/-- The actions of a thread: the actions of a typed term, and the choice. -/
def Model.TAct (I : Model 𝔸 S W) (a : I.sig.Act) : Prop :=
  Machine.GAct (TyDen I.base) I.mach a ∨ a = I.sch.ch

/-- Every action of the tree of `r` is an action of a thread. -/
def RTm.Thr {l : S.LTy} (r : RTm I Γ l .reg) : Prop :=
  ∀ γ, Machine.Acts I.TAct (r.den γ)

/-- The same for a label term. -/
def RTm.ThrLab {l k : S.LTy} (t : RTm I Γ l (.lab k)) : Prop :=
  ∀ γ e, Machine.Acts I.TAct (t.den γ e)

theorem Model.tAct_persAct (I : Model 𝔸 S W) (hW1 : NomSepAlg.W1 𝔸 W) (a : I.sig.Act)
    (h : I.TAct a) : I.M.PersAct a :=
  I.sch.ghost_persAct hW1 a h

/-- A typed region whose actions are those of a thread is a thread (`Par/Nest.lean`). -/
theorem ValidReg.thread {m : Mode} {ε : Fx} {l : S.LTy} {L : LTyR I Γ l} {r : RTm I Γ l .reg}
    {P : Assn I Γ} (h : ValidReg m L r P ε) (hr : r.Thr) (γ : I.env Γ) :
    I.M.Thread I.TAct (r.den γ) (P.sat γ) (L.post γ) :=
  ⟨hr γ, (h γ).triple, ⟨supp γ, r.supports_den γ⟩, ⟨supp γ, L.supports_post γ⟩⟩

/-! ### A condition on the syntax -/

/-- Every action of a denotation is an action of a thread. -/
@[reducible]
def SemActs (I : Model 𝔸 S W) (l : S.LTy) : (P : S.CTy) → Sem I l P → Prop
  | .lab _, f => ∀ e, Machine.Acts I.TAct (f e)
  | .reg, c => Machine.Acts I.TAct c

/-- Every `exhale` of the term is of a determinate assertion, and every `observe` of a
functional one: the side conditions of the two typing rules. -/
def RTm.Wf : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → RTm I Γ l P → Prop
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
