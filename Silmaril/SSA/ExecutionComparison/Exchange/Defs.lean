module

public import Silmaril.SSA.PrimitiveExchange.Thms

/-!
# Two interpretations of the same sequential syntax

New independence argument for Neel Krishnaswami's λ_lab, theory §8.2.
See [the source notice](../../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section

namespace SSA.ExecutionComparison.Exchange

open Nom Ref PrimitiveExchange
noncomputable section

/-- In the local interpretation both extra commands stop and preserve the state.
The other primitives and the specification language stay the same. -/
def returns : (k : Op) → State → Set (Res ℕ (TyDen base (sig.etrg k) × State))
  | .cmd _, w => {Res.mk ∅ (stop, w)}
  | k, w => steps k w

def localMachine : Machine ℕ actions State where
  step a w := some (returns a.kind w)

@[reducible] def I : Model ℕ sig State :=
  { model with mach := localMachine, sched := { scheduler with step_eq := fun _ => rfl } }

variable {Γ : Ctx sig} {l : sig.LTy} {p : sig.CTy}

/-- Erase the model index while retaining exactly the same predicate. -/
def pred (P : Assn I Γ) : Assn model Γ := ⟨P.sat, P.smul_mem⟩

def labels : {l : sig.LTy} → LTyR I Γ l → LTyR model Γ l
  | _, .arr A P φ => .arr A (pred P) φ
  | _, .prod L K => .prod (labels L) (labels K)
  | _, .top => .top

/-- A partial loop independent of the context and the stoup. -/
def spin : RTm model Γ l .reg := .app (.fix .top (.snd .stoup)) .unit

/-- Reinterpret the sequential syntax literally. The partial-only par rule
has no congruence rule. Erasing par to a silent loop avoids transferring
its machine-specific thread premise. -/
def term : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} → RTm I Γ l p → RTm model Γ l p
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (term t)
  | _, _, _, .snd t => .snd (term t)
  | _, _, _, .pair t u => .pair (term t) (term u)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (term r)
  | _, _, _, .fix s t => .fix (term s) (term t)
  | _, _, _, .app t v => .app (term t) v
  | _, _, _, .let_ v r => .let_ v (term r)
  | _, _, _, .op f v r => .op f v (term r)
  | _, _, _, .letpair v r => .letpair v (term r)
  | _, _, _, .case v r s => .case v (term r) (term s)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (term t) (term u)
  | _, _, _, .inhale A P r => .inhale A (pred P) (term r)
  | _, _, _, .exhale A P r => .exhale A (pred P) (term r)
  | _, _, _, .observe A P r => .observe A (pred P) (term r)
  | _, _, _, .new r => .new (term r)
  | _, _, _, .par _ _ _ => spin

/-- Admit every equation valid in both interpretations. The action contracts
and freshness attributes are identical. -/
def shared : Specs I where
  sp k := ⟨(spec k).G, (spec k).pre, (spec k).post, (spec k).pre_smul, (spec k).post_smul⟩
  fresh := specs.fresh
  ax L r s P := EqReg L r s P ∧ EqReg (labels L) (term r) (term s) (pred P)

/-- All valid ground equations of the separating interpretation. -/
def target : Specs model := { specs with ax := EqReg }

theorem det (k : Op) (h : model.Deterministic k) : I.Deterministic k := by
  cases k <;> try exact h
  rintro _ _ _ ⟨⟩ _ hx _ hy
  exact hx.trans hy.symm

/-- Keep the conservative generator attributes even when a new interpretation
could justify a stronger effect. -/
def grades : EffAlg I :=
  { effects with
    le := fun P => effects.le (pred P)
    pred_le := fun _ _ _ _ sub h _ hg => h _ (sub hg)
    ro_act := fun k _ h => by
      obtain ⟨rfl, hr⟩ := h (.act k) rfl
      exact hr
    det_act := fun k _ h => det k (h (.act k) rfl) }

def judge : Judg I grades → Judg model effects
  | .reg m L r P ε => .reg m (labels L) (term r) (pred P) ε
  | .lab m L t K => .lab m (labels L) (term t) (labels K)
  | .eqReg L r s P => .eqReg (labels L) (term r) (term s) (pred P)
  | .eqLab L t u K => .eqLab (labels L) (term t) (term u) (labels K)

/-- Reindex the test from PrimitiveExchange in the local model. -/
abbrev Prefix := RTm I [] U .reg

/-- The left branch exits. The right branch jumps back to the loop header. -/
def round : RTm I [] (.prod U U) (.lab U) :=
  .lam (.op (Op.cmd .tick) .unit (.case (.var .z)
    (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit)))

def loop : Prefix := .app (.fix .stoup round) .unit

/-- Run the second primitive once, ignoring the result. -/
def commit : Prefix := .op (Op.cmd .seal) .unit (.exit .unit)

/-- The common continuation ignores the two unit arguments. -/
def done : RTm I [.unit, .unit] U .reg := .exit .unit

def before : Prefix := .slet (.lam (.slet (.lam done) commit.wk)) loop
def after : Prefix := .slet (.lam (.slet (.lam (done.ren Ren.swap)) loop.wk)) commit

def exits : LTyR I [] U := .arr .unit .top Fx.one
def inputs : Assn I [] := (Assn.top.star .top).star .emp

end
end SSA.ExecutionComparison.Exchange
