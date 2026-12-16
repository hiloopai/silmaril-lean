module

public import Silmaril.SSA.Conservativity.Defs
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-!
# The sequential calculus in Neel Krishnaswami's *ssa-v2*

The real fragment of `Ref.RTm` has the same constructors as λ_lab.
The inclusion and partial erasure follow `lean/SSA/Conc/Embed.lean`.
Here the additional parallel node is `par`, and `Ref.Der` has fix-simulation.
-/

@[expose] public section

namespace SSA.Conservativity.Sequential

open Ref Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

/-- Include real code in the assertion calculus, preserving binders. -/
def embed (I : Model 𝔸 S W) : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} →
    LTm S Γ l p → RTm I Γ l p
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (embed I t)
  | _, _, _, .snd t => .snd (embed I t)
  | _, _, _, .pair t s => .pair (embed I t) (embed I s)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (embed I r)
  | _, _, _, .fix s t => .fix (embed I s) (embed I t)
  | _, _, _, .app t v => .app (embed I t) v
  | _, _, _, .let_ v r => .let_ v (embed I r)
  | _, _, _, .op f v r => .op f v (embed I r)
  | _, _, _, .letpair v r => .letpair v (embed I r)
  | _, _, _, .case v r s => .case v (embed I r) (embed I s)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (embed I t) (embed I u)

/-- Remove a ghost binder only when strengthening succeeds. Parallel composition
has no corresponding λ_lab node. -/
def erase : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → RTm I Γ l p → Option (LTm S Γ l p)
  | _, _, _, .stoup => some .stoup
  | _, _, _, .fst t => (erase t).map .fst
  | _, _, _, .snd t => (erase t).map .snd
  | _, _, _, .pair t s => (erase t).bind fun a => (erase s).map (.pair a)
  | _, _, _, .top => some .top
  | _, _, _, .lam r => (erase r).map .lam
  | _, _, _, .fix s t => (erase s).bind fun a => (erase t).map (.fix a)
  | _, _, _, .app t v => (erase t).map fun a => .app a v
  | _, _, _, .let_ v r => (erase r).map (.let_ v)
  | _, _, _, .op f v r => (erase r).map (.op f v)
  | _, _, _, .letpair v r => (erase r).map (.letpair v)
  | _, _, _, .case v r s => (erase r).bind fun a => (erase s).map (.case v a)
  | _, _, _, .abort v => some (.abort v)
  | _, _, _, .slet t u => (erase t).bind fun a => (erase u).map (.slet a)
  | _, _, _, .inhale _ _ r => (erase r).bind fun u => u.pren PRen.str
  | _, _, _, .exhale _ _ r => (erase r).bind fun u => u.pren PRen.str
  | _, _, _, .observe _ _ r => (erase r).bind fun u => u.pren PRen.str
  | _, _, _, .new r => (erase r).bind fun u => u.pren PRen.str
  | _, _, _, .par _ _ _ => none

/-- The trivial assertion at every exit, with the indicated effect predicates. -/
def exits (I : Model 𝔸 S W) (Γ : Ctx S) (φ : Fx) : (l : S.LTy) → LTyR I Γ l
  | .top => .top
  | .arr A => .arr A .top φ
  | .prod l k => .prod (exits I Γ φ l) (exits I Γ φ k)

/-- The trivial-type equation to derive in the sequential calculus. -/
def judgement (E : EffAlg I) : {p : S.CTy} → LTm S Γ l p → LTm S Γ l p → Judg I E
  | .reg, u, v => .eqReg (exits I Γ Fx.none l) (embed I u) (embed I v) .top
  | .lab k, u, v => .eqLab (exits I Γ Fx.none l) (embed I u) (embed I v) (exits I Γ Fx.none k)

/-- Sufficient effect laws for the sequential typing proof. Pure terms use `one`.
Other terms use a context-stable upper bound, represented here by `inhale`. -/
structure Grades (E : EffAlg I) : Prop where
  pure : ∀ {Γ}, E.fx (Γ := Γ) E.one = Fx.one
  wkOne : ∀ {Γ A}, E.wk (Γ := Γ) (A := A) E.one = E.one
  wkBound : ∀ {Γ A}, E.wk (Γ := Γ) (A := A) E.inhale = E.inhale
  joinOne : ∀ {Γ}, E.le (Γ := Γ) .top (E.join E.one E.one) E.one
  joinBound : ∀ {Γ}, E.le (Γ := Γ) .top (E.join E.inhale E.inhale) E.inhale
  oneBound : ∀ {Γ}, E.le (Γ := Γ) .top E.one E.inhale
  opBound : ∀ {Γ} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
    E.le .top (E.seq (E.act f v) E.inhale) E.inhale

/-- A conservative effect estimate for any machine. Actions promise no predicates. -/
def coarse (I : Model 𝔸 S W) : EffAlg I where
  E _ := Fx
  one := Fx.one
  seq := Fx.both
  join := Fx.both
  star := id
  act _ _ := Fx.none
  inhale := Fx.none
  exhale := Fx.detNb
  observe := Fx.one
  new := Fx.detNb
  par := Fx.none
  wk := id
  le _ := Fx.le
  pred π ε := ε.has π
  pred_seq _ _ _ := Fx.has_both.mp
  pred_join _ _ _ := Fx.has_both.mp
  pred_star _ _ := id
  pred_wk _ _ := id
  pred_le _ _ _ _ h h' := h.has h'
  ro_act _ _ h := h.elim
  det_act _ _ h := h.elim
  not_inhale := Fx.not_has_none
  not_ro_exhale := id
  not_ro_new := id
  not_par := Fx.not_has_none

end SSA.Conservativity.Sequential
