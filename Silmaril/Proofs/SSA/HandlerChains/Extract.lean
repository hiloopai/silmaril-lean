module

public import Silmaril.SSA.HandlerChains.Defs
public import Silmaril.SSA.HandlerChains.Walk.Thms
public import Silmaril.SSA.RecordDerivations.Thms
public import Silmaril.SSA.RecordEntailment.Thms

/-! # Recover intermediate sorts and handlers along independent cuts

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains.Proofs
open Ref SSA.Std BaseStructure RecordDerivations BasePreservation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {l k j : sig.LTy} {A B : sig.Ty} {bs : List sig.Ty}
local notation "I" => model N
local notation "St" => specs N
variable {L K : LTyR (model N) Γ l} {P : Assn (model N) (A :: Γ)}
    {p q : Chain N Γ l A bs} {φ : Fx}

private theorem inj_label (h : label p = label q) : p = q := by
  induction bs generalizing A with
  | nil => exact RTm.lam.inj h
  | cons _ _ ih =>
    obtain ⟨_, a, b⟩ := RTm.slet.inj h
    exact Prod.ext (RTm.lam.inj (eq_of_heq b)) (ih (eq_of_heq a))

private theorem wk_set (L : LTyR I Γ l) : (L.wk (A := A)).set .none = (L.set .none).wk := by
  induction L with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

private theorem wk_star (L : LTyR I Γ l) (F : Assn I Γ) :
    (L.star F).wk (A := A) = L.wk.star F.wk := by
  induction L with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

private theorem wk_sub (d : SubD K L) : SubD (K.wk (A := A)) L.wk := by
  induction d with
  | top => exact .top
  | arr e f => exact .arr (fun δ => e (δ.1.1, δ.2)) f
  | prod _ _ a b => exact .prod a b

theorem walk_refl (h : D St (.lab .part L (label p) (.arr A P φ))) : Walk St L P p p := by
  induction bs generalizing A φ with
  | nil => exact block (.reflReg (Abstraction.body h))
  | cons _ _ ih =>
    obtain ⟨T, a, b⟩ := RecordEntailment.split h
    cases T
    exact .single ⟨_, block (.reflReg (Abstraction.body b)), ih a⟩

private theorem shift (h : Walk St L P p q)
    (g : ∀ {A : sig.Ty} {r s : RTm I (A :: Γ) l .reg} {P : Assn I (A :: Γ)},
      Block St L.wk r s P → Block St K.wk r s P) : Walk St K P p q := by
  induction bs generalizing A with
  | nil => exact g h
  | cons B bs ih =>
    change Relation.TransGen _ _ _ at h
    induction h with
    | single e =>
      obtain ⟨R, a, b⟩ := e
      exact .single ⟨R, a, ih b⟩
    | tail _ e prev =>
      obtain ⟨R, a, b⟩ := e
      exact .tail prev ⟨R, a, ih b⟩

private theorem add_frame (h : Walk St L P p q) (F : Assn I Γ) : Walk St (L.star F) (P.star F.wk) p q := by
  induction bs generalizing A with
  | nil =>
    change Block St (L.star F).wk p q (P.star F.wk)
    rw [wk_star]
    exact block (h.eqn.frameEq F.wk)
  | cons B bs ih =>
    change Relation.TransGen _ _ _ at h
    induction h with
    | single e =>
      obtain ⟨R, a, b⟩ := e
      exact .single ⟨R.star F.wk, block (a.eqn.frameEq F.wk), ih b⟩
    | tail _ e prev =>
      obtain ⟨R, a, b⟩ := e
      exact .tail prev ⟨R.star F.wk, block (a.eqn.frameEq F.wk), ih b⟩

variable {M U : LTyR (model N) Γ k} {t u v : RTm (model N) Γ l (.lab k)}

/-- Shape recovery from either endpoint also recovers the sorts at *every*
interior cut, without a separate test on the cut terms. -/
private def Follow (L : LTyR I Γ l) :
    {k : sig.LTy} → LTyR I Γ k → RTm I Γ l (.lab k) → RTm I Γ l (.lab k) → Prop
  | _, .arr A P _, t, u => ∀ {bs : List sig.Ty} (p : Chain N Γ l A bs), t = label p →
      ∃ q : Chain N Γ l A bs, u = label q ∧ Walk St L P p q
  | _, .prod _ _, _, _ | _, .top, _, _ => True

private theorem follow_refl (d : D St (.lab .part L t M)) : Follow L M t t := by
  cases M <;> try trivial
  intro _ p e
  exact ⟨p, e, walk_refl (e ▸ d)⟩

private theorem follow_trans (a : Follow L M t u) (b : Follow L M u v) : Follow L M t v := by
  cases M <;> try trivial
  intro _ p e
  obtain ⟨q, f, x⟩ := a p e
  obtain ⟨r, g, y⟩ := b q f
  exact ⟨r, g, x.trans y⟩

private theorem follow_sub (a : Follow L M t u) (h : SubD M U) : Follow L U t u := by
  cases h with
  | top | prod => trivial
  | arr h _ =>
    intro _ p e
    obtain ⟨q, f, x⟩ := a p e
    exact ⟨q, f, x.restrict h⟩

private theorem follow_narrow (a : Follow L M t u) (h : SubD K L) : Follow K M t u := by
  cases M <;> try trivial
  intro _ p e
  obtain ⟨q, f, x⟩ := a p e
  exact ⟨q, f, shift x (fun b => b.move (wk_sub h))⟩

private theorem follow_eff (a : Follow L M t u) (h : L.set .none = K.set .none)
    (g : M.set .none = U.set .none) : Follow K U t u := by
  cases M <;> cases U <;> try trivial
  cases (LTyR.arr.inj g).1
  intro _ p e
  obtain ⟨q, f, x⟩ := a p e
  exact ⟨q, f, shift x (fun b => block (b.eqn.effEq (by rw [wk_set, wk_set, h])))⟩

private theorem follow_frame (a : Follow L M t u) (F : Assn I Γ) :
    Follow (L.star F) (M.star F) t u := by
  cases M <;> try trivial
  intro _ p e
  obtain ⟨q, f, x⟩ := a p e
  exact ⟨q, f, add_frame x F⟩

private theorem follow_lam {r s : RTm I (A :: Γ) l .reg} (e : D St (.eqReg L.wk r s P)) :
    Follow L (.arr A P φ) (.lam r) (.lam s) := by
  intro bs p h
  cases bs with
  | nil =>
    cases RTm.lam.inj h
    exact ⟨s, rfl, block e⟩
  | cons => cases h

private theorem follow_bind {V : LTyR I Γ j} {f g : RTm I Γ k (.lab j)}
    (a : Follow L M t u) (b : Follow M V f g) :
    Follow L V (.slet t f) (.slet u g) := by
  cases V <;> try trivial
  intro bs p h
  cases bs with
  | nil => cases h
  | cons B bs =>
    obtain ⟨e, d, c⟩ := RTm.slet.inj h
    cases e
    cases M
    obtain ⟨q, eq, z⟩ := a p.2 (eq_of_heq d)
    obtain ⟨r, er, y⟩ := b (bs := []) p.1 (eq_of_heq c)
    refine ⟨(r, q), ?_, .single ⟨_, block (y.eqn.effEq rfl), z⟩⟩
    rw [eq, er]; rfl

private def Pulled : Escape.Site.J N → Prop
  | .eqLab L t u M => Follow L M t u ∧ Follow L M u t
  | h => Escape.Proven h

private theorem node {b : Rule} (ok : StageRule b)
    (h : Step St (HeapTypicality.effects N) Pulled b (.eqLab L t u M)) :
    Follow L M t u ∧ Follow L M u t := by
  cases h with
  | reflLab a => exact ⟨follow_refl a, follow_refl a⟩
  | symmLab a => exact ⟨a.2, a.1⟩
  | transLab a b => exact ⟨follow_trans a.1 b.1, follow_trans b.2 a.2⟩
  | subEq a h => exact ⟨follow_sub a.1 h, follow_sub a.2 h⟩
  | narrowEqLab a h => exact ⟨follow_narrow a.1 h, follow_narrow a.2 h⟩
  | effEqLab a h e => exact ⟨follow_eff a.1 h e, follow_eff a.2 h e⟩
  | frameEqLab a F => exact ⟨follow_frame a.1 F, follow_frame a.2 F⟩
  | congLam a =>
    constructor
    · apply follow_lam; exact a
    · apply follow_lam; exact Der.symmReg a
  | congSletLab a b => exact ⟨follow_bind a.1 b.1, follow_bind a.2 b.2⟩
  | andBeta1 | andBeta2 | arrEta | stoupBetaLab | fixBeta | fixUnique | fixSim => exact False.elim ok
  | congPair => exact ⟨trivial, trivial⟩
  | andEta | topEta =>
    rename_i m _ _ _
    cases m
    exact ⟨trivial, trivial⟩
  | congFix | fixNat | fixDiag | congFst | congSnd =>
    cases M <;> try exact ⟨trivial, trivial⟩
    constructor <;> intro bs p e <;> cases bs <;> cases e

private theorem pull {i : Escape.Site.J N} (d : Outer StageRule i) : Pulled i := by
  induction d with
  | reg p | lab p | eqReg p => exact p
  | eqLab ok hs _ ih => exact node ok (step_mono ih hs)

/-- Recover intermediate stages without assuming their forms, typings or
membership in the endpoint grammar. -/
theorem extract (d : Outer StageRule (.eqLab L (label p) (label q) (.arr A P φ))) :
    Walk St L P p q := by
  obtain ⟨t, e, h⟩ := (pull d).1 p rfl
  rwa [← inj_label e] at h

end SSA.HandlerChains.Proofs
