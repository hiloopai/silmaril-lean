module

public import Silmaril.SSA.HandlerChains.Walk.Defs
import Silmaril.Proofs.SSA.HandlerChains.Walk

/-! # From typed region comparisons to label equations

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains
open SSA.Std Ref SepAlg Nom
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {A B : sig.Ty} {l : sig.LTy}
local notation "I" => model N
variable {S : Specs (model N)} {L : LTyR (model N) Γ l}

theorem standard (N : Type) [DecidableEq N] [Infinite N] : SoundContracts (specs N) :=
  ⟨specs_valid, fun _ _ _ _ h => h.elim⟩

theorem SoundContracts.valid (c : SoundContracts S) {j : Judg I (HeapTypicality.effects N)}
    (d : D S j) : j.Valid :=
  Der.sound equivariant noInvent Heap.w1 SSA.Std.w2 c.actions c.equations d

section Regions
variable {r s t : RTm (model N) Γ l .reg} {P Q : Assn (model N) Γ}

/-- No check on any of the 123 inference rules inside the region proof. -/
theorem block (d : D (specs N) (.eqReg L r s P)) : Block (specs N) L r s P :=
  let h := BasePreservation.Endpoints.region (fun _ _ _ _ e => e) d
  ⟨h.1, h.2, d⟩

theorem Block.trans (a : Block S L r s P) (b : Block S L s t P) : Block S L r t P :=
  ⟨a.first, b.last, a.eqn.transReg b.eqn⟩

theorem Block.symm (a : Block S L r s P) : Block S L s r P :=
  ⟨a.last, a.first, a.eqn.symmReg⟩

theorem Block.restrict (a : Block S L r s P) (h : Q.Entails P) : Block S L r s Q :=
  ⟨a.first.conseq h, a.last.conseq h, a.eqn.conseqEq h⟩

theorem Block.move (a : Block S L r s P) {K : LTyR I Γ l} (h : SubD K L) : Block S K r s P :=
  ⟨a.first.narrowReg h, a.last.narrowReg h, a.eqn.narrowEq h⟩

end Regions

variable {bs : List sig.Ty} {P Q : Assn (model N) (A :: Γ)}
  {p q u : Chain N Γ l A bs}

/-- One use of stoup congruence at an arbitrary intermediate predicate. -/
theorem Walk.bind {R : Assn I (B :: Γ)} {f g : RTm I (A :: Γ) (.arr B) .reg}
    {t w : Chain N Γ l B bs} (a : Block S (port R).wk f g P) (b : Walk S L R t w) :
    Walk S L (bs := B :: bs) P (f, t) (g, w) := .single ⟨R, a, b⟩

/-- Compose without identifying the two internal interfaces. -/
theorem Walk.trans (a : Walk S L P p q) (b : Walk S L P q u) : Walk S L P p u := by
  cases bs with
  | nil => exact Block.trans a b
  | cons => exact Relation.TransGen.trans a b

theorem Walk.symm (h : Walk S L P p q) : Walk S L P q p :=
  Proofs.walk_symm h

theorem Walk.restrict (d : Walk S L P p q) (h : Q.Entails P) : Walk S L Q p q :=
  Proofs.walk_restrict d h

/-- Recover the two original typings and the label equation. -/
theorem Walk.typed (d : Walk S L P p q) :
    D S (.lab .part L (label p) (port P)) ∧ D S (.lab .part L (label q) (port P)) ∧
    D S (.eqLab L (label p) (label q) (port P)) :=
  Proofs.walk_typed d

/-- All supported exit predicates can be intersected. For an exit in a
frame use a representative avoiding the frame and environment. Cancellation
identifies the *same* residual heap for every predicate. -/
theorem typ_least {f : RTm I (A :: Γ) (.arr B) .reg} {R : Assn I (B :: Γ)}
    (d : TypReg (port R).wk f P) : TypReg (port (least f P)).wk f P :=
  Proofs.typ_least d

end SSA.HandlerChains
