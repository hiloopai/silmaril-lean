module

public import Silmaril.Semantics.SparcTso.Footprint.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# SPARC TSO: footprints of pomsets

Kavanagh–Brookes (arXiv:1711.00931v4) §3.4, global-write environments `Γ(P)` and
Def. 3.4, the footprint `⟦P⟧_Λ` of a pomset `P` under `Λ ∈ Γ(P)`.

Representation choices:

* **Environments keep event identity.** The paper identifies `P` with its image
  in `Λ ∈ Γ(P) = ⋃_{L ∈ Ls} Lin(P ∥ L)`, and the `Par` rule deletes actions *of
  `P₂`*, which label lists cannot express when `P₁` and `P₂` share labels. An
  environment is therefore a list of `Slot P`: an event `inl e` of `P` or a
  foreign global write `inr (x, v)`. `Gamma P` holds when every event occurs exactly
  once and the list respects `<_P`. This is a linearisation of `P ∥ L`, with `L`
  the foreign writes in their order.
* **`P = P₁;P₂` and `P = P₁ ∥ P₂` up to isomorphism.** The rules split `P` by a
  predicate `D` on its events, with `P₁ = P↾D` and `P₂ = P↾¬D` (`Pomset.induced`).
  For `Seq`, every `D`-event precedes every other event. For `Par`, no
  `D`-event is comparable with another event. These are exactly the
  decompositions of `P` as a sequential or parallel composition up to
  isomorphism. Only finite pomsets have environments, so the paper's
  infinite-left case of `;` does not arise.
* **`Seq`.** `Λ = Λ₁;Λ₂`, where the events of `Λ₁` lie in `D` and those of
  `Λ₂` do not. Each `Λᵢ` is moved to `Slot Pᵢ`, and foreign writes are kept
  where they stand.
* **`Act`.** The `Act` rule's environment is `Λ₁;{λ};Λ₂` with foreign writes
  `Λ₁, Λ₂ ∈ Ls`.
* **`Par`, disclosed reading.** `Λᵢ` keeps `Pᵢ`'s events and turns the *global
  writes* of the other component into foreign writes. It deletes the other
  component's reads, buffer writes **and `δ` actions**. The paper deletes only
  reads and buffer writes, but then any `δ` of the other side would leave
  `Λᵢ ∉ Γ(Pᵢ)`, since `Ls = lists(A_w)`. The rule also requires `τ₁ ⇑ τ₂`, so that
  `τ₁ ∪ τ₂` is a state, as in Prop. 3.8.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe u u' v w

open Pomset BState Footstep

variable {Loc : Type v} {Val : Type w}

/-- Positions of a global-write environment for `P`: an event of `P` or a foreign
global write `x := v`. -/
abbrev Slot (P : Pomset.{u} (Act Loc Val)) := P.E ⊕ (Loc × Val)

namespace Slot

variable {P : Pomset.{u} (Act Loc Val)}

/-- The action at a position. -/
def label : Slot P → Act Loc Val
  | .inl e => P.label e
  | .inr (x, v) => .write x v

/-- Positions of the sub-pomset `P↾D` as positions of `P`. -/
def lift (D : P.E → Prop) : Slot (P.induced D) → Slot P
  | .inl e => .inl e.1
  | .inr w => .inr w

open Classical in
/-- The `Par` projection onto `P↾D`: keep `D`-events; the other component's global
writes become foreign writes and its other actions are deleted. -/
noncomputable def parProj (D : P.E → Prop) : Slot P → Option (Slot (P.induced D))
  | .inl e =>
    if h : D e then some (.inl ⟨e, h⟩)
    else match P.label e with
      | .write x v => some (.inr (x, v))
      | _ => none
  | .inr w => some (.inr w)

/-- Positions of the left operand of `P · Q`. -/
def inLeft {Q : Pomset.{u} (Act Loc Val)} : Slot P → Slot (Pomset.concat P Q) :=
  Sum.map Sum.inl id

/-- Positions of the right operand of `Q · P`. -/
def inRight {Q : Pomset.{u} (Act Loc Val)} : Slot P → Slot (Pomset.concat Q P) :=
  Sum.map Sum.inr id

/-- Positions of the left operand of `P ∥ Q`. -/
def parInLeft {Q : Pomset.{u} (Act Loc Val)} : Slot P → Slot (Pomset.par P Q) :=
  Sum.map Sum.inl id

/-- Positions of the right operand of `Q ∥ P`. -/
def parInRight {Q : Pomset.{u} (Act Loc Val)} : Slot P → Slot (Pomset.par Q P) :=
  Sum.map Sum.inr id

/-- The global write at a position, if any. -/
def globalWrite (x : Slot P) : Option (Loc × Val) :=
  match x.label with
  | .write y v => some (y, v)
  | _ => none

/-- Positions transported along an isomorphism `P ≅ Q`. -/
def map {Q : Pomset.{u'} (Act Loc Val)} (e : Iso P Q) : Slot P → Slot Q :=
  Sum.map e.toEquiv id

end Slot

/-- `Λ↾A_w`: the global writes of `Λ`, in order, as an environment list. -/
def globalWrites {P : Pomset.{u} (Act Loc Val)} (Λ : List (Slot P)) : List (Loc × Val) :=
  Λ.filterMap Slot.globalWrite

/-- `Λ ∈ Γ(P)`: every event of `P` occurs exactly once in `Λ`, in an order extending `<_P`;
the remaining entries are foreign global writes. -/
def Gamma (P : Pomset.{u} (Act Loc Val)) (Λ : List (Slot P)) : Prop :=
  (∀ e, ∃! i : Fin Λ.length, Λ.get i = .inl e) ∧
    ∀ (i j : Fin Λ.length) (a b : P.E), Λ.get i = .inl a → Λ.get j = .inl b → P.lt a b → i < j

variable [DecidableEq Loc]

/-- Def. 3.4: `FP P Λ s` holds when `s ∈ ⟦P⟧_Λ`, the least family closed under:

* `Act`: if `P = {λ}` and `Λ = Λ₁;P;Λ₂` with `Λ₁, Λ₂ ∈ Ls`, then
  `⟦P⟧_Λ ⊇ ⟦Λ₁⟧* ◁ ⟦λ⟧ ◁ ⟦Λ₂⟧*`. (The paper writes `=`. `Act` is the only rule
  that applies to a one-event pomset, which `FP.single_iff` checks.)
* `Seq`: if `P = P₁;P₂` and `Λ = Λ₁;Λ₂`, then `⟦P₁⟧_{Λ₁} ◁ ⟦P₂⟧_{Λ₂} ⊆ ⟦P⟧_Λ`.
* `Par`: if `P = P₁ ∥ P₂`, with `Λᵢ` as described in the module docstring,
  `(σᵢ,τᵢ) ∈ ⟦Pᵢ⟧_{Λᵢ}`, `ζ(σᵢ)`, `ζ(τᵢ)`, `σ₁ ⇑ σ₂` and `τ₁ ⇑ τ₂`, then
  `(σ₁ ∪ σ₂, τ₁ ∪ τ₂) ∈ ⟦P⟧_Λ`. -/
inductive FP : (P : Pomset.{u} (Act Loc Val)) → List (Slot P) → Footstep Loc Val → Prop
  | act (P : Pomset.{u} (Act Loc Val)) (e : P.E) (he : ∀ e', e' = e)
      (L₁ L₂ : List (Loc × Val)) (s : Footstep Loc Val)
      (hs : s ∈ seqFp (seqFp (envFp L₁) (P.label e).footprint) (envFp L₂)) :
      FP P (L₁.map .inr ++ .inl e :: L₂.map .inr) s
  | seq (P : Pomset.{u} (Act Loc Val)) (D : P.E → Prop)
      (hD : ∀ a b, D a → ¬ D b → P.lt a b)
      (Λ₁ : List (Slot (P.induced D))) (Λ₂ : List (Slot (P.induced fun e => ¬ D e)))
      (s₁ s₂ : Footstep Loc Val)
      (h₁ : FP (P.induced D) Λ₁ s₁) (h₂ : FP (P.induced fun e => ¬ D e) Λ₂ s₂)
      (ok : SeqOk s₁ s₂) :
      FP P (Λ₁.map (Slot.lift D) ++ Λ₂.map (Slot.lift _)) (s₁.seq s₂)
  | par (P : Pomset.{u} (Act Loc Val)) (D : P.E → Prop)
      (hD : ∀ a b, D a → ¬ D b → ¬ P.lt a b ∧ ¬ P.lt b a)
      (Λ : List (Slot P)) (s₁ s₂ : Footstep Loc Val)
      (h₁ : FP (P.induced D) (Λ.filterMap (Slot.parProj D)) s₁)
      (h₂ : FP (P.induced fun e => ¬ D e) (Λ.filterMap (Slot.parProj _)) s₂)
      (z₁ : Zeta s₁.1) (z₁' : Zeta s₁.2) (z₂ : Zeta s₂.1) (z₂' : Zeta s₂.2)
      (c : Compat s₁.1 s₂.1) (c' : Compat s₁.2 s₂.2) :
      FP P Λ (union s₁.1 s₂.1, union s₁.2 s₂.2)

/-- The footprint `⟦P⟧_Λ`. -/
def pomsetFp (P : Pomset.{u} (Act Loc Val)) (Λ : List (Slot P)) : Set (Footstep Loc Val) :=
  {s | FP P Λ s}

/-! ## Footprints of sub-pomsets, with environments in the ambient pomset

`FPR P S Λ s` is `FP (P↾S) Λ' s` with `Λ = Λ'.map (Slot.lift S)` (`FPR.iff_fp`),
restated so that every sub-pomset is a predicate on the events of `P` and every
environment is a `List (Slot P)`. Nested restrictions `(P↾S)↾D` become
predicates `T ⊆ S`. This is how decompositions of `⟦P⟧_Λ` are compared. -/

open Classical in
/-- The `Par` projection inside `P`: keep the events of `T`, turn other global
writes into foreign writes, delete other actions. -/
noncomputable def Slot.relProj {P : Pomset.{u} (Act Loc Val)} (T : P.E → Prop) :
    Slot P → Option (Slot P)
  | .inl e =>
    if T e then some (.inl e)
    else match P.label e with
      | .write x v => some (.inr (x, v))
      | _ => none
  | .inr w => some (.inr w)

open Classical in
/-- Positions of `P` as positions of `P↾S`; events outside `S` are dropped. -/
noncomputable def Slot.restrict {P : Pomset.{u} (Act Loc Val)} (S : P.E → Prop) :
    Slot P → Option (Slot (P.induced S))
  | .inl e => if h : S e then some (.inl ⟨e, h⟩) else none
  | .inr w => some (.inr w)

/-- Def. 3.4 for the sub-pomsets `P↾S` of a fixed pomset `P`. -/
inductive FPR (P : Pomset.{u} (Act Loc Val)) :
    (P.E → Prop) → List (Slot P) → Footstep Loc Val → Prop
  | act (S : P.E → Prop) (e : P.E) (hS : S e) (he : ∀ a, S a → a = e)
      (L₁ L₂ : List (Loc × Val)) (s : Footstep Loc Val)
      (hs : s ∈ seqFp (seqFp (envFp L₁) (P.label e).footprint) (envFp L₂)) :
      FPR P S (L₁.map .inr ++ .inl e :: L₂.map .inr) s
  | seq (S T : P.E → Prop) (hT : ∀ a, T a → S a)
      (hD : ∀ a b, T a → S b → ¬ T b → P.lt a b)
      (Λ₁ Λ₂ : List (Slot P)) (s₁ s₂ : Footstep Loc Val)
      (h₁ : FPR P T Λ₁ s₁) (h₂ : FPR P (fun a => S a ∧ ¬ T a) Λ₂ s₂) (ok : SeqOk s₁ s₂) :
      FPR P S (Λ₁ ++ Λ₂) (s₁.seq s₂)
  | par (S T : P.E → Prop) (hT : ∀ a, T a → S a)
      (hD : ∀ a b, T a → S b → ¬ T b → ¬ P.lt a b ∧ ¬ P.lt b a)
      (Λ : List (Slot P)) (hΛ : ∀ a, .inl a ∈ Λ → S a) (s₁ s₂ : Footstep Loc Val)
      (h₁ : FPR P T (Λ.filterMap (Slot.relProj T)) s₁)
      (h₂ : FPR P (fun a => S a ∧ ¬ T a) (Λ.filterMap (Slot.relProj fun a => S a ∧ ¬ T a)) s₂)
      (z₁ : Zeta s₁.1) (z₁' : Zeta s₁.2) (z₂ : Zeta s₂.1) (z₂' : Zeta s₂.2)
      (c : Compat s₁.1 s₂.1) (c' : Compat s₁.2 s₂.2) :
      FPR P S Λ (union s₁.1 s₂.1, union s₁.2 s₂.2)

/-- The environment of the left component of `P₁ ∥ P₂` (Prop. 3.8): its events, the
global writes of `P₂` as foreign writes, and the foreign writes. -/
def Slot.parLeftProj {P₁ P₂ : Pomset.{u} (Act Loc Val)} (x : Slot (Pomset.par P₁ P₂)) :
    Option (Slot P₁) :=
  match (x : (P₁.E ⊕ P₂.E) ⊕ (Loc × Val)) with
  | .inl (.inl a) => some (.inl a)
  | .inl (.inr b) => match P₂.label b with
    | .write y v => some (.inr (y, v))
    | _ => none
  | .inr w => some (.inr w)

/-- The environment of the right component of `P₁ ∥ P₂`. -/
def Slot.parRightProj {P₁ P₂ : Pomset.{u} (Act Loc Val)} (x : Slot (Pomset.par P₁ P₂)) :
    Option (Slot P₂) :=
  match (x : (P₁.E ⊕ P₂.E) ⊕ (Loc × Val)) with
  | .inl (.inr b) => some (.inl b)
  | .inl (.inl a) => match P₁.label a with
    | .write y v => some (.inr (y, v))
    | _ => none
  | .inr w => some (.inr w)

/-! ## `n`-ary decompositions (Props. 3.6 and 3.8) -/

/-- `⟦P↾T₁⟧_{Λ₁} ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦P↾Tₙ⟧_{Λₙ} ◁ ⟦Eₙ⟧*` for blocks `(Tᵢ, Λᵢ, Eᵢ)`. -/
def blockFp (P : Pomset.{u} (Act Loc Val)) :
    List ((P.E → Prop) × List (Slot P) × List (Loc × Val)) → Set (Footstep Loc Val)
  | [] => unitFp
  | (T, Λ, E) :: rest => seqFp (seqFp {t | FPR P T Λ t} (envFp E)) (blockFp P rest)

/-- The environment `Λ₁;E₁;⋯;Λₙ;Eₙ` of blocks `(Tᵢ, Λᵢ, Eᵢ)`. -/
def blockEnv {P : Pomset.{u} (Act Loc Val)} :
    List ((P.E → Prop) × List (Slot P) × List (Loc × Val)) → List (Slot P)
  | [] => []
  | (_, Λ, E) :: rest => Λ ++ (E.map .inr ++ blockEnv rest)

/-- `⟦P↾T₁⟧_{Λ↾T₁} ∥ ⋯ ∥ ⟦P↾Tₙ⟧_{Λ↾Tₙ}` (Prop. 3.8's operator, right-nested). -/
def parBlocks (P : Pomset.{u} (Act Loc Val)) (Λ : List (Slot P)) :
    List (P.E → Prop) → Set (Footstep Loc Val)
  | [] => unitFp
  | [T] => {t | FPR P T (Λ.filterMap (Slot.relProj T)) t}
  | T :: T' :: rest =>
    parFp {t | FPR P T (Λ.filterMap (Slot.relProj T)) t} (parBlocks P Λ (T' :: rest))

/-! ## Write counts (Prop. 3.11) -/

/-- The number `b_x` of buffer writes `x̄ := _` in `P`. -/
noncomputable def bufWriteCount (P : Pomset.{u} (Act Loc Val)) (x : Loc) : ℕ :=
  Nat.card {a : P.E // ∃ v, P.label a = .bufWrite x v}

/-- The number `g_x` of global writes `x := _` in `P`. -/
noncomputable def writeCount (P : Pomset.{u} (Act Loc Val)) (x : Loc) : ℕ :=
  Nat.card {a : P.E // ∃ v, P.label a = .write x v}

/-- The value of a buffer write `x̄ := v`, if the action is one. -/
def Act.bufWriteVal (x : Loc) : Act Loc Val → Option Val
  | .bufWrite y v => if y = x then some v else none
  | _ => none

/-- The value of a buffer write to `x` at a position, if any. -/
def Slot.bufWriteVal {P : Pomset.{u} (Act Loc Val)} (x : Loc) :
    Slot P → Option Val
  | .inl e => (P.label e).bufWriteVal x
  | .inr _ => none

/-- The value of the last buffer write `x̄ := v` in `Λ`, if any. -/
def lastBufWrite {P : Pomset.{u} (Act Loc Val)} (Λ : List (Slot P))
    (x : Loc) : Option Val :=
  (Λ.filterMap (Slot.bufWriteVal x)).getLast?

/-! ## Linear pomsets (Cor. 3.7) -/

/-- `⟦λ₁⟧ ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦λₙ⟧ ◁ ⟦Eₙ⟧*` for the steps `(λᵢ, Eᵢ)`. -/
def linFp : List (Act Loc Val × List (Loc × Val)) → Set (Footstep Loc Val)
  | [] => unitFp
  | (a, E) :: rest => seqFp (seqFp a.footprint (envFp E)) (linFp rest)

/-- The environment `{e₁};E₁;⋯;{eₙ};Eₙ` for the events `eᵢ` and foreign writes `Eᵢ`. -/
def linEnv {P : Pomset.{u} (Act Loc Val)} : List (P.E × List (Loc × Val)) → List (Slot P)
  | [] => []
  | (e, E) :: rest => .inl e :: (E.map .inr ++ linEnv rest)

namespace PomsetFootprintExamples

/-- `x̄:=1 → x:=1`, with events `0 : x̄:=1` and `1 : x:=1`. -/
abbrev flushPomset : Pomset.{0} (Act Unit ℕ) where
  E := Fin 2
  lt a b := a.val < b.val
  lt_irrefl _ := Nat.lt_irrefl _
  lt_trans := Nat.lt_trans
  label := ![.bufWrite () 1, .write () 1]

/-- `δ ∥ δ`, with events `false` and `true` and no order. -/
abbrev skipPar : Pomset.{0} (Act Unit ℕ) where
  E := Bool
  lt _ _ := False
  lt_irrefl _ h := h
  lt_trans h _ := h
  label _ := .skip

end PomsetFootprintExamples

end Silmaril.Semantics.SparcTso
