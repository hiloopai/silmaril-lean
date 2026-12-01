module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Defs

/-! # A shared spine of requests with each program's own query blocks

- A `Spine Φ Δ` is a finite sequence of requests `g₀(a₀), g₁(a₁), …`.
  - The argument of each request is a symbolic value over `Δ` and the
    earlier replies.
  - `sp.finalCtx` is `Δ` followed by all replies.
  - `sp.weaken` embeds an intermediate reply context into `sp.finalCtx`.
  - `sp.requests t` binds the requests in order and then runs `t`.
- A `Sched Φ sp` places one fixed query block before each request and one
  after the last.
  - Each block's keys are over the reply context at its position, so they may
    use earlier replies but no pure answer.
  - `sch.term Γ W body` is the program: blocks and requests interleaved, then
    `body`.
  - The program runs inside an actual context `Γ`, which also holds pure
    answers. `W` embeds the reply context into `Γ`.
  - The body sees `Δ`, every reply and every pure answer
    (`sch.bodyCtx Γ W`).
- `sch.allQueries` lists every query of the schedule, weakened to the final
  reply context.
- Given a list `K` over the final reply context and a selection
  `sel : sch.Sel K` locating each block query in `K`, `sch.slots K sel acc`
  is the slot map from the body context into the answer context of `K`.
  - It sends each reply to the reply and each pure answer to the answer of
    its query in `K`.
  - On the actual context it agrees with `acc`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- A shared sequence of requests whose arguments may use earlier replies. -/
inductive Spine (Φ : Type) [HasTy Φ (Ty α)] : {n : Nat} → BoundCtx (Ty α) n → Type where
  | done {n : Nat} {Δ : BoundCtx (Ty α) n} : Spine Φ Δ
  | step {n : Nat} {Δ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
      (rest : Spine Φ (Δ.snoc (instrTrg (τ := Ty α) g))) : Spine Φ Δ

namespace Spine

/-- The size of the final reply context. -/
def size : {n : Nat} → {Δ : BoundCtx (Ty α) n} → Spine Φ Δ → Nat
  | n, _, .done => n
  | _, _, .step _ _ rest => rest.size

/-- `Δ` followed by every reply. -/
def finalCtx : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (sp : Spine Φ Δ) → BoundCtx (Ty α) sp.size
  | _, Δ, .done => Δ
  | _, _, .step _ _ rest => rest.finalCtx

/-- The reply context inside the final one. -/
def weaken : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (sp : Spine Φ Δ) →
    BoundCtx.Renaming Δ sp.finalCtx
  | _, Δ, .done => .id Δ
  | _, Δ, .step g _ rest => (BoundCtx.Renaming.succ Δ (instrTrg (τ := Ty α) g)).comp rest.weaken

/-- Bind the requests in order, then run `t`. -/
def requests : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (sp : Spine Φ Δ) →
    Tm Empty Φ sp.size → Tm Empty Φ n
  | _, _, .done, t => t
  | _, _, .step g a rest, t => .let₁ (.op g a.term) (rest.requests t)

def requestsDerivation : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (sp : Spine Φ Δ) →
    {t : Tm Empty Φ sp.size} → {D : Ty α} → Derivation Φ Γ₀ sp.finalCtx t D →
      Derivation Φ Γ₀ Δ (sp.requests t) D
  | _, _, .done, _, _, d => d
  | _, _, .step g a rest, _, _, d => .let₁ (.op (f := g) a.derivation) (rest.requestsDerivation d)

/-- Every request of the spine is effectful. -/
def Effectful {ε : Type} [HasEff Φ ε] (pe : ε) :
    {n : Nat} → {Δ : BoundCtx (Ty α) n} → Spine Φ Δ → Prop
  | _, _, .done => True
  | _, _, .step g _ rest => ¬ IsPure pe g ∧ rest.Effectful pe

end Spine

/-- One query block before each request of a spine and one after the last. -/
inductive Sched (Φ : Type) [HasTy Φ (Ty α)] :
    {n : Nat} → {Δ : BoundCtx (Ty α) n} → Spine Φ Δ → Type where
  | final {n : Nat} {Δ : BoundCtx (Ty α) n} {k : Nat} (q : Fin k → Query Φ Δ) :
      Sched Φ (Spine.done (Δ := Δ))
  | step {n : Nat} {Δ : BoundCtx (Ty α) n} {k : Nat} (q : Fin k → Query Φ Δ) {g : Φ}
      {a : Symbol Δ (instrSrc (τ := Ty α) g)} {rest : Spine Φ (Δ.snoc (instrTrg (τ := Ty α) g))}
      (next : Sched Φ rest) : Sched Φ (Spine.step g a rest)

namespace Sched

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- The size of the body context, starting from an actual context of size `m`. -/
def bodySize : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} → Sched Φ sp → Nat → Nat
  | _, _, _, .final (k := k) _, m => m + k
  | _, _, _, .step (k := k) _ next, m => next.bodySize (m + k + 1)

/-- The context the body sees. -/
def bodyCtx : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} → (sch : Sched Φ sp) →
    {m : Nat} → (Γ : BoundCtx (Ty α) m) → BoundCtx.Renaming Δ Γ → BoundCtx (Ty α) (sch.bodySize m)
  | _, _, _, .final q, _, Γ, W => answerCtx Γ (fun i => (q i).rename W)
  | _, _, _, .step (g := g) q next, _, Γ, W =>
      next.bodyCtx ((answerCtx Γ (fun i => (q i).rename W)).snoc (instrTrg (τ := Ty α) g))
        ((W.comp (answerWeaken Γ (fun i => (q i).rename W))).up (instrTrg (τ := Ty α) g))

/-- The program: blocks and requests interleaved, then the body. -/
def term : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} → (sch : Sched Φ sp) →
    {m : Nat} → (Γ : BoundCtx (Ty α) m) → BoundCtx.Renaming Δ Γ →
      Tm Empty Φ (sch.bodySize m) → Tm Empty Φ m
  | _, _, _, .final q, _, _, W, body => bindQueries (fun i => (q i).rename W) body
  | _, _, _, .step (g := g) (a := a) q next, _, Γ, W, body =>
      bindQueries (fun i => (q i).rename W)
        (.let₁ (.op g (((a.rename W).rename (answerWeaken Γ (fun i => (q i).rename W))).term))
          (next.term _ ((W.comp (answerWeaken Γ (fun i => (q i).rename W))).up
            (instrTrg (τ := Ty α) g)) body))

def derivation : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} → (sch : Sched Φ sp) →
    {m : Nat} → (Γ : BoundCtx (Ty α) m) → (W : BoundCtx.Renaming Δ Γ) →
    {body : Tm Empty Φ (sch.bodySize m)} → {D : Ty α} →
      Derivation Φ Γ₀ (sch.bodyCtx Γ W) body D → Derivation Φ Γ₀ Γ (sch.term Γ W body) D
  | _, _, _, .final q, _, _, W, _, _, d => bindDerivation (fun i => (q i).rename W) d
  | _, _, _, .step (g := g) (a := a) q next, _, Γ, W, _, _, d =>
      bindDerivation (fun i => (q i).rename W)
        (.let₁ (.op (f := g) ((a.rename W).rename (answerWeaken Γ (fun i => (q i).rename W))).derivation)
          (next.derivation _ _ d))

/-- Every query of the schedule, weakened to the final reply context. -/
def allQueries : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} → Sched Φ sp →
    List (Query Φ sp.finalCtx)
  | _, _, _, .final q => List.ofFn fun i => (q i).rename (Spine.done).weaken
  | _, _, _, .step (g := g) (a := a) (rest := rest) q next =>
      (List.ofFn (fun i => (q i).rename (Spine.step g a rest).weaken) :
        List (Query Φ rest.finalCtx)) ++ next.allQueries

/-- A location in `K` for every query of the schedule. -/
def Sel {M : Nat} : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} → Sched Φ sp →
    (Fin M → Query Φ sp.finalCtx) → Type
  | _, _, _, .final (k := k) q, K => {σ : Fin k → Fin M // ∀ i, K (σ i) = (q i).rename (Spine.done).weaken}
  | _, _, _, .step (k := k) (g := g) (a := a) (rest := rest) q next, K =>
      {σ : Fin k → Fin M // ∀ i, K (σ i) = (q i).rename (Spine.step g a rest).weaken} × next.Sel K

/-- Extend a slot map by one block of answers. -/
def extendSlots {m M' : Nat} (acc : Fin m → Fin M') : {k : Nat} → (Fin k → Fin M') →
    Fin (m + k) → Fin M'
  | 0, _ => acc
  | k + 1, slot => Fin.cases (slot (Fin.last k)) (extendSlots acc (fun i : Fin k => slot i.castSucc))

/-- The slot map from the body context into the answer context of `K`. -/
def slots {M : Nat} : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} →
    (sch : Sched Φ sp) → (K : Fin M → Query Φ sp.finalCtx) → sch.Sel K → {m : Nat} →
      (Fin m → Fin (sp.size + M)) → Fin (sch.bodySize m) → Fin (sp.size + M)
  | _, _, _, .final _, _, sel, _, acc =>
      extendSlots acc (fun i => answerSlot _ (sel.1 i))
  | _, _, _, .step (rest := rest) _ next, K, sel, _, acc =>
      next.slots K sel.2
        (Fin.cases ((answerWeaken rest.finalCtx K).toFun (rest.weaken.toFun 0))
          (extendSlots acc (fun i => answerSlot _ (sel.1.1 i))))

end Sched

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
