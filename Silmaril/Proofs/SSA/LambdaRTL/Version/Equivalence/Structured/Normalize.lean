module

public import Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.Scope

public section

namespace Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured

open Silmaril.Elgot
open Silmaril.SSA.LambdaRTL Silmaril.SSA.LambdaRTL.Version
open Silmaril.SSA.LambdaRTL.Version.Equivalence Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

universe v w
variable {V L : Type w} {F : Type v} {M : Type w → Type w} {α : Type w}
variable [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]

/-- Naturality on the return value followed by pure uniformity on the loop state. -/
private theorem iterate {A B C D : Type w} (f : A → M (B ⊕ A)) (g : C → M (D ⊕ C))
    (p : B → D) (q : A → C) (h : ∀ a, Sum.map p q <$> f a = g (q a)) (a : A) :
    iter g (q a) = iter f a >>= fun b => pure (p b) := by
  let f' := mapReturn f (liftPure p)
  have comm : (f' >=> liftPure (Sum.map id q)) = (liftPure q >=> g) := by
    funext x
    change (f' x >>= _) = (pure (q x) >>= g)
    rw [pure_bind, ← h, ← bind_pure_comp]
    simp only [f', mapReturn, bind_assoc, liftPure]
    exact bind_congr fun s => by cases s <;> simp
  exact ((congrFun (LawfulElgotMonad.naturality f (liftPure p)) a).trans
    ((congrFun (LawfulElgotMonad.uniformity f' g q comm) a).trans (pure_bind _ _))).symm

variable [DecidableEq V] [DecidableEq L] (m : Model F M α)

omit [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M] [DecidableEq V] in
private theorem readVal (cur : V → ℕ) (σ : V → α) (ρ : V × ℕ → α) (a : Val V)
    (h : ∀ z ∈ a.fvList, ρ (z, cur z) = σ z) : (rn cur a).eval m ρ = a.eval m σ := by
  induction a with
  | var x => exact h x (by simp [Val.fvList])
  | unit => rfl
  | pair a b ia ib =>
    exact congrArg₂ m.pair (ia (fun z hz => h z (by simp [Val.fvList, hz])))
      (ib (fun z hz => h z (by simp [Val.fvList, hz])))

omit [LawfulMonad M] [Iterate M] [LawfulElgotMonad M] [DecidableEq V] in
private theorem readOp (cur : V → ℕ) (σ : V → α) (ρ : V × ℕ → α) (o : Op V F)
    (h : ∀ z ∈ o.fvList, ρ (z, cur z) = σ z) : (rnOp cur o).eval m ρ = o.eval m σ := by
  cases o <;> simp only [rnOp, Op.fvList, Op.eval] at h ⊢ <;> rw [readVal m cur σ ρ _ h]

private theorem write (cur : V → ℕ) (σ : V → α) (ρ : V × ℕ → α) (x z : V) (k : ℕ) (a : α)
    (h : z ≠ x → ρ (z, cur z) = σ z) :
    upd ρ (x, k) a (z, setv cur x k z) = upd σ x a z := by
  by_cases e : z = x <;> simp [setv, upd, e, h]

omit [LawfulElgotMonad M] in
private theorem decode (hm : m.PairLawful) (ys : List V) (p : V × ℕ) (cur : V → ℕ) (d : ℕ)
    (σ : V → α) (ρ : V × ℕ → α) (b : Loop.Region (V × ℕ) L F) (hp : ρ p = packVal m σ ys) :
    ∃ ρ', (Structured.unpack ys p d b).evalSSA m ρ = b.evalSSA m ρ' ∧
      ∀ z, ρ' (z, unpackCur ys cur d z) = if z ∈ ys then σ z else ρ (z, cur z) := by
  induction ys generalizing p cur d ρ with
  | nil => exact ⟨ρ, rfl, by simp [unpackCur]⟩
  | cons y ys ih =>
    let next := upd (upd ρ (y, d + 1) (σ y)) (y, d + 2) (packVal m σ ys)
    obtain ⟨ρ', hb, h⟩ := ih (y, d + 2) (setv cur y (d + 1)) (d + 2) next (by simp [next, upd])
    refine ⟨ρ', ?_, ?_⟩
    · simp only [Structured.unpack, Loop.Region.evalSSA, Op.eval, Val.eval, hp, packVal,
        pure_bind, hm.unpair_pair]
      exact hb
    · intro z
      rw [unpackCur, h]
      by_cases e : z = y <;> simp [next, upd, setv, e]

private def packet (ys : List V) (p : α × (V → α)) := m.pair p.1 (packVal m p.2 ys)

omit [LawfulElgotMonad M] in
private theorem receive (hm : m.PairLawful) (x : V) (ys : List V) (hx : x ∉ ys) (cur : V → ℕ)
    (d : ℕ) (p : α × (V → α)) (ρ : V × ℕ → α) (b : Loop.Region (V × ℕ) L F) :
    ∃ ρ', (handler x ys d b).evalSSA m (upd ρ (x, d + 1) (packet m ys p)) = b.evalSSA m ρ' ∧
      ∀ z, z = x ∨ z ∈ ys →
        ρ' (z, unpackCur ys (setv cur x (d + 2)) (d + 3) z) = upd p.2 x p.1 z := by
  let next := upd (upd (upd ρ (x, d + 1) (packet m ys p)) (x, d + 2) p.1) (x, d + 3) (packVal m p.2 ys)
  obtain ⟨ρ', hb, h⟩ := decode m hm ys (x, d + 3) (setv cur x (d + 2)) (d + 3) p.2 next b
    (by simp [next, upd])
  refine ⟨ρ', ?_, ?_⟩
  · simp only [handler, Loop.Region.evalSSA, Op.eval, Val.eval, upd, ↓reduceIte, packet, pure_bind,
      hm.unpair_pair]
    exact hb
  · intro z hz
    rw [h]
    rcases hz with rfl | hz
    · simp [next, hx, upd, setv]
    · have ne : z ≠ x := fun e => hx (e ▸ hz)
      simp [hz, upd, ne]

omit [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M] [DecidableEq V] in
private theorem encode_push (env : L → Option (List V)) (ℓ : L) (ys : List V) (e : L × α × (V → α)) :
    enc m (setl env ℓ ys) e = if e.1 = ℓ then (ℓ, packet m ys e.2) else enc m env e := by
  by_cases h : e.1 = ℓ <;> simp [enc, setl, h, packet]

omit [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M] [DecidableEq V] [DecidableEq L] in
private theorem encode_fst (env : L → Option (List V)) (e : L × α × (V → α)) :
    (enc m env e).1 = e.1 := by unfold enc; cases env e.1 <;> rfl

omit [DecidableEq V] in
/-- Match every iteration, including transfers to shadowed and enclosing labels. -/
private theorem run_loop (env : L → Option (List V)) (ℓ : L) (ys : List V)
    (f : α × (V → α) → M (L × α × (V → α))) (g : α → M (L × α))
    (h : ∀ p, g (packet m ys p) = f p >>= fun e => pure (enc m (setl env ℓ ys) e))
    (p : α × (V → α)) :
    iter (fun a => Loop.routeSSA ℓ <$> g a) (packet m ys p) =
      iter (fun q => Loop.routeRTL ℓ <$> f q) p >>= fun e => pure (enc m env e) := by
  apply iterate
  intro q
  rw [h]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply bind_congr
  intro e
  rw [encode_push]
  by_cases hit : e.1 = ℓ <;> simp [Loop.routeSSA, Loop.routeRTL, hit, encode_fst]

theorem version_evalSSA (hm : m.PairLawful) (r : Loop.Region V L F) env live cur d
    (σ : V → α) (ρ : V × ℕ → α) (hl : covers env live)
    (hc : ∀ z, needs r live z → ρ (z, cur z) = σ z) :
    (Structured.version env live cur d r).evalSSA m ρ =
      r.evalRTL m σ >>= fun e => pure (enc m env e) := by
  induction r generalizing env live cur d σ ρ with
  | br ℓ a =>
    rw [Structured.version, Loop.Region.evalSSA_ofAcyclic]
    exact Version.version_evalSSA m hm (.br ℓ a) env live cur d σ ρ hl hc
  | let1 x o r ih =>
    simp only [Structured.version, Loop.Region.evalSSA, Loop.Region.evalRTL, bind_assoc]
    rw [readOp m cur σ ρ o (fun z hz => hc z (by simp [needs, skeleton, Region.fvList, hz]))]
    refine bind_congr fun a => ih _ _ _ _ _ _ hl fun z h => write _ _ _ _ _ _ _ fun ne => ?_
    exact hc z (by simp [needs, skeleton, Region.fvList, ne] at h ⊢; tauto)
  | let2 x y o r ih =>
    simp only [Structured.version, Loop.Region.evalSSA, Loop.Region.evalRTL, bind_assoc]
    rw [readOp m cur σ ρ o (fun z hz => hc z (by simp [needs, skeleton, Region.fvList, hz]))]
    refine bind_congr fun a => bind_congr fun p => ih _ _ _ _ _ _ hl fun z h => ?_
    exact write _ _ _ _ _ _ _ fun ny => write _ _ _ _ _ _ _ fun nx =>
      hc z (by simp [needs, skeleton, Region.fvList, nx, ny] at h ⊢; tauto)
  | case o x r y s ir is =>
    simp only [Structured.version, Loop.Region.evalSSA, Loop.Region.evalRTL, bind_assoc]
    rw [readOp m cur σ ρ o (fun z hz => hc z (by simp [needs, skeleton, Region.fvList, hz]))]
    refine bind_congr fun a => bind_congr fun p => ?_
    cases p
    · exact ir _ _ _ _ _ _ hl fun z h => write _ _ _ _ _ _ _ fun ne =>
        hc z (by simp [needs, skeleton, Region.fvList, ne] at h ⊢; tauto)
    · exact is _ _ _ _ _ _ hl fun z h => write _ _ _ _ _ _ _ fun ne =>
        hc z (by simp [needs, skeleton, Region.fvList, ne] at h ⊢; tauto)
  | join r ℓ x t ir it | loop r ℓ x t ir it =>
    let ys := liveIns (skeleton t) x live
    have hx : x ∉ ys := by simp [ys, liveIns]
    have body := ir _ _ cur d σ ρ (hl.push ℓ ys) (fun z h => hc z (needs_body r t ℓ x live z h))
    have handle (env' : L → Option (List V)) (live' : List V) (hl' : covers env' live')
        (ok : ∀ z, needs t live' z → z = x ∨ z ∈ ys) (p : α × (V → α)) :
        (handler x ys d (Structured.version env' live' (unpackCur ys (setv cur x (d + 2)) (d + 3))
          (d + 3 + 2 * ys.length) t)).evalSSA m (upd ρ (x, d + 1) (packet m ys p)) =
            t.evalRTL m (upd p.2 x p.1) >>= fun e => pure (enc m env' e) := by
      obtain ⟨ρ', eq, agrees⟩ := receive m hm x ys hx cur d p ρ (Structured.version env' live'
        (unpackCur ys (setv cur x (d + 2)) (d + 3)) (d + 3 + 2 * ys.length) t)
      rw [eq]
      exact it _ _ _ _ _ _ hl' fun z hz => agrees z (ok z hz)
    simp only [Structured.version, Loop.Region.evalSSA, Loop.Region.evalRTL, bind_assoc]
    rw [body, bind_assoc]
    refine bind_congr fun e => ?_
    simp only [pure_bind, encode_push]
    by_cases hit : e.1 = ℓ
    · simp only [hit, ↓reduceIte]
      first
      | exact handle env live hl (fun z h => needs_handler t x live z (Or.inr h)) e.2
      | apply run_loop m env ℓ ys
        exact handle _ _ (hl.push ℓ ys) (fun z h => needs_handler t x live z (Or.inl h))
    · simp only [hit, ↓reduceIte, encode_fst, pure_bind]

end Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured
