module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Quotient
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic

/-! # Proofs: the compiled loop of a graph with a closed silent set -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice choiceModel mrun pending)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

section Pack

/-- Combine per-summand functions on a right-nested packed sum. -/
def combS {X : Type} : (Ls : List (Ty α)) → ((i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → X) →
    CVal α Φ (packedExitType Ls) → X
  | [], _, s => (s : PEmpty).elim
  | _ :: Ls, f, s => Sum.elim (f 0 (by simp)) (combS Ls fun i h => f (i + 1) (by simpa using h)) s

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem combS_packV {X : Type} : ∀ (Ls : List (Ty α)) (f : (i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → X)
    (i : Nat) {A : Ty α} (hA : At Ls i A) (v : CVal α Φ A) (hi : i < Ls.length) (x : X),
    (∀ u, f i hi u = x) → combS Ls f (packV i hA v) = x
  | [], _, _, _, hA, _, _, _, _ => absurd hA (by simp [At])
  | _ :: _, f, 0, _, _, _, _, _, h => h _
  | _ :: Ls, f, i + 1, _, hA, v, hi, x, h =>
    combS_packV Ls (fun i h => f (i + 1) (by simpa using h)) i hA v (by simpa using hi) x h

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem combS_pair {X Y : Type} (P : X → Y → Prop) : ∀ (Ls : List (Ty α))
    (f : (i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → X) (g : (i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → Y),
    (∀ i h u, P (f i h u) (g i h u)) → ∀ s, P (combS Ls f s) (combS Ls g s)
  | [], _, _, _, s => (s : PEmpty).elim
  | _ :: Ls, f, g, h, s => by
    rcases s with u | s
    · exact h 0 _ u
    · exact combS_pair P Ls (fun i h => f (i + 1) (by simpa using h)) (fun i h => g (i + 1) (by simpa using h))
        (fun i hi u => h (i + 1) _ u) s

end Pack

section Runs

theorem mrun_dispLD_exchS {T : Ty α} : ∀ (Ls : List (Ty α))
    (code : (i : Nat) → i < Ls.length → (k : Nat) → LTm (0 + k + 1))
    (hc : ∀ (i : Nat) (h : i < Ls.length) (xs : List (Ty α)),
      LDer ((extendCtx (BoundCtx.nil : BoundCtx (Ty α) 0) xs).snoc Ls[i]) (code i h xs.length) T)
    (rq : (i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → Option (CCall α Φ))
    (Kq : (i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → CEvent α Φ → CVal α Φ T)
    (sq : (i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → CVal α Φ T),
    (∀ i h xs ch (ρ : BoundEnv (CVal α Φ) (extendCtx (BoundCtx.nil : BoundCtx (Ty α) 0) xs)) v,
      mrun (choiceModel pe ch) (hc i h xs) (ρ.snoc v) = exchS (rq i h) (Kq i h) (sq i h) v) →
      ∀ xs ch (ρ : BoundEnv (CVal α Φ) (extendCtx (BoundCtx.nil : BoundCtx (Ty α) 0) xs)) s, mrun (choiceModel pe ch) (dispLD (Φ := Φ) (c := 0) (β := BoundCtx.nil) (T := T) Ls code hc xs)
        (ρ.snoc s) = exchS (combS Ls rq) (combS Ls Kq) (combS Ls sq) s
  | [], _, _, _, _, _, _, _, _, _, s => (s : PEmpty).elim
  | B :: Ls, code, hc, rq, Kq, sq, h, xs, ch, ρ, s => by
    simp only [mrun, dispLD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
    split
    · rename_i x hs
      have e : s = .inl x := hs
      subst e
      have := h 0 (by simp) (packedExitType (B :: Ls) :: xs) ch (ρ.snoc (.inl x)) x
      simp only [mrun] at this
      rw [this]
      rfl
    · rename_i x hs
      have e : s = .inr x := hs
      subst e
      have := mrun_dispLD_exchS Ls (fun i h => code (i + 1) (by simpa using h))
        (fun i h xs' => hc (i + 1) (by simpa using h) xs') (fun i h => rq (i + 1) (by simpa using h))
        (fun i h => Kq (i + 1) (by simpa using h)) (fun i h => sq (i + 1) (by simpa using h))
        (fun i hi xs' => h (i + 1) _ xs') (packedExitType (B :: Ls) :: xs) ch (ρ.snoc (.inr x)) x
      simp only [mrun] at this
      rw [this]
      rfl

/-- **Dispatch at a packed injection** runs that summand's branch. -/
theorem mrun_dispLD_packV {T : Ty α} (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)) :
    ∀ (Ls : List (Ty α)) (code : (i : Nat) → i < Ls.length → (k : Nat) → LTm (0 + k + 1))
    (hc : ∀ (i : Nat) (h : i < Ls.length) (xs : List (Ty α)),
      LDer ((extendCtx (BoundCtx.nil : BoundCtx (Ty α) 0) xs).snoc Ls[i]) (code i h xs.length) T)
    (xs : List (Ty α)) (ρ : BoundEnv (CVal α Φ) (extendCtx (BoundCtx.nil : BoundCtx (Ty α) 0) xs))
    (i : Nat) {A : Ty α} (hA : At Ls i A) (v : CVal α Φ A),
    ∃ (hi : i < Ls.length) (xs' : List (Ty α)) (ρ' : BoundEnv (CVal α Φ) (extendCtx (BoundCtx.nil : BoundCtx (Ty α) 0) xs'))
      (u : CVal α Φ Ls[i]), HEq u v ∧
      mrun M (dispLD (Φ := Φ) (c := 0) (β := BoundCtx.nil) (T := T) Ls code hc xs) (ρ.snoc (packV i hA v)) =
        mrun M (hc i hi xs') (ρ'.snoc u)
  | [], _, _, _, _, _, _, hA, _ => absurd hA (by simp [At])
  | B :: Ls, code, hc, xs, ρ, 0, A, hA, v => by
    refine ⟨by simp, packedExitType (B :: Ls) :: xs, ρ.snoc (packV 0 hA v),
      cast (congrArg (CVal α Φ) (Option.some.inj hA).symm) v, cast_heq _ _, ?_⟩
    simp only [mrun, dispLD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
    rfl
  | B :: Ls, code, hc, xs, ρ, i + 1, A, hA, v => by
    obtain ⟨hi, xs', ρ', u, hu, h⟩ := mrun_dispLD_packV M Ls (fun i h => code (i + 1) (by simpa using h))
      (fun i h xs' => hc (i + 1) (by simpa using h) xs') (packedExitType (B :: Ls) :: xs)
      (ρ.snoc (packV (i + 1) hA v)) i hA v
    refine ⟨by simpa using hi, xs', ρ', u, hu, ?_⟩
    rw [← h]
    simp only [mrun, dispLD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
    rfl

theorem mrun_castCtxLD {m : Nat} {γ : BoundCtx (Ty α) m} {A B T : Ty α} {t : LTm (m + 1)} (e : A = B)
    (d : LDer (γ.snoc A) t T) (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ))
    (ρ : BoundEnv (CVal α Φ) γ) (u : CVal α Φ B) :
    mrun M (castCtxLD e d) (ρ.snoc u) = mrun M d (ρ.snoc (cast (congrArg (CVal α Φ) e.symm) u)) := by
  subst e
  rfl

/-- The value of an injected operation-free payload. -/
theorem mrun_injL_opFree {m : Nat} {β : BoundCtx (Ty α) m} {a : LTm m} (ha : opFree a = true)
    (ρ : BoundEnv (CVal α Φ) β) :
    ∀ (L : List (Ty α)) (i : Nat) (d : LDer β (injL i a) (packedExitType L)),
      ∃ (A : Ty α) (hA : At L i A) (v : CVal α Φ A),
        ∀ M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ), mrun M d ρ = pure (packV i hA v)
  | [], 0, d => by cases d
  | [], _ + 1, d => by cases d
  | B :: L, 0, d => by
    cases d with
    | inl da =>
      obtain ⟨v, hv⟩ := mrun_opFree da ha ρ
      refine ⟨B, rfl, v, fun M => ?_⟩
      have h := hv M
      simp only [mrun] at h ⊢
      simp only [LetCase.LocallyNameless.Derivation.denote]
      rw [h, pure_bind]
      rfl
  | B :: L, i + 1, d => by
    cases d with
    | inr d' =>
      obtain ⟨A, hA, v, hv⟩ := mrun_injL_opFree ha ρ L i d'
      refine ⟨A, hA, v, fun M => ?_⟩
      have h := hv M
      simp only [mrun] at h ⊢
      simp only [LetCase.LocallyNameless.Derivation.denote]
      rw [h, pure_bind]
      rfl

variable {blocks exits : Nat} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

/-- **A silent forwarding block** runs purely, to a packed jump into row `t`. -/
theorem mrun_forward {A : Ty α} (b : Flat Φ (blocks + exits) 1) {t : Fin blocks} {a : LTm 1}
    (hb : b = .br (Fin.castAdd exits t) a) (ha : opFree a = true)
    (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (flatL b) (flatTy R D)) (x : CVal α Φ A) :
    ∃ (C : Ty α) (hC : At (List.ofFn R) t.val C) (v : CVal α Φ C),
      ∀ M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ),
        mrun M d (env₀.snoc x) = pure (.inr (packV t.val hC v)) := by
  subst hb
  have e : flatL (.br (Fin.castAdd exits t) a : Flat Φ (blocks + exits) 1) = .inr (injL t.val a) := by
    simp [flatL, routeL]
  generalize flatL (.br (Fin.castAdd exits t) a : Flat Φ (blocks + exits) 1) = u at d e
  subst e
  cases d with
  | inr d' =>
    obtain ⟨C, hC, v, hv⟩ := mrun_injL_opFree ha (env₀.snoc x) (List.ofFn R) t.val d'
    refine ⟨C, hC, v, fun M => ?_⟩
    have h := hv M
    simp only [mrun] at h ⊢
    simp only [LetCase.LocallyNameless.Derivation.denote]
    rw [h, pure_bind]
    rfl

/-- **The compiled loop body with a closed silent set.** Visible rows make
one request; silent rows forward, with an operation-free payload, to
silent rows. -/
theorem graphBody_oneStepS {g : FiniteCFG Φ blocks exits 0} (w : Witness g BoundCtx.nil R D)
    (silent : Fin blocks → Bool) (hvisB : ∀ j, silent j = false → PhaseOneStep pe (w.block j).letD)
    (hsilB : ∀ j, silent j = true → ∃ t a, silent t = true ∧ g.block j = .br (Fin.castAdd exits t) a ∧ opFree a = true) :
    ∃ (req : CVal α Φ (packedExitType (List.ofFn R)) → Option (CCall α Φ))
      (K : CVal α Φ (packedExitType (List.ofFn R)) → CEvent α Φ →
        CVal α Φ (packedExitType (List.ofFn D)) ⊕ CVal α Φ (packedExitType (List.ofFn R)))
      (stay : CVal α Φ (packedExitType (List.ofFn R)) → CVal α Φ (packedExitType (List.ofFn R))),
      SilentClosed req stay ∧
      ∀ ch s, mrun (choiceModel pe ch) (graphBodyD w) (env₀.snoc s) = oneStepS req K stay s := by
  -- per-block step data
  have hB : ∀ j : Fin blocks, ∃ (rq : CVal α Φ (R j) → Option (CCall α Φ))
      (Kq : CVal α Φ (R j) → CEvent α Φ → CVal α Φ (flatTy R D)) (sq : CVal α Φ (R j) → CVal α Φ (flatTy R D)),
      (silent j = false → ∀ x, rq x ≠ none) ∧
      (silent j = true → ∀ x, rq x = none ∧ ∃ (t : Fin blocks) (C : Ty α) (hC : At (List.ofFn R) t.val C)
        (v : CVal α Φ C), silent t = true ∧ sq x = .inr (packV t.val hC v)) ∧
      ∀ ch x, mrun (choiceModel pe ch) (w.block j).letD (env₀.snoc x) = exchS rq Kq sq x := by
    intro j
    cases hj : silent j with
    | false =>
      obtain ⟨rq, Kq, h⟩ := hvisB j hj
      refine ⟨fun x => some (rq x), Kq, fun x => .inr (packV j.val (Positional.Iter.ofFn_at R j rfl) x),
        fun _ _ => by simp, fun h => (Bool.false_ne_true h).elim, fun ch x => ?_⟩
      rw [h ch x]
      rfl
    | true =>
      obtain ⟨t, a, ht, hb, ha⟩ := hsilB j hj
      have hf := fun x => mrun_forward (g.block j) hb ha (w.block j).letD x
      choose C hC v hv using hf
      refine ⟨fun _ => none, fun x _ => .inr (packV t.val (hC x) (v x)),
        fun x => .inr (packV t.val (hC x) (v x)), fun h => (Bool.false_ne_true h.symm).elim,
        fun _ x => ⟨rfl, t, C x, hC x, v x, ht, rfl⟩, fun ch x => ?_⟩
      rw [hv x (choiceModel pe ch)]
      rfl
  choose rqB KqB sqB hvisR hsilR hrun using hB
  -- per-branch data on the packed list
  let Ls := List.ofFn R
  let cj : (i : Nat) → i < Ls.length → Fin blocks := fun i h => ⟨i, by simpa [Ls] using h⟩
  let cv : (i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → CVal α Φ (R (cj i h)) :=
    fun i h u => cast (congrArg (CVal α Φ) (getElem_ofFn_block R i h).symm) u
  let rq : (i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → Option (CCall α Φ) := fun i h u => rqB (cj i h) (cv i h u)
  let Kq : (i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → CEvent α Φ → CVal α Φ (flatTy R D) :=
    fun i h u => KqB (cj i h) (cv i h u)
  let sq : (i : Nat) → (h : i < Ls.length) → CVal α Φ Ls[i] → CVal α Φ (flatTy R D) := fun i h u => sqB (cj i h) (cv i h u)
  have hbody : ∀ ch s, mrun (choiceModel pe ch) (graphBodyD w) (env₀.snoc s) =
      exchS (combS Ls rq) (combS Ls Kq) (combS Ls sq) s := by
    intro ch s
    refine mrun_dispLD_exchS (pe := pe) (T := flatTy R D) Ls
      (fun i h k => underIterL k (flatL (g.block ⟨i, by simpa [Ls] using h⟩)))
      (fun i h xs => castCtxLD (getElem_ofFn_block R i h) (underIterLD (w.block ⟨i, by simpa [Ls] using h⟩).letD xs))
      rq Kq sq (fun i h xs ch ρ u => ?_) [] ch env₀ s
    rw [mrun_castCtxLD, mrun_underIterLD]
    exact hrun (cj i h) ch (cv i h u)
  -- closure, summand by summand
  have hclo : ∀ s, combS Ls rq s = none → ∃ s', combS Ls sq s = .inr s' ∧ combS Ls rq s' = none :=
    combS_pair (fun r st => r = none → ∃ s', st = .inr s' ∧ combS Ls rq s' = none) Ls rq sq
      (fun i h u hr => by
        cases hj : silent (cj i h) with
        | false => exact absurd hr (hvisR _ hj _)
        | true =>
          obtain ⟨-, t, C, hC, v, ht, hs⟩ := hsilR _ hj (cv i h u)
          exact ⟨packV t.val hC v, hs, combS_packV Ls rq t.val hC v (by simp [Ls]) none fun u' =>
            (hsilR (cj t.val (by simp [Ls])) ht _).1⟩)
  let stay : CVal α Φ (packedExitType (List.ofFn R)) → CVal α Φ (packedExitType (List.ofFn R)) := fun s =>
    match combS Ls sq s with
    | .inr s' => s'
    | .inl _ => s
  refine ⟨combS Ls rq, combS Ls Kq, stay, fun x hx => ?_, fun ch s => ?_⟩
  · obtain ⟨s', hs', hr'⟩ := hclo x hx
    show combS Ls rq (match combS Ls sq x with | .inr s' => s' | .inl _ => x) = none
    rw [hs']
    exact hr'
  · rw [hbody ch s]
    cases hr : combS Ls rq s with
    | some c => simp only [exchS, oneStepS, hr]
    | none =>
      obtain ⟨s', hs', -⟩ := hclo s hr
      simp only [exchS, oneStepS, hr, stay, hs']

end Runs

section Graph

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitValue)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

variable {blocks exits : Nat} {R : Fin blocks → Ty α} {D : Fin exits → Ty α} {g : FiniteCFG Φ blocks exits 0}

theorem mrun_injLD_packV {m : Nat} {β : BoundCtx (Ty α) m} {a : LTm m} {ρ : BoundEnv (CVal α Φ) β} :
    ∀ {L : List (Ty α)} (i : Nat) {A : Ty α} (hA : At L i A) (da : LDer β a A) {v : CVal α Φ A},
      (∀ ch, mrun (choiceModel pe ch) da ρ = pure v) →
      ∀ ch, mrun (choiceModel pe ch) (injLD i hA da) ρ = pure (packV i hA v)
  | [], _, _, hA, _, _, _ => absurd hA (by simp [At])
  | B :: L, 0, A, hA, da, v, h => by
    have e : B = A := Option.some.inj hA
    subst e
    intro ch
    have hc := h ch
    simp only [mrun] at hc
    simp only [mrun, injLD, castLD, LetCase.LocallyNameless.Derivation.denote]
    rw [hc, pure_bind]
    rfl
  | B :: L, i + 1, A, hA, da, v, h => by
    intro ch
    have hc := mrun_injLD_packV (L := L) i hA da h ch
    simp only [mrun] at hc
    simp only [mrun, injLD, LetCase.LocallyNameless.Derivation.denote]
    rw [hc, pure_bind]
    rfl

/-- The graph's compiled loop, its step with a closed silent set, and its start. -/
theorem graph_loopS (w : Witness g BoundCtx.nil R D) {silent : Fin blocks → Bool} (hS : SpinRows pe w silent)
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v) :
    ∃ (s : LTm 0) (ds : LDer BoundCtx.nil s (packedExitType (List.ofFn R)))
      (req : CVal α Φ (packedExitType (List.ofFn R)) → Option (CCall α Φ))
      (K : CVal α Φ (packedExitType (List.ofFn R)) → CEvent α Φ →
        CVal α Φ (packedExitType (List.ofFn D)) ⊕ CVal α Φ (packedExitType (List.ofFn R)))
      (stay : CVal α Φ (packedExitType (List.ofFn R)) → CVal α Φ (packedExitType (List.ofFn R))),
      SilentClosed req stay ∧
      LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
        (.iter (Morphism.CaseIter.embed s) (Morphism.CaseIter.embed (graphBodyL g R))) (packedExitType (List.ofFn D)) ∧
      (∀ ch, mrun (choiceModel pe ch) ds env₀ =
        pure (packV i.val (Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl) v)) ∧
      ∀ ch s, mrun (choiceModel pe ch) (graphBodyD w) (env₀.snoc s) = oneStepS req K stay s := by
  have hA := Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl
  obtain ⟨req, K, stay, hcl, hK⟩ := graphBody_oneStepS w silent hS.visible hS.forward
  exact ⟨_, injLD i.val hA da, req, K, stay, hcl, graphTm_equiv_loop w hentry hi hA da,
    mrun_injLD_packV i.val hA da ha, hK⟩

/-- The region's observations are the outcomes of the loop. -/
theorem region_obs_loop [DecidableEq α] {ch : Choice α Φ} (htot : ChoiceTotal pe ch) (w : Witness g BoundCtx.nil R D)
    {s : LTm 0} (ds : LDer BoundCtx.nil s (packedExitType (List.ofFn R)))
    {req : CVal α Φ (packedExitType (List.ofFn R)) → Option (CCall α Φ)}
    {K : CVal α Φ (packedExitType (List.ofFn R)) → CEvent α Φ →
        CVal α Φ (packedExitType (List.ofFn D)) ⊕ CVal α Φ (packedExitType (List.ofFn R))}
    {stay : CVal α Φ (packedExitType (List.ofFn R)) → CVal α Φ (packedExitType (List.ofFn R))}
    {s₀ : CVal α Φ (packedExitType (List.ofFn R))}
    (E : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
        (.iter (Morphism.CaseIter.embed s) (Morphism.CaseIter.embed (graphBodyL g R))) (packedExitType (List.ofFn D)))
    (hs : mrun (choiceModel pe ch) ds env₀ = pure s₀)
    (hK : ∀ s, mrun (choiceModel pe ch) (graphBodyD w) (env₀.snoc s) = oneStepS req K stay s) :
    obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
      (Silmaril.Elgot.iter (oneStepS req K stay) s₀).outcomes := by
  rw [← obs_runTm_graphTm, obs_eq_of_abortEquiv htot w.graphD
    (IDer.iter (Morphism.CaseIter.derivation ds) (Morphism.CaseIter.derivation (graphBodyD w))) (.equiv E) env₀,
    irun_obs htot, irun_iter_oneStepS ds (graphBodyD w) hs hK]

omit [HasEff Φ ε] in
theorem error_mem_oneStepS {B S : Type} {req : S → Option (CCall α Φ)} {K : S → CEvent α Φ → B ⊕ S}
    {stay : S → S} (x : S) (c : CCall α Φ) :
    ((Except.error c, 1) : Except (CCall α Φ) (B ⊕ S) × FreeMonoid (CEvent α Φ)) ∈
      (oneStepS req K stay x).outcomes ↔ req x = some c := by
  cases hx : req x with
  | none =>
    simp only [oneStepS, hx, mem_pure_iff]
    simp
  | some c' =>
    simp only [oneStepS, hx]
    rw [mem_pending_bind]
    constructor
    · rintro (⟨he, -⟩ | ⟨y, v, -, hw⟩)
      · rw [Except.error.inj he]
      · exact absurd hw.symm (of_mul_ne_one _ _)
    · intro h
      cases h
      exact Or.inl ⟨rfl, rfl⟩

/-- The compiled body at the packed entry state runs the entry block. -/
theorem mrun_graphBody_packV (w : Witness g BoundCtx.nil R D) (ch : Choice α Φ) {j : Nat} (hj : j < blocks)
    (v : CVal α Φ (R ⟨j, hj⟩)) :
    mrun (choiceModel pe ch) (graphBodyD w) (env₀.snoc (packV j (Positional.Iter.ofFn_at R ⟨j, hj⟩ rfl) v)) =
      mrun (choiceModel pe ch) (w.block ⟨j, hj⟩).letD (env₀.snoc v) := by
  obtain ⟨hi', xs', ρ', u, hu, h⟩ := mrun_dispLD_packV (choiceModel pe ch) (List.ofFn R)
    (fun i h k => underIterL k (flatL (g.block ⟨i, by simpa using h⟩)))
    (fun i h xs => castCtxLD (getElem_ofFn_block R i h) (underIterLD (w.block ⟨i, by simpa using h⟩).letD xs))
    [] env₀ j (Positional.Iter.ofFn_at R ⟨j, hj⟩ rfl) v
  refine h.trans ?_
  rw [mrun_castCtxLD, mrun_underIterLD]
  have e : cast (congrArg (CVal α Φ) (getElem_ofFn_block R j hi').symm) u = v :=
    eq_of_heq ((cast_heq _ _).trans hu)
  rw [e]

/-- **The pending first request, with its operand.** A graph's region
records the pending first request `c`, with no events, exactly when its
entry block's single run does. A spinning region records nothing. -/
theorem Witness.region_pending_iff_proof [DecidableEq α] {ch : Choice α Φ} (htot : ChoiceTotal pe ch)
    (w : Witness g BoundCtx.nil R D) {silent : Fin blocks → Bool} (hS : SpinRows pe w silent)
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v) (c : CCall α Φ) :
    ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ (packedExitType (List.ofFn D))) × FreeMonoid (CEvent α Φ)) ∈
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) ↔
      ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ (flatTy R D)) × FreeMonoid (CEvent α Φ)) ∈
        (mrun (choiceModel pe ch) (w.block ⟨i.val, hi⟩).letD (env₀.snoc v)).outcomes := by
  obtain ⟨s, ds, req, K, stay, hcl, E, hs, hK⟩ := graph_loopS w hS hentry hi da ha
  rw [region_obs_loop htot w ds E (hs ch) (hK ch), pending_mem_iff hcl, ← error_mem_oneStepS (K := K) (stay := stay),
    ← hK ch]
  rw [mrun_graphBody_packV]

theorem mrun_silent_block (w : Witness g BoundCtx.nil R D) {silent : Fin blocks → Bool} (hS : SpinRows pe w silent)
    {j : Fin blocks} (hj : silent j = true) (ch : Choice α Φ) (x : CVal α Φ (R j)) (c : CCall α Φ) :
    ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ (flatTy R D)) × FreeMonoid (CEvent α Φ)) ∉
      (mrun (choiceModel pe ch) (w.block j).letD (env₀.snoc x)).outcomes := by
  obtain ⟨t, a, -, hb, ha⟩ := hS.forward j hj
  obtain ⟨C, hC, v, hv⟩ := mrun_forward (g.block j) hb ha (w.block j).letD x
  rw [hv (choiceModel pe ch), mem_pure_iff]
  simp

/-- **Entering a silent row observes nothing**: no return, no pending
request. -/
theorem Witness.region_obs_silent_proof [DecidableEq α] {ch : Choice α Φ} (htot : ChoiceTotal pe ch)
    (w : Witness g BoundCtx.nil R D) {silent : Fin blocks → Bool} (hS : SpinRows pe w silent)
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v) (hsil : silent ⟨i.val, hi⟩ = true) :
    obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) = ∅ := by
  have hno : ∀ c, ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ (packedExitType (List.ofFn D))) ×
      FreeMonoid (CEvent α Φ)) ∉ obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) := fun c hc =>
    mrun_silent_block w hS hsil ch v c ((Witness.region_pending_iff_proof htot w hS hentry hi da ha c).mp hc)
  obtain ⟨s, ds, req, K, stay, hcl, E, hs, hK⟩ := graph_loopS w hS hentry hi da ha
  have hobs := region_obs_loop htot w ds E (hs ch) (hK ch)
  rw [hobs] at hno ⊢
  cases hr : req (packV i.val (Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl) v) with
  | none => exact iter_silent hcl hr
  | some c => exact absurd ((pending_mem_iff hcl _ c).mpr hr) (hno c)

variable [DecidableEq α] {blocks' : Nat} {R' : Fin blocks' → Ty α} {g' : FiniteCFG Φ blocks' exits 0}

/-- **Native observational converse with a closed silent set.** -/
theorem Witness.regionValidity_iff_obs_spin_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g BoundCtx.nil R D) (w' : Witness g' BoundCtx.nil R' D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {silent : Fin blocks → Bool} {silent' : Fin blocks' → Bool} (hS : SpinRows pe w silent)
    (hS' : SpinRows pe w' silent')
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (blocks' + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < blocks')
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v') :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) := by
  obtain ⟨s, ds, req, K, stay, hcl, E, hs, hK⟩ := graph_loopS w hS hentry hi da ha
  obtain ⟨s', ds', req', K', stay', hcl', E', hs', hK'⟩ := graph_loopS w' hS' hentry' hi' da' ha'
  have DL := IDer.iter (Morphism.CaseIter.derivation ds) (Morphism.CaseIter.derivation (graphBodyD w))
  have DL' := IDer.iter (Morphism.CaseIter.derivation ds') (Morphism.CaseIter.derivation (graphBodyD w'))
  rw [w.regionValidity_iff_iterAbortEquiv pe w' hg hg']
  constructor
  · intro h ch htot
    exact w.region_obs_eq_of_abortEquiv htot w' h env₀
  · intro h
    have o₁ := obsRuns_of_abortEquiv DL w.graphD (.equiv E.symm)
    have o₂ := obsRuns_of_abortEquiv w'.graphD DL' (.equiv E')
    have hobs : ObsRuns pe BoundCtx.nil
        (.iter (Morphism.CaseIter.embed s) (Morphism.CaseIter.embed (graphBodyL g R)))
        (.iter (Morphism.CaseIter.embed s') (Morphism.CaseIter.embed (graphBodyL g' R')))
        (packedExitType (List.ofFn D)) := by
      intro ch htot ρ hρ
      have e : ρ = env₀ := funext fun j => j.elim0
      subst e
      refine (o₁ ch htot env₀ hρ).trans (Eq.trans ?_ (o₂ ch htot env₀ hρ))
      rw [obs_runTm_graphTm, obs_runTm_graphTm]
      exact h ch htot
    have T := iter_abortEquiv_of_obsRuns_oneStepS_proof hvis (isEnum_packed_ofFn R hR) (isEnum_packed_ofFn R' hR')
      ds ds' (graphBodyD w) (graphBodyD w') hs hs' hK hK' hcl hcl' hobs
    have A₁ : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
        (.iter (Morphism.CaseIter.embed s) (Morphism.CaseIter.embed (graphBodyL g R))) (packedExitType (List.ofFn D)) :=
      .equiv E
    exact A₁.trans (T.trans (.equiv E'.symm))

/-- **One exchange, then an exit.** The region records the exchange `e`
followed by the exit `b` exactly when the entry block's single run does. A
branch to a silent row records no exit. -/
theorem Witness.region_exit_one_iff_proof {ch : Choice α Φ} (htot : ChoiceTotal pe ch)
    (w : Witness g BoundCtx.nil R D) {silent : Fin blocks → Bool} (hS : SpinRows pe w silent)
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v) (b : CVal α Φ (packedExitType (List.ofFn D)))
    (e : CEvent α Φ) :
    ((Except.ok b, FreeMonoid.of e) : Except (CCall α Φ) (CVal α Φ (packedExitType (List.ofFn D))) ×
        FreeMonoid (CEvent α Φ)) ∈
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) ↔
      ((Except.ok (Sum.inl b : CVal α Φ (flatTy R D)), FreeMonoid.of e) :
          Except (CCall α Φ) (CVal α Φ (flatTy R D)) × FreeMonoid (CEvent α Φ)) ∈
        (mrun (choiceModel pe ch) (w.block ⟨i.val, hi⟩).letD (env₀.snoc v)).outcomes := by
  obtain ⟨s, ds, req, K, stay, hcl, E, hs, hK⟩ := graph_loopS w hS hentry hi da ha
  rw [region_obs_loop htot w ds E (hs ch) (hK ch), exit_one_iff hcl, ← hK ch, mrun_graphBody_packV]

omit [DecidableEq α] in
theorem SpinRowsSyn.spinRows (hvis : ∀ f : Φ, ¬ IsPure pe f) (w : Witness g BoundCtx.nil R D)
    {silent : Fin blocks → Bool} (h : SpinRowsSyn g silent) : SpinRows pe w silent :=
  ⟨fun j hj => w.block_phaseOneStep hvis j (h.1 j hj), h.2⟩

/-- **Rejection by the pending first request.** -/
theorem Witness.not_regionValidity_of_pending_proof (w : Witness g BoundCtx.nil R D)
    (w' : Witness g' BoundCtx.nil R' D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    {silent : Fin blocks → Bool} {silent' : Fin blocks' → Bool} (hS : SpinRows pe w silent)
    (hS' : SpinRows pe w' silent')
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (blocks' + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < blocks')
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    {ch : Choice α Φ} (htot : ChoiceTotal pe ch) (c : CCall α Φ)
    (h₁ : ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ (flatTy R D)) × FreeMonoid (CEvent α Φ)) ∈
      (mrun (choiceModel pe ch) (w.block ⟨i.val, hi⟩).letD (env₀.snoc v)).outcomes)
    (h₂ : ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ (flatTy R' D)) × FreeMonoid (CEvent α Φ)) ∉
      (mrun (choiceModel pe ch) (w'.block ⟨i'.val, hi'⟩).letD (env₀.snoc v')).outcomes) :
    ¬ RepairedRegionValidity pe hg hg' := by
  intro hv
  have he := w.region_obs_eq_of_abortEquiv htot w' ((w.regionValidity_iff_iterAbortEquiv pe w' hg hg').mp hv) env₀
  have m := (Witness.region_pending_iff_proof htot w hS hentry hi da ha c).mpr h₁
  rw [he, Witness.region_pending_iff_proof htot w' hS' hentry' hi' da' ha' c] at m
  exact h₂ m

end Graph

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
