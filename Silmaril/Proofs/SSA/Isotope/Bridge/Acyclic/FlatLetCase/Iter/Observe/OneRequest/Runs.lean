module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Embed
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient

/-! # Proofs: the compiled graph loop makes one request per step -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice choiceModel mrun)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- One request per run, at every environment of the context. -/
def OneExAt (pe : ε) {m : Nat} {γ : BoundCtx (Ty α) m} {A T : Ty α} {t : LTm (m + 1)} (d : LDer (γ.snoc A) t T) :
    Prop :=
  ∃ (req : CVal α Φ A → CCall α Φ) (K : CVal α Φ A → CEvent α Φ → CVal α Φ T),
    ∀ ch (ρ : BoundEnv (CVal α Φ) γ) v, mrun (choiceModel pe ch) d (ρ.snoc v) = oneExchange req K v

theorem mrun_underBinderAt (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)) {m : Nat}
    {γ : BoundCtx (Ty α) m} {X Y T : Ty α} {t : LTm (m + 1)} (d : LDer (γ.snoc Y) t T)
    (ρ : BoundEnv (CVal α Φ) γ) (x : CVal α Φ X) (y : CVal α Φ Y) :
    mrun M (d.underBinder (X := X)) ((ρ.snoc x).snoc y) = mrun M d (ρ.snoc y) :=
  LetCase.Structural.Finite.Stop.PureAtom.ShapeReplyProofs.mrun_rename d _ _ _
    (fun i => Fin.cases HEq.rfl (fun _ => HEq.rfl) i)

theorem mrun_underIterLD (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)) {S T : Ty α}
    {t : LTm 1} (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc S) t T) :
    ∀ (xs : List (Ty α)) (ρ : BoundEnv (CVal α Φ) (extendCtx BoundCtx.nil xs)) (v : CVal α Φ S),
      mrun M (underIterLD d xs) (ρ.snoc v) = mrun M d (env₀.snoc v)
  | [], ρ, v => by
    have : ρ = env₀ := funext fun i => i.elim0
    subst this
    rfl
  | x :: xs, ρ, v => by
    rw [show ρ = BoundEnv.snoc (β := extendCtx BoundCtx.nil xs) (fun i => ρ i.succ) (ρ 0) from
      funext fun i => Fin.cases rfl (fun _ => rfl) i]
    rw [underIterLD, mrun_underBinderAt, mrun_underIterLD M d xs]

theorem oneExAt_castCtx {m : Nat} {γ : BoundCtx (Ty α) m} {A B T : Ty α} {t : LTm (m + 1)} (e : A = B)
    (d : LDer (γ.snoc A) t T) (h : OneExAt pe d) : OneExAt pe (castCtxLD e d) := by
  subst e
  exact h

theorem oneExAt_dispLD {T : Ty α} : ∀ (Ls : List (Ty α))
    (code : (i : Nat) → i < Ls.length → (k : Nat) → LTm (0 + k + 1))
    (hc : ∀ (i : Nat) (h : i < Ls.length) (xs : List (Ty α)),
      LDer ((extendCtx (BoundCtx.nil : BoundCtx (Ty α) 0) xs).snoc Ls[i]) (code i h xs.length) T),
    (∀ i h xs, OneExAt pe (hc i h xs)) →
      ∀ xs, OneExAt pe (dispLD (Φ := Φ) (c := 0) (β := BoundCtx.nil) (T := T) Ls code hc xs)
  | [], _, _, _, xs => by
    refine ⟨fun s => ?_, fun s => ?_, fun _ _ s => ?_⟩ <;> exact (s : PEmpty).elim
  | B :: Ls, code, hc, h, xs => by
    obtain ⟨req₀, K₀, h₀⟩ := h 0 (by simp) (packedExitType (B :: Ls) :: xs)
    obtain ⟨req₁, K₁, h₁⟩ := oneExAt_dispLD Ls (fun i h => code (i + 1) (by simpa using h))
      (fun i h xs' => hc (i + 1) (by simpa using h) xs') (fun i hi xs' => h (i + 1) _ xs')
      (packedExitType (B :: Ls) :: xs)
    refine ⟨Sum.elim req₀ req₁, fun s e => Sum.elim (K₀ · e) (K₁ · e) s, fun ch ρ s => ?_⟩
    simp only [mrun, dispLD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
    split
    · rename_i x hs
      have e : s = .inl x := hs
      subst e
      have := h₀ ch (ρ.snoc (.inl x)) x
      simp only [mrun] at this
      rw [this]
      rfl
    · rename_i x hs
      have e : s = .inr x := hs
      subst e
      have := h₁ ch (ρ.snoc (.inr x)) x
      simp only [mrun] at this
      rw [this]
      rfl

variable {blocks exits : Nat} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

/-- **The loop body makes one request per step**, from the per-block witnesses. -/
theorem graphBody_oneStep {g : FiniteCFG Φ blocks exits 0} (w : Witness g BoundCtx.nil R D)
    (hblk : ∀ j, PhaseOneStep pe (w.block j).letD) :
    ∃ (req : CVal α Φ (packedExitType (List.ofFn R)) → CCall α Φ)
      (K : CVal α Φ (packedExitType (List.ofFn R)) → CEvent α Φ →
        CVal α Φ (packedExitType (List.ofFn D)) ⊕ CVal α Φ (packedExitType (List.ofFn R))),
      ∀ ch s, mrun (choiceModel pe ch) (graphBodyD w) (env₀.snoc s) = oneStep req K s := by
  obtain ⟨req, K, h⟩ := oneExAt_dispLD (Φ := Φ) (pe := pe) (T := flatTy R D) (List.ofFn R)
    (fun i h k => underIterL k (flatL (g.block ⟨i, by simpa using h⟩)))
    (fun i h xs => castCtxLD (getElem_ofFn_block R i h) (underIterLD (w.block ⟨i, by simpa using h⟩).letD xs))
    (fun i hi xs => by
      refine oneExAt_castCtx _ _ ?_
      obtain ⟨rq, Kq, hq⟩ := hblk ⟨i, by simpa using hi⟩
      exact ⟨rq, Kq, fun ch ρ v => (mrun_underIterLD _ _ xs ρ v).trans (hq ch v)⟩) []
  exact ⟨req, K, fun ch s => h ch env₀ s⟩

theorem mrun_injLD {m : Nat} {β : BoundCtx (Ty α) m} {a : LTm m} {ρ : BoundEnv (CVal α Φ) β} :
    ∀ {L : List (Ty α)} (i : Nat) {A : Ty α} (hA : At L i A) (da : LDer β a A) {v : CVal α Φ A},
      (∀ ch, mrun (choiceModel pe ch) da ρ = pure v) →
      ∃ s : CVal α Φ (packedExitType L), ∀ ch, mrun (choiceModel pe ch) (injLD i hA da) ρ = pure s
  | [], _, _, hA, _, _, _ => absurd hA (by simp [At])
  | B :: L, 0, A, hA, da, v, h => by
    have e : B = A := Option.some.inj hA
    subst e
    refine ⟨.inl v, fun ch => ?_⟩
    have hc := h ch
    simp only [mrun] at hc
    simp only [mrun, injLD, castLD, LetCase.LocallyNameless.Derivation.denote]
    rw [hc, pure_bind]
    rfl
  | B :: L, i + 1, A, hA, da, v, h => by
    obtain ⟨s, hs⟩ := mrun_injLD (L := L) i hA da h
    refine ⟨.inr s, fun ch => ?_⟩
    have hc := hs ch
    simp only [mrun] at hc
    simp only [mrun, injLD, LetCase.LocallyNameless.Derivation.denote]
    rw [hc, pure_bind]
    rfl

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
