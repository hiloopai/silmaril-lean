module

public import Silmaril.SSA.BasePreservation.Escape.Thms

/-! Read-only at the exits and in the producer implies that all three
predicates can be derived. In the induction, copy just the read-only
component to every component, including in the recursive assumptions. -/

public section

namespace SSA.BasePreservation.ProtectedNames.Proofs
open Ref SSA.Std Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
variable {S : Specs (model N)}
local notation "E" => HeapTypicality.effects N

private def copy (φ : Fx) : Fx := ⟨φ.ro, φ.ro, φ.ro⟩

private def record : {k : sig.LTy} → LTyR (model N) Γ k → LTyR (model N) Γ k
  | _, .top => .top
  | _, .prod X Y => .prod (record X) (record Y)
  | _, .arr B Q φ => .arr B Q (copy φ)

private theorem copy_le {φ ψ : Fx} (e : φ.le ψ) : (copy φ).le (copy ψ) := ⟨e.1, e.1, e.1⟩

private theorem sub {X Y : LTyR (model N) Γ l} (h : SubD X Y) : SubD (record X) (record Y) := by
  induction h with
  | top => exact .top
  | arr h e => exact .arr h (copy_le e)
  | prod _ _ x y => exact .prod x y

variable (L M : LTyR (model N) Γ l) (X : LTyR (model N) (A :: Γ) l)

private theorem wk : record (L.wk (A := A)) = (record L).wk := by
  induction L <;> simp_all [record, LTyR.wk, LTyR.map]

private theorem frame (F : Assn (model N) Γ) : record (L.star F) = (record L).star F := by
  induction L <;> simp_all [record, LTyR.star]

private theorem conj (F : Assn (model N) Γ) : record (L.and F) = (record L).and F := by
  induction L <;> simp_all [record, LTyR.and]

private theorem seq (φ : Fx) : record (L.seq φ) = (record L).seq (copy φ) := by
  induction L <;> simp_all [record, LTyR.seq, copy, Fx.both]

private theorem ex : record X.ex = (record X).ex := by
  induction X <;> simp_all [record, LTyR.ex]

private theorem lower (ρ : (model N).ty A → (model N).ty A → Prop)
    (he : ∀ (π : Nom.FinPerm N) a b, ρ a b → ρ (π • a) (π • b)) :
    record (X.lower ρ he) = (record X).lower ρ he := by
  induction X <;> simp_all [record, LTyR.lower]

private theorem meet : record (L.meet M) = (record L).meet (record M) := by
  induction L <;> cases M <;> simp_all [record, LTyR.meet, copy, Fx.both]

private theorem same : (record L).set .none = L.set .none := by
  induction L <;> simp_all [record, LTyR.set]

private theorem all_one : SubD (L.set .one) (record L) := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ h => h) (Fx.one_le _)
  | prod _ _ x y => exact .prod x y

private theorem action (f : SEOp) (ε : Fx) : ((actFx f).both (copy ε)).le (copy ((actFx f).both ε)) := by
  cases f <;> exact ⟨id, fun h => ⟨by first | trivial | exact h.1.elim, h.2⟩, fun h => ⟨trivial, h.2⟩⟩

private def Lift (S : Specs (model N)) : Site.J N → Prop
  | .reg m L r P ε => Der S E (.reg m (record L) r P (copy ε))
  | .lab m L t M => Der S E (.lab m (record L) t (record M))
  | .eqReg .. | .eqLab .. => True

private theorem copied {j : Site.J N} (h : Der S E j) : Lift S j := by
  induction h with
  | eqEffectReg _ e _ a _ b => exact .eqEffectReg a (.effEq e (same _).symm) b
  | eqEffectLab _ g e _ a _ b =>
    exact .eqEffectLab a ((same _).trans (g.trans (same _).symm))
      (.effEqLab e (same _).symm (same _).symm) b
  | roInv _ h G F δ a =>
    simp only [Lift, seq, frame, conj]
    exact .roInv a h G F (copy δ)
  | thenReg _ δ a => simp only [Lift, seq]; exact .thenReg a (copy δ)
  | thenLab _ δ a => simp only [Lift, seq]; exact .thenLab a (copy δ)
  | meet _ _ a b => simp only [Lift, meet]; exact .meet a b
  | frameLab _ F a => simp only [Lift, frame]; exact .frameLab a F
  | frameReg _ F a => simp only [Lift, frame]; exact .frameReg a F
  | exLab _ a => simp only [Lift, wk, ex] at a ⊢; exact .exLab a
  | exReg _ a => simp only [Lift, wk] at a; exact .exReg a
  | fixTotal ρ he wf _ _ a b =>
    simp only [Lift, record, wk, lower] at b
    simp only [Lift, ex]
    exact .fixTotal ρ he wf a b
  | narrowReg _ e a => exact .narrowReg a (sub e)
  | narrowLab _ e a => exact .narrowLab a (sub e)
  | subLab _ e a => exact .subLab a (sub e)
  | subEffectReg _ e a => exact .subEffectReg a (copy_le e)
  | @app _ _ _ _ _ _ φ _ ε _ v g a =>
    exact .app (𝓔 := E) (ε := copy ε) a v (copy_le (φ := φ) (ψ := ε) g)
  | @op _ _ _ _ f v e _ _ ε _ a =>
    simp only [Lift, wk] at a
    exact .subEffectReg (.op (𝓔 := E) (ε := copy ε) v e a) (action f ε)
  | @opFresh _ _ _ _ f v e _ _ ε hf _ a =>
    simp only [Lift, wk] at a
    exact .subEffectReg (.opFresh (𝓔 := E) (ε := copy ε) v e hf a) (action f ε)
  | @new _ _ _ _ _ _ ε _ a =>
    simp only [Lift, wk] at a
    exact .subEffectReg (.new (𝓔 := E) (ε := copy ε) a) (action .alloc ε)
  | @exhale _ _ _ _ _ _ _ _ ε e hd _ a =>
    simp only [Lift, wk] at a
    exact .subEffectReg (.exhale (𝓔 := E) (ε := copy ε) e hd a) (action .alloc ε)
  | @refillTotal _ _ _ _ _ _ _ _ _ ε e hd ha _ a =>
    simp only [Lift, wk] at a
    exact .subEffectReg (.refillTotal (𝓔 := E) (ε := copy ε) e hd ha a) (action .alloc (Fx.none.both ε))
  | @newInhaleTotal _ _ _ _ _ _ _ ε ha _ a =>
    simp only [Lift, wk] at a
    exact .subEffectReg (.newInhaleTotal (𝓔 := E) (ε := copy ε) ha a) (action .alloc (Fx.none.both ε))
  | @lam _ _ _ _ _ _ _ ε _ a =>
    simp only [Lift, wk] at a
    exact .lam (𝓔 := E) (ε := copy ε) a
  | @case _ _ _ _ _ _ _ _ _ _ ε δ _ _ a b =>
    simp only [Lift, wk] at a b
    exact .case (𝓔 := E) (ε := copy ε) (ε' := copy δ) a b
  | @inhale _ _ _ _ _ _ _ ε _ a =>
    simp only [Lift, wk] at a
    exact .inhale (𝓔 := E) (ε := copy ε) a
  | @inhaleTotal _ _ _ _ _ _ _ ε ha _ a =>
    simp only [Lift, wk] at a
    exact .inhaleTotal (𝓔 := E) (ε := copy ε) ha a
  | @observe _ _ _ _ _ _ _ _ ε v hf _ a =>
    simp only [Lift, wk] at a
    exact .observe (𝓔 := E) (ε := copy ε) v hf a
  | @par _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ε _ _ ht hu _ a b c =>
    simp only [Lift, wk] at c
    exact .par (𝓔 := E) (ε := copy ε) a b ht hu c
  | _ => first | exact trivial | simp only [Lift, record, wk] at *; rule_by_tag SSA.Ref.Der <;> assumption

theorem readOnly {m : Mode} {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {ε : Fx}
    (h : Der S E (.reg m L r P ε)) (hr : ε.ro) : Der S E (.reg m (L.set .one) r P Fx.one) :=
  .subEffectReg (.narrowReg (copied h) (all_one L)) ⟨fun _ => hr, fun _ => hr, fun _ => hr⟩

end SSA.BasePreservation.ProtectedNames.Proofs
