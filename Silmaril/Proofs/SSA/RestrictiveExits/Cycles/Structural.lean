module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Action

/-! Structural consequences of framed validity and the two feedback identities. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
variable {γ : (model 𝔸).env Γ} {z : Box 𝔸} {s : State 𝔸} {A : sig.Ty}
  {P Q F : CAssn (thr 𝔸) Γ} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}

theorem arrive.cast (h : arrive L γ z x s) (i : L.set Fx.none = N.set Fx.none) : arrive N γ z x s := by
  unfold arrive at *
  rwa [← LTyR.at_eq_of_set_eq i]

theorem arrive.sub (h : arrive L γ z x s) (i : SubD N L) : arrive N γ z x s :=
  ⟨h.1, h.2.map (i.sound.1 γ x)⟩

theorem Here.or {U V} (h : Here γ z (U ∪ V) s) : Here γ z U s ∨ Here γ z V s := by
  obtain ⟨i, j, w, m|m, k⟩ := h
  · exact .inl ⟨i, j, w, m, k⟩
  · exact .inr ⟨i, j, w, m, k⟩

theorem Here.bot (h : Here γ z ∅ s) : False := by
  obtain ⟨_, _, _, m, _⟩ := h
  exact m

theorem Here.pair {B} (v : Tm sig .pure Γ (.prod A B)) (h : Here γ z (P.sat γ) s) :
    Pre (P.wk.wk.and (Assn.pairTop v)) (γ, ((I).val v γ).1) z ((I).val v γ).2 s := by
  obtain ⟨u, t⟩ := (knows_pair ..).mp (knows_val v h.1)
  exact ((h.push u).push t).map (fun _ j => ⟨j, (T).val_eq v γ⟩)

theorem Here.left {B} {v : Tm sig .pure Γ (.sum A B)} {y}
    (h : Here γ z (P.sat γ) s) (e : (I).val v γ = .inl y) : Pre (P.wk.and (Assn.inlTop v)) γ z y s := by
  have t := knows_val v h.1
  rw [e] at t
  exact (h.push ((knows_inl ..).mp t)).map (fun _ j => ⟨j, ((T).val_eq v γ).trans e⟩)

theorem Here.right {B} {v : Tm sig .pure Γ (.sum A B)} {y}
    (h : Here γ z (P.sat γ) s) (e : (I).val v γ = .inr y) : Pre (P.wk.and (Assn.inrTop v)) γ z y s := by
  have t := knows_val v h.1
  rw [e] at t
  exact (h.push ((knows_inr ..).mp t)).map (fun _ j => ⟨j, ((T).val_eq v γ).trans e⟩)

theorem Here.jump {U : CAssn T (A :: Γ)} {φ} {v : Tm sig .pure Γ A} (h : Here γ z ((U.subst v).sat γ) s) :
    arrive (.arr A U φ) γ z ((I).val v γ) s := by
  refine ⟨knows_val v h.1, ?_⟩
  rw [← (T).val_eq]; exact h

theorem stopped : Valid L γ z a False s signal := ⟨fun _ _ _ => False.elim, fun _ => .inl trivial, False.elim⟩

theorem Equal.symm (h : Equal L γ z s f g) : Equal L γ z s g f :=
  ⟨by unfold Safe; rw [← h.2]; exact h.1, h.2.symm⟩

theorem Equal.trans {r} (h : Equal L γ z s f g) (i : Equal L γ z s g r) : Equal L γ z s f r :=
  ⟨h.1, h.2.trans i.2⟩

theorem test_nat {n} (u : CTm T Γ m (.lab k)) (r : CTm T Γ l (.lab m))
    (t : CTm T Γ (.prod k n) (.lab n)) (x : (I).lab n) :
    test (.fix (u.ssubst r) t) γ x =
      test (.fix r (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) γ x := by
  simp only [test, test_ssubst, fixed]
  rw [← seq_assoc, ← loop_nat]
  congr 2
  funext a
  rw [← shift _ _ (test_end t γ a)]
  congr 1
  funext b
  cases b with
  | inl y =>
    simp only [Sum.elim_inl, wait_seq, test_wait]
    exact (map_now _ _ (test_end u γ y)).symm
  | inr => exact wait_now _

theorem test_diag (r : CTm T Γ l (.lab k)) (t : CTm T Γ (.prod (.prod k m) m) (.lab m)) (x : (I).lab m) :
    test (.fix r (.fix .stoup t)) γ x =
      test (.fix r (t.ssubst (.pair .stoup (.snd .stoup)))) γ x := by
  have e : fixed pureC (test t γ) = loop (test t γ) := funext (loop_end _ (test_end t γ))
  simp only [test, test_ssubst, e]
  unfold fixed
  rw [loop_diag]
  congr 2
  funext a
  rw [← map_now _ _ (test_end t γ a)]
  congr 1
  funext b
  cases b <;> rfl

end SSA.HeapTest
