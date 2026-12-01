module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface
public import Mathlib.Data.List.Dedup

/-! # Computed key tables cover and separate -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {A : Ty α}
set_option backward.isDefEq.respectTransparency false

/-- Symbolic values embed injectively. -/
theorem ofSymbol_injective {B : Ty α} :
    Function.Injective (Free.ofSymbol (Φ := Φ) (pe := pe) : Symbol Δ B → Free Φ pe Δ B) := by
  intro s
  induction s with
  | var i a h =>
    intro t e
    cases t with
    | var j _ h' =>
      injection e with e1
      subst e1
      rfl
  | unit => intro t _; cases t; rfl
  | pair a b iha ihb =>
    intro t e
    cases t with
    | pair c d =>
      simp only [Free.ofSymbol, Free.pair.injEq] at e
      rw [iha e.1, ihb e.2]
  | inl a ih =>
    intro t e
    cases t with
    | inl c =>
      simp only [Free.ofSymbol, Free.inl.injEq] at e
      rw [ih e]
    | inr _ => cases e
  | inr b ih =>
    intro t e
    cases t with
    | inl _ => cases e
    | inr d =>
      simp only [Free.ofSymbol, Free.inr.injEq] at e
      rw [ih e]

/-- Equal keys at the canonical inputs are the same typed query. -/
theorem key_identity (hΔ : Atomic Δ) {p q : QKey Φ Δ}
    (h : (p.1, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) p.2).eval (codeEnv hΔ))) =
      (q.1, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) q.2).eval (codeEnv hΔ)))) : p = q := by
  obtain ⟨f, s⟩ := p
  obtain ⟨g, t⟩ := q
  obtain ⟨rfl, hc⟩ := Prod.mk.inj h
  have values := PureAtomProofs.encode_injective _ _ hc
  have frees := MixedProofs.eval_injective_of (MixedProofs.codeEnv_separated hΔ)
    (MixedProofs.codeEnv_bounded hΔ) values
  cases ofSymbol_injective frees
  rfl

section Table

open Classical

variable (L : List (QKey Φ Δ)) (pos : 0 < L.length)

/-- Look a key up in a list of keys. -/
noncomputable def lookup (f : Φ) (v : Symbol Δ (instrSrc (τ := Ty α) f)) : Fin L.length :=
  if hm : (⟨f, v⟩ : QKey Φ Δ) ∈ L then ⟨L.idxOf ⟨f, v⟩, List.idxOf_lt_length_of_mem hm⟩
  else ⟨0, pos⟩

theorem lookup_get {f : Φ} {v : Symbol Δ (instrSrc (τ := Ty α) f)}
    (hm : (⟨f, v⟩ : QKey Φ Δ) ∈ L) : L.get (lookup L pos f v) = ⟨f, v⟩ := by
  unfold lookup
  rw [dite_eq_left_of_eq_true (eq_true hm)]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)

/-- A program whose reachable keys are listed is covered by the lookup. -/
theorem covered_of_subset : {h : Nat} → (σ : Fin h → Bool) → (P : AProg Φ pe Δ A h) →
    (∀ p ∈ P.keyList σ, p ∈ L) →
      P.Covered (fun i => (L.get i).1) (fun i => (L.get i).2) (lookup L pos) σ
  | _, _, .leaf _, _ => True.intro
  | _, σ, .query f _ _ arg c, hs => by
    refine ⟨?_, fun b => covered_of_subset _ c (fun p hp => hs p ?_)⟩
    · have hm : (⟨f, arg.ground σ⟩ : QKey Φ Δ) ∈ L := hs _ (List.mem_cons_self ..)
      change Tm.op (L.get (lookup L pos f (arg.ground σ))).1
        (L.get (lookup L pos f (arg.ground σ))).2.term = _
      rw [lookup_get L pos hm]
    · cases b
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hp)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hp)
  | _, σ, .branch j l r, hs => by
    change if σ j then _ else _
    split
    · next hj =>
      refine covered_of_subset σ l (fun p hp => hs p ?_)
      change p ∈ (if σ j then _ else _)
      simp only [hj, ite_true]
      exact hp
    · next hj =>
      refine covered_of_subset σ r (fun p hp => hs p ?_)
      change p ∈ (if σ j then _ else _)
      simp only [hj]
      exact hp

/-- A duplicate-free key list gives distinct keys at the canonical inputs. -/
theorem table_injective (hΔ : Atomic Δ) (nd : L.Nodup) :
    Function.Injective fun i : Fin L.length =>
      ((L.get i).1, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (L.get i).2).eval (codeEnv hΔ))) :=
  fun _ _ h => nd.injective_get (key_identity hΔ h)

end Table

/-- Every reachable key's operator is a declared-pure Boolean query. -/
theorem keyList_ops : {h : Nat} → (σ : Fin h → Bool) → (P : AProg Φ pe Δ A h) →
    ∀ p ∈ P.keyList σ, IsPure pe p.1 ∧ instrTrg (τ := Ty α) p.1 = boolTy
  | _, _, .leaf _, _, hp => by cases hp
  | _, σ, .query f hf htrg _ c, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hf, htrg⟩
    · rcases List.mem_append.mp hp with hp | hp
      · exact keyList_ops _ c p hp
      · exact keyList_ops _ c p hp
  | _, σ, .branch j l r, p, hp => by
    change p ∈ (if σ j then _ else _) at hp
    split at hp
    · exact keyList_ops σ l p hp
    · exact keyList_ops σ r p hp

/-- A top-level program with no reachable query is a leaf. -/
theorem leaf_of_keyList_nil : (P : AProg Φ pe Δ A 0) → P.keyList Fin.elim0 = [] →
    ∃ v, P = .leaf v
  | .leaf v, _ => ⟨v, rfl⟩
  | .query .., h => by cases h
  | .branch j .., _ => j.elim0

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem liftK_zero (t : Tm Empty Φ n) : liftK 0 t = t :=
  (Tm.rename_congr (fun _ => rfl) t).trans (Tm.rename_id t)

/-- Adaptive Boolean surface programs are valid-equal exactly when natively
equal; the key table is computed from the programs. -/
theorem surface_iff_auto (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    (P Q : AProg Φ pe Δ A 0) (d : Derivation Φ Γ₀ Δ P.term A) (e : Derivation Φ Γ₀ Δ Q.term A) :
    AbortEquiv pe Γ₀ Δ P.term Q.term A ↔ ValidAt pe d e := by
  classical
  refine ⟨validAt_of_abortEquiv d e, fun h => ?_⟩
  by_cases hL : keyTable P Q = []
  · have hP : P.keyList Fin.elim0 = [] := by
      have := (List.dedup_eq_nil _).mp hL
      exact List.append_eq_nil_iff.mp this |>.1
    have hQ : Q.keyList Fin.elim0 = [] := by
      have := (List.dedup_eq_nil _).mp hL
      exact List.append_eq_nil_iff.mp this |>.2
    obtain ⟨v, rfl⟩ := leaf_of_keyList_nil P hP
    obtain ⟨w, rfl⟩ := leaf_of_keyList_nil Q hQ
    have runs := SumProofs.orun_of_validAt hps (fun _ _ => true) h (codeEnv hΔ)
    have hv : Stop.Pure.NoPure pe (AProg.leaf (Φ := Φ) (pe := pe) (h := 0) v).term := by
      change Stop.Pure.NoPure pe (liftK 0 v.term)
      rw [liftK_zero]
      exact v.noPure
    have hw : Stop.Pure.NoPure pe (AProg.leaf (Φ := Φ) (pe := pe) (h := 0) w).term := by
      change Stop.Pure.NoPure pe (liftK 0 w.term)
      rw [liftK_zero]
      exact w.noPure
    exact leaf_reflect hΔ d e hv hw runs
  · have pos : 0 < (keyTable P Q).length := List.length_pos_iff.mpr hL
    have nd : (keyTable P Q).Nodup := List.nodup_dedup _
    have sub : ∀ R : AProg Φ pe Δ A 0, (∀ p ∈ R.keyList Fin.elim0,
        p ∈ P.keyList Fin.elim0 ++ Q.keyList Fin.elim0) →
        R.Covered (fun i => ((keyTable P Q).get i).1) (fun i => ((keyTable P Q).get i).2)
          (lookup (keyTable P Q) pos) Fin.elim0 :=
      fun R hR => covered_of_subset _ pos Fin.elim0 R (fun p hp => List.mem_dedup.mpr (hR p hp))
    have pure_ops : ∀ i, IsPure pe ((keyTable P Q).get i).1 ∧
        instrTrg (τ := Ty α) ((keyTable P Q).get i).1 = boolTy := by
      intro i
      have hm := List.mem_dedup.mp (List.get_mem (keyTable P Q) i)
      rcases List.mem_append.mp hm with hm | hm
      · exact keyList_ops _ P _ hm
      · exact keyList_ops _ Q _ hm
    exact (surface_iff hps hΔ _ (fun i => (pure_ops i).1) (fun i => (pure_ops i).2) _
      (table_injective _ hΔ nd) _ P Q (sub P (fun p hp => List.mem_append_left _ hp))
      (sub Q (fun p hp => List.mem_append_right _ hp)) d e).mpr h

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs
