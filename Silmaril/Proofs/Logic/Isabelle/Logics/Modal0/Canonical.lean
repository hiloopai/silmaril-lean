module

public import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Separation
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Derivations

public section

/-! # The canonical Kripke model of a proper sequent theory -/

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Canonical

open Silmaril.Logic Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.Modal0
open Form

variable {k : Frame} {T : Theory k} (w : World T) {L R : Context} (p q : Formula)

private theorem closed (d : Derives (.regular k) [] L R) : LK0.Holds (· ∈ w.yes) (L, R) :=
  w.closed (lift₀ T d)

private theorem bot_false : bot ∉ w.yes := by
  simpa [LK0.Holds, ops] using closed w (lk₀ (.falseL [] [] []))

private theorem neg_true : neg p ∈ w.yes ↔ p ∉ w.yes := by
  have a := closed w (lk₁ (.notL [] p [p] []) (lk₀ (.basic [] p [] [] [])))
  have b := closed w (lk₁ (.notR [] [] p [p]) (lk₀ (.basic [] p [] [] [])))
  simp [LK0.Holds, ops] at a b
  grind

private theorem conj_true : conj p q ∈ w.yes ↔ p ∈ w.yes ∧ q ∈ w.yes := by
  have a := closed w (lk₁ (.conjL [] p q [] [p]) (lk₀ (.basic [] p [q] [] [])))
  have b := closed w (lk₁ (.conjL [] p q [] [q]) (lk₀ (.basic [p] q [] [] [])))
  have e := closed w (lk₂ (.conjR [p, q] [] p q [])
    (lk₀ (.basic [] p [q] [] [])) (lk₀ (.basic [p] q [] [] [])))
  simp [LK0.Holds, ops] at a b e
  grind

private theorem disj_true : disj p q ∈ w.yes ↔ p ∈ w.yes ∨ q ∈ w.yes := by
  have a := closed w (lk₁ (.disjR [p] [] p q []) (lk₀ (.basic [] p [] [] [q])))
  have b := closed w (lk₁ (.disjR [q] [] p q []) (lk₀ (.basic [] q [] [p] [])))
  have e := closed w (lk₂ (.disjL [] p q [] [p, q])
    (lk₀ (.basic [] p [] [] [q])) (lk₀ (.basic [] q [] [p] [])))
  simp [LK0.Holds, ops] at a b e
  grind

private theorem imp_true : imp p q ∈ w.yes ↔ (p ∈ w.yes → q ∈ w.yes) := by
  have a := closed w (lk₂ (.impL [] p q [p] [q])
    (lk₀ (.basic [] p [] [q] [])) (lk₀ (.basic [] q [p] [] [])))
  have b := closed w (lk₁ (.impR [] [] p q [p]) (lk₀ (.basic [] p [] [q] [])))
  have e := closed w (lk₁ (.impR [q] [] p q []) (lk₀ (.basic [] q [p] [] [])))
  simp [LK0.Holds, ops] at a b e
  grind

private def access (u v : World T) : Prop := ∀ p, box p ∈ u.yes → p ∈ v.yes

private theorem refl : access w w := by
  intro p
  have h := closed w (Silmaril.Logic.Isabelle.Logics.Modal0.reflexivity (.regular k) p)
  simpa [LK0.Holds, lawT, imp_true] using h

private theorem trans (hk : k ≠ .t) (u v : World T) (h : access w u) (g : access u v) :
    access w v := by
  intro p hp
  have a := closed w (Silmaril.Logic.Isabelle.Logics.Modal0.four hk p)
  simp only [LK0.Holds, law4] at a
  have e : box p ∈ w.yes → box (box p) ∈ w.yes := by simpa [imp_true] using a
  exact g p (h (box p) (e hp))

private theorem connected (hk : k = .s43) : Connected (@access k T) := by
  subst k
  intro w u v a b
  by_contra! hn
  unfold access at hn
  push Not at hn
  obtain ⟨⟨p, hp, np⟩, q, hq, nq⟩ := hn
  have h := closed w (Silmaril.Logic.Isabelle.Logics.Modal0.linearity p q)
  simp [LK0.Holds, law3, disj_true] at h
  rcases h with e | e
  · exact nq ((imp_true u _ _).mp (a _ e) hp)
  · exact np ((imp_true v _ _).mp (b _ e) hq)

/-- Precisely the context passed to a successor by a left star. -/
private def inherited : Set Formula := {x | ∃ p, box p ∈ w.yes ∧ k.take .left p = x}

private theorem access_of_inherited (v : World T) (h : inherited w ⊆ v.yes) : access w v := by
  intro p hp
  have e := h ⟨p, hp, rfl⟩
  by_cases hk : k = .t
  · simpa [Frame.take, hk] using e
  · apply refl v p
    simpa [Frame.take, hk, Side.modal] using e

private theorem collect (h : Fits (inherited w) L) :
    ∃ ps : Context, Fits w.yes (ps.map box) ∧ ps.map (k.take .left) = L := by
  induction L with
  | nil => exact ⟨[], by simp [Fits], rfl⟩
  | cons p ps ih =>
    obtain ⟨q, hq, e⟩ := h p (List.mem_cons_self ..)
    obtain ⟨xs, hx, he⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨q :: xs, List.forall_mem_cons.mpr ⟨hq, hx⟩, by simp [e, he]⟩

private theorem box_true : box p ∈ w.yes ↔ ∀ v, access w v → p ∈ v.yes := by
  refine ⟨fun hb v e => e p hb, fun h => ?_⟩
  by_contra hn
  have a : Apart T (inherited w) {p} := by
    intro L R hl hr d
    obtain ⟨ps, hs, rfl⟩ := collect w hl
    have e : Sequent T (ps.map (k.take .left)) [p] :=
      weaken T d (fun _ h => h) (fun q hq => List.mem_singleton.mpr (hr q hq))
    have b : Sequent T (ps.map box) [box p] :=
      lift₁ T e (boxR (L := ps) (R := []) (assumption k _ _))
    obtain ⟨q, hq, hqw⟩ := w.closed b hs
    exact hn (List.mem_singleton.mp hq ▸ hqw)
  obtain ⟨v, hl, hr⟩ := extend T a
  exact hr p rfl (h v (access_of_inherited w v hl))

private theorem dual : Derives (.regular k) [] [] [box (neg p), dia p] := by
  apply boxR (L := []) (R := [p])
  apply lk₁ (.notR [] [] p [_])
  by_cases hk : k = .t
  · subst k
    exact lk₀ (.basic [] p [] [] [])
  · simp only [Frame.take, hk, ↓reduceIte, Side.modal]
    exact diaR (lk₀ (.basic [] p [] [] []))

private theorem dia_true : dia p ∈ w.yes ↔ ∃ v, access w v ∧ p ∈ v.yes := by
  constructor
  · intro hp
    have a : Apart T (insert p (inherited w)) ∅ := by
      by_contra hn
      obtain ⟨L, R, hl, hr, d⟩ := obstructL T hn
      obtain ⟨ps, hs, rfl⟩ := collect w hl
      have e : Sequent T (p :: ps.map (k.take .left)) [] :=
        weaken T d (by grind) (fun q hq => (hr q hq).elim)
      have b : Sequent T (dia p :: ps.map box) [] :=
        lift₁ T e (diaL (L := ps) (R := []) (assumption k _ _))
      obtain ⟨_, hn, _⟩ := w.closed b (List.forall_mem_cons.mpr ⟨hp, hs⟩)
      exact List.not_mem_nil hn
    obtain ⟨v, hl, _⟩ := extend T a
    exact ⟨v, access_of_inherited w v (fun _ h => hl (.inr h)), hl (.inl rfl)⟩
  · rintro ⟨v, hv, hp⟩
    have h := closed w (dual (k := k) p)
    simp [LK0.Holds] at h
    exact h.resolve_left (fun hb => (neg_true v p).mp (hv _ hb) hp)

private def model (point : World T) : Model k :=
  ⟨⟨World T, access, fun a v => atom a ∈ v.yes, point⟩,
    refl, fun h w => trans w h, connected⟩

private theorem truth (point : World T) :
    p.holds (model point).val w ↔ p ∈ w.yes := by
  induction p generalizing w with
  | atom _ => rfl
  | bot => exact iff_of_false id (bot_false w)
  | neg p h => exact (not_congr (h w)).trans (neg_true w p).symm
  | conj p q h g => exact (and_congr (h w) (g w)).trans (conj_true w p q).symm
  | disj p q h g => exact (or_congr (h w) (g w)).trans (disj_true w p q).symm
  | imp p q h g => exact (imp_congr (h w) (g w)).trans (imp_true w p q).symm
  | box p h =>
    exact (forall_congr' fun v => imp_congr_right fun _ => h v).trans (box_true w p).symm
  | dia p h =>
    exact (exists_congr fun v => and_congr_right fun _ => h v).trans (dia_true w p).symm

theorem realization (T : Theory k) (h : ¬ Sequent T [] []) :
    ∃ m : Model k, ∀ L R, sat m (.seq L R) ↔ Sequent T L R := by
  obtain ⟨pt, _⟩ := counterworld T h
  refine ⟨model pt, fun L R => ⟨?_, ?_⟩⟩
  · intro hs
    by_contra hn
    obtain ⟨w, hl, hr⟩ := counterworld T hn
    obtain ⟨p, hp, hv⟩ := hs w (fun q hq => (truth w q pt).mpr (hl q hq))
    exact hr p hp ((truth w p pt).mp hv)
  · intro d w hl
    obtain ⟨p, hp, hv⟩ := w.closed d (fun q hq => (truth w q pt).mp (hl q hq))
    exact ⟨p, hp, (truth w p pt).mpr hv⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Canonical
