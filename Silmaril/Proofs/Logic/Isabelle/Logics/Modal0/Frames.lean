module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Laws

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Modal0

open Silmaril.Logic.Isabelle.Logics.Modal0
variable {W : Type} {R : W → W → Prop}

theorem onFrameT : OnFrame R (lawT (.atom 0)) ↔ ∀ w, R w w :=
  ⟨fun h w => h (fun _ => R w) w (fun _ e => e),
   fun h _ w b => b w (h w)⟩

theorem onFrame4 : OnFrame R (law4 (.atom 0)) ↔ ∀ w u v, R w u → R u v → R w v :=
  ⟨fun h w u v a b => h (fun _ => R w) w (fun _ e => e) u a v b,
   fun h _ w s u a v b => s v (h w u v a b)⟩

theorem onFrame3 : OnFrame R (law3 (.atom 0) (.atom 1)) ↔ Connected R := by
  constructor
  · intro h w u v a b
    rcases h (fun i => if i = 0 then R u else R v) w with e | e
    · exact .inr (e u a (fun _ hu => hu))
    · exact .inl (e v b (fun _ hv => hv))
  · intro h V w
    change (∀ u, R w u → (∀ z, R u z → V 0 z) → V 1 u) ∨
      (∀ v, R w v → (∀ z, R v z → V 1 z) → V 0 v)
    by_contra! hn
    obtain ⟨⟨u, a, p, nq⟩, v, b, q, np⟩ := hn
    exact (h w u v a b).elim (fun e => np (p v e)) (fun e => nq (q u e))

private theorem valid {k : Frame} {p : Formula} (h : Derives (.regular k) [] [] [p])
    (hr : k.admits R) : OnFrame R p := by
  intro V w
  obtain ⟨q, hq, ht⟩ := sound h ⟨⟨W, R, V, w⟩, hr⟩ w (by simp)
  exact List.mem_singleton.mp hq ▸ ht

theorem not_four : ¬ Derives (.regular .t) [] [] [law4 (.atom 0)] := by
  intro h
  have tr := onFrame4.mp (valid h (R := missingEdge)
    ⟨by unfold missingEdge; decide, by simp, by simp⟩)
  exact (by simp [missingEdge] : ¬ missingEdge 0 2)
    (tr 0 1 2 (by simp [missingEdge]) (by simp [missingEdge]))

theorem not_three : ¬ Derives (.regular .s4) [] [] [law3 (.atom 0) (.atom 1)] := by
  intro h
  have hc := onFrame3.mp (valid h (R := fork)
    ⟨fun _ => .inr rfl, by unfold fork; grind, by simp⟩)
  exact (by simp [fork] : ¬ (fork 1 2 ∨ fork 2 1)) (hc 0 1 2 (.inl rfl) (.inl rfl))

theorem consistent (k : Frame) : ¬ Derives (.regular k) [] [] [] := by
  intro h
  obtain ⟨_, hp, _⟩ := sound h (singleton k) () (by simp)
  exact List.not_mem_nil hp

theorem star_distinct (k : Frame) (h : k ≠ .t) :
    ¬ Proves (.regular k) (.star .left [.box .bot] [.bot]) := by
  intro d
  have e := sound d (singleton k)
  cases k with
  | t => exact h rfl
  | s4 | s43 => cases e with | skip _ z => cases z

theorem proves_mono {a b : Calculus} (h : axioms a ≤ axioms b) {j} (p : Proves a j) :
    Proves b j := by
  apply (derives_iff b [] j).mpr
  exact Silmaril.Logic.Isabelle.Pure.Derives.map_cut ((derives_iff a [] j).mp p) le_rfl
    (fun φ hx => .extra φ (hx.imp_left fun he => h _ he))

end Silmaril.Proofs.Logic.Isabelle.Logics.Modal0
