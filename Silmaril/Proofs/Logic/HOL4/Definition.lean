module

public import Silmaril.Logic.HOL4.Definition.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4

open Silmaril.Logic Silmaril.Logic.HOL4 CategoryTheory Institution

variable {O : TypeOps} {S : Signature O} (d : Definition S)

theorem reduct_expand (M : Model S) : (d.expand M).reduct d.inclusion = M := by
  unfold Model.reduct Definition.expand
  congr 1
  funext q s h
  have ne : q ≠ d.key := by rintro rfl; simp [d.fresh] at h
  exact dite_eq_right ne

theorem equation_iff (N : Model d.target) (σ : Fin d.scheme.params → Ty O 0) :
    (d.equation σ).closed N = true ↔
    N.value d.key d.scheme d.declared σ = d.meaning (N.reduct d.inclusion) σ := by
  classical
  have h := (d.rhs.subst σ).denote_map d.inclusion N (@HOL.emptyBoundEnv _ N.families.toHOL)
  unfold Definition.equation Term.closed
  simp only [Term.denote]
  rw [h]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem expand_models (M : Model S) (σ : Fin d.scheme.params → Ty O 0) :
    (d.equation σ).closed (d.expand M) = true := by
  apply (equation_iff d _ σ).2
  have same : ∀ X Y : Model S, X = Y → HEq (d.meaning X σ) (d.meaning Y σ) := by
    rintro X _ rfl; rfl
  rw [eq_of_heq (same ((d.expand M).reduct d.inclusion) M (reduct_expand d M))]
  simp [Definition.expand]

theorem expand_reduct (N : Model d.target) (h : ∀ σ, (d.equation σ).closed N = true) :
    d.expand (N.reduct d.inclusion) = N := by
  unfold Definition.expand
  congr 1
  funext q s hq
  by_cases same : q = d.key
  · subst q
    have : s = d.scheme := Option.some.inj (hq.symm.trans d.declared)
    subst s
    simp only [dite_true]
    exact funext fun σ => ((equation_iff d N σ).1 (h σ)).symm
  · exact dite_eq_right same

theorem conservative (E : Set (Sentence S)) (p : Sentence S) :
    (room d.target).Entails (d.presentation E).axioms (p.map d.inclusion) ↔
      (room S).Entails E p := by
  let c := corridor d.inclusion
  constructor
  · intro h ⟨M⟩ hm
    have hh : ∀ t : Sentence S, (room d.target).Sat (.mk (d.expand M)) (t.map d.inclusion) ↔
        (room S).Sat (.mk M) t := by
      intro t
      have ht := c.sat (.mk (d.expand M)) t
      change _ ↔ t.closed ((d.expand M).reduct d.inclusion) = true at ht
      rwa [reduct_expand d M] at ht
    apply (hh p).1
    apply h
    rintro _ (⟨t, ht, rfl⟩ | ⟨σ, rfl⟩)
    · exact (hh t).2 (hm t ht)
    · exact expand_models d M σ
  · intro h N hn
    exact c.entails_map h N (fun t ht => hn t (.inl ht))

end Silmaril.Proofs.Logic.HOL4
