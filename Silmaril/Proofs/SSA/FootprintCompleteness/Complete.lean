module

public import Silmaril.SSA.FootprintCompleteness.Routed.Thms
public import Silmaril.SSA.FootprintCompleteness.Flatten.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
open Silmaril.SSA.AssertionCompleteness

variable {l : sig.LTy} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
  {r s : RTm (model N) Γ (.arr l.erase) .reg} {d n e m : ℕ}

private theorem restricted {t u : RTm (model N) Γ l .reg} :
    EqReg L t u P ↔ ∀ k, EqReg L t u (small k P) := by
  constructor
  · intro h k
    have sub : (small k P).Entails P := fun _ _ hh => hh.1
    exact ⟨h.1.conseq sub, h.2.1.conseq sub, h.2.2.conseq sub⟩
  · intro h
    refine ⟨validReg_none_iff.mpr ?_, validReg_none_iff.mpr ?_, ?_⟩
    · exact fun γ w hw => (h w.dom.card).1.typ γ w ⟨hw, le_rfl⟩
    · exact fun γ w hw => (h w.dom.card).2.1.typ γ w ⟨hw, le_rfl⟩
    · exact fun γ w hw => (h w.dom.card).2.2 γ w ⟨hw, le_rfl⟩

private theorem named_small (k : ℕ) (P : Assn (model N) Γ) : Named (small k P) :=
  named_iff_bounded.mpr ⟨k, fun _ _ h => h.2⟩

/-- Arbitrary owned heaps and arbitrary posts. The right side is a
family of finite derivations, one per size bound. -/
theorem Proofs.all_sizes_iff (hr : Block l.erase d n r) (hs : Block l.erase e m s) :
    EqReg L (route l r) (route l s) P ↔
      ∀ k, Der (vectorSpecs N) (effects N) (.eqReg L (route l r) (route l s) (small k P)) := by
  exact restricted.trans (forall_congr' fun k => routed_iff hr hs (named_small k P))

private theorem trees_congr {t t' u u' : RTm (model N) Γ l .reg}
    (ht : ∀ γ, t.den γ = t'.den γ) (hu : ∀ γ, u.den γ = u'.den γ) :
    EqReg L t u P ↔ EqReg L t' u' P := by
  simp only [EqReg, validReg_none_iff, TypReg, AgreeReg, ht, hu]

/-- Every pair of real loop-free heap programs has a *fixed* pair
of real representatives for all interfaces and size bounds. The
equations on the right are about those representatives. -/
theorem Proofs.represented_sizes {t u : Reg sig Γ l} (ht : heapStraight t) (hu : heapStraight u) :
    ∃ t' u' : Reg sig Γ l, heapStraight t' ∧ heapStraight u' ∧
      (∀ γ, (realize (model N) t').den γ = (realize (model N) t).den γ) ∧
      (∀ γ, (realize (model N) u').den γ = (realize (model N) u).den γ) ∧
      ∀ (L : LTyR (model N) Γ l) (P : Assn (model N) Γ),
        EqReg L (realize (model N) t) (realize (model N) u) P ↔
          ∀ k, Der (vectorSpecs N) (effects N)
            (.eqReg L (realize (model N) t') (realize (model N) u') (small k P)) := by
  obtain ⟨a, _, _, _, ha, ea⟩ := flatten (N := N) ht
  obtain ⟨b, _, _, _, hb, eb⟩ := flatten (N := N) hu
  obtain ⟨t', ht', he⟩ := route_real ha
  obtain ⟨u', hu', hf⟩ := route_real hb
  refine ⟨t', u', ht', hu', ?_⟩
  rw [he, hf]
  have left := fun γ => (route_den (l := l) (realize (model N) a) γ).trans (ea γ)
  have right := fun γ => (route_den (l := l) (realize (model N) b) γ).trans (eb γ)
  exact ⟨left, right, fun _ _ => (trees_congr left right).symm.trans (Proofs.all_sizes_iff ha hb)⟩

/-- No bound or upward closure. On arbitrary real C2 syntax it suffices
to check safety and the exit post on the left, and compare nominal
outcomes on the owned inputs alone. This is semantic equality. -/
theorem Proofs.bare_iff {t u : Reg sig Γ l} (ht : heapStraight t) (hu : heapStraight u) :
    EqReg L (realize (model N) t) (realize (model N) u) P ↔
      ∀ γ w, w ∈ P.sat γ →
        ¬ (model N).M.Faults ((realize (model N) t).den γ) w ∧
        (∀ B a v, (model N).M.Exits ((realize (model N) t).den γ) w B a v →
          Disjoint B (supp γ) → v ∈ L.at γ a) ∧
        (model N).M.out ((realize (model N) t).den γ) w =
          (model N).M.out ((realize (model N) u).den γ) w := by
  constructor
  · intro he γ w hw
    have hh := he.1.typ γ
    refine ⟨(hh w hw _ _ (join_emp w)).1, ?_, he.2.2 γ w hw _ _ (join_emp w)⟩
    intro B a v he hd
    obtain ⟨q, hj, hq⟩ := hh.exits (L.supports_post γ) hw (join_emp w) he
      (by rwa [NomSepAlg.supp_emp, Finset.empty_union])
    rw [join_func hj (join_emp q)]
    exact hq
  · intro h
    obtain ⟨a, _, n, _, ha, ea⟩ := flatten (N := N) ht
    obtain ⟨b, _, _, _, hb, eb⟩ := flatten (N := N) hu
    refine (trees_congr (fun γ => (route_den _ γ).trans (ea γ))
      (fun γ => (route_den _ γ).trans (eb γ))).mp ?_
    apply (Proofs.all_sizes_iff ha hb).mpr
    intro k
    have ok : LocalPost n (realize (model N) a) (small k P) (packed L) := by
      intro γ w hw
      rw [ea]
      exact ⟨(h γ w hw.1).1, fun B x v he hd _ => (h γ w hw.1).2.1 B x v he hd⟩
    refine route_der (φ := .none) (VectorTypicality.complete ha hb (named_small k P) ok ?_)
    intro γ w hw
    rw [ea, eb]
    exact (h γ w hw.1).2.2

end SSA.FootprintCompleteness
