module

public import Silmaril.Proofs.SSA.BasePreservation.AllocationKeys.Actions

/-! At an active read-only stage retain the actual input heap by invariance.
Otherwise remember a footprint with the required domain in the frame. -/

public section
namespace SSA.BasePreservation.AllocationKeys.Proofs.Keys
open Ref Nom SSA.Std Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
  {L : LTyR (model N) Γ l} {r : RTm (model N) Γ l .reg} {ε : Fx}
  (g : Keys N Γ) (b : Bool) (G F : Assn (model N) Γ)

private theorem inv (L : LTyR (model N) Γ l) :
    SubD (g.lab b ((L.and G).star F)) ((((L.set .one).and (g.cut G)).star (g.cut F)).seq (grade b)) := by
  induction L with
  | top => exact .top
  | prod _ _ a c => exact .prod a c
  | arr =>
    refine .arr ?_ ⟨And.right, And.right, And.right⟩
    rintro ⟨γ, a⟩ _ ⟨p, f, ⟨hp, hg, hs⟩, ⟨hf, ht⟩, j⟩
    exact ⟨⟨p, f, ⟨hp, hg⟩, hf, j⟩, (split _ j).mpr ⟨hs, ht⟩⟩

theorem invariant {P : Assn (model N) Γ} (d : Proven (.reg .tot L r P ε)) (ro : ε.ro) (δ : Fx) :
    Proven (.reg .tot (g.lab b (((L.and G).star F).seq δ)) r (g.cut ((P.and G).star F)) (grade b)) := by
  have a := Der.roInv (ProtectedNames.readOnly d ro) trivial (g.cut G) (g.cut F) (grade b)
  rw [g.seq, g.star]
  refine .subEffectReg (.conseq (.narrowReg a (g.inv b G F L)) ?_) ?_
  · rintro γ w ⟨p, f, ⟨⟨hp, hg⟩, h⟩, hf, j⟩
    exact ⟨p, f, ⟨hp, hg, h⟩, hf, j⟩
  · exact ⟨fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩⟩

private theorem simplify (L : LTyR (model N) Γ l) :
    SubD L (((L.and .top).star .emp).seq .one) := by
  induction L with
  | top => exact .top
  | prod _ _ a c => exact .prod a c
  | arr =>
    refine .arr ?_ ⟨And.left, And.left, And.left⟩
    rintro _ w ⟨p, _, ⟨hp, _⟩, rfl, j⟩
    rw [join_func j (join_emp p)]
    exact hp

theorem restrict_ro (d : Proven (.reg .tot L r F ε)) (ro : ε.ro) :
    Proven (.reg .tot (g.lab b L) r (g.cut F) (grade b)) :=
  .conseq (.narrowReg (g.invariant b .top .emp d ro .one) (g.mono b (simplify L)))
    (fun _ w h => ⟨⟨w, emp, ⟨h.1, trivial⟩, rfl, join_emp w⟩, h.2⟩)

private theorem ignore (L : LTyR (model N) Γ l) :
    SubD (L.set .one) (empty.lab true L) := by
  induction L with
  | top => exact .top
  | prod _ _ a c => exact .prod a c
  | arr => exact .arr (fun _ _ k => k.1) (Fx.one_le _)

variable {P : Assn (model N) (A :: Γ)} {u : RTm (model N) (A :: Γ) l .reg}
  (e : Tm sig .pure Γ A)
local notation "E" => HeapTypicality.effects N

theorem staged (hf : ∀ γ, (P.fam γ).Functional)
    (d : Proven (.reg .tot (empty.lab true L.wk) u (empty.cut (((P.subst e).star F).wk.and (Assn.eqTop e)))
      (grade true))) :
    Proven (.reg .tot (g.lab b L) (.observe A P u) (g.cut ((P.subst e).star F)) (grade b)) := by
  rw [show (empty : Keys N (A :: Γ)) = (empty : Keys N Γ).wk from rfl, under] at d
  have k := Der.narrowReg d (ignore L).wk
  have a := Der.observe (𝓔 := E) (ε := grade true) e hf
    (Der.conseq k (fun _ _ h => ⟨h, Finset.disjoint_empty_right _⟩))
  have t := g.restrict_ro b _ a ⟨trivial, rfl⟩
  rwa [g.set] at t

theorem observe (hf : ∀ γ, (P.fam γ).Functional) (stable : FixedKeys P)
    (d : Proven (.reg .tot (g.wk.lab b L.wk) u (g.wk.cut (((P.subst e).star F).wk.and (Assn.eqTop e)))
      (grade b))) :
    Proven (.reg .tot (g.lab b L) (.observe A P u) (g.cut ((P.subst e).star F)) (grade b)) := by
  rw [under] at d
  refine .conseq (.subEffectReg (.observe (𝓔 := E) (ε := grade b) e hf (.conseq d ?_))
    ⟨fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩⟩) (g.input _ F)
  rintro ⟨γ, a⟩ w ⟨⟨p, q, hp, ⟨⟨hq, h⟩, x, hx, k⟩, j⟩, ha⟩
  have eq : p.dom = x.dom := stable (γ, (model N).val e γ) p x hp hx
  exact ⟨⟨⟨p, q, hp, hq, j⟩, ha⟩, (split _ j).mpr ⟨eq.symm ▸ k, h⟩⟩

end SSA.BasePreservation.AllocationKeys.Proofs.Keys
