module

public import Silmaril.SSA.SignatureRestriction.RA.Runs.Thms
public import Silmaril.SSA.SignatureRestriction.Institution.Thms

/-! Composition, the ordinary RA output, and arbitrary framed triples. -/

public section

namespace SSA.SignatureRestriction.Viewed.Proofs

open Nom RAV

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U T : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  {L : Machine 𝔸 (S.withView 𝔸) W} {M : Machine 𝔸 (U.withView 𝔸) W}
  {N : Machine 𝔸 (T.withView 𝔸) W} {σ : St 𝔸 S X} {τ : St 𝔸 U X} {υ : St 𝔸 T X}

theorem restrict_id (L : Machine 𝔸 (S.withView 𝔸) W) :
    L.restrict (identity 𝔸 S).withView = L := by
  exact SignatureRestriction.restrict_id L

theorem restrict_comp (f : ActSig.Hom 𝔸 S U) (g : ActSig.Hom 𝔸 U T)
    (N : Machine 𝔸 (T.withView 𝔸) W) :
    N.restrict (compose f g).withView = (N.restrict g.withView).restrict f.withView := by
  exact SignatureRestriction.restrict_comp (f := f.withView) (g := g.withView) N

theorem Agrees.trans (a : Agrees L M σ τ) (b : Agrees M N τ υ) : Agrees L N σ υ := by
  exact ⟨fun v w o => (a.exits v w o).trans (b.exits v w o),
    fun v w => (a.faults v w).trans (b.faults v w),
    fun v w => (a.diverges v w).trans (b.diverges v w),
    fun v w => (a.deadlocks v w).trans (b.deadlocks v w)⟩

private theorem forget_view {v : Views 𝔸} {w : W}
    (he : ∀ o, ExitsTo L (σ, v) w o → ExitsTo M (τ, v) w o)
    {o : Option (Res 𝔸 (X × W))}
    (h : ∃ B x m, RPoolExits L (σ, v) w B x m ∧ o = some (Res.mk B (x, m))) :
    ∃ B x m, RPoolExits M (τ, v) w B x m ∧ o = some (Res.mk B (x, m)) := by
  obtain ⟨B, x, m, hs, rfl⟩ := h
  obtain ⟨V, hv⟩ := hs.exitsV
  obtain ⟨C, y, _, u, ht, eq⟩ := he _ ⟨B, x, V, m, hv, rfl⟩
  let drop : X × RA.View 𝔸 × W → X × W := fun t => (t.1, t.2.2)
  exact ⟨C, y, u, ht.exits, congrArg some (congrArg (Res.map drop (fun _ _ => rfl)) eq)⟩

/-- The original fault-masking RA observations, without the final view. -/
theorem Agrees.out (a : Agrees L M σ τ) (v : Views 𝔸) (w : W) :
    outR L (σ, v) w = outR M (τ, v) w := by
  unfold outR
  rw [a.faults v w, a.diverges v w]
  split
  · rfl
  · refine congrArg some (Set.ext fun o => or_congr ?_ Iff.rfl)
    exact ⟨forget_view (fun x => (a.exits v w x).mp), forget_view (fun x => (a.exits v w x).mpr)⟩

variable (P : Set (RA.View 𝔸 × W)) (Q : Set (X × RA.View 𝔸 × W))

private theorem transfer (bad : ∀ v m, RPoolFaults M (τ, v) m → RPoolFaults L (σ, v) m)
    (he : ∀ v m o, ExitsTo M (τ, v) m o → ExitsTo L (σ, v) m o)
    (t : RPoolTripleV L σ P Q) : RPoolTripleV M τ P Q := by
  intro V p g m hp hj
  obtain ⟨hn, hq⟩ := t V p g m hp hj
  refine ⟨mt (bad _ _) hn, fun B x U' m' hx F => ?_⟩
  obtain ⟨C, y, V', w', hy, eq⟩ := he _ _ _ ⟨B, x, U', m', hx, rfl⟩
  rw [eq]
  exact hq C y V' w' hy F

/-- The postcondition need not be equivariant. Reuse the same fresh representative and frame. -/
theorem Agrees.triple (a : Agrees L M σ τ) : RPoolTripleV L σ P Q ↔ RPoolTripleV M τ P Q := by
  exact ⟨transfer P Q (fun v m => (a.faults v m).mpr) (fun v m o => (a.exits v m o).mpr),
    transfer P Q (fun v m => (a.faults v m).mp) (fun v m o => (a.exits v m o).mp)⟩

theorem Agrees.total (a : Agrees L M σ τ) :
    RPoolTripleTotalV L σ P Q ↔ RPoolTripleTotalV M τ P Q := by
  unfold RPoolTripleTotalV
  simp only [Agrees.triple P Q a, a.diverges, a.deadlocks]

end SSA.SignatureRestriction.Viewed.Proofs
