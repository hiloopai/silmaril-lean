module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Defs

/-! Keep structural congruences down to the lambda bodies. This form
can be merged and projected without transporting a client equation
under a new argument. See also `SSA.RecordDerivations`. -/

@[expose] public section
namespace SSA.BasePreservation.ObservationRelay.Proofs
open Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k j : sig.LTy}
  {A Y : sig.Ty} {L K : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {t : RTm (model N) Γ l (.lab k)} {b : Bool} {S : Specs (model N)}

theorem reindex {i : sig.CTy} (b : Bool) (t : RTm (model N) Γ l i) (σ : Subst Γ Δ) :
    relay b (t.subst σ) = (relay b t).subst σ := by
  induction t generalizing Δ with
  | op f v r ih =>
    by_cases h : StagedObservation.stop b f = true <;> simp only [RTm.subst, relay, h, Bool.false_eq_true, ↓reduceIte, ih]
  | _ => simp only [relay, RTm.subst, StagedObservation.bind, Tm.subst, Tm.up_pure, Subst.lift, *]

theorem weaken {i : sig.CTy} (b : Bool) (t : RTm (model N) Γ l i) (A : sig.Ty) :
    relay b (t.wk (A := A)) = (relay b t).wk := by
  rw [wk_eq_subst, wk_eq_subst, reindex]

def Incl (L K : LTyR (model N) Γ l) := ∀ γ x, L.at γ x ⊆ K.at γ x

namespace Incl

theorem refl (L : LTyR (model N) Γ l) : Incl L L := fun _ _ => Set.Subset.rfl

theorem trans {X : LTyR (model N) Γ l} (a : Incl L K) (c : Incl K X) : Incl L X :=
  fun γ x => (a γ x).trans (c γ x)

theorem prod (a : Incl L K) (c : Incl M U) : Incl (.prod L M) (.prod K U) := by
  rintro γ (x | x)
  · exact a γ x
  · exact c γ x

theorem sub (a : Incl L K) : SubD (K.set .one) L := by
  induction K with
  | top => cases L; exact .top
  | arr => cases L; exact .arr (fun γ => a γ.1 γ.2) (Fx.one_le _)
  | prod _ _ s t => cases L; exact .prod (s (fun γ x => a γ (.inl x))) (t (fun γ x => a γ (.inr x)))

theorem mono {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} (a : Incl L K)
    (e : Der S (HeapTypicality.effects N) (.eqReg L r s P)) : Der S (HeapTypicality.effects N) (.eqReg K r s P) :=
  (e.narrowEq a.sub).effEq (LTyR.set_set ..)

theorem wk (a : Incl L K) : Incl (L.wk (A := A)) K.wk :=
  fun γ x => by rw [LTyR.at_wk, LTyR.at_wk]; exact a _ x

theorem left (L K : LTyR (model N) Γ l) : Incl L (L.meet K) :=
  fun γ x => by rw [LTyR.at_meet]; exact Set.subset_union_left

theorem right (L K : LTyR (model N) Γ l) : Incl K (L.meet K) :=
  fun γ x => by rw [LTyR.at_meet]; exact Set.subset_union_right

theorem meet {X Z : LTyR (model N) Γ l} (a : Incl L X) (c : Incl K Z) : Incl (L.meet K) (X.meet Z) :=
  fun γ x => by rw [LTyR.at_meet, LTyR.at_meet]; exact Set.union_subset_union (a γ x) (c γ x)

theorem frame (a : Incl L K) (F : Assn (model N) Γ) : Incl (L.star F) (K.star F) := by
  intro γ x
  rw [LTyR.at_star, LTyR.at_star]
  rintro _ ⟨p, f, h, u, z⟩
  exact ⟨p, f, a γ x h, u, z⟩

theorem ex {X Z : LTyR (model N) (Y :: Γ) k} (a : Incl X Z) : Incl X.ex Z.ex := by
  intro γ x
  rw [LTyR.at_ex, LTyR.at_ex]
  rintro _ ⟨y, h⟩
  exact ⟨y, a _ _ h⟩

end Incl

/-- Keep the loop invariant even if the final entry domain was decreased. -/
inductive Aligned (S : Specs (model N)) (b : Bool) : {Γ : Ctx sig} → {l k : sig.LTy} →
    LTyR (model N) Γ l → RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | stoup {Γ : Ctx sig} {l : sig.LTy} {L K : LTyR (model N) Γ l} : Incl K L → Aligned S b L .stoup K
  | top {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Γ l} : Aligned S b L .top .top
  | fst {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
      {u : RTm (model N) Γ l (.lab (.prod k j))} {X : LTyR (model N) Γ j} :
      Aligned S b L u (.prod M X) → Aligned S b L (.fst u) M
  | snd {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
      {u : RTm (model N) Γ l (.lab (.prod j k))} {X : LTyR (model N) Γ j} :
      Aligned S b L u (.prod X M) → Aligned S b L (.snd u) M
  | pair {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
      {t : RTm (model N) Γ l (.lab k)} {u : RTm (model N) Γ l (.lab j)} {X : LTyR (model N) Γ j} :
      Aligned S b L t M → Aligned S b L u X → Aligned S b L (.pair t u) (.prod M X)
  | lam {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Γ l} {A : sig.Ty}
      {r : RTm (model N) (A :: Γ) l .reg} {P : Assn (model N) (A :: Γ)} {φ : Fx} :
      Der S (HeapTypicality.effects N) (.eqReg L.wk r (relay b r) P) → Aligned S b L (.lam r) (.arr A P φ)
  | fix {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
      {s : RTm (model N) Γ l (.lab j)} {u : RTm (model N) Γ (.prod j k) (.lab k)} {X : LTyR (model N) Γ j} :
      Aligned S b L s X → Aligned S b (.prod X U) u U → Incl M U → Aligned S b L (.fix s u) M
  | slet {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
      {s : RTm (model N) Γ l (.lab j)} {u : RTm (model N) Γ j (.lab k)} {X : LTyR (model N) Γ j} :
      Aligned S b L s X → Aligned S b X u M → Aligned S b L (.slet s u) M

namespace Aligned

theorem derive (a : Aligned S b L t M) : Der S (HeapTypicality.effects N) (.eqLab L t (relay b t) M) := by
  induction a with
  | stoup e => exact ((Der.reflLab (.subLab .stoup e.sub)).effEqLab (LTyR.set_set ..) rfl)
  | top => exact .reflLab .top
  | fst _ h => exact .congFst h
  | snd _ h => exact .congSnd h
  | pair _ _ h g => exact .congPair h g
  | lam e => exact .congLam e
  | fix _ _ e h g =>
    exact .subEq ((Der.congFix h g).effEqLab rfl (LTyR.set_set ..).symm) e.sub
  | slet _ _ h g => exact .congSletLab h g

theorem mono (a : Aligned S b L t M) (h : Incl L K) (g : Incl U M) : Aligned S b K t U := by
  induction a with
  | stoup e => exact .stoup ((g.trans e).trans h)
  | top => cases U; exact .top
  | fst _ p => exact .fst (p h (g.prod (.refl _)))
  | snd _ p => exact .snd (p h ((Incl.refl _).prod g))
  | pair _ _ p q =>
    cases U
    exact .pair (p h (fun γ x => g γ (.inl x))) (q h (fun γ x => g γ (.inr x)))
  | lam e =>
    cases U
    exact .lam (.conseqEq (h.wk.mono e) (fun γ => g γ.1 γ.2))
  | fix _ e f p _ => exact .fix (p h (.refl _)) e (g.trans f)
  | slet _ _ p q => exact .slet (p h (.refl _)) (q (.refl _) g)

theorem frame (a : Aligned S b L t M) (F : Assn (model N) Γ) : Aligned S b (L.star F) t (M.star F) := by
  induction a with
  | stoup e => exact .stoup (e.frame F)
  | top => exact .top
  | fst _ p => exact .fst p
  | snd _ p => exact .snd p
  | pair _ _ p q => exact .pair p q
  | lam e =>
    refine .lam (Incl.mono ?_ (e.frameEq F.wk))
    intro γ x
    simp only [LTyR.at_wk, LTyR.at_star]
    exact Set.Subset.rfl
  | fix _ _ f p q => exact .fix p q (f.frame F)
  | slet _ _ p q => exact .slet p q

theorem merge (a : Aligned S b L t M) (c : Aligned S b K t U) :
    Aligned S b (L.meet K) t (M.meet U) := by
  induction a with
  | stoup e => cases c with | stoup f => exact .stoup (e.meet f)
  | top => cases c; exact .top
  | fst _ p => cases c with | fst e => exact .fst (p e)
  | snd _ p => cases c with | snd e => exact .snd (p e)
  | pair _ _ p q => cases c with | pair e f => exact .pair (p e) (q f)
  | lam e =>
    cases c with
    | lam f => exact .lam (.orEq ((Incl.left _ _).wk.mono e) ((Incl.right _ _).wk.mono f))
  | fix _ _ f p q => cases c with | fix x y g => exact .fix (p x) (q y) (f.meet g)
  | slet _ _ p q => cases c with | slet e f => exact .slet (p e) (q f)

end Aligned
end SSA.BasePreservation.ObservationRelay.Proofs
