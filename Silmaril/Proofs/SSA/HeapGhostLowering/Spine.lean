module

public import Silmaril.SSA.HeapGhostLowering.Defs

/-! Generalize Silmaril's ObservationRelay label proof from a fixed
transformation to independently selected reductions in both children.
Keep both terms and the internal recursive invariant. -/

@[expose] public section
namespace SSA.HeapGhostLowering.Proofs
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
  {A Y : sig.Ty} {L K : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {t z : RTm (model N) Γ l (.lab k)}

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
    (e : WithHeap (.eqReg L r s P)) : WithHeap (.eqReg K r s P) :=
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
inductive Aligned (N : Type) [DecidableEq N] [Infinite N] : {Γ : Ctx sig} → {l k : sig.LTy} →
    LTyR (model N) Γ l → RTm (model N) Γ l (.lab k) → RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | stoup {Γ : Ctx sig} {l : sig.LTy} {L K : LTyR (model N) Γ l} : Incl K L → Aligned N L .stoup .stoup K
  | top {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Γ l} : Aligned N L .top .top .top
  | fst {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
      {u u' : RTm (model N) Γ l (.lab (.prod k j))} {X : LTyR (model N) Γ j} :
      Aligned N L u u' (.prod M X) → Aligned N L (.fst u) (.fst u') M
  | snd {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
      {u u' : RTm (model N) Γ l (.lab (.prod j k))} {X : LTyR (model N) Γ j} :
      Aligned N L u u' (.prod X M) → Aligned N L (.snd u) (.snd u') M
  | pair {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
      {t t' : RTm (model N) Γ l (.lab k)} {u u' : RTm (model N) Γ l (.lab j)} {X : LTyR (model N) Γ j} :
      Aligned N L t t' M → Aligned N L u u' X → Aligned N L (.pair t u) (.pair t' u') (.prod M X)
  | lam {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Γ l} {A : sig.Ty}
      {r r' : RTm (model N) (A :: Γ) l .reg} {P : Assn (model N) (A :: Γ)} {φ : Fx} :
      WithHeap (.eqReg L.wk r r' P) → Aligned N L (.lam r) (.lam r') (.arr A P φ)
  | fix {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
      {s s' : RTm (model N) Γ l (.lab j)} {u u' : RTm (model N) Γ (.prod j k) (.lab k)} {X : LTyR (model N) Γ j} :
      Aligned N L s s' X → Aligned N (.prod X U) u u' U → Incl M U → Aligned N L (.fix s u) (.fix s' u') M
  | slet {Γ : Ctx sig} {l k j : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
      {s s' : RTm (model N) Γ l (.lab j)} {u u' : RTm (model N) Γ j (.lab k)} {X : LTyR (model N) Γ j} :
      Aligned N L s s' X → Aligned N X u u' M → Aligned N L (.slet s u) (.slet s' u') M

namespace Aligned

theorem derive (a : Aligned N L t z M) : WithHeap (.eqLab L t z M) := by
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

theorem mono (a : Aligned N L t z M) (h : Incl L K) (g : Incl U M) : Aligned N K t z U := by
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

theorem frame (a : Aligned N L t z M) (F : Assn (model N) Γ) : Aligned N (L.star F) t z (M.star F) := by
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

theorem merge (a : Aligned N L t z M) (c : Aligned N K t z U) :
    Aligned N (L.meet K) t z (M.meet U) := by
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
end SSA.HeapGhostLowering.Proofs
