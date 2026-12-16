module

public import Silmaril.SSA.ImplementationMaps.Institution.Defs

/-! Compare the four refined judgement forms over the two machines. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom
open Silmaril.SSA.SpawnLaws (Sequential)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  (hp : Progress F) {m : Mode} (hu : m = .tot → Unblocked F)

theorem exits_fx (L : LTyR I Γ l) : (exits F keep L).fx = (F.label L).fx := by
  induction L with
  | arr => rfl
  | prod _ _ ih ih' =>
    funext e
    cases e <;> [exact congrFun ih _; exact congrFun ih' _]
  | top => rfl

private theorem exits_post (L : LTyR I Γ l) (γ : I.env Γ) :
    (exits F keep L).post γ = (F.label L).post γ := by
  ext p
  change p.2 ∈ (exits F keep L).at γ p.1 ↔ p.2 ∈ (F.label L).at γ p.1
  rw [exits_at]

include he hi hw hp hu in
theorem region_point {r : RTm I Γ l .reg} (hr : Sequential r) (γ : I.env Γ)
    (P : Set W) (Q : Set (I.lab l × W)) (ε : Fx) (φ : I.lab l → Fx) :
    (reduct F keep).M.HoldsL m ε (supp γ) ((represent F keep r).den γ) P Q φ ↔
      I.M.HoldsL m ε (supp γ) ((F.term r).den γ) P Q φ := by
  rw [← region_den F keep r hr]
  have hs := (represent F keep r).supports_den γ
  exact ⟨expand_holds keep he hi hw hu hs, reflect_holds keep he hi hw hp hs⟩

include he hi hw hp hu in
theorem label_point {t : RTm I Γ l (.lab k)} (ht : Sequential t) (γ : I.env Γ) (a : I.lab k)
    (P : Set W) (Q : Set (I.lab l × W)) (ε : Fx) (φ : I.lab l → Fx) :
    (reduct F keep).M.HoldsL m ε (supp γ ∪ supp a) ((represent F keep t).den γ a) P Q φ ↔
      I.M.HoldsL m ε (supp γ ∪ supp a) ((F.term t).den γ a) P Q φ := by
  rw [← label_den F keep t ht]
  have hs := ((represent F keep t).funSupports_den γ).apply a
  exact ⟨expand_holds keep he hi hw hu hs, reflect_holds keep he hi hw hp hs⟩

include he hi hw hp hu in
theorem region_valid_iff {r : RTm I Γ l .reg} (hr : Sequential r)
    (L : LTyR I Γ l) (P : Assn I Γ) (ε : Fx) :
    ValidReg m (exits F keep L) (represent F keep r) (predicate F keep P) ε ↔
      ValidReg m (F.label L) (F.term r) (F.assn P) ε := by
  unfold ValidReg
  refine forall_congr' fun γ => ?_
  rw [exits_fx, exits_post]
  exact region_point keep he hi hw hp hu hr γ _ _ _ _

include he hi hw hp hu in
theorem label_valid_iff {t : RTm I Γ l (.lab k)} (ht : Sequential t) (L : LTyR I Γ l) (K : LTyR I Γ k) :
    ValidLab m (exits F keep L) (represent F keep t) (exits F keep K) ↔
      ValidLab m (F.label L) (F.term t) (F.label K) := by
  unfold ValidLab
  refine forall_congr' fun γ => forall_congr' fun a => ?_
  rw [exits_fx, exits_fx, exits_at, exits_post]
  exact label_point keep he hi hw hp hu ht γ a _ _ _ _

include he hi hw hp in
theorem region_equation_iff {r s : RTm I Γ l .reg} (hr : Sequential r) (hs : Sequential s)
    (L : LTyR I Γ l) (P : Assn I Γ) :
    EqReg (exits F keep L) (represent F keep r) (represent F keep s) (predicate F keep P) ↔
      EqReg (F.label L) (F.term r) (F.term s) (F.assn P) := by
  unfold EqReg
  have h : Mode.part = .tot → Unblocked F := by intro e; cases e
  refine and_congr (region_valid_iff keep he hi hw hp h hr L P _) (and_congr
    (region_valid_iff keep he hi hw hp h hs L P _) ?_)
  unfold AgreeReg Machine.Agree
  have eq {u : RTm I Γ l .reg} (h : Sequential u) (γ : I.env Γ) (w : W) :
      (reduct F keep).M.out ((represent F keep u).den γ) w = I.M.out ((F.term u).den γ) w := by
    rw [← region_den F keep u h]
    exact (progress_iff keep he hi hw).mp hp _ ((represent F keep u).supports_den γ) w
  simp only [eq hr, eq hs, predicate]

include he hi hw hp in
theorem label_equation_iff {t u : RTm I Γ l (.lab k)} (ht : Sequential t) (hu' : Sequential u)
    (L : LTyR I Γ l) (K : LTyR I Γ k) :
    EqLab (exits F keep L) (represent F keep t) (represent F keep u) (exits F keep K) ↔
      EqLab (F.label L) (F.term t) (F.term u) (F.label K) := by
  have valid {v : RTm I Γ l (.lab k)} (hv : Sequential v) :
      ValidLab .part (exits F keep L) (represent F keep v) ((exits F keep K).set Fx.none) ↔
        ValidLab .part (F.label L) (F.term v) ((F.label K).set Fx.none) := by
    unfold ValidLab
    refine forall_congr' fun γ => forall_congr' fun a => ?_
    simp only [LTyR.at_set, LTyR.fx_set, exits_fx, exits_at, exits_post]
    exact label_point keep he hi hw hp (by intro e; cases e) hv γ a _ _ _ _
  refine and_congr (valid ht) (and_congr (valid hu') ?_)
  unfold AgreeLab Machine.Agree
  have eq {v : RTm I Γ l (.lab k)} (hv : Sequential v) (γ : I.env Γ) (a : I.lab k) (w : W) :
      (reduct F keep).M.out ((represent F keep v).den γ a) w = I.M.out ((F.term v).den γ a) w := by
    rw [← label_den F keep v hv]
    exact (progress_iff keep he hi hw).mp hp _ (((represent F keep v).funSupports_den γ).apply a) w
  simp only [eq ht, eq hu', exits_at]

end SSA.Ref.ImplementationMaps.Proofs
