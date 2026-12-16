module

public import Silmaril.SSA.TypedHoare.Open.Defs
import Silmaril.Proofs.SSA.TypedHoare.Open

/-! # Exact open CSL preconditions and their scheduled consequences -/

public section

namespace Silmaril.SSA.TypedHoare

open _root_.SSA SSA.Nom SSA.Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} {Γ : Ctx S} {l : S.LTy}

theorem interior_le (U : I.env Γ → Set W) : (interior I U).sat ≤ U := by
  intro γ w h
  simpa only [one_smul] using h 1

/-- No raw state satisfying a nominal assertion is lost by passing
from validity at all its states to entailment of the interior. -/
theorem entails_interior (P : Assn I Γ) (U : I.env Γ → Set W) :
    P.Entails (interior I U) ↔ P.sat ≤ U :=
  ⟨fun h γ _ hw => interior_le U γ (h γ hw),
    fun h γ w hw π => h _ (P.smul_mem π γ w hw)⟩

namespace Open

variable {T : ThrModel I} {r : Concurrent.Region T Γ l} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

theorem partial_iff : CValidReg L r P ↔ P.Entails (wlp r L) :=
  by rw [wlp, entails_interior]; rfl

theorem total_iff : CValidRegT L r P ↔ P.Entails (wp r L) :=
  by rw [wp, entails_interior]; rfl

theorem wlp_valid : CValidReg L r (wlp r L) :=
  partial_iff.mpr (fun _ _ h => h)

theorem wp_valid : CValidRegT L r (wp r L) :=
  total_iff.mpr (fun _ _ h => h)

theorem wp_entails_wlp : (wp r L).Entails (wlp r L) :=
  partial_iff.mp wp_valid.forget

theorem wlp_mono {L' : LTyR T.parts Γ l} (h : ∀ γ x, L.at γ x ⊆ L'.at γ x) :
    (wlp r L).Entails (wlp r L') :=
  partial_iff.mp (wlp_valid.narrow h)

theorem wp_mono {L' : LTyR T.parts Γ l} (h : ∀ γ x, L.at γ x ⊆ L'.at γ x) :
    (wp r L).Entails (wp r L') :=
  total_iff.mp (wp_valid.narrow h)

theorem wlp_frame (hw : NomSepAlg.W1 A W) (G : CAssn T Γ) :
    ((wlp r L).star G).Entails (wlp r (L.star G)) :=
  partial_iff.mp (wlp_valid.frame hw G)

theorem wp_frame (hw : NomSepAlg.W1 A W) (G : CAssn T Γ) :
    ((wp r L).star G).Entails (wp r (L.star G)) :=
  total_iff.mp (wp_valid.frame hw G)

/-- A jump to the current exit preserves the actual obligation set. -/
theorem total_jump {a : S.Ty} (P : CAssn T Γ) (Q : CAssn T (a :: Γ)) (φ : Fx)
    (v : Tm S .pure Γ a) :
    CValidRegT (.arr a Q φ) (.app .stoup v) P ↔ P.Entails (Q.subst v) :=
  Proofs.total_jump P Q φ v

theorem wp_jump {a : S.Ty} (Q : CAssn T (a :: Γ)) (φ : Fx) (v : Tm S .pure Γ a) :
    wp (.app .stoup v) (.arr a Q φ) = Q.subst v :=
  Assn.ext fun γ => Set.Subset.antisymm ((total_jump _ Q φ v).mp wp_valid γ)
    (total_iff.mp (CValidRegT.app (CValidLabT.stoup _) v) γ)

/-- An immediate exit at unchanged obligations distinguishes the two
postcondition readings. Even at this fixed precondition and program,
the total judgment cannot factor through a post-independent must test. -/
theorem no_post_independent_must (T : ThrModel I) :
    ¬ ∃ M : Prop, ∀ K : LTyR T.parts [] (.arr .unit),
      CValidRegT K (.app .stoup .unit) (obsA T [] ⊤ ∅) ↔
        CValidReg K (.app .stoup .unit) (obsA T [] ⊤ ∅) ∧ M :=
  Proofs.no_post_independent_must T

variable [Nonempty T.Fml] (F : Frontend (Concurrent.Region T))
  (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
  {i : F.program.Input} {o : F.program.Output}
  (t : F.program.Code i o) (K : LTyR T.parts (F.context i) (F.exits o))

include he hw

/-- Initialization projects an open WLP to a sufficient condition for
the closed scheduler. Reflection is not assumed. -/
theorem close_wlp :
    Concurrent.entry (wlp (F.lower t) K) ≤
      Logic.Hoare.Typed.wlp (Concurrent.logic F) t (Concurrent.exit K) :=
  Logic.Hoare.Typed.partial_iff_le_wlp.mp
    (Concurrent.of_valid F he hw wlp_valid le_rfl)

theorem close_wp (hd : Concurrent.Discharged K) :
    Concurrent.entry (wp (F.lower t) K) ≤
      Logic.Hoare.Typed.wp (Concurrent.logic F) t (Concurrent.exit K) :=
  Logic.Hoare.Typed.total_iff_le_wp.mp
    (Concurrent.of_valid_total F he hw wp_valid le_rfl hd)

end Open
end Silmaril.SSA.TypedHoare
