module

public import Silmaril.SSA.GradedIteration.Bounds
public import Silmaril.SSA.GradedIteration.Sound
import Silmaril.Proofs.SSA.GradedIteration.Exact

/-!
# The filtered term model and completeness of effect bounds

Every assignment of instruction costs and loop closure gives a filtration
on Krishnaswami's term model. A bound holds there exactly when some
provably equal term satisfies the structural estimate.
-/

@[expose] public section

namespace SSA.GradedIteration.Grades

open CategoryTheory MonoidalCategory

universe u v w g
variable {S : Sig} {G : Type g} [SemilatticeSup G] [OrderBot G] (d : Grades S G)
  {Γ : Ctx S} {A : S.Ty} {L M : S.LTy} {P : S.CTy}

theorem control_tab (r : Reg S (M.erase :: Γ) L) :
    d.control (LTm.tab M r) ≤ d.control r :=
  Silmaril.Proofs.SSA.GradedIteration.control_tab d r

theorem controlAt_iff_D (q : G) (t : LTm S Γ L P) :
    d.controlAt q t ↔ d.directAt q t.D :=
  Silmaril.Proofs.SSA.GradedIteration.controlAt_iff_D d q t

theorem directAt_iff_C (q : G) (a : Tm S .imp Γ L.erase) :
    d.directAt q a ↔ d.controlAt q (a.C (LTm.dispatch L (.var .z) .stoup)) := by
  rw [d.controlAt_iff_D, d.directAt_congr q (Eqv.D_C_dispatch L a)]

/-- Bounds for SSA records reduce to the individual handlers. -/
theorem controlAt_record (K : Ctx S) (q : G) (t : Lbl S Γ L (lty K)) :
    d.controlAt q t ↔ ∀ ⦃B : S.Ty⦄ (x : Var K B), d.controlAt q (LTm.proj x t) :=
  Silmaril.Proofs.SSA.GradedIteration.controlAt_record d K q t

/-- Selecting or permuting fields only requires bounds for the selected fields. -/
theorem controlAt_restrict {K K' : Ctx S} (ρ : Ren K K') (q : G) (t : Lbl S Γ L (lty K')) :
    d.controlAt q (LTm.rstr ρ t) ↔
      ∀ ⦃B : S.Ty⦄ (x : Var K B), d.controlAt q (LTm.proj (ρ x) t) := by
  rw [d.controlAt_record]
  exact forall_congr' fun _ => forall_congr' fun x => d.controlAt_congr q (LEqv.proj_rstr ρ t x)

/-- Use bounded representatives of the existing one-variable quotient homs. -/
def termModel : Filtration (Syn.K S) d.loop where
  allowed := d.generated
  mono h := by rintro ⟨a, he, ha⟩; exact ⟨a, he, ha.trans h⟩
  pure q _ _ v := by
    induction v using Syn.ind with | h v => ?_
    exact ⟨v.up, rfl, (d.direct_up v).le.trans bot_le⟩
  reidx u _ hf := by
    obtain ⟨a, rfl, ha⟩ := hf
    induction u using Syn.ind with | h u => ?_
    exact ⟨a.inst u, rfl, (d.direct_inst a u).le.trans ha⟩
  bind hf hh := by
    obtain ⟨a, rfl, ha⟩ := hf
    obtain ⟨b, rfl, hb⟩ := hh
    exact ⟨Tm.bindT a b, rfl, by simpa [Tm.bindT, direct] using sup_le ha hb⟩
  cases hf hh := by
    obtain ⟨a, rfl, ha⟩ := hf
    obtain ⟨b, rfl, hb⟩ := hh
    exact ⟨Tm.caseT a b, rfl, by simpa [Tm.caseT, Tm.pr₂, direct] using sup_le ha hb⟩
  iter hc hf := by
    obtain ⟨b, rfl, hb⟩ := hf
    exact ⟨Tm.iterT b, rfl, by simpa [Tm.iterT, Tm.pr₂, direct] using (d.loop.monotone hb).trans_eq hc⟩

theorem termModel_cost (f : S.EOp) : d.termModel.allowed (d.cost f) ((Syn.interp S).eop f) :=
  ⟨_, rfl, by simp [direct]⟩

section sound
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : IndexedElgotFreyd.{w} V} (F : Filtration K d.loop) (I : Interp S K)
  (cost : ∀ f, F.allowed (d.cost f) (I.eop f)) {q : G}
include cost

theorem directAt_sound {a : Tm S .imp Γ A} (h : d.directAt q a) : F.allowed q (I.interp a) := by
  obtain ⟨b, e, hb⟩ := h
  rw [← I.sound e]
  exact F.mono hb (d.direct_sound F I cost b)

theorem labelAt_sound {t : Lbl S Γ L M} (h : d.controlAt q t) : F.allowed q (I.interpL t) := by
  rw [← I.interp_D_lbl]
  exact d.directAt_sound F I cost ((d.controlAt_iff_D _ _).mp h)

theorem regionAt_sound {t : Reg S Γ L} (h : d.controlAt q t) : F.allowed q (I.interpL t) := by
  rw [← I.interp_D_reg]
  exact d.directAt_sound F I cost ((d.controlAt_iff_D _ _).mp h)

end sound

theorem directAt_iff_termModel (q : G) (a : Tm S .imp Γ A) :
    d.directAt q a ↔ d.termModel.allowed q ((Syn.interp S).interp a) :=
  ⟨d.directAt_sound d.termModel (Syn.interp S) d.termModel_cost,
    Silmaril.Proofs.SSA.GradedIteration.reflect_bound d q a⟩

theorem labelAt_iff_termModel (q : G) (t : Lbl S Γ L M) :
    d.controlAt q t ↔ d.termModel.allowed q ((Syn.interp S).interpL t) := by
  rw [d.controlAt_iff_D, d.directAt_iff_termModel, Interp.interp_D_lbl]

theorem regionAt_iff_termModel (q : G) (t : Reg S Γ L) :
    d.controlAt q t ↔ d.termModel.allowed q ((Syn.interp S).interpL t) := by
  rw [d.controlAt_iff_D, d.directAt_iff_termModel, Interp.interp_D_reg]

/-- It suffices to quantify over universe-zero models, since these include
the term model. Soundness itself has no such restriction. -/
theorem directAt_iff_models (q : G) (a : Tm S .imp Γ A) :
    d.directAt q a ↔ ∀ (m : IterModel S) (F : Filtration m.K d.loop),
      (∀ f, F.allowed (d.cost f) (m.I.eop f)) → F.allowed q (m.I.interp a) :=
  ⟨fun h m F cost => d.directAt_sound F m.I cost h,
    fun h => (d.directAt_iff_termModel q a).mpr (h (Syn.model S) d.termModel d.termModel_cost)⟩

theorem labelAt_iff_models (q : G) (t : Lbl S Γ L M) :
    d.controlAt q t ↔ ∀ (m : IterModel S) (F : Filtration m.K d.loop),
      (∀ f, F.allowed (d.cost f) (m.I.eop f)) → F.allowed q (m.I.interpL t) :=
  ⟨fun h m F cost => d.labelAt_sound F m.I cost h,
    fun h => (d.labelAt_iff_termModel q t).mpr (h (Syn.model S) d.termModel d.termModel_cost)⟩

theorem regionAt_iff_models (q : G) (t : Reg S Γ L) :
    d.controlAt q t ↔ ∀ (m : IterModel S) (F : Filtration m.K d.loop),
      (∀ f, F.allowed (d.cost f) (m.I.eop f)) → F.allowed q (m.I.interpL t) :=
  ⟨fun h m F cost => d.regionAt_sound F m.I cost h,
    fun h => (d.regionAt_iff_termModel q t).mpr (h (Syn.model S) d.termModel d.termModel_cost)⟩

end SSA.GradedIteration.Grades
