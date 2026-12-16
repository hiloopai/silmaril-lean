module

public import Silmaril.SSA.GradedIteration.Structure
public import Silmaril.SSA.Krishnaswami.Complete.Complete.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Record.Thms

/-!
# Bounds up to Krishnaswami's equations

The structural cost of a dead branch need not survive simplification.
Ask instead whether an equal program has the required structural bound.
-/

@[expose] public section

namespace SSA.GradedIteration.Grades

universe g
variable {S : Sig} {G : Type g} [SemilatticeSup G] [OrderBot G] (d : Grades S G)
  {Γ : Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}

def directAt (q : G) (a : Tm S .imp Γ A) : Prop :=
  ∃ b, Eqv b a ∧ d.direct b ≤ q

def controlAt (q : G) (t : LTm S Γ L P) : Prop :=
  ∃ s, LEqv s t ∧ d.control s ≤ q

theorem directAt_congr {a b : Tm S .imp Γ A} (q : G) (h : Eqv a b) :
    d.directAt q a ↔ d.directAt q b :=
  ⟨fun ⟨s, e, hs⟩ => ⟨s, e.trans h, hs⟩, fun ⟨s, e, hs⟩ => ⟨s, e.trans h.symm, hs⟩⟩

theorem controlAt_congr {t u : LTm S Γ L P} (q : G) (h : LEqv t u) :
    d.controlAt q t ↔ d.controlAt q u :=
  ⟨fun ⟨s, e, hs⟩ => ⟨s, e.trans h, hs⟩, fun ⟨s, e, hs⟩ => ⟨s, e.trans h.symm, hs⟩⟩

/-- The grade on a quotient hom in the native term model. -/
def generated (q : G) {X Y : Syn S} (f : (Syn.K S).Hom X Y) : Prop :=
  ∃ a, Syn.kmk a = f ∧ d.direct a ≤ q

@[simp] theorem direct_app {B : S.Ty} (e : Tm S .pure [A] B) (a : Tm S .imp Γ A) :
    d.direct (e.app a) = d.direct a := by
  simp only [Tm.app, direct, direct_up, sup_bot_eq]

@[simp] theorem direct_inst {B : S.Ty} (a : Tm S .imp [A] B) (v : Tm S .pure Γ A) :
    d.direct (a.inst v) = d.direct a := d.direct_subst a _

theorem boolean_directAt (a : Tm S .imp Γ A) :
    (boolean S).directAt false a ↔ ∃ v : Tm S .pure Γ A, Eqv v.up a :=
  ⟨fun ⟨b, e, hb⟩ => let ⟨v, hv⟩ := (boolean_direct b).mp (bot_unique hb)
    ⟨v, hv.symm ▸ e⟩,
    fun ⟨v, e⟩ => ⟨_, e, ((boolean S).direct_up v).le⟩⟩

theorem boolean_controlAt (t : LTm S Γ L P) :
    (boolean S).controlAt false t ↔ ∃ s, LEqv s t ∧ LTm.Pure s := by
  change (∃ s, LEqv s t ∧ (boolean S).control s ≤ ⊥) ↔ _
  simp only [le_bot_iff]
  simp only [show (⊥ : Bool) = false from rfl, boolean_control]

variable {q r : G} {M N : S.LTy}

theorem directAt_subst {a : Tm S .imp Γ A} {Ξ : Ctx S} (σ : Subst Γ Ξ) :
    d.directAt q a → d.directAt q (a.subst σ) :=
  fun ⟨b, e, hb⟩ => ⟨_, e.subst σ, (d.direct_subst b σ).le.trans hb⟩

theorem controlAt_subst {t : LTm S Γ L P} {Ξ : Ctx S} (σ : Subst Γ Ξ) :
    d.controlAt q t → d.controlAt q (t.subst σ) :=
  fun ⟨s, e, hs⟩ => ⟨_, e.subst σ, (d.control_subst s σ).le.trans hs⟩

theorem controlAt_ssubst {u : LTm S Γ M P} {t : Lbl S Γ L M} :
    d.controlAt q u → d.controlAt r t → d.controlAt (q ⊔ r) (u.ssubst t) :=
  fun ⟨_, e, h⟩ ⟨_, e', h'⟩ =>
    ⟨_, e.ssubst e', d.control_ssubst _ _ (h.trans le_sup_left) (h'.trans le_sup_right)⟩

theorem directAt_iter {B : S.Ty} {a : Tm S .imp Γ A} {b : Tm S .imp (A :: Γ) (.sum B A)} :
    d.directAt q a → d.directAt r b → d.directAt (q ⊔ d.loop r) (.iter a b) :=
  fun ⟨_, e, h⟩ ⟨_, e', h'⟩ => ⟨_, .iter_congr e e', sup_le_sup h (d.loop.monotone h')⟩

theorem controlAt_fix {s : Lbl S Γ L M} {t : Lbl S Γ (.prod M N) N} :
    d.controlAt q s → d.controlAt r t → d.controlAt (d.loop r ⊔ q) (.fix s t) :=
  fun ⟨_, e, h⟩ ⟨_, e', h'⟩ => ⟨_, .fix_congr e e', sup_le_sup (d.loop.monotone h') h⟩

/-- A single block is bounded precisely when jumping to it with a fresh
argument is bounded. -/
theorem controlAt_arr (t : Lbl S Γ L (.arr A)) :
    d.controlAt q t ↔ d.controlAt q (.app t.wk (.var .z)) :=
  ⟨fun ⟨s, e, hs⟩ => ⟨_, .app_congr e.wk (.refl _), (d.control_ren s _).le.trans hs⟩,
    fun ⟨s, e, hs⟩ => ⟨.lam s, (LEqv.lam_congr e).trans (.arr_eta t), hs⟩⟩

theorem controlAt_top (t : Lbl S Γ L .top) : d.controlAt q t :=
  ⟨.top, (LEqv.top_eta t).symm, bot_le⟩

theorem controlAt_prod (t : Lbl S Γ L (.prod M N)) :
    d.controlAt q t ↔ d.controlAt q (.fst t) ∧ d.controlAt q (.snd t) :=
  ⟨fun ⟨s, e, hs⟩ => ⟨⟨.fst s, .fst_congr e, hs⟩, ⟨.snd s, .snd_congr e, hs⟩⟩,
    fun ⟨⟨s, e, hs⟩, ⟨u, e', hu⟩⟩ =>
      ⟨.pair s u, (LEqv.pair_congr e e').trans (.pair_eta t), sup_le hs hu⟩⟩

end SSA.GradedIteration.Grades
