module

public import Silmaril.SSA.CASChoice.Runs.Defs
import Silmaril.Proofs.SSA.CASChoice.Toss

public section
namespace SSA.CASChoice.Proofs

open Nom RAV CASWinners
open scoped ProdAlg
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {m n : Mem A} {V U : RA.View A} {B : Finset A} {x : X}
    {t : Flip.Program A X} {out : Val A → X} {f : Bit → X} {σ : Pool A X}

private theorem exits (hs : HasSupp t) :
    RPoolExitsV (machine A) (St.init (embed t), Views.init V) m B x U n ↔
      RPoolExitsV (Atomic.mach A) (St.init t, Views.init V) m B x U n :=
  (related hs).exitsV_iff ghostIncl_inj Atomic.machW_restrict_ghostIncl

private theorem total (hs : HasSupp t) :
    Total (St.init (embed t)) V m ↔
      let c := (St.init t, Views.init V)
      ¬ RPoolFaults (Atomic.mach A) c m ∧ ¬ RPoolDeadlocks9BA (Atomic.mach A) c m ∧
        ¬ RPoolDiverges (Atomic.mach A) c m := by
  have h := related hs
  unfold Total
  dsimp only
  rw [h.faults_iff ghostIncl_inj Atomic.machW_restrict_ghostIncl,
      h.deadlocks_iff ghostIncl_inj Atomic.machW_restrict_ghostIncl,
      h.diverges_iff ghostIncl_inj Atomic.machW_restrict_ghostIncl]

private theorem hidden (fixed : ∀ π : FinPerm A, π • x = x)
    (fresh : Disjoint B (supp (𝔸 := A) m)) : Res.mk B (x, m) = Res.mk ∅ (x, m) := by
  have sx : supp (𝔸 := A) x = ∅ := Finset.subset_empty.1 (supp_subset fun π _ => fixed π)
  rw [← Res.mk_inter_supp B, supp_prod, sx, Finset.empty_union, Finset.disjoint_iff_inter_eq_empty.1 fresh]

private theorem outcomes (fixed : ∀ (π : FinPerm A) b, π • f b = f b)
    (safe : Total σ V m)
    (sound : ∀ B x U n, RPoolExitsV (machine A) (σ, Views.init V) m B x U n →
      n = m ∧ Disjoint B (supp (𝔸 := A) m) ∧ ∃ b, x = f b)
    (complete : ∀ b, ∃ B U n, RPoolExitsV (machine A) (σ, Views.init V) m B (f b) U n) :
    outR (machine A) (σ, Views.init V) m = choices f m := by
  unfold outR choices
  rw [ite_eq_right safe.1]
  apply congrArg some
  ext o
  constructor
  · rintro (⟨B, x, n, run, rfl⟩ | ⟨bad, _⟩)
    · obtain ⟨_, run⟩ := run.exitsV
      obtain ⟨rfl, fresh, b, rfl⟩ := sound _ _ _ _ run
      exact ⟨b, congrArg some (hidden (fun π => fixed π b) fresh)⟩
    · exact (safe.2.2 bad).elim
  · rintro ⟨b, rfl⟩
    obtain ⟨B, U, n, run⟩ := complete b
    obtain ⟨rfl, fresh, _⟩ := sound _ _ _ _ run
    exact .inl ⟨_, _, _, run.exits, congrArg some (hidden (fun π => fixed π b) fresh).symm⟩

private theorem contend_outR
    (eqv : ∀ (π : FinPerm A) w, π • out w = out (π • w))
    (left : out (.num 1) = f (.inl .unit)) (right : out (.num 2) = f (.inr .unit)) :
    outR (machine A) (St.init (embed (Flip.program out)), Views.init V) m = choices f m := by
  have hs := Flip.supported eqv
  apply outcomes _ ((total hs).2 (Flip.total hs m V))
  · intro B x U n run
    have run' := (exits hs).1 run
    obtain ⟨eq, fresh, _⟩ := Flip.clean hs run'
    refine ⟨eq, fresh, ?_⟩
    rcases (Flip.exits_iff hs).1 ⟨_, _, _, run'⟩ with h | h
    · exact ⟨_, h.trans left⟩
    · exact ⟨_, h.trans right⟩
  · intro b
    have h : f b = out (.num 1) ∨ f b = out (.num 2) := by
      cases b <;> first | exact .inl left.symm | exact .inr right.symm
    obtain ⟨_, _, _, run⟩ := (Flip.exits_iff (m := m) (V := V) hs).2 h
    exact ⟨_, _, _, (exits hs).2 run⟩
  · rintro π (_ | _)
    · rw [← left, eqv]; rfl
    · rw [← right, eqv]; rfl

private theorem toss_outR (fixed : ∀ (π : FinPerm A) b, π • f b = f b) :
    outR (machine A) (St.init (embed (toss f)), Views.init V) m = choices f m := by
  have hs := toss_supported fixed
  refine outcomes fixed ((total hs).2 (toss_total hs m V)) ?_ ?_
  · intro B x U n run
    obtain ⟨rfl, _, eq, hx⟩ := (toss_exits hs).1 ((exits hs).1 run)
    exact ⟨eq, Finset.disjoint_empty_left _, hx⟩
  · intro b
    exact ⟨∅, V, m, (exits hs).2 ((toss_exits hs).2 ⟨rfl, rfl, rfl, b, rfl⟩)⟩

private theorem equiv (π : FinPerm A) (w : Val A) : π • isOne w = isOne (π • w) :=
  ((tested A).equiv none π w).symm

omit [DecidableEq A] [Infinite A] in
private theorem fixedBit (π : FinPerm A) (b : Bit) : π • id b = id b := by cases b <;> rfl

private theorem cas_initial : casPool A = St.init (embed (Flip.program (A := A) isOne)) :=
  congrArg St.init (flipCas_den (A := A))

private theorem flip_initial : flipPool A = St.init (embed (toss (A := A) id)) :=
  congrArg St.init (primitive_den (tested A))

theorem cas_outR (V : RA.View A) (m : Mem A) :
    outR (machine A) (casPool A, Views.init V) m = choices id m := by
  rw [cas_initial]
  exact contend_outR equiv rfl rfl

theorem flip_outR (V : RA.View A) (m : Mem A) :
    outR (machine A) (flipPool A, Views.init V) m = choices id m := by
  rw [flip_initial]
  exact toss_outR fixedBit

theorem number_outR (V : RA.View A) (m : Mem A) :
    outR (machine A) (numberPool A, Views.init V) m = choices toNum m := by
  unfold numberPool
  rw [number_den]
  exact contend_outR (fun _ _ => rfl) rfl rfl

theorem pick_outR (V : RA.View A) (m : Mem A) :
    outR (machine A) (pickPool A, Views.init V) m = choices toNum m := by
  unfold pickPool
  rw [pick_den]
  exact toss_outR fun _ b => by cases b <;> rfl

theorem both_total (V : RA.View A) (m : Mem A) :
    Total (casPool A) V m ∧ Total (flipPool A) V m := by
  rw [cas_initial, flip_initial]
  exact ⟨(total (Flip.supported equiv)).2 (Flip.total (Flip.supported equiv) m V),
    (total (toss_supported fixedBit)).2 (toss_total (toss_supported fixedBit) m V)⟩

theorem numeric_total (V : RA.View A) (m : Mem A) :
    Total (numberPool A) V m ∧ Total (pickPool A) V m := by
  unfold numberPool pickPool
  rw [number_den, pick_den]
  have h := Flip.supported (A := A) (out := id) (fun _ _ => rfl)
  have g := toss_supported (A := A) (f := toNum (A := A)) (fun _ b => by cases b <;> rfl)
  exact ⟨(total h).2 (Flip.total h m V), (total g).2 (toss_total g m V)⟩

variable {b : Bit}

theorem cas_run :
    RPoolExitsV (machine A) (casPool A, Views.init V) m B b U n ↔
      RPoolExitsV (Atomic.mach A) (St.init (Flip.program isOne), Views.init V) m B b U n := by
  rw [cas_initial]
  exact exits (Flip.supported equiv)

theorem flip_run :
    RPoolExitsV (machine A) (flipPool A, Views.init V) m B b U n ↔ B = ∅ ∧ U = V ∧ n = m := by
  rw [flip_initial, exits (toss_supported fixedBit), toss_exits (toss_supported fixedBit)]
  simp

theorem cas_possible (V : RA.View A) (m : Mem A) (b : Bit) :
    ∃ B U, RPoolExitsV (machine A) (casPool A, Views.init V) m B b U m := by
  have h : b = isOne (.num 1 : Val A) ∨ b = isOne (.num 2 : Val A) := by
    cases b <;> first | exact .inl rfl | exact .inr rfl
  obtain ⟨B, U, _, run⟩ := (Flip.exits_iff (V := V) (m := m) (Flip.supported equiv)).2 h
  rw [(Flip.clean (Flip.supported equiv) run).1] at run
  exact ⟨B, U, cas_run.2 run⟩

end SSA.CASChoice.Proofs
