module

public import Silmaril.Machine.ArchFragment.Category.Thms
public import Silmaril.Machine.ArchFragment.RiscV.Thms

/-!
# Equal RV64 steps with different declared operands

Both instructions discard their result at x0 and leave the whole state, including
the PC, unchanged. Each architecture has just one opcode. A structural arrow
can add operands but cannot drop x1 and x2, whatever state frame it uses.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.Examples.RV

open CategoryTheory RegisterLayout Silmaril.Machine.ArchFragment.RiscV

/-- Retain the RV64 state, schema, footprint and step of just instruction `i`. -/
abbrev one (i : InstId) : ArchOver schema Id :=
  { arch.over with
    Inst := Unit
    footprint := fun _ => arch.footprint i
    step := fun _ => arch.step i }

/-- `ADDI x0, x0, 0` uses no stored registers. -/
abbrev addiZero := one (.addi 0 0 0)

/-- `ADD x0, x1, x2` declares two source registers. -/
abbrev addZero := one (.add 0 1 2)

theorem addiZero_fp : addiZero.toArch.fp () = ∅ := by decide +kernel

theorem addZero_fp : addZero.toArch.fp () = {schema.reg 1, schema.reg 2} := by decide +kernel

private theorem step_id (i : InstId) (h : i.dest = 0#5) : arch.step i = id := by
  funext l
  simp [arch, step, writeReg, h, footprint_zero]

private theorem local_id (i : InstId) (h : i.dest = 0#5) : arch.localStep i = id := by
  rw [Arch.localStep, step_id i h]
  exact RegisterFrame.lift_id _

/-- Ignoring writes to x0 makes the entire register-only step the identity. -/
theorem sem_id_of_dest_zero (i : InstId) (h : i.dest = 0#5) : arch.sem i = id := by
  rw [Arch.sem_eq_subset, step_id i h]
  exact RegisterFrame.lift_id _

theorem zero_sem_eq : addZero.toArch.sem () = addiZero.toArch.sem () :=
  (sem_id_of_dest_zero (.add 0 1 2) rfl).trans (sem_id_of_dest_zero (.addi 0 0 0) rfl).symm

/-- Widen the identity step from the empty footprint to x1 and x2. -/
def widenZero : addiZero ⟶ addZero where
  reindex _ := ()
  frame := RegisterFrame.id _
  regs_eq := rfl
  fp_le _ := by rw [addiZero_fp]; exact Finset.empty_subset _
  local_eq _ := by
    change arch.localStep (.add 0 1 2) =
      (Footprint.widen schema.V _).liftM (arch.localStep (.addi 0 0 0))
    rw [local_id (.add 0 1 2) rfl, local_id (.addi 0 0 0) rfl]
    exact (RegisterFrame.lift_id _).symm

/-- No reindexing or state frame can give a structural arrow in the other direction. -/
theorem no_reverse : IsEmpty (addZero ⟶ addiZero) := ⟨fun f => by
  have h : addZero.toArch.fp () ≤ addiZero.toArch.fp () := f.fp_le ()
  simp [addZero_fp, addiZero_fp] at h⟩

/-- On whole states, the forward arrow has an inverse with the identity frame. -/
def zeroIso : ArchOver.toFrag.obj addiZero ≅ ArchOver.toFrag.obj addZero where
  hom := ArchOver.toFrag.map widenZero
  inv := ⟨fun _ => (), RegisterFrame.id _, fun _ => zero_sem_eq.symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

example : (SemanticArch.toFrag (M := Id)).Faithful := inferInstance
example : (SemanticArch.toFrag (M := Id)).Full := inferInstance

example : (show SemanticArch Id from addiZero.toArch) ≅
    (show SemanticArch Id from addZero.toArch) :=
  InducedCategory.isoMk zeroIso

/-- The faithful structural projection misses the inverse of `zeroIso`. -/
theorem toFrag_not_full : ¬ (ArchOver.toFrag (S := schema) (M := Id)).Full := by
  intro h
  obtain ⟨f, _⟩ := h.map_surjective zeroIso.inv
  exact no_reverse.false f

example : 𝟙 addiZero ≫ widenZero ≫ 𝟙 addZero = widenZero := by simp

example : LayoutFrag.toFrag.map (ArchOver.toLayoutFrag.map widenZero) ≫ addZero.toArch.schemaHom =
    addiZero.toArch.schemaHom ≫ zeroIso.hom :=
  ArchOver.schemaHom_naturality widenZero

end Silmaril.Machine.ArchFragment.Examples.RV

/-! ## Axioms of the category, projections and RV64 separation -/

/-- info: 'Silmaril.Machine.ArchFragment.ArchOver.instCategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.ArchOver.instCategory

/-- info: 'Silmaril.Machine.ArchFragment.ArchOver.schemaHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.ArchOver.schemaHom

/-- info: 'Silmaril.Machine.ArchFragment.ArchOver.toFrag_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.ArchOver.toFrag_faithful

/-- info: 'Silmaril.Machine.ArchFragment.Examples.RV.toFrag_not_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.Examples.RV.toFrag_not_full
