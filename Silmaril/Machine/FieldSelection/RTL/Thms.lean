module

public import Silmaril.Machine.FieldSelection.RTL.Defs
public import Silmaril.Machine.FieldSelection.Thms
import Silmaril.Proofs.Machine.FieldSelection.RTL.Lower

public section
namespace Silmaril.Machine.FieldSelection.RTL

/-- First write the coalesced pseudo, then the result. Other SI registers
are framed by 'install_frame'. The two destinations may alias. -/
theorem Recipe.run_expand (r : Recipe) (i : Input) (n : Nat) :
    r.expand.run i n = (r.getter.run i n).map (install i.si r.merged r.result) :=
  Proofs.Machine.FieldSelection.RTL.run_expand r i n

theorem Recipe.observe_expand (r : Recipe) (i : Input) (n : Nat) :
    r.expand.observe i n = r.getter.run i n :=
  Proofs.Machine.FieldSelection.RTL.observe_expand r i n

theorem Recipe.recover_expand (r : Recipe) : r.expand.recover? = some r := by
  change recognize Recipe.expand (some r) r.expand = some r
  simp [recognize]

theorem Plan.expand_recovered {t : Plan} {r : Recipe} (h : t.recover? = some r) :
    r.expand = t :=
  recognize_sound Recipe.expand _ h

/-- The actual ordered SETs in a recognized plan refine the SSA getter. -/
theorem Plan.observe_recovered {t : Plan} {r : Recipe} (h : t.recover? = some r)
    (i : Input) (n : Nat) : t.observe i n = r.getter.run i n := by
  rw [← Plan.expand_recovered h, Recipe.observe_expand]

end Silmaril.Machine.FieldSelection.RTL
