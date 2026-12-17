module

import Silmaril.SSA.RoundDisclosure.Chain.Thms
import Silmaril.SSA.RoundNames.CachedName.Thms

/-! A positive test on the standard machine. The exempt stopped output
forces a receipt even though the initial lock contains the same name. -/

open SSA SSA.Pool SSA.Nom SSA.Pool.RoundNames SSA.Pool.RoundNames.Receipt
open SSA.Pool.RoundNames.Receipt.Cache
open SSA.Pool.RoundDisclosure (Takes receipt_or_edit)
open scoped Pointwise ProdAlg

private abbrev v : Val Nat := .name 4
private abbrev obs := collect.test reserve
private noncomputable abbrev here := collect.atPos reserve 0

private theorem exempt_output :
    ∃ ts D, Logged machine Std.Fml.sem obs [] ts (reserve, initial v lookup, here) (D, stopped v, here) ∧
      ∃ t ∈ ts, t.took Std.Fml.sem 4 ∧ ∃ c p, t.dst.pool.val t.actor = some (c, p) ∧ 4 ∈ supp p := by
  have init := supported (v := v) (by decide)
  obtain ⟨_, get⟩ := log (prelude (v := v) (by decide) init.env init.state rfl)
  obtain ⟨_, _, send, fit⟩ := publication v
  have h := get.trans send
  have pers := Designated.Ref.Model.mt_persAct (I := Designated.SC.Std.model Nat) Std.localActD16 Heap.w1
  rcases receipt_or_edit (f := id) pers Designated.SC.Std.mt_noInvent (LeR.refl target_valid)
      (Finset.Subset.refl _) (by decide) init (fits _ _) (fun _ => subset_rfl) (apart _) h edit cleared
      (supported (v := .name 5) (by decide)) ⟨rfl, rfl⟩ (by simp) with got | only
  · obtain ⟨t, ht, act⟩ := got
    exact ⟨_, _, h, t, ht, act, (Turn.received act).2.2⟩
  · rcases exposed v with ⟨a, _, _, _, _, key, _⟩ | ⟨a, Q, p, slot, exempt, key, hit⟩
    · simp [frame, hdl] at key
    · obtain ⟨_, act⟩ := can_join fit slot key
      exact (exempt (only _ _ (Takes.last .thread act) hit).1).elim
