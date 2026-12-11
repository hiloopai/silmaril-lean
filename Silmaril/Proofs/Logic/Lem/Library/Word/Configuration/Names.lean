module

public import Silmaril.Logic.Lem.Library.Word.Configuration.Defs
import all Init.Data.Repr

public section
namespace Silmaril.Logic.Lem.Library.Word.Configuration.Proofs

theorem release : dimindex.Valid widths := by
  refine ⟨by decide +kernel, ?_, fun _ h => ⟨h, rfl⟩⟩
  decide +kernel

theorem lookup (c : Configuration) (name : String) (n : Nat) :
    c.profile.lookup name = some n ↔ name = "ty" ++ toString n ∧ n ∈ c.sizes := by
  rw [Profile.lookup_iff]
  simp only [profile, List.contains_iff_mem]
  exact and_congr_right fun _ => ⟨And.right, fun seen => ⟨(c.valid.2.2 n seen).1, seen⟩⟩

theorem unique_heads (c : Configuration) : c.heads.Nodup := by
  unfold heads
  apply List.Nodup.map_on _ c.valid.2.1
  intro x hx y hy e
  have xok := (lookup c _ x).mpr ⟨rfl, hx⟩
  have yok := (lookup c _ y).mpr ⟨rfl, hy⟩
  have same := congrArg Core.TypeCtor.name e
  change "ty" ++ toString x = "ty" ++ toString y at same
  rw [same, yok] at xok
  exact Option.some.inj xok.symm

end Silmaril.Logic.Lem.Library.Word.Configuration.Proofs
