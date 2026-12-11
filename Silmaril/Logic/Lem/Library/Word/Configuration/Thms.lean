module

public import Silmaril.Logic.Lem.Library.Word.Configuration.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Configuration.Names

/-! # Exactness of the checked width selection -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word

theorem Profile.select_iff (P : Profile) (ns : List Nat) : (P.select ns).isOk ↔ P.Valid ns := by
  unfold Profile.select
  split <;> simp_all <;> rfl

theorem Profile.select_eq {P : Profile} {ns} {c : Configuration} (h : P.select ns = .ok c) :
    c.base = P ∧ c.sizes = ns := by
  unfold select at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

namespace Configuration

theorem valid_release : dimindex.Valid widths := Proofs.release

/-- All release widths in one model. No evaluation of finite cardinality
is required to validate the list. -/
noncomputable def release : Configuration := ⟨dimindex, widths, valid_release⟩

theorem lookup_iff (c : Configuration) (name : String) (n : Nat) :
    c.profile.lookup name = some n ↔ name = "ty" ++ toString n ∧ n ∈ c.sizes :=
  Proofs.lookup c name n

theorem heads_nodup (c : Configuration) : c.heads.Nodup := Proofs.unique_heads c

theorem head_mem {c : Configuration} {name n} (h : c.profile.lookup name = some n) :
    Scalar.head ["Machine_word"] name ∈ c.heads := by
  obtain ⟨rfl, seen⟩ := (c.lookup_iff name n).mp h
  exact List.mem_map.mpr ⟨n, seen, rfl⟩

end Configuration
end Silmaril.Logic.Lem.Library.Word
