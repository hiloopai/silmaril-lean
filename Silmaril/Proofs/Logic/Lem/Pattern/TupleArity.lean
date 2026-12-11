module

public import Silmaril.Logic.Lem.Pattern.TupleArity.Defs

namespace Silmaril.Logic.Lem.Pattern.TupleArity.Proofs

public theorem consistent_iff (gs : Groups) : consistent gs = true ↔ Consistent gs := by
  rw [consistent, List.all_eq_true]
  constructor
  · intro h pos m n hm hn
    have a := beq_iff_eq.mp (h (pos, m) hm)
    have b := beq_iff_eq.mp (h (pos, n) hn)
    exact Option.some.inj (a.symm.trans b)
  · rintro h ⟨pos, m⟩ hm
    have found : (gs.lookup pos).isSome := List.lookup_isSome_iff.mpr ⟨(pos, m), hm, by simp⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨pre, post, he, _⟩ := List.lookup_eq_some_iff.mp hn
    have mem : (pos, n) ∈ gs := by rw [he]; simp
    exact beq_iff_eq.mpr (hn.trans (congrArg some (h pos n m mem hm)))

public theorem component_iff {s ps i pos n} :
    (Part.component i :: pos, n) ∈ ofPattern ⟨s, .tuple ps⟩ ↔
      ∃ p, ps[i]? = some p ∧ (pos, n) ∈ ofPattern p := by
  simp [ofPattern, indexed, under, List.mem_zipIdx_iff_getElem?, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, ⟨p, hp, eq⟩, hg⟩ => ⟨p, hp, eq.symm ▸ hg⟩, fun ⟨p, hp, hg⟩ => ⟨_, ⟨p, hp, rfl⟩, hg⟩⟩

end Silmaril.Logic.Lem.Pattern.TupleArity.Proofs
