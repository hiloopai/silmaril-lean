module

import Silmaril.SSA.KrishnaswamiSysSeq.Thms
import Silmaril.SSA.KrishnaswamiRenameRun.Run.SysRename.Thms

/-! Two uses of Neel Krishnaswami's system renaming laws with a marked sequence. -/

open SSA Nom

namespace SysSeqClient

variable {𝔸 St : Type*} {S : Sys St} {s : St}
  {act : FinPerm 𝔸 → St → St} {nm : St → Finset 𝔸} {K : St → Prop}

/-- For a fixed permutation, lift a specified run position by position. -/
theorem permute (h : S.Renames act nm K) (hk : K s) (π : FinPerm 𝔸)
    (fixes : ∀ a ∈ nm s, π a = a) (r : S.MarkedSeq s) :
    ∃ q : S.MarkedSeq s, (∀ i, q.state i = act π (r.state i)) ∧
      ∀ i, r.marked i → q.marked i :=
  (h.sim π s hk fixes).lift_markedSeq (h.fixes π s hk fixes).symm r

/-- With a prescribed infinite name supply, (D4) yields a sequence of
admissible states. The sequence is existential and the permutation may
depend on the position. Include position zero explicitly. -/
theorem renamed (h : S.Renames act nm K) (hk : K s) {F : Set 𝔸} (hf : F.Infinite)
    (hi : S.Inf s) :
    ∃ r : S.MarkedSeq s, ∀ i, S.Renamed act nm s F S.Inf (r.state i) := by
  let P := S.Renamed act nm s F S.Inf
  obtain ⟨r⟩ : Nonempty ((S.into P).MarkedSeq s) :=
    Sys.inf_iff_markedSeq.mp (Sys.Inf.rename h hk hf hi)
  let q : S.MarkedSeq s := {
    state := r.state
    start := r.start
    tr := fun i => (r.tr i).elim (fun ht => Or.inl ht.1) (fun ⟨b, hm⟩ => Or.inr ⟨b, hm.1⟩)
    cofinal := fun i => by
      obtain ⟨j, hij, hm⟩ := r.cofinal i
      exact ⟨j, hij, hm.1⟩
  }
  refine ⟨q, fun i => ?_⟩
  change P (r.state i)
  cases i with
  | zero =>
    rw [r.start]
    have fixes : ∀ a ∈ nm s, (1 : FinPerm 𝔸) a = a := fun _ _ => rfl
    exact ⟨Set.subset_union_left, 1, s, fixes, Sys.Reach.refl s, hi, (h.fixes 1 s hk fixes).symm⟩
  | succ i => exact (r.tr i).elim (fun ht => ht.2) (fun ⟨_, hm⟩ => hm.2)

end SysSeqClient
