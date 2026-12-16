module

public import Silmaril.SSA.RADKL.Boundary.Defs
import Silmaril.Proofs.SSA.RADKL.Order
import Silmaril.Proofs.SSA.RADKL.Transport
import Mathlib.Tactic.NormNum

/-! Checked separations between exact observations, forwarded views,
and interference with the location of a read. -/

@[expose] public section

namespace SSA.RADKL.Proofs

open Nom Boundary

variable {n : ℕ} {V X : Type} [Nominal ℕ V] [Nominal ℕ X] [Finite V]
  {μ : Mem n V} {a : View n} {c : Tick n} {h : RA.WStore ℕ V}

theorem discard_iff (rep : Represents c μ a h) (i : Fin n) (x : X) :
    (raW ℕ V).RefAt (lower (.ask i fun _ => .ret x)) (lower (Code.ret (n := n) x)) h ↔
      ∀ m ∈ μ, m.loc = i → m.time ≤ a i := by
  rw [refAt_iff rep]
  constructor
  · intro sim m hm key
    by_contra! lt
    have e := sim _ _ (.ask m hm key lt.le .ret)
    have eq : a ⊔ m.view = a := by
      generalize a ⊔ m.view = b at e ⊢
      cases e; rfl
    have le := (sup_eq_left.mp eq) i
    exact (not_le_of_gt lt) (by simpa [Msg.time, key] using le)
  · intro last b r ev
    cases ev with
    | ask m hit key can next =>
      obtain ⟨d, hd, dk, dt, low⟩ := rep.down i
      have eq := unique rep.valid hit hd (key.trans dk.symm)
        ((le_antisymm (last m hit key) can).trans dt.symm)
      rw [eq, sup_eq_left.mpr low] at next
      exact next

-- Single-location memories have no edges once endpoints are unique.
theorem one {μ : Mem 1 Bool} (inh : μ.Nonempty)
    (seg : ∀ m ∈ μ, m.start < m.time)
    (apart : ∀ d ∈ μ, ∀ e ∈ μ, d ≠ e → d.time ≤ e.start ∨ e.time ≤ d.start) : ValidMem μ := by
  refine ⟨inh, seg, fun d hd e he _ => apart d hd e he, ?_, ?_⟩
  · intro m hit i
    have eq : m.loc = i := Subsingleton.elim _ _
    exact ⟨m, hit, eq, congrArg m.view eq, le_rfl⟩
  · have no {d e} (edge : Edge μ d e) : False := by
      obtain ⟨hd, he, ne, eq⟩ := edge
      have same : d.time = e.time := by simpa [Msg.time, Subsingleton.elim e.loc d.loc] using eq
      rcases apart d hd e he ne with le | le
      · exact (not_le_of_gt (seg e he)) (same ▸ le)
      · exact (not_le_of_gt (seg d hd)) (same.symm ▸ le)
    intro m path
    cases path with
    | single e => exact (no e).elim
    | tail _ e => exact (no e).elim

theorem valid_initial : ValidMem initial := by
  refine one ⟨old, by simp [initial]⟩ ?_ ?_
  · simp [initial, old, Msg.time]
  · simp [initial]

theorem valid_pair (g : ℚ) (lo : 0 ≤ g) (hi : g < 2) : ValidMem (pair g) := by
  classical
  refine one ⟨old, by simp [pair]⟩ ?_ ?_
  · simp [pair, old, recent, Msg.time, hi]
  · simp [pair, old, recent, Msg.time, lo]

theorem separation :
    Included discard skip ∧ Included skip discard ∧
    ∃ h ∈ compatible 1 Bool, ¬ (raW ℕ Bool).RefAt (lower discard) (lower skip) h ∧
      ¬ (raW ℕ Bool).RefAlong (lower discard) (lower skip) h := by
  have hm := valid_pair 0 le_rfl (by norm_num)
  obtain ⟨h, rep⟩ := represents_exists hm (hm.causal old (by simp [pair])) (ranks_rank _)
  have bad : ¬ (raW ℕ Bool).RefAt (lower discard) (lower skip) h := by
    intro good
    have le := (discard_iff rep 0 false).mp good (recent 0) (by simp [pair]) rfl
    norm_num [old, recent, Msg.time] at le
  exact ⟨(unused 0 skip).1, (unused 0 skip).2, h, ⟨_, _, _, rep⟩, bad,
    fun good => bad (along_refAt rep good)⟩

theorem strict :
    Included discard skip ∧ ¬ (raW ℕ Bool).Refines (lower discard) (lower skip) (compatible 1 Bool) := by
  obtain ⟨inc, _, h, ok, bad, _⟩ := separation
  exact ⟨inc, fun ref => bad (ref h ok _ _ (SepAlg.join_emp h))⟩

theorem interruption :
    (∃ h, Represents (rank initial) initial old.view h ∧
      (raW ℕ Bool).Refines (lower inspect) (lower skip) {h}) ∧
    denote inspect old.view [initial, pair 0] (recent 0).view true ∧
    ¬ denote skip old.view [initial, pair 0] (recent 0).view true := by
  have ha := valid_initial.causal old (by simp [initial])
  obtain ⟨h, rep⟩ := represents_exists valid_initial ha (ranks_rank _)
  constructor
  · refine ⟨h, rep, ?_⟩
    rintro _ rfl _ _ j
    apply (refAt_iff (rep.frame j)).mpr
    intro b r ev
    cases ev with
    | ask m hit key can next =>
      have : m = old := Finset.mem_singleton.mp hit
      subst m
      rw [sup_idem] at next
      exact next
  have hm := valid_pair 0 le_rfl (by norm_num)
  have ha' := hm.causal old (by simp [pair])
  have hd := hm.causal (recent 0) (by simp [pair])
  have le : old.view ≤ (recent 0).view := fun _ => by norm_num [old, recent]
  have ok : Valid old.view [initial, pair 0] (recent 0).view :=
    ⟨by simp [valid_initial, hm], by simp [initial, pair], by simp [ha, ha'],
      ⟨_, by simp, hd⟩, le⟩
  constructor
  · apply (trace_iff (xs := [initial]) (μ := pair 0)).mpr
    exact ⟨ok, _, .ask (recent 0) (by simp [pair]) rfl (le 0) .ret, sup_le le le_rfl⟩
  · intro tr
    obtain ⟨_, b, ev, _⟩ := (trace_iff (xs := [initial]) (μ := pair 0)).mp tr
    cases ev

end SSA.RADKL.Proofs
