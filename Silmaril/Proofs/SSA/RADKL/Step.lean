module

public import Silmaril.Proofs.SSA.RADKL.Encoding
import Silmaril.Proofs.SSA.RADKL.Transport

/-! Exact read simulation in both directions, including the nominal support
obligation for a branching node of the pinned machine. -/

@[expose] public section

namespace SSA.RADKL.Proofs

open Nom Machine
open scoped Pointwise

variable {n : ℕ} {V X : Type} [Nominal ℕ V] [Nominal ℕ X]
  {μ : Mem n V} {a b : View n} {c : Tick n} {h l : RA.WStore ℕ V}
  {i : Fin n} {k : V → Code n V X} {p : Code n V X}

theorem supported [Finite V] (p : Code n V X) : Tree.FinSupp ℕ (lower p) := by
  classical
  let := Fintype.ofFinite V
  induction p with
  | ret x => exact Tree.finSupp_ret x
  | ask i k ih =>
    let act : (raSig ℕ V).Act := ⟨.read, (n, i.val)⟩
    choose s hs using ih
    let all := Finset.univ.biUnion fun v : V => supp (𝔸 := ℕ) v ∪ s v
    refine ⟨supp act ∪ all, fun π fix => ?_⟩
    have ha := supp_supports act π fun x hx => fix x (Finset.mem_union_left _ hx)
    change π • Tree.node act _ = _
    rw [Tree.smul_node_fixed π ha]
    apply congrArg (Tree.node act)
    funext v
    have small (x) (hx : x ∈ supp (𝔸 := ℕ) (v : V) ∪ s v) : π x = x :=
      fix x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩))
    have hv := supp_supports (v : V) π fun x hx => small x (Finset.mem_union_left _ hx)
    have inv : π⁻¹ • (v : V) = v := by rw [inv_smul_eq_iff]; exact hv.symm
    change π • lower (k (π⁻¹ • (v : V))) = lower (k v)
    rw [inv]
    exact hs v π fun x hx => small x (Finset.mem_union_right _ hx)

private theorem same {x : ℕ} {H : RA.Hist ℕ V} (e : h.val.val x = some (.hist H)) :
    h.val.put x (some (.hist H)) = h.val := by
  apply RA.Store.ext_val
  funext j
  by_cases eq : j = x
  · subst j; rw [RA.Store.put_val_self, e]
  · exact RA.Store.put_val_ne _ _ eq

theorem changed (rep : Represents c μ a h) (down : Down μ b)
    (eq : l.val = h.val.put n (some (.view (encodeView c b)))) :
    Represents c μ b l ∧ Unchanged n h l := by
  have keep : Unchanged n h l := fun j ne => by rw [eq, RA.Store.put_val_ne _ _ ne]
  refine ⟨⟨rep.valid, down, rep.ranks, by rw [eq, RA.Store.put_val_self], fun i => ?_⟩, keep⟩
  rw [keep _ (ne_of_lt i.isLt)]
  exact rep.cells i

theorem invert {B d} (rep : Represents c μ a h)
    (st : (raW ℕ V).Step (lower (.ask i k)) h B d l) :
    B = ∅ ∧ ∃ m ∈ μ, m.loc = i ∧ a i ≤ m.time ∧ d = lower (k m.val) ∧
      Represents c μ (a ⊔ m.view) l ∧ Unchanged n h l := by
  obtain ⟨_, v, step, mem, sub, _, _, eq⟩ := (Step.of_sub st).node_inv
  obtain ⟨rfl, _, _, _, _, _, rd, key, ⟨U, H, t, M, rfl, rfl, le, msg, rfl, rfl⟩, out⟩ :=
    RA.relStep_mem step mem sub
  obtain ⟨K, hist, data⟩ := rep.cells i
  cases rd.symm.trans rep.reader
  cases key.symm.trans hist
  obtain ⟨m, hit, loc, time, val, mv⟩ := (data _ _ _).mp msg
  have down := rep.valid.causal m hit
  have time' : m.time = m.view i := by rw [Msg.time, loc]
  have can := (cmp rep.ranks rep.down down i).mp (by rwa [← time', time, ← at_key (a := a) (c := c) i])
  rw [same key, ← mv, ← encode_sup rep.ranks rep.down down] at out
  refine ⟨rfl, m, hit, loc, can.trans_eq time'.symm, ?_, changed rep (down_sup rep.down down) out⟩
  rwa [val]

theorem advance [Finite V] (rep : Represents c μ a h) (m : Msg n V) (hit : m ∈ μ)
    (loc : m.loc = i) (can : a i ≤ m.time) :
    ∃ l, (raW ℕ V).Step (lower (.ask i k)) h ∅ (lower (k m.val)) l ∧
      Represents c μ (a ⊔ m.view) l ∧ Unchanged n h l := by
  obtain ⟨H, key, data⟩ := rep.cells i
  have down := rep.valid.causal m hit
  have time : m.time = m.view i := by rw [Msg.time, loc]
  let w := h.val.put n (some (.view (encodeView c (a ⊔ m.view))))
  have o : RA.Out n i.val (RA.readF i.val) h.val m.val w := by
    refine ⟨(ne_of_lt i.isLt).symm, _, _, _, _, rep.reader, key,
      ⟨_, H, c i m.time, encodeView c m.view, rfl, rfl, ?_,
        (data _ _ _).mpr ⟨m, hit, loc, rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩
    · rw [at_key, time]
      exact (cmp rep.ranks rep.down down i).mpr (can.trans_eq time)
    · rw [same key, ← encode_sup rep.ranks rep.down down]
  have raw : (raMachine ℕ V).Step (lower (.ask i k)) h.val ∅ (lower (k m.val)) w :=
    Step.node_fin (supported (.ask i k)) (b := m.val) (RA.relStep_some ⟨m.val, w, o⟩)
      ⟨m.val, w, o, rfl⟩
  obtain ⟨l, eq, st⟩ := raw.sub ra_keeps
  exact ⟨l, st, changed rep (down_sup rep.down down) eq⟩

end SSA.RADKL.Proofs
