module

public import Silmaril.SSA.RARelease.Sequence.Defs
public import Silmaril.Proofs.SSA.RARelease.Replay

/-! Factor out the continuation of each actual pinned step. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RARelease.Proofs Nom Machine
open scoped Pointwise

theorem ofWrites_tree {n : ℕ} {V X : Type} (x : X) (ws : List (Fin n × V)) :
    (ofWrites x ws).tree = emit x ws := by
  induction ws with
  | nil => rfl
  | cons p ws ih => simp only [ofWrites, Prog.tree, ih, emit]

theorem ofProgram_tree {n : ℕ} {V X : Type} (p : Program n V X) :
    (ofProgram p).tree = compile p := by
  induction p with
  | ret z => simpa only [ofProgram, compile, RADKL.lower, Tree.ret_bind, finish] using
      ofWrites_tree z.result z.writes
  | ask i k ih =>
    simp only [ofProgram, Prog.tree, compile, RADKL.lower, Tree.bind_node]
    exact congrArg _ (funext ih)

variable {n : ℕ} {V X : Type} [Nominal ℕ V] [Nominal ℕ X]
  {i : Fin n} {v : V} {p : Prog n V X} {f : V → Prog n V X} {B : Finset ℕ}
  {h k l : RA.WStore ℕ V}

theorem supports [Finite V] (p : Prog n V X) : Tree.FinSupp ℕ p.tree := by
  classical
  let := Fintype.ofFinite V
  induction p with
  | ret x => exact Tree.finSupp_ret x
  | put _ _ _ ih => exact Tree.finSupp_node_const _ ih
  | get i f ih =>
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
    change π • (f (π⁻¹ • (v : V))).tree = (f v).tree
    rw [inv]
    exact hs v π fun x hx => small x (Finset.mem_union_right _ hx)

def Acquires (i : Fin n) (h : RA.WStore ℕ V) (v : V) (l : RA.WStore ℕ V) : Prop :=
  RA.Out n i.val (RA.readF i.val) h.val v l.val

theorem read_keeps (r : Acquires i h v l) :
    (∃ U, l.val.val n = some (.view U)) ∧ RADKL.Unchanged n h l := by
  obtain ⟨_, _, _, _, _, _, key, ⟨_, _, _, _, rfl, rfl, _, _, rfl, rfl⟩, post⟩ := r
  refine ⟨⟨_, post ▸ RA.Store.put_val_self ..⟩, fun j ne => ?_⟩
  rw [post, RA.Store.put_val_ne _ _ ne]
  by_cases eq : j = i.val
  · subst j; rw [RA.Store.put_val_self, key]
  · exact RA.Store.put_val_ne _ _ eq

theorem keeps_read (pre : Owns n h) (r : Acquires i h v l) : Owns n l :=
  ⟨(read_keeps r).1, fun j => by rw [(read_keeps r).2 _ (ne_of_lt j.isLt)]; exact pre.2 j⟩

theorem get_inv {d} (st : (raW ℕ V).Step (Prog.get i f).tree h B d l) :
    B = ∅ ∧ ∃ v, d = (f v).tree ∧ Acquires i h v l := by
  obtain ⟨_, v, step, mem, sub, _, _, eq⟩ := (Step.of_sub st).node_inv
  obtain ⟨rfl, out⟩ := RA.relStep_mem step mem sub
  exact ⟨rfl, v, eq, out⟩

theorem put_inv {d} (st : (raW ℕ V).Step (Prog.put i v p).tree h B d l) :
    B = ∅ ∧ d = p.tree ∧ ∃ M, Adds h ⟨i, v, M⟩ l := by
  obtain ⟨_, _, step, mem, sub, _, _, eq⟩ := (Step.of_sub st).node_inv
  obtain ⟨rfl, _, _, _, _, _, key, hist, ⟨U, H, t, rfl, rfl, lt, vacant, rfl, rfl⟩, post⟩ :=
    RA.relStep_mem step mem sub
  refine ⟨rfl, eq, U.set i.val t, U, H, key, hist, ?_⟩
  simp only [Event.time, RA.View.set_ts_self]
  exact ⟨lt, vacant, True.intro, post⟩

theorem get_step [Finite V] (r : Acquires i h v l) (f : V → Prog n V X) :
    (raW ℕ V).Step (Prog.get i f).tree h ∅ (f v).tree l := by
  have st : (raMachine ℕ V).Step (Prog.get i f).tree h.val ∅ (f v).tree l.val :=
    Step.node_fin (supports (.get i f)) (b := v) (RA.relStep_some ⟨v, _, r⟩) ⟨v, _, r, rfl⟩
  obtain ⟨_, same, run⟩ := st.sub ra_keeps
  rwa [Subtype.ext same] at run

theorem put_step [Finite V] {e : Event n V} (w : Adds h e l) (p : Prog n V X) :
    (raW ℕ V).Step (Prog.put e.loc e.value p).tree h ∅ p.tree l := by
  obtain ⟨U, H, key, hist, lt, vacant, pub, eq⟩ := w
  have out : RA.Out n e.loc.val (RA.writeF e.loc.val e.value) h.val () l.val :=
    ⟨(ne_of_lt e.loc.isLt).symm, _, _, _, _, key, hist,
      ⟨U, H, e.time, rfl, rfl, lt, vacant, rfl, rfl⟩, by rw [← pub, eq]⟩
  have st : (raMachine ℕ V).Step (Prog.put e.loc e.value p).tree h.val ∅ p.tree l.val :=
    Step.node_fin (supports (.put e.loc e.value p)) (b := ()) (RA.relStep_some ⟨(), _, out⟩)
      ⟨(), _, out, rfl⟩
  obtain ⟨_, same, run⟩ := st.sub ra_keeps
  rwa [Subtype.ext same] at run

end SSA.RARelease.Sequence.Proofs
