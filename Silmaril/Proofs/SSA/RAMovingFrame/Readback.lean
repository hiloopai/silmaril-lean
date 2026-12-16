module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Iteration
import Silmaril.Proofs.SSA.RAMovingFrame.Moving
import Silmaril.Proofs.SSA.RAMovingFrame.Interrupted
import Silmaril.Proofs.SSA.RAMovingFrame.Overwrites
import Silmaril.Proofs.SSA.RAMovingFrame.Write
import Silmaril.Proofs.SSA.RAMovingFrame.Read

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]
  {F : WStore A V → Prop} {I : X → WStore A V → Prop} {s B : Finset A}
  {c d : Tree (raSig A V).R X} {f g : X → Tree (raSig A V).R (Y ⊕ X)}
  {τ x : A} {v b : V} {h k : WStore A V} {z : X}

/-- Different rounds may optimize different locations. Each can end in
arbitrary code, including allocation. No comparison of runs is a premise. -/
theorem named_overwrite_rounds (hf : FunSupports (↑s : Set A) f) (hg : FunSupports (↑s : Set A) g)
    (safe : ∀ z h, I z h → ¬ (raW A V).Faults (f z) h)
    (safe' : ∀ z h, I z h → ¬ (raW A V).Faults (g z) h)
    (back : ∀ z h B a l, I z h → (raW A V).Exits (f z) h B (.inr a) l → I a l)
    (change : ∀ z h, I z h → f z = g z ∨ ∃ τ x, Overwrites τ x (f z) (g z) ∧
      Appends h.val τ x ∧ ∀ k, F k → SeesOld x h.val k.val) (init : I z h) :
    NamedReplay F (s ∪ supp z) (Tree.dagger f z) (Tree.dagger g z) h := by
  apply named_dagger hf hg safe safe' back _ init
  intro z h inv
  rcases change z h inv with eq | ⟨τ, x, o, cur, old⟩
  · rw [eq]; exact named_refl _ _
  exact named_overwrites o cur (safe z h inv) old

private theorem afterWrite (st : (raW A V).Step (storeThen τ x v c) h B d k) :
    QuietRead k.val τ x := by
  obtain ⟨_, _, ne, _, _, _, _, a, hx, ⟨U, H, t, rfl, rfl, _, _, rfl, rfl⟩, eq⟩ := write_inv st
  refine ⟨U.set x t, H.add t (v, U.set x t), t, v, U.set x t, ?_, ?_, by simp, by simp, fun _ => le_rfl⟩
  · rw [eq, Store.put_val_self]
  · rw [eq, Store.put_val_ne _ _ ne.symm, Store.put_val_self]

private theorem quietLast (cur : AtLast h.val τ x) (quiet : QuietRead h.val τ x)
    (st : (raW A V).Step (ignoreRead τ x c) h B d k) : d = c ∧ k = h := by
  obtain ⟨_, eq, U, H, t, v, M, a, key, le, hit, out⟩ := readInv st
  obtain ⟨_, _, aa, kk, last⟩ := cur
  cases a.symm.trans aa
  cases key.symm.trans kk
  obtain ⟨_, _, n, _, _, aa, kk, ge, msg, dom⟩ := quiet
  cases a.symm.trans aa
  cases key.symm.trans kk
  have tn : t = n := le_antisymm
    ((last.2 t (by rw [hit]; exact Option.some_ne_none _)).trans ge)
    ((last.2 n (by rw [msg]; exact Option.some_ne_none _)).trans le)
  subst n
  cases hit.symm.trans msg
  have keep : U ⊔ M = U := View.ext_ts (funext fun y => max_eq_left (dom y))
  exact ⟨eq, Subtype.ext (by rw [out, keep, sameCell a])⟩

private theorem writeSafe (cur : AtLast h.val τ x)
    (next : ∀ k, AtLast k.val τ x → ¬ (raW A V).Faults c k) :
    ¬ (raW A V).Faults (storeThen τ x v c) h := by
  intro f
  rcases faults_node f with bad | ⟨_, _, _, st, tail⟩
  · obtain ⟨U, H, a, key, _⟩ := cur
    exact sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨U, H, a, key⟩) bad
  rw [(write_inv st).2.1] at tail
  exact next _ (last_step cur st).1 tail

private theorem readSafe (cur : AtLast h.val τ x) : ¬ (raW A V).Faults (ignoreRead τ x (Tree.ret z)) h := by
  intro f
  rcases faults_node f with bad | ⟨_, _, _, st, tail⟩
  · obtain ⟨U, H, a, key, _⟩ := cur
    exact sub_step_ne_none.mpr (read_ne_none_of_wf h.wf a key) bad
  rw [(readInv st).2.1] at tail
  exact (raW A V).not_faults_ret tail

private theorem backRead (cur : AtLast h.val τ x) {t : X}
    (e : (raW A V).Exits (storeThen τ x v (ignoreRead τ x (Tree.ret z))) h B t k) :
    AtLast k.val τ x ∧ ∀ a, SeesOld x h.val a → SeesOld x k.val a := by
  obtain ⟨_, _, _, _, st, e, _⟩ := exits_node e
  rw [(write_inv st).2.1] at e
  obtain ⟨_, _, _, _, read, last, _⟩ := exits_node e
  have p := last_step cur st
  obtain ⟨rfl, rfl⟩ := quietLast p.1 (afterWrite st) read
  rw [((raW A V).exits_ret_iff.mp last).2.2]; exact p

private theorem canWrite (cur : AtLast h.val τ x) (fs : Tree.FinSupp A c) (v : V) :
    ∃ k, (raW A V).Step (storeThen τ x v c) h ∅ c k ∧ AtLast k.val τ x := by
  obtain ⟨U, H, a, key, last⟩ := cur
  obtain ⟨_, w, o⟩ := relStep_ne_none.mp (write_ne_none_iff.mpr ⟨U, H, a, key⟩ :
    (raMachine A V).step ⟨.write, (τ, x, v)⟩ h.val ≠ none)
  have st := write_step (k := ⟨w, h.wf.write o⟩) fs o
  exact ⟨_, st, (last_step ⟨U, H, a, key, last⟩ st).1⟩

private theorem canReadBack (cur : AtLast h.val τ x) (v : V) (z : X) :
    ∃ k, (raW A V).Exits (storeThen τ x v (ignoreRead τ x (Tree.ret z))) h ∅ z k ∧
      AtLast k.val τ x := by
  have fs : Tree.FinSupp A (ignoreRead (V := V) τ x (Tree.ret z)) :=
    Tree.finSupp_node_const _ (Tree.finSupp_ret z)
  obtain ⟨k, st, p⟩ := canWrite cur fs v
  have rd := quietStep (afterWrite st) (Tree.finSupp_ret z)
  exact ⟨k, by simpa using Exits.step st (Exits.step rd (.ret ..)), p⟩

/-- Both loops read after each retained write and have actual infinite
executions. All frames fitting the initial part are permitted to move. -/
theorem readback_spin (cur : AtLast h.val τ x) (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    let f := fun _ : Unit => storeThen τ x v (ignoreRead τ x (Tree.ret (Sum.inr () : Unit ⊕ Unit)))
    let g := fun z => storeThen τ x b (f z)
    (raW A V).Diverges (Tree.dagger f ()) h ∧ (raW A V).Diverges (Tree.dagger g ()) h ∧
      ∃ s, NamedReplay (fun a => ∃ w, Join h a w) s (Tree.dagger f ()) (Tree.dagger g ()) h := by
  intro f g
  have fs : Tree.FinSupp A (ignoreRead (V := V) τ x (Tree.ret (Sum.inr () : Unit ⊕ Unit))) :=
    Tree.finSupp_node_const _ (Tree.finSupp_ret _)
  have ft : Tree.FinSupp A (f ()) := Tree.finSupp_node_const _ fs
  have gt : Tree.FinSupp A (g ()) := Tree.finSupp_node_const _ ft
  obtain ⟨s, hs⟩ := ft
  obtain ⟨t, ht⟩ := gt
  have hf : FunSupports (↑(s ∪ t) : Set A) f :=
    fun π fix _ => hs.mono (Finset.coe_subset.mpr Finset.subset_union_left) π fix
  have hg : FunSupports (↑(s ∪ t) : Set A) g :=
    fun π fix _ => ht.mono (Finset.coe_subset.mpr Finset.subset_union_right) π fix
  refine ⟨?_, ?_, s ∪ t ∪ supp (), ?_⟩
  · apply LoopDiverges.diverges raW_equivariant hf subset_rfl
    refine ⟨fun _ w => AtLast w.val τ x, cur, ?_⟩
    intro _ w a
    obtain ⟨k, e, p⟩ := canReadBack a v (Sum.inr () : Unit ⊕ Unit)
    exact .inr ⟨∅, (), k, e, Finset.disjoint_empty_left _, p⟩
  · apply LoopDiverges.diverges raW_equivariant hg subset_rfl
    refine ⟨fun _ w => AtLast w.val τ x, cur, ?_⟩
    intro z w a
    obtain ⟨k, st, p⟩ := canWrite a (c := f z) ⟨s, hs⟩ b
    obtain ⟨l, e, p'⟩ := canReadBack p v (Sum.inr () : Unit ⊕ Unit)
    exact .inr ⟨∅, (), l, by simpa using Exits.step st e, Finset.disjoint_empty_left _, p'⟩
  let F := fun a => ∃ w, Join h a w
  let I := fun (_ : Unit) (w : WStore A V) => AtLast w.val τ x ∧ ∀ a, F a → SeesOld x w.val a.val
  apply named_overwrite_rounds (I := I) hf hg
  · exact fun _ _ p => writeSafe p.1 (fun _ a => readSafe a)
  · exact fun _ _ p => writeSafe p.1 (fun _ a => writeSafe a (fun _ a' => readSafe a'))
  · intro z w B a k inv ex
    obtain ⟨p, old⟩ := backRead inv.1 ex
    exact ⟨p, fun a j => old _ (inv.2 _ j)⟩
  · exact fun _ _ p => .inr ⟨τ, x, overwrite_once fs names, p.1.appends, p.2⟩
  · exact ⟨cur, fun _ ⟨_, j⟩ => join_seesOld cur j⟩

end Silmaril.Proofs.SSA.RAMovingFrame
