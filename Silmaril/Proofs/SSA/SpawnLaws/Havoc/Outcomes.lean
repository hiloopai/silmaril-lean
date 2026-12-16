module

public import Silmaril.SSA.SpawnLaws.Havoc.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Havoc.Terms
import Silmaril.Proofs.SSA.SpawnLaws.Havoc.Order

public section

namespace Silmaril.SSA.SpawnLaws.Havoc.Proofs

open _root_.SSA Nom Ref Std Heap InhalePar SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {k l : 𝔸}

private abbrev take (k l : 𝔸) : (model 𝔸).sig.Act := ⟨.inr (.inhale .unit), havocFam k l⟩
private abbrev give (k l : 𝔸) : (model 𝔸).sig.Act := ⟨.inr (.exhale .unit), havocFam k l⟩
private abbrev free (l : 𝔸) : (model 𝔸).sig.Act := ⟨.inl .free, l⟩

private theorem bind_done (c : (model 𝔸).T Unit) : (c.bind fun _ => Tree.ret ()) = c :=
  Tree.bind_ret c

private theorem reset_eq (ne : k ≠ l) :
    (reset 𝔸).den (env 𝔸 k l) = (Tree.op (give k l)).bind (fun _ => Tree.op (take k l)) := by
  rw [reset, RTm.den_havoc, family_eq ne]
  exact bind_done _

private theorem release_eq (k l : 𝔸) : (release 𝔸).den (env 𝔸 k l) = Tree.op (free l) := by
  simp only [release, RTm.den, Model.val, Model.var, env]
  exact bind_done _

private theorem transfer {c d : (model 𝔸).T Unit} {w w' : Heap 𝔸}
    {O : Set (Res 𝔸 (Unit × Heap 𝔸))} (eq : (model 𝔸).M.out c w = (model 𝔸).M.out d w')
    (h : (model 𝔸).M.OutIs d w' O) : (model 𝔸).M.OutIs c w O := by
  obtain ⟨f, v⟩ := Machine.out_eq_iff'.mp eq
  have nf := mt f.mp h.1
  obtain ⟨x, d⟩ := v nf
  exact ⟨nf, mt d.mp h.2.1, fun o => (x o).trans (h.2.2 o)⟩

private theorem skip {a : (model 𝔸).sig.Act} {b : (model 𝔸).sig.R a}
    {w w' : Heap 𝔸} {c : (model 𝔸).T Unit} {O : Set (Res 𝔸 (Unit × Heap 𝔸))}
    (eq : (model 𝔸).M.step a w = some {Res.mk ∅ (b, w')}) (fs : Tree.FinSupp 𝔸 c)
    (h : (model 𝔸).M.OutIs c w' O) :
    (model 𝔸).M.OutIs ((Tree.op a).bind fun _ => c) w O := by
  obtain ⟨D, hc⟩ := fs
  exact transfer (Machine.out_op_bind_uniq (Machine.withGhost_equivariant Std.equivariant)
    (Machine.withGhost_noInvent Std.noInvent Heap.w1) (sd := D) (fun π hπ _ => hc π hπ) eq) h

private theorem op_fs (a : (model 𝔸).sig.Act) :
    Tree.FinSupp 𝔸 (Tree.op a : (model 𝔸).T _) :=
  ⟨_, Tree.supports_op (supp_supports a)⟩

private theorem two_fs (a b : (model 𝔸).sig.Act) :
    Tree.FinSupp 𝔸 ((Tree.op a).bind fun _ => (Tree.op b : (model 𝔸).T _)) := by
  rw [← Tree.node_eq_bind]
  exact Tree.finSupp_node_const _ (op_fs b)

private theorem free_start (ne : k ≠ l) :
    (model 𝔸).M.step (free l) (hStart k l) = some {Res.mk ∅ ((), single k (.num 0))} := by
  change (mach 𝔸).step ⟨SEOp.free, l⟩ _ = _
  rw [Std.step_free, ite_eq_left (show l ∈ (hStart k l).dom from Finset.mem_insert_self _ _),
    hStart, erase_set (by rw [single_dom, Finset.mem_singleton]; exact ne.symm)]
  rfl

private theorem give_step (ne : k ≠ l) {w w' : Heap 𝔸} (j : Join w' (single k (.num 0)) w) :
    (model 𝔸).M.step (give k l) w = some {Res.mk ∅ ((), w')} :=
  GhostHeap.step_exhA_eq (havocFam_determinate ne) (Or.inl rfl) j

theorem image_eq : serial (program 𝔸) = ordered (reset 𝔸) (release 𝔸) (.exit .unit) := by
  rw [program, serial, serial_identity (reset 𝔸) trivial, serial_identity (release 𝔸) trivial]
  rfl

private theorem order_eq (a b : RTm (model 𝔸) context (.arr .unit) .reg)
    (γ : (model 𝔸).env context) :
    (ordered a b (.exit .unit)).den γ = (a.den γ).bind (fun _ => b.den γ) := by
  rw [den_ordered]
  congr 1
  funext x
  exact bind_done (b.den γ)

theorem serial_out (ne : k ≠ l) :
    (model 𝔸).M.OutIs ((serial (program 𝔸)).den (env 𝔸 k l)) (hStart k l)
      {Res.mk ∅ ((), single k (.num 0))} := by
  rw [image_eq, order_eq, reset_eq ne, release_eq]
  change (model 𝔸).M.OutIs (((Tree.op (give k l)).bind fun _ => Tree.op (take k l)).bind
    (fun _ => Tree.op (free l))) _ _
  rw [Tree.bind_assoc]
  apply skip (give_step ne (join_start ne)) (two_fs (take k l) (free l))
  have take_eq : (model 𝔸).M.step (take k l) (single l (.num 5)) = some {Res.mk ∅ ((), hStart k l)} :=
    congrArg some (inhale_before ne)
  exact skip take_eq (op_fs (free l)) (Machine.outIs_op (free_start ne))

theorem reverse_out (ne : k ≠ l) :
    (model 𝔸).M.OutIs ((freeFirst 𝔸).den (env 𝔸 k l)) (hStart k l)
      {Res.mk ∅ ((), single k (.num 0)), Res.mk ∅ ((), hTwo k l)} := by
  rw [freeFirst, order_eq, release_eq, reset_eq ne]
  apply skip (free_start ne) (two_fs (give k l) (take k l))
  apply skip (give_step ne (join_comm (join_emp _))) (op_fs (take k l))
  exact Machine.outIs_op (congrArg some (inhale_after k l))

theorem parallel_out (ne : k ≠ l) :
    (model 𝔸).M.OutIs ((program 𝔸).den (env 𝔸 k l)) (hStart k l)
      {Res.mk ∅ ((), single k (.num 0)), Res.mk ∅ ((), hTwo k l)} :=
  transfer (agree_freeFirst _ _ (start_mem ne) _ _ (join_emp _)) (reverse_out ne)

theorem out_ne (ne : k ≠ l) :
    (model 𝔸).M.out ((program 𝔸).den (env 𝔸 k l)) (hStart k l) ≠
      (model 𝔸).M.out ((serial (program 𝔸)).den (env 𝔸 k l)) (hStart k l) := by
  intro eq
  have an := parallel_out ne
  have sn := transfer eq (serial_out ne)
  let o := Res.mk (∅ : Finset 𝔸) ((), hTwo k l)
  have hx := (an.2.2 o).mpr (Or.inr rfl)
  have he := Set.mem_singleton_iff.mp ((sn.2.2 o).mp hx)
  exact hTwo_ne ne (congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty he).1)

end Silmaril.SSA.SpawnLaws.Havoc.Proofs
