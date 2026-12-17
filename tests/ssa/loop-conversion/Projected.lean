module

import Silmaril.SSA.LoopConversion.Projected.Thms
import Silmaril.SSA.LoopConversion.Range.Thms
import Silmaril.SSA.LoopConversion.Ranked.Thms

/-!
# Changing both the part and the parameter on Neel Krishnaswami's standard heap

Check a round with a read and two writes before each backedge.
Then erase the address after a choice among several different writes.
-/

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std LoopConversion
open scoped ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

private abbrev E (A : Type) [DecidableEq A] [Infinite A] := PoolOrders.SC.Std.poolEq A

private theorem idEq {k : sigD16.LTy} (K : LTyR (thr A).parts [] k) :
    CEqLab (ξ := Comp.all9BA []) (E A) K .stoup .stoup K :=
  CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret K)

-- The initial heap actually changes. OneOut includes the part as well as the return.
example (x : A) :
    Labels.Single (input (A := A)) save ∧
    (model A).Mt.Exits (Labels.base save () x) (Heap.single x (.num 0)) ∅ () (Heap.single x (.num 1)) ∧
    Heap.single x (.num 0) ≠ Heap.single x (.num 1) := by
  refine ⟨save_single input_owned, changes x, ?_⟩
  intro same
  have h := congrArg (fun w : Heap A => w.val x) same
  simp [Heap.single, Heap.set_val] at h

-- The source reads the old contents, writes n, restores and repeats.
-- The target enters after one write of 1 and jumps straight back.
private def repeatStore (n : ℕ) : Label (A := A) (.prod done loc) loc :=
  .slet (.snd .stoup) ((stash n).ssubst restore)

private theorem roundEq (n : ℕ) :
    UniformDer.Square (E A) output input output (repeatStore n) (.snd .stoup) save := by
  let target : Label (A := A) (.prod done done) loc := save.ssubst (.snd .stoup)
  have ref : CEqLab (E A) (.prod output output) target target input := by
    intro γ x q hq D hd hp
    unfold target
    rw [CTm.den_ssubst_lab]
    exact ((idEq (.prod output output)).snd.slet
      (CEqLab.refl (E := E A) equivariantD16 Heap.w1 typed.forget)) γ x q hq D hd hp
  intro γ x q hq D hd hp
  have h := ref.slet (snapshot_trip n input_owned) γ x q hq D hd hp
  change RelAt (E A) _ _ _ _ (Tree.bind (Tree.ret x) (target.den γ)) _ at h
  rw [Tree.ret_bind] at h
  change RelAt (E A) _ _ _ (((repeatStore n).ssubst (Labels.edge save)).den γ x) (target.den γ x) _
  rw [CTm.den_ssubst_lab]
  change RelAt _ _ _ _ (Tree.bind (Tree.bind _ (fun y => Tree.ret (Sum.inr y))) _) _ _
  rw [Tree.bind_assoc]
  simp only [Tree.ret_bind]
  exact h

example (n : ℕ) : CEqLab (E A) output (.fix .stoup (repeatStore n))
    (save.ssubst (.fix .stoup (.snd .stoup))) input := by
  have orig := (idEq (A := A) (.prod output input)).snd.slet (snapshot_trip n input_owned)
  exact save_simulation (idEq output).left orig.left (idEq (.prod output output)).snd.left (roundEq n)

-- Rule out even a fixed observer live at every depth as a separator.
example {t : Label (A := A) (.prod done loc) loc} {u : Label (A := A) (.prod done done) done}
    (a : CValidLab (.prod output input) t input) (b : CValidLab (.prod output output) u output)
    (sq : UniformDer.Square (E A) output input output t u save) :
    ¬ Divergence.Separation input .stoup t u save :=
  (Divergence.standard (idEq output).left a b typed.forget sq
    (Labels.silent_of_private equivariantD16 noInventD16 Heap.w1 localActD16 Store.bridge.i0 priv typed)).mp
      (save_simulation (idEq output).left a b sq)

-- No name guard for the derived rule, even where a pointer disappears.
example {M : LTyR (thr A).parts [] loc} (own : HasCell M)
    {t : Label (A := A) (.prod done loc) loc} {u : Label (A := A) (.prod done done) done}
    (a : CValidLab (.prod output M) t M) (b : CValidLab (.prod output output) u output)
    (sq : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A)
      (.eqLab true (.prod output output) (t.ssubst (Labels.edge save)) (save.ssubst u) M)) :
    CEqLab (E A) output (.fix .stoup t) (save.ssubst (.fix .stoup u)) M :=
  Ranked.standard (idEq output).left a b sq.toOn (save_backup own)

private def erase : Label (A := A) done loc := .lam (.app .stoup .unit)

-- The hidden result is unit for every branch. The heaps may differ.
example {M : LTyR (thr A).parts [] loc} (own : HasCell M) (n : ℕ) :
    Labels.ForwardBackup (E A) M output (.slet erase (putUpTo n)) := by
  have v : CValidLabT (output (A := A)) erase numeric := by
    intro γ x q hq D hd hp m O ha
    exact Machine.safeDTot_retRev (fun π _ => Tree.smul_ret π ()) ⟨trivial, fun _ => rfl⟩
  have proj := CEqLab.refl (E := E A) equivariantD16 Heap.w1 v.forget
  exact (putUpTo_backup own n).project (.lam (.app _ .stoup)) v.forget
    (proj.slet (CEqLab.refl equivariantD16 Heap.w1 (putUpTo_total own n).forget))

end
end SSA.Designated.SC.Std.PrivateStore
