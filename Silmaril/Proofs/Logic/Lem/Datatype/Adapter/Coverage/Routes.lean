module

public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Instance
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Coverage.Read
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Coverage.Paths

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Proofs
open Core
open Pattern (Bits Path Observations Cube)

private theorem slots_at (s : Nat → Bits) (j m : Nat) (p : Path) :
    slots s m (List.replicate j true ++ false :: p) = s (m+j) p := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append, slots, ih, Nat.add_right_comm, Nat.add_assoc]

private theorem address (c : Nat) (s : Nat → Bits) (j : Nat) (p : Path) :
    code c s (slotPath j ++ p) = s j p := by
  simp [code, Bits.node, slotPath, List.append_assoc, slots_at]

private theorem tag {k : Nat} (c d : Fin k) (s : Nat → Bits) (h : (guard c).accepts (code d.val s)) :
    d = c := by
  let test := if c.val+1 = k then Cube.successors c.val else Cube.numeral c.val
  have ht : test.accepts (.nat d.val) := fun t hm =>
    h ([false] ++ t.1, t.2) (List.mem_map.mpr ⟨t, hm, rfl⟩)
  unfold test at ht
  split at ht
  · obtain ⟨j, hj, _⟩ := Cube.successors_sound _ _ ht
    exact Fin.ext (by omega)
  · exact Fin.ext (Cube.numeral_sound _ _ ht)

variable {D : TypeModel} {n : Nat} (T : Table D) (b : Branch D n)
  (ok : Tracks b.law b.index T) (δ : TyEnv n) (x : Val δ b.self)

private abbrev value := cast (b.self_carrier δ) x

private abbrev payload (c : b.group.Tag b.index) :=
  contents b.law b.index (observations T) b.sizes (b.params δ)
    (fun j => @Pattern.observe D (observations T) n δ (b.args j)) c (value b δ x)

include ok in
private theorem observation :
    let c := (b.law.out b.sizes (b.params δ) b.index (value b δ x)).1
    @Pattern.observe D (observations T) n δ b.self x = code c (payload T b δ x c) := by
  have e : (observations T).named (b.header.head b.index) = member b.law b.index (observations T) := by
    rw [unfolding T]
    unfold step
    change T _ = some _ at ok
    simp only [ok]
  exact (read_subst (observations T) δ b.args _ _ _ (cast_heq (b.self_carrier δ) x).symm).trans
    (congrFun (congrFun (congrFun (congrFun e b.sizes) (b.params δ)) _) (value b δ x))

include ok in
private theorem selected (hit : (guard b.tag).accepts (@Pattern.observe D (observations T) n δ b.self x)) :
    (b.law.out b.sizes (b.params δ) b.index (value b δ x)).1 = b.tag := by
  rw [observation T b ok] at hit
  exact tag _ _ _ hit

variable {F : Fragment} {M : @Model D F} (f : Pattern.Includes M b.law.model)

private theorem apply_op {t : Ty b.header.params}
    (o : b.group.Op b.sizes b.index b.tag (.arr (b.header.self b.sizes b.index) t)) :
    HEq ((Group.useOp f _ _ _ b.args o).value M δ x) (b.law.evalOp (b.params δ) o (value b δ x)) :=
  Branch.Proofs.app (b.self_carrier δ) (congrArg HOL.Pointed.carrier (t.denote_subst b.args δ))
    (Branch.Proofs.op b f δ (Γ := Fin.elim0) (fun i => i.elim0) o) (cast_heq _ x).symm

include ok in
private theorem test (hit : (guard b.tag).accepts (@Pattern.observe D (observations T) n δ b.self x)) :
    (Group.useOp f b.sizes b.index b.tag b.args .test).value M δ x = true :=
  (eq_of_heq (apply_op b δ x f .test)).trans (decide_eq_true (selected T b ok δ x hit))

include ok in
theorem literal (hz : (b.group.layout b.index b.tag).arity = 0)
    (hit : (guard b.tag).accepts (@Pattern.observe D (observations T) n δ b.self x)) :
    x = (Group.useOp f b.sizes b.index b.tag b.args (.literal hz)).value M δ :=
  (Group.literal_at f _ _ _ _ _ _ _).1 (test T b ok δ x f hit)

include ok in
theorem constructor (hn : (b.group.layout b.index b.tag).arity ≠ 0)
    (hit : (guard b.tag).accepts (@Pattern.observe D (observations T) n δ b.self x)) :
    letI := observations T
    ∃ y, x = (Group.useOp f b.sizes b.index b.tag b.args .make).value M δ y ∧
      ∀ p, Pattern.observe δ ((b.group.payload b.sizes b.index b.tag).subst b.args) y p =
        Pattern.observe δ b.self x (slotPath 0 ++ p) := by
  let y := (Group.useOp f b.sizes b.index b.tag b.args .select).value M δ x
  refine ⟨y, (Group.payload_at f _ _ _ _ hn _ _ _).2 ⟨test T b ok δ x f hit, rfl⟩, ?_⟩
  intro p
  rw [observation T b ok, selected T b ok δ x hit, address]
  exact congrFun (read_subst (observations T) δ b.args _ _ _ (apply_op b δ x f .select)) p

include ok in
theorem field (single : ∀ d, d = b.tag) (j : b.Slot) (p : Path) :
    letI := observations T
    Pattern.observe δ (b.arg j) ((Group.useOp f b.sizes b.index b.tag b.args (.get j)).value M δ x) p =
      Pattern.observe δ b.self x (slotPath (j.val+1) ++ p) := by
  rw [observation T b ok, single (b.law.out b.sizes (b.params δ) b.index (value b δ x)).1, address]
  simp only [payload, contents, dite_eq_left j.isLt]
  exact congrFun (read_subst (observations T) δ b.args _ _ _ (apply_op b δ x f (.get j))) p

end Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Proofs
