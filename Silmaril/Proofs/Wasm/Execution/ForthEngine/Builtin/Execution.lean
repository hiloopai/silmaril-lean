module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Reservation
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Reflection.Thms
import Silmaril.Wasm.Execution.ForthEngine.Register.Thms
import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Thms

/-! Select a registered or direct import and discharge its logical preflight. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Proofs

open Core Numerics
variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {b : Bounds} {ws : Words.Table}
  {registered ready : Bool} {d : Words.Descriptor}

variable (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
  (live : Step.Live im mi.pages) (hb : b.valid) (sp : (im (.hdr .sp)).toNat ≤ b.data.toNat)
  (fetch : (im (.hdr .pc)).toNat < (im (.hdr .len)).toNat) (local0 : 0 < f.locals.length)
  (linked : Linked s f.module ws registered ready)

include hm rep in
private theorem test {x y : Step.Term} {yes no : Expr}
    (hx : x.safe im [] mi.pages) (hy : y.safe im [] mi.pages)
    (h : models P host s f ma mi im b ws ready
      (if (x.eval im []).toNat < (y.eval im []).toNat then yes else no)) :
    models P host s f ma mi im b ws ready (Step.branch (Step.compare .lt x y) yes no) := by
  apply branch (k := bool32 (Step.Rel.lt.test (x.eval im []) (y.eval im [])))
  · intro rest
    exact Step.Reflection.compare_forced (vs := []) .lt hm rep.positive rep.limit
      (fun _ h => rep.load h) (by simp) hx hy
  · by_cases lt : (x.eval im []).toNat < (y.eval im []).toNat <;>
      simpa [models, Step.Rel.test, bool32, lt] using h

include hm rep live hb sp local0 linked

private theorem reserved (word : lookup ws ready (selector im) = some d)
    (inp : d.sig.inputs ≤ (im (.hdr .sp)).toNat) :
    models P host s f ma mi im b ws ready (reserve b registered (selector im).toNat d.sig) := by
  have hd : ws[(selector im).toNat]? = some d := by
    cases ready <;> simp_all [lookup]
  obtain ⟨a, hx, _⟩ := linked.installed _ _ hd
  unfold reserve
  split
  · exact full word inp (by omega)
  split
  · rename_i inc
    refine test hm rep ?_ ?_ ?_ <;> try exact trivial
    have small := b.data.isLt
    simp only [Step.Term.eval, Step.sp, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show b.data.toNat - (d.sig.outputs - d.sig.inputs) < 2 ^ 32 by omega)]
    split
    · exact full word inp (by omega)
    · exact growth hm rep live local0 linked word inp (by omega) hb hx inc
  · exact no_growth hm rep live local0 linked word inp (by omega) hx (by assumption)

private theorem depth_checked (word : lookup ws ready (selector im) = some d) :
    models P host s f ma mi im b ws ready (checked b registered (selector im).toNat d.sig) := by
  unfold checked
  split
  · exact short word (by omega)
  refine test hm rep ?_ ?_ ?_ <;> try exact trivial
  have small := b.data.isLt
  simp only [Step.Term.eval, Step.sp, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show d.sig.inputs < 2 ^ 32 by omega)]
  split
  · exact short word (by assumption)
  · exact reserved hm rep live hb sp local0 linked word (by omega)

private theorem selected (hd : ws[(selector im).toNat]? = some d) :
    models P host s f ma mi im b ws ready (arm b registered (selector im).toNat d.sig) := by
  cases registered with
  | false =>
    exact depth_checked hm rep live hb sp local0 linked (by simpa [lookup, linked.direct rfl] using hd)
  | true =>
    have hi := (List.getElem?_eq_some_iff.mp hd).1
    apply branch (k := if ready then 0 else 1)
    · intro rest
      exact Register.missing_forced (vs := []) (linked.table rfl) rfl hi
    · cases ready with
      | false => exact missing (by rfl)
      | true => exact depth_checked hm rep live hb sp local0 linked hd

include fetch in
theorem body_matches :
    models P host s f ma mi im b ws ready (body b ws registered) := by
  have safe : Step.imm.safe im [] mi.pages := by
    refine ⟨trivial, (Memory.slot_fits ..).mpr ?_⟩
    have code := live.code
    change ((im (.hdr .pc)).toNat + 1) / 4096 + 1 ≤ mi.pages
    omega
  have read (rest) : Register.Forced P host ⟨s, f, expression Step.imm.emit ++ rest⟩
      ⟨s, f, constI32 (selector im) :: rest⟩ :=
    Step.Reflection.term_forced (vs := []) hm rep.positive rep.limit (fun _ h => rep.load h) (by simp) safe
  have size : (arms b ws registered).length < 2 ^ 32 := by simpa [arms] using linked.size
  have leaf : models P host s f ma mi im b ws ready
      ((arms b ws registered)[(selector im).toNat]?.getD (Step.answer .unavailable)) := by
    cases hd : ws[(selector im).toNat]? with
    | none =>
      simp only [arms, List.getElem?_map, List.getElem?_zipIdx, hd, Option.map_none, Option.getD_none]
      exact missing (by simp [lookup, hd])
    | some d =>
      simp only [arms, List.getElem?_map, List.getElem?_zipIdx, hd, Option.map_some, Nat.zero_add,
        Option.getD_some]
      exact selected hm rep live hb sp local0 linked hd
  exact ⟨fun h => Dispatch.steps size (by simpa using (read []).steps) (leaf.steps h),
    fun q _ _ _ run => leaf.reflect q ((Dispatch.steps_iff size read (leaf.exits q)).mp run),
    fun q => Dispatch.exits size read (leaf.exits q)⟩

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Proofs
