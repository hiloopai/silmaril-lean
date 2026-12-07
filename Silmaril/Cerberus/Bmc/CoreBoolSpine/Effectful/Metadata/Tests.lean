module

import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Metadata.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.CheckedMetadata.Tests

open Core Preexec PreexecCat Cat

private abbrev P := Pexpr Codec.wireModel BaseType Sym
private abbrev E := Expr Codec.wireModel Unit BaseType Sym
private def flag : Sym := ⟨⟨[]⟩, 1, .none⟩
private def address : Sym := ⟨⟨[]⟩, 2, .none⟩
private def tmp : Sym := ⟨⟨[]⟩, 3, .none⟩
private def ty : P := .mk [] .ctype (.val (.ctype (.mk [] (.basic (.integer (.signed .int))))))
private def ptr : P := .mk [] (.object .pointer) (.sym address)
private def read (t : P) : E := .mk [] (.action (.mk .neg (.mk .unknown () (.load t ptr .acquire))))
private def fence : E := .mk [] (.action (.mk .pos (.mk .unknown () (.fence .seqCst))))
private def expr (t : P) : E := .mk [] (.let_ (.mk [] (.base (some tmp, .boolean)))
  (.mk [] .boolean (.not (.mk [] .boolean (.sym flag))))
  (.mk [] (.if_ (.mk [] .boolean (.sym tmp)) (read t) fence)))
private def deps : DependencyCandidates := ⟨[], [], []⟩
private def out := generate [flag] 1 (expr ty) deps
private theorem outSome : out.isSome = true := by decide +kernel
private def result := out.get outSome
private def p := result.generated.preexec
private def sameLoc : Matrix (ids p).length := fun _ _ => false
private def value : BaseWitness.ValueFacts (ids p).length :=
  ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => false⟩
private def yes : Fin result.plan.keys.length → Bool := fun _ => true
private def w : WitnessSmt.Choices (ids p).length := ⟨id, fun _ => 1⟩

example : ids p = [0, 1] := by decide +kernel
example : result.generated.rows.map Prod.fst = [[0, 0], [0, 1]] := by decide +kernel
example : (vertices (ids p).length).map (fun v => ((result.metadata sameLoc value).event v).form) =
    [.load .acquire, .fence .seqCst] := by decide +kernel
example : (ids p).filter (activeB p yes) = [1] := by decide +kernel
-- An invalid action shape is rejected even if its arm can be inactive.
example : (generate [flag] 1 (expr ptr) deps).isNone = true := by decide +kernel

private theorem passes : WitnessSmt.Passes ((result.metadata sameLoc value).fixed yes) w := by
  let checks := RC11.program.evalChecks (((result.metadata sameLoc value).fixed yes).env w)
  have hc : (match checks with
    | .ok bs => bs == [true, true, true, true, true]
    | .error _ => false) = true := by decide +kernel
  refine ⟨by decide +kernel, [true, true, true, true, true], ?_, rfl⟩
  change checks = _
  cases he : checks with
  | ok bs => simp [he] at hc; rw [hc]
  | error _ => simp [he] at hc

example : (result.script sameLoc value).Sat :=
  (sat_iff result sameLoc value).mpr ⟨yes, w, passes⟩

private def no : Fin result.plan.keys.length → Bool := fun _ => false

private theorem fails_no (choices : WitnessSmt.Choices (ids p).length) :
    ¬ WitnessSmt.Passes ((result.metadata sameLoc value).fixed no) choices := by
  intro hw
  let i : Vertex p := ⟨0, by decide +kernel⟩
  have h := hw.1
  rw [BaseWitness.Witness.check, Bool.and_eq_true, Bool.and_eq_true] at h
  have hread := List.all_eq_true.mp h.1.1 i (mem_vertices i)
  have hsrc := (BaseWitness.checkRead_iff (((result.metadata sameLoc value).fixed no).witness choices)
    ((result.metadata sameLoc value).fixed no).active i).mp hread ⟨by
      change (((result.metadata sameLoc value).fixed no).kind i).isRead = true
      decide +kernel, by decide +kernel⟩
  have hs : (((result.metadata sameLoc value).fixed no).kind (choices.rf i)).isWrite = true := hsrc.1
  let zero : Vertex p := ⟨0, by decide +kernel⟩
  let one : Vertex p := ⟨1, by decide +kernel⟩
  have hlen : (ids p).length = 2 := by decide +kernel
  have hlt : (choices.rf i).val < 2 := lt_of_lt_of_eq (choices.rf i).isLt hlen
  have hcases : choices.rf i = zero ∨ choices.rf i = one := by
    have hval : (choices.rf i).val = 0 ∨ (choices.rf i).val = 1 := by omega
    exact hval.imp Fin.ext Fin.ext
  have hz : (((result.metadata sameLoc value).fixed no).kind zero).isWrite = false := by decide +kernel
  have ho : (((result.metadata sameLoc value).fixed no).kind one).isWrite = false := by decide +kernel
  rcases hcases with h | h
  · rw [h, hz] at hs
    contradiction
  · rw [h, ho] at hs
    contradiction

-- Consume the activation conjunct of decoding in a concrete environment. The
-- true-arm read has no writer, so the decoded input selects the fence arm.
open Core.Dynamics hiding Program in
example (file : Core.Dynamics.Program) :
    ∃ (guard : PE) (fuel : Nat),
      Lowers (bindings result.plan.keys) result.plan.shape.guard guard result.plan.guard ∧
      evalUpdate ∅ fuel file guard ((∅ : Env).insert flag (boolean true)) = .ok (boolean false) := by
  have hg : generate [flag] 1 (expr ty) deps = some result := by
    change out = some result
    simp [result]
  have lower := (generate_exact _ _ _ _ _ hg).1
  let m := result.metadata sameLoc value
  have hm : (result.script sameLoc value).Holds (WitnessSmt.encode w) :=
    (PreexecSmt.FiniteValuations.holds_iff m (Silmaril.Logic.boolDomain result.plan.keys.length) _).mpr
      ⟨yes, Silmaril.Logic.mem_boolDomain yes,
        (WitnessSmt.script_holds_iff _ (WitnessSmt.encode_wellTyped w)
          (WitnessSmt.encode_represents w)).mpr passes⟩
  obtain ⟨guard, depth, hguard, decode⟩ := Effectful.decode_concrete lower m
  obtain ⟨v, _, _, hpass, activation⟩ := decode hm
  let j : Fin result.plan.keys.length := ⟨0, by decide +kernel⟩
  have hlen : result.plan.keys.length = 1 := by decide +kernel
  have hconst : v = fun _ => v j := by
    funext i
    apply congrArg v
    apply Fin.ext
    have hi : i.val < 1 := lt_of_lt_of_eq i.isLt hlen
    change i.val = 0
    omega
  have hv : v = yes := by
    rw [hconst] at hpass ⊢
    cases hb : v j
    · rw [hb] at hpass
      exact (fails_no _ hpass).elim
    · rfl
  subst v
  let env : Env := (∅ : Env).insert flag (boolean true)
  have he (i : Fin result.plan.keys.length) :
      env.lookup (result.plan.keys.get i) = some (boolean (yes i)) := by
    have hk : result.plan.keys.map Sym.key = [flag.key] := by decide +kernel
    have hmem := List.mem_map_of_mem (f := Sym.key) (List.mem_iff_get.mpr ⟨i, rfl⟩)
    rw [hk] at hmem
    have key := List.mem_singleton.mp hmem
    exact (congrArg (fun key => Finmap.lookup key env) key).trans (Map.lookup_insert _ _ _)
  obtain ⟨side, act, heval, harm, hid, _⟩ := (activation file env depth (Nat.le_refl _) he 1).mp
    (by decide +kernel)
  cases side with
  | false => exact ⟨guard, depth, hguard, heval⟩
  | true =>
    have hid0 : act.id = 0 := by
      have hproject := congrArg (Option.map (Option.map Preexec.Action.id)) harm
      have computed : (Effectful.arm (σ := Fin result.plan.keys.length → Bool)
          (fun path _ => CoreActionMetadata.Entries.leafAt result.generated.rows path)
          (result.plan.shape.armPath true) (result.plan.shape.arm true)).map
            (Option.map Preexec.Action.id) = some (some 0) := by decide +kernel
      exact Option.some.inj (Option.some.inj (hproject.symm.trans computed))
    exact (Nat.zero_ne_one (hid0.symm.trans hid)).elim

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.CheckedMetadata.Tests
