module

public import OrderingModel
public import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Defs

/-! # Qualified HOL4 declarations and substitutions used by the ordering client -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
open Core HOL4.FromLem

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)

def primitive : List Op := [.neg, .equiv]

def arguments : Op → List (Core.Ty 0)
  | .ordinary => [fn, fn, .bool, .bool]
  | .nested => [mf, mf, .bool, .bool]
  | .mixed => [fn, .bool, .bool, fn]
  | .l | .r | .cross => [fn, .bool]
  | .ln | .rn => [mf, .bool]
  | .lb | .rb => [.bool, fn]
  | .maybe => [fn, fn]
  | .absent | .just => [fn]
  | .bit | .identity => [.bool]
  | _ => []

def substitutions : Ground.Substitutions O F :=
  fun r _ i => HOL4.FromLem.ty B ((arguments (Ground.op r.sym))[i.val]?.getD .bool)

def logical : Globals B F S 0
  | Δ, ⟨_, .op .neg, _⟩ => Boolean.globals B Δ (Boolean.ref .neg)
  | Δ, ⟨_, .op .equiv, _⟩ => Boolean.globals B Δ (Boolean.ref (.bin .equiv))
  | _, _ => .choice (.lam _ (.bool true))

def globals (root : String) :=
  Ground.link (logical B S) (imports false root) primitive (substitutions B)

variable {w : Elaboration.World} {root : String} (C : Client w root)

theorem builtin (N : HOL4.Model S) :
    ∀ r ∈ primitive.map ref, Globals.AgreesAt (globals B S root) (model C) N Fin.elim0 r := by
  simp only [primitive, List.map_cons, List.map_nil, List.forall_mem_cons]
  exact ⟨Boolean.operation (D := w.types) B N (Boolean.ref .neg),
    Boolean.operation (D := w.types) B N (Boolean.ref (.bin .equiv)), by simp⟩

def orderHead : HOL4.QName := ⟨"ternaryComparisons", "ordering"⟩
def sumHead : HOL4.QName := ⟨"sum", "sum"⟩

private def orderPin (fresh : O orderHead = none) : B.Pin :=
  ⟨⟨Directives.Linker.OrderingTokens.head, Datatype.Adapter.anchor⟩, orderHead,
    by decide, by decide, by decide, by decide, fresh⟩
private def sumPin (fresh : O sumHead = none) : B.Pin :=
  ⟨⟨Lem.Library.Structural.Either.head, Datatype.Adapter.anchor⟩, sumHead,
    by decide, by decide, by decide, by decide, fresh⟩

def declared (root : String) : Bool :=
  B.name ⟨Directives.Linker.OrderingTokens.head, Datatype.Adapter.anchor⟩ == orderHead &&
  B.name ⟨Lem.Library.Structural.Maybe.head, Datatype.Adapter.anchor⟩ == HOL4.FromLem.Datatype.Maybe.head &&
  B.name ⟨Lem.Library.Structural.Either.head, Datatype.Adapter.anchor⟩ == sumHead &&
  Ground.declared B S (imports false root) primitive (substitutions B)

theorem named (ok : declared B S root) :
    Ground.Named (globals B S root) (imports false root) (primitive.map ref) :=
  Ground.link_named _ _ _ _ (Bool.and_eq_true_iff.mp ok).2

def principal : HOL4.Scheme O := scheme B Sums.sig
  (by change ∀ i : Fin 4, i ∈ [0, 1, 2, 3, 0, 2, 1, 3]; decide)

private def operation (o : Op) : HOL4.Scheme O :=
  let sum : Core.Ty 2 := .named Lem.Library.Structural.Either.head Datatype.Adapter.anchor Core.Ty.param
  let opt : Core.Ty 1 := .named Lem.Library.Structural.Maybe.head Datatype.Adapter.anchor Core.Ty.param
  match o with
  | .ordinary | .nested | .mixed => principal B
  | .l | .ln | .lb => scheme B ⟨2, .arr (.param 0) sum⟩ (by change ∀ i : Fin 2, i ∈ [0,0,1]; decide)
  | .r | .rn | .rb => scheme B ⟨2, .arr (.param 1) sum⟩ (by change ∀ i : Fin 2, i ∈ [1,0,1]; decide)
  | .maybe | .cross => scheme B OptionCompare.sig (by change ∀ i : Fin 2, i ∈ [0,1,0,1]; decide)
  | .absent => scheme B ⟨1, opt⟩ (by change ∀ i : Fin 1, i ∈ [0]; decide)
  | .just | .bit => scheme B ⟨1, .arr (.param 0) opt⟩ (by change ∀ i : Fin 1, i ∈ [0,0]; decide)
  | .identity => scheme B ⟨1, .arr (.param 0) (.param 0)⟩ (by change ∀ i : Fin 1, i ∈ [0,0]; decide)
  | _ => scheme B ⟨0, ty o⟩ (fun i => i.elim0)

private def signature (root : String) : HOL4.Signature O where
  lookup q := if q.external then
    ((Op.ordinary :: initial).find? (fun o => key false root o == [q.thy,q.name])).map (operation B)
    else none
  external q _ e := by by_contra h; simp [h] at e

def distinct (root : String) : Prop :=
  ((imports false root).instances.map fun r => ((imports false root).name r, HOL4.FromLem.ty B r.type)).Nodup

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 65536 in
theorem available (client : root = "Client" ∨ root = "Altered") :
    ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O),
      B.Separated ∧ S.lookup ⟨"lem_either","either_setElemCompare"⟩ = some (principal B) ∧
      declared B S root ∧ distinct B root := by
  obtain ⟨_, B, sep, _, free⟩ := exists_library_fresh 0
  let l := orderPin B (free orderHead (by decide))
  let m := HOL4.FromLem.Datatype.Maybe.pin l.library (free _ (by decide))
  let t := sumPin m.library (free _ (by decide))
  refine ⟨_, t.library, signature t.library root, t.separated (m.separated (l.separated sep)), rfl, ?_⟩
  rcases client with rfl | rfl
  all_goals refine ⟨rfl, ?_⟩
  all_goals unfold distinct; exact of_decide_eq_true rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
