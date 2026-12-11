module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Branches.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.HOL4

/-! # Linking the declared ordering operations in HOL4 -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core HOL4.FromLem
variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)
  {D : TypeModel}

namespace Order

def primitive : List Op := [.both]

/-- Keep both eliminators and all three constructors named. -/
def declaredGlobals : Globals B fragment S 0 :=
  Ground.link (globals (fun _ _ => .choice (.lam _ (.bool true)))) (table false) primitive (fun _ _ _ => .bool)

variable (e : X D ≃ ToIsabelle.Basic.Order.carrier.{0}.val) (N : HOL4.Model S)

theorem nativeLogic : ∀ r ∈ primitive.map ref, Globals.AgreesAt (declaredGlobals B S) (model e) N Fin.elim0 r := by
  simp only [primitive, List.map_cons, List.map_nil, List.forall_mem_singleton]
  exact Boolean.operation (D := D) B N (Boolean.ref (.bin .conj))

/-- Check the qualified type operator as well as each visible scheme
at the Boolean instance selected by the prover. -/
def declared : Bool :=
  B.name ⟨Directives.Linker.OrderingTokens.head, Datatype.Adapter.anchor⟩ == ⟨"ternaryComparisons", "ordering"⟩ &&
    Ground.declared B S (table false) primitive (fun _ _ _ => .bool)

variable (lookup : declared B S)

include lookup in
theorem named : Ground.Named (declaredGlobals B S) (table false) (primitive.map ref) :=
  Ground.link_named _ _ _ _ (Bool.and_eq_true_iff.mp lookup).2

include lookup in
theorem consistent (sep : B.Separated) :
    ∃ K : HOL4.KernelModel O, @HOL4.FromLem.Standard _ D B K.families ∧
      ∀ r ∈ (table false).instances, Globals.AgreesAt (declaredGlobals B S) (model e) (K.restrict S) Fin.elim0 r :=
  Ground.realize _ _ sep (named B S lookup) (Ground.injective B _ (by decide +kernel)) (fun N _ => nativeLogic B S e N)

variable {ss k xs} {d : Standard.Linked .hol ss} {L : Inputs d.development.world}
  {q : Shallow.NamedClaim d.development k} (c : (reader d L).Observation q xs)
  (K : HOL4.KernelModel O) (h : @HOL4.FromLem.Standard _ d.development.world.types B K.families)

include lookup in
/-- No semantic hypothesis on a defined function. The declarations
are checked at their qualified names in S, and K satisfies the
closed equations at the same instances as the given consumer. -/
theorem declared_iff
    (ct : ∀ r ∈ ctors, (Instances.closedHOL4 (declaredGlobals B S) (K.restrict S) h).agrees (model L.view) r)
    (eqs : ∀ b ∈ equations false, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 (declaredGlobals B S)).lower) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) (declaredGlobals B S) c.checked.term (fun i => i.elim0)).lower ↔ q.Holds :=
  ClaimTable.hol4_branches_iff (reader d L) c _ K h (Ground.initial _ _ K h _ (named B S lookup)
    (Equation.covers_subset (eq := Ground.symbolEq) rfl) (nativeLogic B S L.view _) ct)
    (List.subset_append_left ..) (named B S lookup) (specifies L.view false) eqs

end Order
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
