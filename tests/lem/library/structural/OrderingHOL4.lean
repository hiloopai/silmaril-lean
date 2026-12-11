module

public import OrderingBatch
public import OrderingDeclarations
meta import Lean.Util.CollectAxioms

/-! # Installed Either comparator equations and their consumers in HOL4 -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
open OrderingInput HOL4.FromLem
open scoped Shallow
attribute [local irreducible] linked client terms installed
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem selection : target = .hol := rfl

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)
  (K : HOL4.KernelModel O) (std : @HOL4.FromLem.Standard _ D B K.families)

def equations := ∀ b ∈ installed, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 (globals B S root)).lower
def initialValues := ∀ r ∈ base, Globals.AgreesAt (globals B S root) M (K.restrict S) Fin.elim0 r
def aligned := ∀ r ∈ I.instances, Globals.AgreesAt (globals B S root) M (K.restrict S) Fin.elim0 r

/-- Only closed values of nonlogical initial instances have to be supplied. -/
theorem of_closed (lookup : declared B S root)
    (ct : ∀ r ∈ (initial.drop 2).map ref,
      (Instances.closedHOL4 (globals B S root) (K.restrict S) std).agrees M r) :
    initialValues B S K :=
  Ground.initial I _ K std M (named B S lookup)
    (Equation.covers_subset (eq := Ground.symbolEq) rfl) (builtin B S client _) ct

include std in
theorem determined (lookup : declared B S root) (init : initialValues B S K) :
    equations B S K ↔ aligned B S K :=
  Ground.hol4_equations_iff K std _ M init (Equation.covers_subset (eq := Ground.symbolEq) rfl)
    (named B S lookup) specification

def sentence (v : Closed F .bool) :=
  (translateWith (Δ := []) (globals B S root) v (fun i => i.elim0)).lower

include std in
theorem consumers_iff (lookup : declared B S root) (init : initialValues B S K) (eqs : equations B S K)
    (v : Closed F .bool) (hv : v ∈ terms) :
    (HOL4.kernelRoom O).Sat (.mk K) (sentence B S v) ↔ verdict v = true := by
  have ok := (determined B S K std lookup init).mp eqs
  let t := translateWith (Δ := []) (globals B S root) v (fun i => i.elim0)
  have h := (t.closed_subst_ground (K.restrict S) Fin.elim0).symm.trans
    (eval_with std Fin.elim0 v ((Mapping.onUses_iff _ _).mpr fun r hr =>
      ok r (coverage (List.mem_flatMap.mpr ⟨v, hv, hr⟩))) _ (fun i => i.elim0) _ (fun i => i.elim0))
  rw [show params (K.restrict S).families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from Subsingleton.elim _ _] at h
  exact (HOL4.sat_lower K _).trans (iff_of_eq (congrArg (· = true) (eq_of_heq h)))

theorem joint :
    ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O) (K : HOL4.KernelModel O),
      S.lookup ⟨"lem_either","either_setElemCompare"⟩ = some (principal B) ∧
      declared B S root ∧ @HOL4.FromLem.Standard _ D B K.families ∧ initialValues B S K ∧ equations B S K ∧
      ∀ v ∈ terms, (HOL4.kernelRoom O).Sat (.mk K) (sentence B S v) ↔ verdict v = true := by
  obtain ⟨_, B, S, sep, scheme, ok, inj⟩ := available (root := root) (by decide +kernel)
  obtain ⟨K, std, agree⟩ := Ground.realize M (globals B S root) sep (named B S ok)
    (fun _ hx _ hy => List.inj_on_of_nodup_map inj hx.1 hy.1) (fun N _ => builtin B S client N)
  have init : initialValues B S K := fun r hr => agree r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  have eqs := (determined B S K std ok init).mpr agree
  exact ⟨_, B, S, K, scheme, ok, std, init, eqs, consumers_iff B S K std ok init eqs⟩

run_elab do
  for thm in [``joint, ``of_closed, ``determined, ``consumers_iff] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
