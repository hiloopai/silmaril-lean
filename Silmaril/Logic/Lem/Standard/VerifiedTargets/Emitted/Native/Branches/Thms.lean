module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Isabelle
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.HOL4
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Isabelle

/-! # Using typed native equations and checking their consistency -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
section HOL4
open Core HOL4.FromLem

variable {F : Fragment} {D : TypeModel}
  {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}

variable {I : ImportsTable F} {r : Ref F 0}

section

variable (g : Globals B F S 0) (N : HOL4.Model S) (std : @HOL4.FromLem.Standard _ D B N.families)

theorem ImportsTable.Declared.stable (x : I.Declared B S r) (use : ∀ Δ, g Δ r = x.term Δ) (Δ η) :
    Instances.hol4 g N std Δ η r = Instances.closedHOL4 g N std r :=
  Proofs.stable g N std x use Δ η

variable (K : HOL4.KernelModel O) (h : @HOL4.FromLem.Standard _ D B K.families)
  (M : @Model D F)

include h in
theorem Branch.hol4_iff (b : Branch F)
    (ok : ∀ r ∈ b.refs, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r) :
    (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 g).lower ↔ b.Holds M :=
  Proofs.hol4_iff g K h M b ok

include h in
theorem Branch.Specifies.hol4_of_agrees {base bs} (s : Branch.Specifies I M base bs)
    (ok : ∀ r ∈ I.instances, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r) :
    ∀ b ∈ bs, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 g).lower :=
  fun b hb => (b.hol4_iff g K h M (fun r hr => ok r (s.covered (List.mem_flatMap.mpr ⟨b, hb, hr⟩)))).mpr
    (((s.iff M).mpr (fun _ _ => rfl)).2 b hb)

namespace Ground
variable {α : Type} {A : α → Ty 0} (g : Globals B (fragment A) S 0)

theorem link_named [DecidableEq α] (I : ImportsTable (fragment A)) (prim : List α)
    (args : Substitutions O (fragment A)) (ok : declared B S I prim args) :
    Named (link g I prim args) I (prim.map (ref A)) :=
  Proofs.link_named g I prim args ok

include h in
theorem hol4_equations_iff {primitive base bs I} (T : @Model D (fragment A))
    (init : ∀ r ∈ base, Globals.AgreesAt g T (K.restrict S) Fin.elim0 r)
    (builtin : primitive ⊆ base) (names : Named g I primitive)
    (spec : Branch.Specifies I T base bs) :
    (∀ b ∈ bs, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 g).lower) ↔
      ∀ r ∈ I.instances, Globals.AgreesAt g T (K.restrict S) Fin.elim0 r :=
  Proofs.hol4_equations_iff K h g T init builtin names spec

end Ground
end

namespace HOL4Batch
variable {ι : Type} {D₀ : ι → TypeModel} {B₀ : ι → HOL4.FromLem.Library O} {S₀ : ι → HOL4.Signature O}
  (b : ∀ i, HOL4Batch (D₀ i) (B₀ i) (S₀ i)) (inc : ∀ i, S₀ i ≤ S)

include inc in
/-- Standard type interpretations may come from different links. Keep
the specified common families, including their values on unused operators. -/
theorem realizeAt {H : HOL4.Families O} (std : ∀ i, @HOL4.FromLem.Standard O (D₀ i) (B₀ i) H)
    (ok : ∀ i j, (b i).Compatible (b j)) :
    ∃ K : HOL4.KernelModel O, K.families = H ∧ ∀ i, (b i).Aligned K :=
  Proofs.realizeAt std b ok inc

include inc in
/-- A common visible signature rules out two different schemes at
the same qualified name. Each batch uses its own signature reduct. -/
theorem joint_iff :
    (∃ K : HOL4.KernelModel O, (∀ i, @HOL4.FromLem.Standard O (D₀ i) (B₀ i) K.families) ∧
      ∀ i, (b i).Aligned K) ↔
    (∃ H, ∀ i, @HOL4.FromLem.Standard O (D₀ i) (B₀ i) H) ∧ ∀ i j, (b i).Compatible (b j) := by
  refine ⟨fun ⟨K, h, a⟩ => ⟨⟨_, h⟩, fun i j => Proofs.compatible (inc i) (inc j) (h i) (h j) (a i) (a j)⟩, ?_⟩
  rintro ⟨⟨H, h⟩, ok⟩; obtain ⟨K, rfl, a⟩ := realizeAt b inc h ok
  exact ⟨K, h, a⟩

end HOL4Batch

/-- One interpretation, also for overlapping batches. Compatibility
includes collisions *within* each table (take i = j). -/
theorem HOL4Batch.realize {ι : Type} (b : ι → HOL4Batch D B S)
    (ok : ∀ i j, (b i).Compatible (b j)) (sep : B.Separated) :
    ∃ K : HOL4.KernelModel O, @HOL4.FromLem.Standard _ D B K.families ∧ ∀ i, (b i).Aligned K := by
  obtain ⟨H, std⟩ := realize_types sep D
  obtain ⟨K, rfl, a⟩ := realizeAt b (fun _ => le_refl S) (fun _ => std) ok
  exact ⟨K, std, a⟩

/-- A visible scheme uses all its parameters. Matching its qualified
name and result type therefore fixes the full HOL4 instance. -/
theorem HOL4Batch.compatible_of_aligned {a c : HOL4Batch D B S} {K : HOL4.KernelModel O}
    (h : @HOL4.FromLem.Standard _ D B K.families) (ha : a.Aligned K) (hc : c.Aligned K) :
    a.Compatible c :=
  HOL4Batch.Proofs.compatible (le_refl S) (le_refl S) h h ha hc

theorem HOL4Batch.realizable_iff {ι : Type} (b : ι → HOL4Batch D B S) (sep : B.Separated) :
    (∃ K : HOL4.KernelModel O, @HOL4.FromLem.Standard _ D B K.families ∧ ∀ i, (b i).Aligned K) ↔
      ∀ i j, (b i).Compatible (b j) :=
  ⟨fun ⟨_, h, a⟩ i j => compatible_of_aligned h (a i) (a j), fun ok => realize b ok sep⟩

namespace Ground
variable {α : Type} {A : α → Ty 0} {I : ImportsTable (fragment A)}
  (M : @Model D (fragment A)) (g : Globals B (fragment A) S 0) {prim}

/-- Unique qualified instances admit a joint interpretation. This
constructs a model of these equations, without imposing equations
at any other instance of a polymorphic scheme. -/
theorem realize (sep : B.Separated) (names : Named g I prim)
    (inj : Set.InjOn (fun r => (I.name r, ty B r.type)) {r | r ∈ I.instances ∧ r ∉ prim})
    (known : ∀ N : HOL4.Model S, @HOL4.FromLem.Standard _ D B N.families →
      ∀ r ∈ prim, Globals.AgreesAt g M N Fin.elim0 r) :
    ∃ K : HOL4.KernelModel O, @HOL4.FromLem.Standard _ D B K.families ∧
      ∀ r ∈ I.instances, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r := by
  let b : HOL4Batch D B S := ⟨_, I, M, g, prim, names, known⟩
  obtain ⟨K, h, same⟩ := HOL4Batch.realize (fun _ : Unit => b) (fun _ _ => b.compatible_self inj) sep
  exact ⟨K, h, same ()⟩

end Ground

variable {ss k xs} {d : Standard.Linked .hol ss}
  {α : Type} {A : α → Ty 0} (T : ClaimTable d.development.world (Ground.fragment A))
  {q : Shallow.NamedClaim d.development k} (c : T.Observation q xs)
  (g : Globals B (Ground.fragment A) S 0)
  (N : HOL4.KernelModel O) (std : @HOL4.FromLem.Standard _ d.development.world.types B N.families)

include std in
/-- A visible constant needs no assumption about its value beneath
binders. The equations and the observed consumer are lowered with
one translation and tested in the same kernel model. -/
theorem ClaimTable.hol4_branches_iff {primitive base bs}
    (init : ∀ r ∈ base, Globals.AgreesAt g T.model (N.restrict S) Fin.elim0 r)
    (builtin : primitive ⊆ base) (names : Ground.Named g T.names primitive)
    (spec : Branch.Specifies T.names T.model base bs)
    (equations : ∀ b ∈ bs, (HOL4.kernelRoom O).Sat (.mk N) (b.hol4 g).lower) :
    (HOL4.kernelRoom O).Sat (.mk N)
      (translateWith (Δ := []) g c.checked.term (fun i => i.elim0)).lower ↔ q.Holds := by
  have ok := (Ground.hol4_equations_iff N std g T.model init builtin names spec).mp equations
  exact T.hol4_iff c g N std ((Mapping.onUses_iff _ _).mpr fun r hr =>
    ok r ((Subject.claim q).uses c.checked.decoded hr))

namespace Ground
variable (B) {α : Type} {A : α → Ty 0} (I : ImportsTable (fragment A)) {primitive : List α}

theorem name_mem [DecidableEq α] {r} (hr : r ∈ I.instances ∧ r ∉ primitive.map (ref A)) :
    I.name r ∈ externalNames I primitive :=
  List.mem_map_of_mem (Proofs.external_mem I r hr)

/-- Distinct external names suffice for instance separation. -/
theorem injective [DecidableEq α] (ok : (externalNames I primitive).Nodup) :
    Set.InjOn (fun r => (I.name r, ty B r.type)) {r | r ∈ I.instances ∧ r ∉ primitive.map (ref A)} :=
  Proofs.injective B I ok

variable {B} (g : Globals B (fragment A) S 0) (K : HOL4.KernelModel O)
  (h : @HOL4.FromLem.Standard _ D B K.families) (M : @Model D (fragment A))

/-- After checking the declaration, compare its closed denotation
only once. No separate alignment at each binder depth is needed. -/
theorem initial {prim cs} (names : Named g I prim)
    (inTable : cs ⊆ I.instances)
    (known : ∀ r ∈ prim, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r)
    (ct : ∀ r ∈ cs, (Instances.closedHOL4 g (K.restrict S) h).agrees M r) :
    ∀ r ∈ prim ++ cs, Globals.AgreesAt g M (K.restrict S) Fin.elim0 r :=
  Proofs.initial I g K h M names inTable known ct

end Ground
end HOL4

open Core Lem.ToHOL
universe u
variable {D : TypeModel} {F : Fragment} {l : Layout 0} (b : Binding F l)
  {N : HOLLight.Model.{u} l.sig} (A : AtomEquiv D l Fin.elim0 N)

theorem Instances.ofSlots_ok (unique : b.refs.Nodup) : (Instances.ofSlots b A).Slots b A :=
  Proofs.ofSlots_ok b A unique

theorem Instances.ofSlots_eq (unique : b.refs.Nodup)
    (v : Instances D F) (ok : v.Slots b A) {r} (hr : r ∈ b.refs) :
    ofSlots b A r = v r :=
  Proofs.ofSlots_eq b A unique v ok hr

theorem ImportsTable.canonical_alignment (I : ImportsTable F) (locals : List (Ty 0)) (M : @Model D F) :
    ∃ E : AtomEquiv D (I.layout locals) Fin.elim0 ((I.binding locals).model M Fin.elim0),
      ∀ r ∈ I.instances, (Instances.ofSlots (I.binding locals) E).agrees M r :=
  Proofs.canonical_alignment M I locals

/-- The same standard model satisfies the premises and gives the pulled-back
slot values at every instance, including any initial instances in the table. -/
theorem ImportsTable.isabelle_exists (I : ImportsTable F) (locals : List (Ty 0))
    {M : @Model D F} {base bs} (s : Branch.Specifies I M base bs) (dom : bs.flatMap Branch.domains ⊆ locals) :
    ∃ (Z : ((Isabelle.rooms.{0} Isabelle.HOL.axioms).obj (I.layout locals).sign).Mod)
      (E : AtomEquiv D (I.layout locals) Fin.elim0 Z.obj.as.object),
      (∀ r ∈ I.instances, (Instances.ofSlots (I.binding locals) E).agrees M r) ∧
      ∀ p ∈ I.premises locals s dom, Isabelle.Pure.Valid Z.obj.as p :=
  Proofs.isabelle_exists M I locals s dom

variable {α : Type} {A : α → Ty 0} {D : TypeModel}
  (I : ImportsTable (Ground.fragment A)) (locals : List (Ty 0))
  (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (I.layout locals).sign).Mod)
  (E : AtomEquiv D (I.layout locals) Fin.elim0 N.obj.as.object)

noncomputable def Ground.repIsabelle :
    Representation (I.binding locals) (Ground.fromIsabelle I locals N E) Fin.elim0 N.obj.as.object := by
  classical
  exact Instances.representation _ E _ _ (Instances.ofSlots_ok _ E (List.nodup_dedup _))
    (fun r _ => (eval_ofRead _ r).symm)

/-- Under primitive alignment, satisfaction determines exactly the
operation table. No freely chosen functions are assigned to non-primitive slots. -/
theorem Ground.isabelle_equations_iff {base bs} {M : @Model D (Ground.fragment A)}
    (s : Branch.Specifies I M base bs) (dom : bs.flatMap Branch.domains ⊆ locals)
    (init : ∀ r ∈ base, (Instances.ofSlots (I.binding locals) E).agrees M r) :
    (∀ p ∈ I.premises locals s dom, Isabelle.Pure.Valid N.obj.as p) ↔
      ∀ r ∈ I.instances, AgreesAt (fromIsabelle I locals N E) M r := by
  rw [I.premises_iff locals _ N (repIsabelle I locals N E) s dom, ← s.iff]
  exact ⟨fun h => ⟨fun r hr => (eval_ofRead _ r).trans (init r hr), h⟩, And.right⟩

variable {ss k xs} {d : Standard.Linked .isabelle ss}
  (T : ClaimTable d.development.world (Ground.fragment A))
  {q : Shallow.NamedClaim d.development k} (c : T.Observation q xs)
  (Z : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (T.names.layout locals).sign).Mod)
  (e : AtomEquiv d.development.world.types (T.names.layout locals) Fin.elim0 Z.obj.as.object)

/-- Constructor alignment and the native equations in this model
determine the higher-order functions used in the observation. -/
theorem ClaimTable.isabelle_branches_iff {base bs} (s : Branch.Specifies T.names T.model base bs)
    (dom : bs.flatMap Branch.domains ⊆ locals) (hd : domains c.checked.term ⊆ locals)
    (init : ∀ r ∈ base, (Instances.ofSlots (T.names.binding locals) e).agrees T.model r)
    (laws : ∀ p ∈ T.names.premises locals s dom, Isabelle.Pure.Valid Z.obj.as p) :
    Isabelle.Pure.Valid Z.obj.as
      (T.names.sentence locals c.checked.term hd ((Subject.claim q).uses c.checked.decoded)) ↔ q.Holds := by
  classical
  have ok := (Ground.isabelle_equations_iff _ _ _ e s dom init).mp laws
  let R := transferSlots (Ground.repIsabelle T.names locals Z e) (fun r hr => ok r (List.mem_dedup.mp hr))
  exact (T.names.sentence_iff locals T.model Z R _ _ _).trans (iff_of_eq (congrArg (· = true) (T.value q c)))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
