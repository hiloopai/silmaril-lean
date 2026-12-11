module

public import Silmaril.Logic.Lem.Shallow.Sized.Check
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Preservation
public import Silmaril.Logic.Lem.Shallow.Reading

/-! # Source readings, institutional satisfaction and native targets for all-size claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Sized
open Elaboration Core

variable {t : Surface.Target} {ss more : Sources} {d : Standard.Linked t ss}
  (file : File (more := more) d)

/-- When there is no leading universal, the original expression, including
every existential binder and operand, is the entire matrix. -/
theorem Closes.retained {ns e ps ls b} (h : Closes ns e ps ls b) (head : leadingUniversal e = none) :
    ls = [] ∧ b.val = e := by
  have scope := h.scope
  generalize eq : ls.map Prod.fst = xs, body : b.val = matrix at scope
  cases scope <;> simp_all

theorem File.origin {q : Claim d.development.world} (mem : q ∈ file.claims) :
    ∃ path ts n, Occurs (.claim q.kind ts n q.source) [file.name] file.source.decls path ∧
      q.key = path ++ [n.val] ∧ selected t (claimTargets q.kind ts) = true :=
  file.trace.selected.property.claim_origin (file.jobs ▸ List.mem_map_of_mem (f := Claim.job) mem)

theorem File.claimed {path kind ts n e}
    (occ : Occurs (.claim kind ts n e) [file.name] file.source.decls path)
    (on : selected t (claimTargets kind ts) = true) :
    ∃ q ∈ file.claims, q.key = path ++ [n.val] ∧ q.kind = kind ∧ q.source = e := by
  obtain ⟨_, mem⟩ := file.trace.selected.property.claimed occ on
  obtain ⟨q, h, eq⟩ := List.mem_map.mp (file.jobs.symm ▸ mem)
  exact ⟨q, h, (Job.claim.inj eq).1, (Job.claim.inj eq).2.2⟩

theorem File.found {k q} (h : file.lookup k = some q) : q ∈ file.claims ∧ q.key = k :=
  ⟨List.mem_of_find?_eq_some h, eq_of_beq (List.find?_some (p := fun x : Claim _ => x.key == k) h)⟩

namespace Claim
universe u v

variable {w : World} {T : TypeModel} (q : Claim w)

open Numeric.Source.Meaning Reconstruction.Expression in
/-- One intrinsic reading of the unchanged matrix at each size agrees
with symbolic evaluation for every pointed type and local environment. -/
theorem reads (hd : w.types = Numeric.Vector.types T) (ν : Numeric.Assignment q.body.params.sizes.length) :
    Reads w.lookup q.scope (w.runtimeAt hd) (unrestricted ν)
      (values (w := w.frame) (ns := q.scope) hd (unrestricted ν) (fun _ => noForms))
      q.body.locals q.body.matrix.val q.body.checked.term :=
  read_plain (w := w.frame) hd (unrestricted ν) q.body.checked.lowers

/-- In a varying interpretation the data and vector symbols must still
have their standard meanings. Other symbols may vary. -/
theorem ground_iff (M : @Model (Numeric.Vector.types T) w.frag)
    (data : letI := Numeric.Vector.types T; M.reduct w.data = Data.model)
    (v : @Pattern.Includes (Numeric.Vector.types T) _ _ M (Numeric.Vector.model T))
    (ν : Numeric.Assignment q.body.params.sizes.length) :
    letI := Numeric.Vector.types T
    (q.ground v.hom ν).holds ⟨_, M⟩ ↔ ∀ δ ρ, q.body.checked.term.eval M ν (unrestricted ν) δ ρ = true := by
  let _ := Numeric.Vector.types T
  exact forall_congr' fun δ => forall_congr' fun ρ =>
    iff_of_eq (congrArg (· = true) (q.body.checked.term.eval_lower ⟨w.data, data⟩ v ν (unrestricted ν) δ ρ))

/-- A family can be used as a set of premises in the existing
institution. Satisfaction uses one model for the entire range. -/
theorem models_iff (V : Hom Numeric.Vector.fragment w.frag) (M : Interpretation w.frag) :
    M ∈ (Core.plain.room w.frag).modelsOf (q.sentences V) ↔ ∀ ν, (q.ground V ν).holds M :=
  ⟨fun h ν => h _ ⟨ν, rfl⟩, fun h _ ⟨ν, eq⟩ => eq ▸ h ν⟩

/-- Consequence in a development contract, with any source premises
(including ranges of other claim families). Reflection requires expansion
of the admitted models, as for individual sentences. -/
theorem entails_iff {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}
    (c : Silmaril.Inst.Comorphism Core.institution B) (S : Development.Signature)
    (cover : S.contract.admitted ⊆ Set.range (c.mod S.frag))
    (p : Claim S.world) (V : Hom Numeric.Vector.fragment S.frag) (ps : Set (Sentence S.frag)) :
    (∀ ν, (Development.plain.room S).Entails ps (p.ground V ν)) ↔
    ∀ ν, ((Development.Target.plain c).room S).Entails (c.sen S.frag '' ps) (c.sen S.frag (p.ground V ν)) :=
  forall_congr' fun ν => Development.Target.entails_iff c S ps (p.ground V ν) cover

theorem runtime_at {D : TypeModel} (hd : w.types = D) :
    Development.runtime w = ⟨D, w.runtimeAt hd⟩ := by cases hd; rfl

theorem data_at {D r} (hr : w.rules = some r) (hd : w.types = D) :
    @Model.reduct D _ _ w.data (w.runtimeAt hd) = @Data.model D := by
  cases hd; exact w.dataLaw (by rw [hr]; rfl)

variable (hd : w.types = Numeric.Vector.types T)

open Numeric.Source.Meaning Reconstruction.Expression in
/-- Direct meaning of the selected intrinsic reading of each original
matrix. The lexical reindexing `env` is an equivalence. -/
def sourceAt : Prop :=
  letI := Numeric.Vector.types T
  ∀ ν δ ρ, ((q.reads hd ν).choose).denote (w.runtimeAt hd) δ
    (direct (unrestricted ν) (values (w := w.frame) (ns := q.scope)
      hd (unrestricted ν) (fun _ => noForms)) δ) (env ν δ q.body.locals ρ) = true

theorem sourceAt_iff : q.sourceAt hd ↔ q.holdsAt hd :=
  forall_congr' fun ν => forall_congr' fun δ => forall_congr' fun ρ =>
    iff_of_eq (congrArg (· = true) ((q.reads hd ν).choose_spec δ ρ))

theorem curriedAt_eq : q.curriedAt hd = q.holdsAt hd := by
  simp only [curriedAt, allArgs_iff]
  rw [nativeModel_eq w hd]; rfl

variable {r : Rules} (op : Numeric.Adapter.Operations T w r)

def groundAt :=
  letI := Numeric.Vector.types T
  q.ground op.vec.hom

theorem holdsAt_iff : q.holdsAt op.types ↔ ∀ ν, (q.groundAt op ν).holds (Development.runtime w) := by
  rw [runtime_at op.types]
  exact forall_congr' fun ν => (q.ground_iff _ (data_at op.policy op.types) op.vec ν).symm

variable (d : Standard.Linked t ss) (p : Claim d.development.world)

def SourceHolds : Prop := p.sourceAt (operations d).types

theorem source_iff : p.SourceHolds d ↔ p.Holds d := p.sourceAt_iff (operations d).types

def atSize := p.groundAt (operations d)

theorem holds_iff : p.Holds d ↔ ∀ ν, (p.atSize d ν).holds (Development.runtime d.development.world) :=
  p.holdsAt_iff (operations d)

theorem curried_eq : p.curried d = p.Holds d := p.curriedAt_eq (operations d).types

theorem viaCurried {P : Prop} (hp : P) (eq : p.curried d = P) : p.Holds d :=
  (p.curried_eq d).mp (eq.mpr hp)

/-- All target components share one interpretation. -/
def targetTruth {F : Fragment} (M : Interpretation F) (s : Sentence F) : Prop :=
  ToHOL.family.holds M (ToHOL.sentence s) ∧
  (∀ V, HOL4.FromLem.Family.family.holds M (HOL4.FromLem.Family.sentence V s)) ∧
  (ToIsabelle.translate s).holds (ToIsabelle.expand M)

theorem targetTruth_iff {F : Fragment} (M : Interpretation F) (s : Sentence F) :
    targetTruth M s ↔ s.holds M := by
  simp only [targetTruth, ToHOL.sat_iff, HOL4.FromLem.Family.sat_iff, ToIsabelle.satisfaction, ToIsabelle.restrict_expand]
  exact ⟨And.left, fun h => ⟨h, fun _ => h, h⟩⟩

def Targets : Prop := ∀ ν, targetTruth (Development.runtime d.development.world) (p.atSize d ν)

theorem targets_iff : p.Targets d ↔ p.Holds d :=
  (forall_congr' fun _ => targetTruth_iff _ _).trans (p.holds_iff d).symm

end Claim
end Silmaril.Logic.Lem.Shallow.Sized
