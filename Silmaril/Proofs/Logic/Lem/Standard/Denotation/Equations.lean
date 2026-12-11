module

public import Silmaril.Logic.Lem.Standard.Denotation.Source.Defs
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Source

namespace Silmaril.Logic.Lem.Standard.Denotation.Proofs
open Core Elaboration Development.Target CrossTarget.Scheduled

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c) {w y z : World}

-- Every history row at a key is justified by the original binding.
-- A replacement updates only the preferred expansion.
private theorem row (e : Extension w y) (tail : Extension y z)
    (N : B.Mod (c.sig z.frag)) (r : Key × B.Sen (c.sig z.frag))
    (mem : r ∈ E.equationsInto e tail.hom) (h : EquationsAt z r.1 (c.mod _ N)) :
    (B.I.obj (c.sig z.frag)).Sat N r.2 := by
  induction e with
  | id | install | replace | note => cases mem
  | comp f g ih jh =>
    rcases List.mem_append.mp mem with left | right
    · exact ih (g.comp tail) left
    · exact jh tail right
  | add w k s b fresh group =>
    cases List.mem_singleton.mp mem
    let M : Interpretation z.frag := c.mod _ N
    let _ := M.types
    have key := tail.lookup (k := k) (c := ⟨s, .inr .fresh⟩) (by simp [World.extend])
    have saved : Stored (w.extend k s b group) k (s := s) (b.map Hom.left) := World.saves w k s b
    have eq := h _ _ _ key (saved.map tail)
    erw [E.sat, Lem.ToHOL.equation_map]
    apply (Lem.ToHOL.family.plain.sat_map tail.hom M _).mpr
    apply (Development.definition_iff (Elaboration.define b) (M.reduct tail.hom) s .fresh).mpr
    funext δ
    exact (congrFun eq δ).trans ((Term.eval_map tail.hom M.terms δ _ _).trans
      (Term.eval_map Hom.left (M.terms.reduct tail.hom) δ b _))

variable {t : Surface.Target} {ss : Sources} (d : CrossTarget.Spine t ss) {k : Key}

open Reconstruction.Expression in
public theorem ordinary {ns spec rhs} (job : Job.definition k ns spec rhs ∈ d.jobs) :
    ∃ (w : World) (sig : Elaboration.Signature) (b : Checked w ns sig.params [] Fin.elim0 rhs.val sig.result)
      (_ : Elaboration.Admitted w ns rhs.val spec sig b.term) (_ : w.lookup k = none)
      (_ : Extension (w.extend k sig.scheme b.term (Shape.exportKey w ns spec rhs sig)) d.world)
      (tree : Derivation w ns sig.params [] Fin.elim0 rhs.val sig.result),
      tree.Valid ∧ tree.emit Installed.code = b.term := by
  obtain ⟨w, sig, b, tail, fresh, ok, _⟩ := hol.definition_mem d.development job
  obtain ⟨tree, valid, eq⟩ := checked_tree b
  exact ⟨w, sig, b, ok, fresh, tail, tree, valid, eq⟩

public theorem admitted (P : Development.InstallPolicy) (C : Development.Contract (World.start d.policy d.types).frag)
    (N : Interpretation d.world.frag) (h : N ∈ (Development.linked d.development P C).contract.admitted)
    (clause : Clause d k) (laws : clause.laws N) : clause.holds N :=
  (clause_iff clause N laws).mp (fun _ _ _ key saved =>
    stored P d.development.files.extension C rfl key saved h)

open VerifiedTargets in
public theorem admission (P : Development.InstallPolicy) (C : Development.Contract (World.start d.policy d.types).frag)
    (use : ∀ k, Option (Clause d k)) (N : B.Mod (c.sig d.world.frag))
    (laws : ∀ k r, use k = some r → r.laws (c.mod _ N)) :
    let e := d.development.files.extension
    let M := c.mod d.world.frag N
    M ∈ (Development.linked d.development P C).contract.admitted ↔
      permitted P e C (M.reduct (includeImports e)) ∧
      (∀ k r, use k = some r → r.holds M) ∧
      (∀ entry ∈ E.equations e, use entry.1 = none → (B.I.obj (c.sig d.world.frag)).Sat N entry.2) := by
  let e := d.development.files.extension
  have criterion := E.admitted_iff P e C N
  constructor
  · intro h
    obtain ⟨all, allowed⟩ := criterion.mp h
    exact ⟨allowed, fun k r hr => admitted d P C _ h r (laws k r hr), fun r hr _ => all r hr⟩
  · rintro ⟨allowed, src, rest⟩
    refine criterion.mpr ⟨fun r hr => ?_, allowed⟩
    cases pick : use r.1 with
    | none => exact rest r hr pick
    | some clause =>
      exact row E e (.id _) N r hr ((clause_iff clause _ (laws _ _ pick)).mpr (src _ _ pick))

end Silmaril.Logic.Lem.Standard.Denotation.Proofs
