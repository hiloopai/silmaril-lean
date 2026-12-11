module

public import Silmaril.Logic.Lem.Development.Targets.Equations.Defs

namespace Silmaril.Logic.Lem.Development.Target.Proofs
open Core
open Elaboration (Key World Extension Code Job Checked Admitted Namespace)
open Silmaril.Inst (Comorphism)

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Comorphism Core.institution B}
  (E : EquationCompiler c) {w v z : World}
  {k : Key} {ns : Namespace} {spec : Option Elaboration.Signature} {rhs : Surface.Expr}

-- Keep the witness while prepending the equations of any intervening installation.
@[expose] public def Records (z : World) (k : Key) (ns : Namespace)
    (spec : Option Elaboration.Signature) (rhs : Surface.Expr) (rows : List (Key × B.Sen (c.sig z.frag))) : Prop :=
  ∃ (u : World) (sig : Elaboration.Signature) (b : Checked u ns sig.params [] Fin.elim0 rhs.val sig.result)
    (tail : Extension (u.extend k sig.scheme b.term (Elaboration.Shape.exportKey u ns spec rhs sig)) z),
    u.lookup k = none ∧ Admitted u ns rhs.val spec sig b.term ∧
    z.lookup k = some ⟨sig.scheme, tail.hom _ (.inr .fresh)⟩ ∧
    (k, E.emit ((Indreln.Binders.global (F := u.frag.sum (Elaboration.single sig.scheme))
      (Sum.inr Elaboration.Single.fresh)).map tail.hom) ((b.term.map Hom.left).map tail.hom)) ∈ rows

private theorem mono {xs ys : List (Key × B.Sen (c.sig z.frag))} (h : xs ⊆ ys)
    (r : Records E z k ns spec rhs xs) : Records E z k ns spec rhs ys := by
  obtain ⟨u, s, b, tail, fresh, ok, found, mem⟩ := r
  exact ⟨u, s, b, tail, fresh, ok, found, h mem⟩

private theorem code {jobs} (a : Code w jobs v) (tail : Extension v z)
    (h : Job.definition k ns spec rhs ∈ jobs) :
    Records E z k ns spec rhs (E.equationsInto a.extension tail.hom) := by
  induction a with
  | done => cases h
  | claim _ _ ih => exact ih tail ((List.mem_cons.mp h).resolve_left (by simp))
  | install i _ _ ih =>
    apply mono E (fun _ => List.mem_append_right _)
    exact ih tail ((List.mem_cons.mp h).resolve_left (by simp))
  | defn sig b ok fresh rest ih =>
    rcases List.mem_cons.mp h with eq | hit
    · cases eq
      let f := rest.extension.comp tail
      exact ⟨_, sig, b, f, fresh.1, ok, f.lookup (c := ⟨_, .inr .fresh⟩) (by simp [World.extend]),
        List.mem_cons_self ..⟩
    · exact mono E (fun _ => List.mem_cons_of_mem _) (ih tail hit)

public theorem definition_mem {t reg fs out} (files : Elaboration.Files t reg w fs out z)
    (h : Job.definition k ns spec rhs ∈ files.jobs) :
    Records E z k ns spec rhs (E.equations files.extension) := by
  induction files with
  | nil => cases h
  | cons a rest ih =>
    rcases List.mem_append.mp h with first | later
    · exact mono E (fun _ => List.mem_append_left _) (code E a.code rest.extension first)
    · exact mono E (fun _ => List.mem_append_right _) (ih later)

end Silmaril.Logic.Lem.Development.Target.Proofs
