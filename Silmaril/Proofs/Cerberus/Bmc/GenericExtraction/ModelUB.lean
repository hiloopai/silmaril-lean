module

public import Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB.Defs
import Silmaril.Cerberus.Bmc.GenericExtraction.Thms
import Silmaril.Cerberus.Bmc.Cat.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB.Proofs

open Cat ConcreteRC11 Preexec PreexecCat

private theorem run_ub {n : Nat} (η : Env n) (r : Report n)
    (h : RC11.program.run η = .ok r) : r.ub = [("race", η.observe (RC11.matrix η "race"))] := by
  have obs := congrArg (Except.map (fun v : Report n => v.ub)) h
  change Except.ok [("race", η.observe (RC11.matrix η "race"))] = .ok r.ub at obs
  exact (Except.ok.inj obs).symm

variable {σ : Type}

theorem mem_edges_iff (p : Preexecution σ) (h : idsUnique p) (c : Candidate (ids p).length)
    (display : Bool) (s : Readout (ids p).length) (a b : Vertex p) :
    (actionId p a, actionId p b) ∈ edges p c display s ↔
      (s.guardTrue a = true ∧ (c.event a).form.showInReport display = true ∧ (c.event a).thread ≠ .initial) ∧
      (s.guardTrue b = true ∧ (c.event b).form.showInReport display = true ∧ (c.event b).thread ≠ .initial) ∧
      s.raceTrue a b = true := by
  let η : Env (ids p).length :=
    ⟨s.guardTrue, fun a => (c.event a).form.showInReport display && ((c.event a).thread != .initial),
      fun _ _ => false, fun _ _ _ => false⟩
  change (actionId p a, actionId p b) ∈ projectEdges p (η.observe s.raceTrue) ↔ _
  rw [mem_projectEdges_iff p h, Env.observe_iff]
  simp [η, and_assoc]

theorem checked_projection (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) (s : Readout (ids p).length) (r : Report (ids p).length)
    (ha : Agrees s (c.envForRC11 p v display))
    (hr : ConcreteRC11.run p v c display = .ok (.checked r)) :
    let es := edges p c display s
    (Result.checked r).classification =
      (if !r.consistent then .inconsistent else if es.isEmpty then .accepted else .undefined) ∧
    ubView (extract p v c display) =
      (if r.consistent then some ([("race", es)], es.isEmpty) else none) := by
  let η := c.envForRC11 p v display
  have hp : c.checkPartition p = true := by
    cases h : c.checkPartition p with
    | false => simp [ConcreteRC11.run, ConcreteRC11.runWith, h, Pure.pure, Except.pure] at hr
    | true => rfl
  have hw : BaseWitness.checkPreexec p v c.witness = true := by
    cases h : BaseWitness.checkPreexec p v c.witness with
    | false => simp [ConcreteRC11.run, ConcreteRC11.runWith, hp, h, Pure.pure, Except.pure] at hr
    | true => rfl
  have run : RC11.program.run η = .ok r := by
    cases h : RC11.program.run η <;>
      simp_all [ConcreteRC11.run, ConcreteRC11.runWith, Bind.bind, Except.bind, Pure.pure, Except.pure, η]
  have he : edges p c display s = projectEdges p (η.observe (RC11.matrix η "race")) := by
    unfold edges Env.observe
    simp only [ha.guard, ha.race, report_visible_eq p v c hp, η]
  have hu := run_ub η r run
  have hf : r.raceFree = (edges p c display s).isEmpty := by
    simp [Report.raceFree, hu, he, projectEdges]
  cases hc : r.consistent <;> cases he' : (edges p c display s).isEmpty <;>
    simp [Result.classification, extract, extractWith, hr, Bind.bind, Except.bind,
      hc, hf, he', ubView, hu, ← he] <;> rfl

end Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB.Proofs
