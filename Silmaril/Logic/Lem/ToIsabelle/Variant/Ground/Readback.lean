module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Programs
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Variant.Ground.Programs

/-! # Closed and higher-order assertions at both linked Vine signatures -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Programs
open Core Datatype.Indexed.Ground.Client
attribute [local irreducible] d Variant.Indexed.Example.d checked
variable {n : Nat} {Γ : scopes n} (ρ : @Env _ _ tw.types Fin.elim0 Γ.dst)

theorem read_bud (x : code Γ .bool) :
    run tw.runtime (read (bud x)).dst ρ = run tw.runtime x.dst ρ :=
  Proofs.read_bud ρ x

theorem read_back (flag : code Γ .bool) (xs : code Γ vine.list) :
    run tw.runtime (read (fallen flag xs)).dst ρ = false :=
  Proofs.read_back ρ flag xs

def sourceHolds (p : code Γ .bool) := (translate p.source).holds (expand (Development.runtime sw))
def targetHolds (p : code Γ .bool) := (translate p.target).holds (expand (Development.runtime tw))

theorem target_iff (p : code Γ .bool) : targetHolds p ↔ ∀ σ, run tw.runtime p.dst σ = true := by
  rw [targetHolds, satisfaction, restrict_expand]; constructor
  · exact fun h => h Fin.elim0
  · intro h δ; cases show δ = (Fin.elim0 : TyEnv 0) from funext fun i => i.elim0; exact h

theorem hit_true : sourceHolds hit ∧ targetHolds hit := by
  have h := (target_iff hit).mpr (fun σ => read_bud σ (.bool true))
  exact ⟨(client_iff hit).mp h, h⟩

theorem miss_false : ¬sourceHolds miss ∧ ¬targetHolds miss := by
  have h : ¬targetHolds miss := fun sat => Bool.false_ne_true
    ((read_back _ _ _).symm.trans ((target_iff miss).mp sat (fun i => i.elim0)))
  exact ⟨fun t => h ((client_iff miss).mpr t), h⟩

/-- The same Boolean computation using the actual linked definitions. -/
def sourceCall (x : Term sw.frag Γ.src .bool) : Term sw.frag Γ.src .bool :=
  .app (.global ⟨_, Variant.Indexed.Example.read.symbol, Fin.elim0⟩)
    (.app (.global ⟨_, Variant.Indexed.Example.bud.symbol, Fin.elim0⟩) x)

def targetCall (x : Term tw.frag Γ.dst .bool) : Term tw.frag Γ.dst .bool :=
  .app (.global ⟨_, Example.read.symbol, Fin.elim0⟩) (.app (.global ⟨_, Example.bud.symbol, Fin.elim0⟩) x)

theorem source_readback (x : code Γ .bool) :
    run sw.runtime (sourceCall x.src) (Γ.env ρ) = run sw.runtime (read (bud x)).src (Γ.env ρ) :=
  ((comparison_iff _ _ _).mp Variant.Indexed.Example.equation Fin.elim0 (fun _ => run sw.runtime x.src (Γ.env ρ))).trans
    ((x.same_bool ρ).symm.trans ((read_bud ρ x).symm.trans ((read (bud x)).same_bool ρ)))

theorem target_readback (x : code Γ .bool) :
    run tw.runtime (targetCall x.dst) ρ = run tw.runtime (read (bud x)).dst ρ :=
  ((comparison_iff _ _ _).mp Example.equation Fin.elim0 (fun _ => run tw.runtime x.dst ρ)).trans (read_bud ρ x).symm

def linkedCall (x : code Γ .bool) : code Γ .bool :=
  ⟨sourceCall x.src, targetCall x.dst, fun σ =>
    (target_readback σ x).trans (((read (bud x)).same_bool σ).trans (source_readback σ x).symm)⟩

/-- Universal closure quantifies over an arbitrary list and an arbitrary
Boolean function of that whole list, in each respective model. -/
noncomputable def inputs : scopes 2 := (Context.empty.push vine.list).push (vine.list.arr .bool)
noncomputable def applyList : code inputs .bool := Program.app (.var 0) (.var 1)
noncomputable def law : code inputs .bool :=
  Program.equal lib reg .bool .bool (linkedCall applyList) applyList

private theorem valid (σ : @Env _ _ tw.types Fin.elim0 inputs.dst) : run tw.runtime law.dst σ = true :=
  (Sugar.eval_singleton reg Fin.elim0 σ .bool (linkedCall applyList).dst (run tw.runtime applyList.dst σ)).mpr
    ((target_readback σ applyList).trans (read_bud σ applyList))

theorem higherOrder : sourceHolds law ∧ targetHolds law := by
  have h := (target_iff law).mpr valid
  exact ⟨(client_iff law).mp h, h⟩

/-- Compare concrete observations with the two sentences actually
selected by the linkers. This comparison is by evaluation. -/
def sourceClaim : Bool → Elaboration.Claim sw
  | true => Variant.Indexed.Example.hit.claim
  | false => Variant.Indexed.Example.miss.claim

def targetClaim : Bool → Elaboration.Claim tw
  | true => Example.hit.claim
  | false => Example.miss.claim

noncomputable def observed : Bool → code .empty .bool
  | true => hit
  | false => miss

private theorem observed_eval (which : Bool) (σ : @Env _ _ tw.types Fin.elim0 (Context.empty (D := sw.types) (J := tw.types)).dst) :
    run tw.runtime (observed which).dst σ = which := by
  cases which
  · exact read_back _ _ _
  · exact read_bud σ (.bool true)

theorem claim_readback (which : Bool) (σ : @Env _ _ tw.types Fin.elim0 (Context.empty (D := sw.types) (J := tw.types)).dst) :
    run sw.runtime (observed which).src (Context.empty.env σ) = (sourceClaim which).run ∧
      run tw.runtime (observed which).dst σ = (targetClaim which).run := by
  rw [← (observed which).same_bool, observed_eval]; cases which
  · exact ⟨Variant.Indexed.Example.miss_false.symm, Example.miss_false.symm⟩
  · exact ⟨Variant.Indexed.Example.hit_holds.symm, Example.hit_holds.symm⟩

private theorem run_claim {w : Elaboration.World} (p : Elaboration.Claim w) (σ : @Env 0 0 w.types Fin.elim0 Fin.elim0) :
    run w.runtime p.term σ = p.run := congrArg (run w.runtime p.term) (funext fun i => i.elim0)

/-- Pair the actual checked Core bodies of the two linked assertions. -/
def parsed (which : Bool) : code .empty .bool :=
  ⟨(sourceClaim which).term, (targetClaim which).term, fun σ => by
    have h := claim_readback which σ
    have e := h.2.symm.trans (((observed which).same_bool σ).trans h.1)
    exact (run_claim _ σ).trans (e.trans (run_claim _ _).symm)⟩

theorem parsed_iff (which : Bool) :
    (translate (Development.assertion (targetClaim which))).holds (expand (Development.runtime tw)) ↔
    (translate (Development.assertion (sourceClaim which))).holds (expand (Development.runtime sw)) :=
  client_iff (parsed which)

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Programs
