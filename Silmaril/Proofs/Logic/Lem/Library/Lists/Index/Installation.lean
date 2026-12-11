module

public import Silmaril.Logic.Lem.Library.Lists.Index.Continuation
import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! Identify the first installation and check the selected metadata without reducing the fold. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Index.Proofs
open Core Elaboration Structural Recursion.Spine
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project Index.origin
variable (isa : Bool)

def decl := file.decls.find? (fun d => d.val matches .value (.recursive ..)) |>.get (by lem_rfl)
def pub : Publication := {values := ["index"]}
def s := (job isa).1
def binding := (job isa).2
theorem found_job : (layout isa).2 = .install (s isa) decl pub :: (layout isa).2.tail :=
  by cases isa <;> lem_rfl
theorem src : decl.val = .value (.recursive .all [binding isa]) := by cases isa <;> lem_rfl
theorem pname : pub = {values := [Recursion.Source.name (binding isa)]} := by cases isa <;> lem_rfl

def partRec {t} (p : Standard.Prepared t) :
    Component (Recursion.Source.policy t) p.rules p.types :=
  let sub := Component.right (D := p.types) (a := Lists.rules t) (b := Recursion.Source.policy t) rfl
  let main : Component (Recursion.Source.policy t) p.coreRules p.types :=
    sub.trans (Component.right (a := Adapter.rules t p.types) (b := (Lists.rules t).union (Recursion.Source.policy t) rfl) rfl)
  main.trans ((Component.left (a := p.coreRules) (b := p.termRules) rfl).trans p.expressionPart)

abbrev CheckedLowering := Σ o : Origin (world isa) (s isa) (binding isa), Compiled o.arms
/-- Shape of the successful spine branch in the standard installer. -/
def install (x : CheckedLowering isa) : CheckedInstallation (world isa) (s isa) decl pub :=
  let ⟨o, q⟩ := x
  let w := world isa
  let u := q.body w.data w.lists
  let f := Extension.add w _ o.sig.scheme u o.fresh
  let p := (project isa).prepared
  let cs := [o.nil, o.cons]
  have h : Recursion.Spine.Step (Extra.Literal.target isa) w.frame (s isa) decl pub (o.world u).frame cs := by
    unfold Step
    rw [src isa]
    exact ⟨_, o.toPlan, u, rfl, (by cases isa <;> lem_rfl), pname isa, rfl, ⟨q⟩, q.implements _ _, rfl⟩
  Installation.step f (project isa).development.files.extension.rules_eq cs
    ((partRec p).declarationStep _ _ _ _ _ _ ((Recursion.Source.step_iff (src isa)).mpr (.inl h)))
    (fun _ hc => (List.mem_cons.mp hc).elim (fun e => e ▸ o.baseChecked)
      (fun g => List.mem_singleton.mp g ▸ o.stepChecked))

def lower := lowerWith (world isa) (s isa) (go isa) (binding isa)
def run :=
  let w := world isa
  let h := hooks isa
  h.runInstallKeys w rfl rfl (s isa) decl pub
    (fun ps => synthGroup w (h.runGroup w rfl rfl) (s isa).visible ps fuel)

theorem run_eq : run isa = some ((lower isa).bind fun x => .ok (install isa x)) := by cases isa <;> lem_rfl

def normalize (q : Compiled (Index.origin isa).arms) : Compiled (arms isa) :=
  cast (show Compiled (Index.origin isa).arms = Compiled (arms isa) by cases isa <;> lem_rfl) q

def site (q : Compiled (Index.origin isa).arms) := install isa ⟨Index.origin isa, q⟩

private theorem compiled_head {w s d p} (h : Hooks w.rules w.types)
    (js : List Job) (i : CheckedInstallation w s d p) (k : Nat)
    (he : h.runInstallKeys w rfl rfl s d p (fun ps => synthGroup w (h.runGroup w rfl rfl) s.visible ps k) =
      some (.ok i))
    (provided : p.provided s w i.world) :
    (compileWith k w h (.install s d p :: js)).toOption.map Sigma.fst =
      (compileWith k i.world (h.forward i.extension) js).toOption.map Sigma.fst := by
  rw [compileWith]
  simp only [he, Bind.bind, Except.bind, provided, ↓reduceDIte]
  cases compileWith k i.world (h.forward i.extension) js <;> rfl

private theorem tail_at (q : Compiled (Index.origin isa).arms) :
    let i := site isa q
    (compileWith fuel i.world ((hooks isa).forward i.extension) (layout isa).2.tail).toOption.map Sigma.fst =
      some (start isa (body isa (normalize isa q))) := by cases isa <;> lem_rfl

def buildCode := compileWith fuel (world isa) (hooks isa) (layout isa).2

theorem code_ok (q : Compiled (Index.origin isa).arms)
    (eq : lower isa = .ok ⟨Index.origin isa, q⟩) :
    (buildCode isa).toOption.map Sigma.fst = some (start isa (body isa (normalize isa q))) := by
  have hi : run isa = some (.ok (site isa q)) := by rw [run_eq, eq]; rfl
  have ok : pub.provided (s isa) (world isa) (site isa q).world = true := by cases isa <;> lem_rfl
  unfold buildCode
  rw [found_job, compiled_head _ _ (site isa q) fuel hi ok]
  exact tail_at isa q

end
end Silmaril.Logic.Lem.Library.Lists.Index.Proofs
