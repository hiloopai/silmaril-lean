module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Contract

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Proofs
open Core Reconstruction
open Elaboration (World Scope Extension)

variable {w v : World} {d : Surface.Decl} {s : Scope} (f : Extension w v)
  {pub : Elaboration.Publication} {t : Surface.Target}

private theorem same_frame {u : World} (prior : u.frame = w.frame) (p : Whole.Plan d) :
    p.Trees u s = p.Trees w s := by
  let atFrame := fun (b : Elaboration.Frame) =>
    ∀ i (j : (p i).Index), let c := (p i).context j
      Reconstruction.Expression.Tree b.lookup s.visible c.params c.forms c.locals c.ctx
        ((Whole.operands d.val).get i).val c.type
  exact congrArg atFrame prior

theorem installed (src : GroupDeclares t w.frame s d pub v.frame) :
    Nonempty (Whole.Installation (GroupContract t) f s d pub) := by
  obtain ⟨u, ts, bs, ⟨ps, env, h⟩, g, prior, shape, active, rfl, inputs, rows, total, next⟩ := src
  obtain ⟨span, _⟩ := d
  cases shape
  let js : Jobs h g := fun i => Classical.choice (jobs rows (List.get_mem bs i))
  exact ⟨plan js, .install f js active prior inputs rows total next, cast (same_frame prior _) (trees js s)⟩

theorem aligned {C : Whole.Contract} (inc : ∀ q, GroupContract t f s d pub q → C f s d pub q)
    (std : Standard w.frame) (src : GroupDeclares t w.frame s d pub v.frame) :
    ∃ x : Whole.Installation C f s d pub, Aligned t x := by
  obtain ⟨u, ts, bs, ⟨ps, env, h⟩, g, prior, shape, active, rfl, inputs, rows, total, next⟩ := src
  obtain ⟨span, _⟩ := d
  cases shape
  let js : Jobs h g := fun i => Classical.choice (jobs rows (List.get_mem bs i))
  have auth := inc _ (.install f js active prior inputs rows total next)
  refine ⟨⟨plan js, auth, cast (same_frame prior _) (trees js s)⟩,
    .group js active prior inputs rows total next rfl (cast_heq _ _) ?_⟩
  let _ := u.types
  have st : Standard u.frame := prior.symm ▸ std
  have valid := g.extend_valid u.runtime total
  exact ⟨(equations_iff rows (N := g.extend u.runtime total) st.1 st.2 s.visible).mpr valid,
    groupTargets_iff.mpr valid⟩

private theorem qualified_one (s : Scope) (b : Binding) :
    (Spine.Ordered.Qualified.publication s b).values.length = 1 := by
  unfold Spine.Ordered.Qualified.publication
  split <;> rfl

private theorem step_one {span ts bs cs} (st : Step t w.frame s (decl span ts bs) pub v.frame cs) :
    pub.values.length = 1 := by
  rcases st with a | b | c | d | e | g | k
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := a; rfl
  · obtain ⟨_, _, o, _, _, _, rfl, _⟩ := b
    unfold Spine.Ordered.Plan.publication
    split <;> first | exact qualified_one .. | rfl
  · obtain ⟨_, _, _, _, rfl, _⟩ := c; rfl
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := d; rfl
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := e; rfl
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := g; rfl
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := k; exact qualified_one ..

theorem mutual_group {span ts bs r} (hr : w.rules = some r) (only : Governed r (.value (.recursive ts bs)))
    (multi : 1 < pub.values.length) (auth : Authorized w v s (decl span ts bs) pub) :
    GroupDeclares r.target w.frame s (decl span ts bs) pub v.frame := by
  obtain ⟨r', he, a | ⟨cs, st, _⟩⟩ := auth <;> cases Option.some.inj (he.symm.trans hr)
  · rcases only.1 _ _ _ _ _ a with h | ⟨_, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, bad, _⟩
    · exact h
    · cases bad
    · cases bad
  · have one := step_one (only.2 _ _ _ _ _ _ st)
    omega

end Silmaril.Logic.Lem.Recursion.Source.Written.Proofs
