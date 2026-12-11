module

import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Thms
meta import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Thms
import Silmaril.Logic.Lem.Surface.Defs
meta import Silmaril.Logic.Lem.Surface.Defs

/-! # Omitting a mapped child can change the least relation -/

namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Tests
open Core Generation

private abbrev sig : Signature 0 1 := fun _ => ⟨1, fun _ => .bool⟩
private abbrev atom (x : Bool) : Atom Data.fragment sig (Fin.elim0 : Ctx 0 0) :=
  ⟨0, fun _ => .bool x⟩

private def rules : Block Data.fragment sig where
  names _ := "R"
  rules := [⟨"base", ⟨0, Fin.elim0⟩, .test (.bool true), atom true⟩,
            ⟨"next", ⟨0, Fin.elim0⟩, .call (atom true), atom false⟩]
  wf := by decide

private def demands (wanted : Bool) : Generation.Mapped.Demands .unit Fin.elim0 rules :=
  fun k _ => if k.val == 0 then [] else [⟨0, fun _ => wanted⟩]

private instance compare : DecidableEq (Fin 1 → Bool) :=
  fun x y => decidable_of_iff (∀ i, x i = y i) funext_iff.symm

@[instance_reducible] private def eqs : EqualArgs .unit sig Fin.elim0 := fun _ => compare

private def base (wanted : Bool) : Generation.Mapped.Certificate (demands wanted) 0 :=
  .node ⟨0, by decide⟩ (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)

private def next (wanted : Bool) : Generation.Mapped.Certificate (demands wanted) 0 :=
  .node ⟨1, by decide⟩ (fun j => j.elim0)
    (fun j => Fin.cases (base wanted) (fun t => t.elim0) j)
    (fun j => Fin.cases (base wanted) (fun t => t.elim0) j)

private def result (wanted : Bool) : Option Bool :=
  (Generation.Mapped.verify (@Data.model .unit) (demands wanted) eqs (next wanted)).map (· 0)

example : result true = some false := by decide +kernel
example : result false = none := by decide +kernel

private def unchecked : Option Bool :=
  (Generation.check (@Data.model .unit) eqs
    (Generation.Mapped.forget (demands false) (next false))).map (· 0)

example : unchecked = some false := by decide +kernel

-- The failed comparison above is decisive here because this family
-- excludes false and satisfies every clause, including the demand.
private def onlyTrue : Relations .unit sig Fin.elim0 := fun _ => {xs | xs 0 = true}

private theorem closed : Generation.Mapped.Closed (@Data.model .unit) (demands false) onlyTrue := by
  rintro ⟨_ | _ | k, hk⟩ ρ _ req
  · rfl
  · exact req ⟨0, fun _ => false⟩ (List.mem_singleton_self _)
  · exact (by change k+2 < 2 at hk; omega)

example : (fun _ => false) ∉ Generation.Mapped.denotes (@Data.model .unit) (demands false) 0 :=
  fun h => Bool.noConfusion (h onlyTrue closed)

-- Exercise the source operand check before requiring a library model.
private def context : Context Elaboration.World.initial [] sig :=
  { visible := .mk [] [] [], names := fun _ => "R", blocked := [], noModes := true }

private def read (call : String) : Bool :=
  let src := "indreln [R : bool -> bool] r : forall xs. " ++ call ++ " ==> R true"
  let test : Option Bool := do
    let f ← (Surface.parseFile src).toOption
    let [⟨_, .relations _ _ [r]⟩] := f.decls | none
    let go : Reader _ context.visible := fun ps ls Γ e hint =>
      Elaboration.synthGroup .initial (fun _ _ _ _ _ _ _ _ _ => none) context.visible ps 32 ls Γ
        (fun _ => none) e hint none
    let v ← (readEach context go ["xs"] (fun _ => .list .bool) r.premise).toOption
    return v.isSome
  test.getD false

private def mapped := "List.all (fun b -> b) (List.map (fun x -> R x) xs)"

#guard read mapped
#guard [("R x", "R (R x)"), ("R x", "R"), ("R x", "R xs"), ("R x", "R y"),
  ("x -> R x", "R -> R R"), ("b -> b", "b -> false"), ("List.all", "Other.all")].all
  fun (a,b) => !(read (mapped.replace a b))

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Tests
