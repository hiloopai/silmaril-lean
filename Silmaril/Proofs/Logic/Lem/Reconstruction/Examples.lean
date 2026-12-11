module

public import Silmaril.Logic.Lem.Reconstruction.Examples.Defs
public import Silmaril.Logic.Lem.Reconstruction.Thms
import Silmaril.Logic.Lem.Resolution.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Independent typing, rejection and kernel replay of a qualified import -/

namespace Silmaril.Logic.Lem.Reconstruction.Examples.Proofs
open Elaboration Core
open scoped Shallow

private theorem equation : Equation .initial world key before.visible none rhs sig (.bool true) :=
  ⟨.bool, .inl rfl, ⟨rfl, rfl⟩, fun term eq => by
    have h : term = .bool true := Term.erase_injective eq
    rw [h]; rfl⟩

private theorem firstTyped : first.Typed .hol [] lib := by
  refine ⟨by lem_rfl, rfl, by decide +kernel, ?_, ⟨equation, True.intro⟩, fun ne => (ne rfl).elim⟩
  refine Layout.step (s := before) (mid := first.finalScope) (d := lib.decls[0]'(by decide))
    (ds := []) (xs := first.jobs) (ys := []) ?_ (.done rfl rfl rfl)
  exact .value (x := ⟨span lib 4 8, "flag"⟩) (e := rhs) rfl rfl (by decide) (by decide) none

private theorem resolves : opened.visible.Resolves (components path) key :=
  .child (m := first.finalScope.exports) rfl (by lem_rfl) (.value (by lem_rfl))

private theorem seen : Lowers world opened.visible [] [] Fin.elim0 src.val .bool (.global flag) :=
  Lowers.global (w := world) (ls := []) (ps := []) (Γ := Fin.elim0) (p := path) flag rfl resolves (by lem_rfl)

private theorem secondTyped : (second (.global flag)).Typed .hol reg client := by
  refine ⟨by lem_rfl, by lem_rfl, by decide +kernel, ?_, ⟨seen, True.intro⟩, fun ne => (ne (by lem_rfl)).elim⟩
  let a := second (.global flag)
  refine Layout.step (s := incoming) (mid := opened) (d := client.decls[0]'(by decide))
    (ds := [client.decls[1]'(by decide)]) (xs := []) (ys := a.jobs) ?_ ?_
  · exact .modules (.cons (.child (by lem_rfl) (.here first.finalScope.exports)) .nil)
  · refine Layout.step (mid := a.finalScope) (xs := a.jobs) (ys := []) ?_ (.done rfl rfl rfl)
    exact .claim (x := ⟨span client 18 22, "seen"⟩) rfl (by decide)

public theorem expected : (batch (.global flag)).Typed .hol sources.val :=
  ⟨List.Perm.swap .., firstTyped, secondTyped, True.intro⟩

public theorem typed_iff (b : Linked world.frag 0 0) :
    (batch b).Typed .hol sources.val ↔ b = .global flag := by
  constructor
  · intro h
    have r : Resolved world opened.visible [] src.val (.global flag.sym) :=
      .global _ rfl resolves (by lem_rfl)
    have eq := ((r.lowers_iff rfl).mp h.2.2.1.typed.1).2
    change Inference.forget b = .global flag.sym at eq
    cases b with
    | global a =>
      obtain ⟨s, c, args⟩ := a
      cases eq
      have hargs : args = flag.args := funext fun i => Fin.elim0 i
      rw [hargs]
      rfl
    | var | bool | lam | app => cases eq
  · rintro rfl; exact expected

private def actual := (Shallow.success (Elaboration.linkFiles .hol sources.val) (by decide +kernel)).val

private theorem computed : eraseBuild actual = batch (.global flag) := by lem_rfl

private theorem agrees : actual = (batch (.global flag)).recover expected :=
  eraseBuild_injective (computed.trans ((batch (.global flag)).erase_recover expected).symm)

public theorem linked :
    Elaboration.linkSources .hol [("client.lem", "import Dep assert seen : Dep.flag"), ("dep.lem", "let flag = true")] =
      .ok ⟨sources.val, sources.property, (batch (.global flag)).recover expected⟩ := by
  rw [← agrees]
  exact Shallow.Parsed.basic_ok sources (by decide +kernel)

public theorem runs : ((batch (.global flag)).recover expected).claims.map Claim.run = [true] := by
  rw [← agrees]
  lem_rfl

end Silmaril.Logic.Lem.Reconstruction.Examples.Proofs
