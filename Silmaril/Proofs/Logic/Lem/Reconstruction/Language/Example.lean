module

public import Silmaril.Logic.Lem.Reconstruction.Language.Example
public import Silmaril.Logic.Lem.Reconstruction.Language.Run
import Silmaril.Logic.Lem.Reconstruction.Language.Empty
import Silmaril.Logic.Lem.Reconstruction.Language.Ordinary
import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Emit
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Realizing the selected inline installation and the unchanged qualified read -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Example.Proofs
open Core Elaboration
open Examples (client path src key sig)
open scoped Shallow

public theorem result {D : TypeModel} {I : Language.Basis D} {A B ls}
    (h : linked.Models I A B ls) :
    B.plain _ flag.sym = (fun _ => true) ∧ ls = [(["Client", "seen"], True)] := by
  obtain ⟨C, xs, ys, left, right, rfl⟩ := h
  obtain ⟨F, _, ⟨_, defined⟩, ⟨rfl, rfl⟩, rfl⟩ := left
  obtain ⟨_, _, _, checked, ⟨rfl, rfl⟩, rfl⟩ := right
  obtain ⟨_, _, rfl, ⟨rfl, rfl⟩, rfl⟩ := checked
  change F.plain _ flag.sym = (fun _ => true) at defined
  refine ⟨defined, ?_⟩
  change [(["Client", "seen"], ∀ δ ρ, Demand.denote test.val I.inputs F δ ρ = true)] = _
  have yes : ∀ δ ρ, Demand.denote test.val I.inputs F δ ρ = true := by
    intro δ ρ
    exact congrFun defined _
  rw [eq_true yes]

private abbrev w := World.start (Directives.Linker.rules .hol) .unit
private abbrev v := w.extend key sig.scheme (.bool true)
private def start : Language.Symbols {} w := Symbols.empty w

private def endMap : Language.Symbols store v := start.extend key sig.scheme (.bool true) rfl

private def bodies : Plan.Emissions installed.terms start :=
  Fin.cases (fun _ => ⟨.bool, rfl⟩) fun i => i.elim0

private def readFlag : Emission test endMap :=
  ⟨.global (ps := []) (ls := []) (Γ := Fin.elim0) (p := path) flag rfl resolves (store.symbol flag.sym), rfl⟩

private def body : Checked w before.visible sig.params [] Fin.elim0 value.val sig.result :=
  Settings.implementation (d := decl) (operand := value) (sig := sig) rfl .here bodies trivial

private def impl : CheckedInstallation w before decl pub :=
  ⟨v, .add w key sig.scheme body.term rfl,
    Settings.template_fresh (D := .unit) (sig := sig) (.refl _) rfl body template (Nat.zero_le _) rfl (.inl rfl)⟩

private def provide : Code w first.jobs v := .install impl (by lem_rfl) (.done v)

private def assertion : Code v second.jobs v :=
  .claim (.concrete ⟨readFlag.code, readFlag.lowers trivial⟩) (.done v)

private def depFile : TypedFile .hol [] w lib v :=
  supplier.lower provide rfl fun h => (h rfl).elim

private def clientFile : TypedFile .hol reg v client v :=
  consumer.lower assertion rfl fun h => (h (by lem_rfl)).elim

public def files : Files .hol [] (World.start (Directives.Linker.rules .hol) .unit) linked.order exports
    ((World.start (Directives.Linker.rules .hol) .unit).extend key sig.scheme (.bool true)) :=
  .cons depFile (.cons clientFile (.nil _ _))

private theorem realized (I : Language.Basis .unit) :
    installed.Realized I impl.extension start endMap bodies v.runtime := by
  constructor
  · intro i ν
    obtain rfl : i = (0 : Fin 1) := Fin.eq_zero i
    exact ⟨rfl, rfl, trivial⟩
  · exact Symbols.definition endMap rfl flag.sym.property

private theorem depStep (I : Language.Basis .unit) :
    Transition I rfl start endMap (.install installed) (.done v) provide :=
  .install bodies (realized I)

private theorem clientStep (I : Language.Basis .unit) :
    Transition (t := .hol) I rfl endMap endMap
      (.claim (ds := ⟨[], Fin.elim0⟩) (.written .closed .nil) rfl test) (.done v) assertion :=
  .concrete readFlag trivial rfl ⟨rfl, rfl, trivial⟩

public theorem realizes (I : Language.Basis .unit) : ∃ f b, History I rfl f b linked.files files := by
  refine ⟨start, endMap, ?_⟩
  refine History.cons (a := selection) (first := depFile) (x := supplier) (b := endMap) rfl ?_ ?_
  · exact .step (depStep I) .done
  · exact History.cons (a := selection) (first := clientFile) (x := consumer) (b := endMap)
      rfl (.step (clientStep I) .done) .nil

public abbrev build := linked.lower files

public theorem runs : build.order = linked.order ∧ build.exports = exports ∧ build.claims.map Claim.run = [true] :=
  ⟨rfl, rfl, rfl⟩

public theorem needs_equation :
    ∃ M : Interpretation build.world.frag,
      M.reduct build.files.extension.hom = Lem.Development.runtime (World.start (Directives.Linker.rules .hol) .unit) ∧
      ∃ q ∈ build.obligations, ¬q.sentence.holds M := by
  let wrong : Interpretation v.frag :=
    ⟨.unit, (w.extend key sig.scheme (.bool false)).runtime⟩
  refine ⟨wrong, rfl, build.obligations[0]'(by decide), List.getElem_mem .., ?_⟩
  intro h
  exact Bool.noConfusion (h Fin.elim0 (fun i => i.elim0))

end Silmaril.Logic.Lem.Reconstruction.Language.Example.Proofs
