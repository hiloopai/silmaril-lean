module

meta import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Source.Whole.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Defs

/-! # Whole source trees for checked groups in their original scopes -/

namespace Silmaril.Logic.Lem.Datatype.Source.Whole.Tests
open Elaboration Reconstruction Reconstruction.Whole
open scoped Shallow
set_option maxRecDepth 60000

-- either.lem, lines 16–18 at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
private def files := lem_files% ["either.lem" =>
  "type either 'a 'b
  = Left  of 'a
  | Right of 'b",
  "client.lem" =>
  "open import Either
   module Nested = struct
     type row 'a = <| value : either 'a bool; flag : bool |>
   end"]

private def hol := files.standard .hol (by lem_rfl)
private def isa := files.standard .isabelle (by lem_rfl)

private def checked {t ss} (a : Standard.Linked t ss) : Bool :=
  let jobs := a.development.files.jobs
  jobs.length == 2 && jobs.all hasInductive && Development.installs a.development.files.extension

private theorem holJobs : checked hol = true := by lem_rfl
private theorem isaJobs : checked isa = true := by lem_rfl

private def mutualFiles := lem_files% ["node.lem" =>
  "type tree 'a = Tip of 'a | Join of branch
   and branch = Link of tree bool"]

private def isaNodes := mutualFiles.standard .isabelle (by lem_rfl)
private def nodes := mutualFiles.standard .hol (by lem_rfl)
private theorem indexedJob :
    nodes.prepared.groups.indexed.length = 1 ∧
    nodes.development.files.jobs.all hasInductive = true ∧
    Development.installs nodes.development.files.extension = true := by
  exact ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

private def Certifies {t ss} (a : Standard.Linked t ss) : Prop :=
  let d := a.development
  let e := d.files.extension
  let P := a.prepared.groups
  let b := eraseBuild d
  (∃ x : BatchTree (profile P .ordinary) t a.source.inputs b,
    x.Matches (alignment P .ordinary) ∧ ChainTree.erase b.chain x.files = d.order) ∧
    ∃! I, Development.Target.permitted Development.pinned e (Development.fixed _) I

private theorem certifies {t ss} (a : Standard.Linked t ss)
    (ok : a.development.files.jobs.all hasInductive = true)
    (actual : Development.installs a.development.files.extension = true) : Certifies a := by
  obtain ⟨x, m⟩ := batch .ordinary a.development rfl
    (fun _ h => inductive_group a.prepared (List.all_eq_true.mp ok _ h))
  let e := a.development.files.extension
  have pinned := inputs_restore e (Development.fixed _) (by simp [Development.fixed, Development.no_laws])
  exact ⟨⟨x, m, ChainTree.erase_eq _ _⟩, inputs e, pinned.1,
    fun I h => ((pinned_iff _ actual _ I).mp h).2⟩

private theorem checked_certifies {t ss} {a : Standard.Linked t ss} (h : checked a = true) :
    Certifies a := by
  simp only [checked, Bool.and_eq_true] at h
  exact certifies a h.1.2 h.2

private theorem holTree : Certifies hol := checked_certifies holJobs
private theorem isaTree : Certifies isa := checked_certifies isaJobs
private theorem mutualTree : Certifies nodes := certifies nodes indexedJob.2.1 indexedJob.2.2

private theorem isaMutualTree : Certifies isaNodes := certifies isaNodes (by lem_rfl) (by lem_rfl)

-- Preserve the successful preparation. A fresh preparation could accept
-- some of these signatures by allocating different carriers.
private def swapped := lem_files% ["either.lem" =>
  "type either 'a 'b = Left of 'b | Right of 'a"]
private def reversed := lem_files% ["either.lem" =>
  "type either 'a 'b = Right of 'b | Left of 'a"]
private def reordered := lem_files% ["either.lem" =>
  "type either 'a 'b
  = Left  of 'a
  | Right of 'b",
  "client.lem" => "open import Either
   module Nested = struct type row 'a = <| flag : bool; value : either 'a bool |> end"]
private def escaped := lem_files% ["either.lem" =>
  "type either 'a 'b
  = Left  of 'a
  | Right of 'b",
  "client.lem" => "open import Either
   type row 'a = <| value : either 'a bool; flag : bool |>"]
private def renamed := lem_files% ["node.lem" =>
  "type tree 'a = Tip of 'a | Join of edge
   and edge = Link of tree bool"]
private def specialized := lem_files% ["node.lem" =>
  "type tree 'a = Tip of 'a | Join of branch
   and branch = Link of tree (bool * bool)"]

private def accepts {t ss us} (a : Standard.Linked t ss) (f : Shallow.Parsed us) : Bool :=
  let p := a.prepared
  (linkFilesWith p.rules p.types p.hooks f.val).toOption.isSome

private theorem swap : accepts hol swapped = false := by lem_rfl
private theorem tags : accepts hol reversed = false := by lem_rfl
private theorem fields : accepts isa reordered = false := by lem_rfl
private theorem scope : accepts isa escaped = false := by lem_rfl
private theorem member : accepts nodes renamed = false := by lem_rfl
private def link (w : World) : Option Core.Scheme :=
  (w.lookup ["Node", "Link"]).map (·.1)

private def arrow (arg : Core.Ty 0) : Core.Ty 0 :=
  .arr (.named ⟨["Node"], "tree", 1, 0⟩ Fin.elim0 (fun _ => arg))
    (.named ⟨["Node"], "branch", 0, 0⟩ Fin.elim0 Fin.elim0)

private def hasType (a : Core.Ty 0) : Option Core.Scheme → Bool
  | some ⟨0, ty⟩ => decide (a = ty)
  | _ => false

private theorem hasType_eq {a x} (h : hasType a x = true) : x = some ⟨0, a⟩ := by
  unfold hasType at h; split at h <;> try contradiction
  cases of_decide_eq_true h; rfl

private theorem original : link nodes.development.world = some ⟨0, arrow .bool⟩ :=
  hasType_eq (by lem_rfl)

private def changed := specialized.standard .hol (by lem_rfl)

private theorem replacement :
    link changed.development.world = some ⟨0, arrow (.prod .bool .bool)⟩ :=
  hasType_eq (by lem_rfl)

-- Executable rejection of the specialization change under the original plan.
#guard !accepts nodes specialized

-- A variant in Num is still a datatype. A bare scalar declaration
-- on the same path has a separate installation policy.
private def mixedFiles := lem_files% ["num.lem" =>
  "let earlier = true
   type localtag = | First | Second
   assert later : earlier"]
private def mixed := mixedFiles.standard .hol (by lem_rfl)
private def scalarFiles := lem_files% ["num.lem" => "type natural"]
private def scalar := scalarFiles.standard .hol (by lem_rfl)

private def reads {t ss} (a : Standard.Linked t ss) (wide : Bool) : Bool :=
  let r := if wide then reader a.prepared else Datatypes.reader a.prepared
  (r.files? a.development.files rfl).isSome

private theorem onlyVariant :
    reads mixed false = false ∧ reads mixed true = true ∧ reads scalar true = false :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

private theorem mixedTree :
    ∃ x : BatchTree (Datatypes.profile mixed.prepared.groups) .hol mixed.source.inputs (eraseBuild mixed.development),
      x.Matches (Datatypes.alignment mixed.prepared.groups) :=
  (reader mixed.prepared).covers mixed.development rfl onlyVariant.2.1

end Silmaril.Logic.Lem.Datatype.Source.Whole.Tests
