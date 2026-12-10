module

public import Silmaril.Logic.Lem.Reconstruction.Recover
import Silmaril.Proofs.Logic.Lem.Reconstruction.Recover

/-! # From independently typed file bodies to the original linker datatypes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction
open Core Elaboration
variable {w v : World} {ns : Namespace} {e : Surface.ExprNode} {jobs : List Job}

@[simp] theorem Matrix.erase_recover (b : Matrix w.frag) (h : b.Typed w ns e) :
    eraseMatrix (b.recover h) = b := Proofs.erase_matrix b h

@[simp] theorem recover_matrix (b : ClaimBody w ns e) :
    (eraseMatrix b).recover (matrix_typed b) = b := Proofs.recover_matrix b

@[simp] theorem Script.erase_recover (s : Script w jobs v) (h : s.Typed) :
    eraseCode (s.recover h) = s := Proofs.erase_code s h

@[simp] theorem recover_code (c : Code w jobs v) :
    (eraseCode c).recover (code_typed c) = c := Proofs.recover_code c

theorem Script.names_recover (s : Script w jobs v) (h : s.Typed) (rs) :
    NameRestriction.CodeOK rs (s.recover h) ↔ s.Names rs := by
  rw [← code_names, Script.erase_recover]

variable {t : Surface.Target} {reg out : Registry} {f : Surface.File} {fs : List Surface.File}

def File.recover (a : File w v) (h : a.Typed t reg f) : TypedFile t reg w f v :=
  ⟨a.name, h.named, h.fresh, h.ready, a.finalScope, a.jobs, h.layout, a.script.recover h.typed,
    fun ne => ⟨(a.script.names_recover h.typed _).mpr (h.names ne).1, (h.names ne).2⟩⟩

@[simp] theorem File.register_recover (a : File w v) (h : a.Typed t reg f) :
    (a.recover h).register = a.register reg := rfl

@[simp] theorem File.erase_recover (a : File w v) (h : a.Typed t reg f) : eraseFile (a.recover h) = a := by
  cases a; simp only [eraseFile, File.recover, Script.erase_recover]

@[simp] theorem recover_file (a : TypedFile t reg w f v) : (eraseFile a).recover (file_typed a) = a := by
  cases a; simp only [eraseFile, File.recover, recover_code]

def Chain.recover {reg w fs out v} (s : Chain reg w fs out v) (h : s.Typed t) :
    Files t reg w fs out v :=
  match s, h with
  | .nil reg w, _ => .nil reg w
  | .cons a rest, h => .cons (a.recover h.1) (rest.recover h.2)

/-- A candidate scheduling of all inputs. The order can be supplied
independently of the priority algorithm. -/
structure Batch (reg : Registry) (w : World) where
  order : List Surface.File
  exports : Registry
  world : World
  chain : Chain reg w order exports world

def Batch.Typed (t : Surface.Target) (inputs : List Surface.File) (b : Batch reg w) : Prop :=
  inputs.Perm b.order ∧ b.chain.Typed t

def eraseBuild (d : Build t reg w fs) : Batch reg w :=
  ⟨d.order, d.exports, d.world, eraseFiles d.files⟩

theorem build_typed (d : Build t reg w fs) : (eraseBuild d).Typed t fs :=
  ⟨d.perm, files_typed d.files⟩

def Batch.recover (b : Batch reg w) (h : b.Typed t fs) : Build t reg w fs :=
  ⟨b.order, h.1, b.exports, b.world, b.chain.recover h.2⟩

def Batch.append (a : Batch reg w) (b : Batch a.exports a.world) : Batch reg w :=
  ⟨a.order ++ b.order, b.exports, b.world, a.chain.append b.chain⟩

end Silmaril.Logic.Lem.Reconstruction
