module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.NatMatch.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Standard
public import Silmaril.Logic.Lem.Shallow.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Targets.Native.NatMatch.Source

/-! # Native equations of particular linked declarations -/

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Elaboration (World Scope Extension Job)
variable {w v z : World} {s : Scope} {b : Source.Binding} {k : Kind}

theorem NativeAt.map (h : NativeAt w s b k v.frame) (tail : Extension v z) :
    NativeAt w s b k z.frame := Proofs.follow tail h

/-- None of these schemes is monomorphic or takes a list argument. -/
theorem nativeAt {span ts p t after x} (std : Source.Standard w.frame)
    (pending : s.pending.lookup (Source.name b) = some ⟨[x], k.type⟩)
    (decl : Source.Declares t w s ⟨span, .value (.recursive ts [b])⟩ p after) :
    NativeAt w s b k after := Proofs.nativeAt std pending decl

theorem installed {inputs rules D span ts pub x} (d : Elaboration.DevelopmentWith rules D inputs)
    (only : Source.Governed rules (.value (.recursive ts [b])))
    (job : Job.install s ⟨span, .value (.recursive ts [b])⟩ pub ∈ d.files.jobs)
    (pending : s.pending.lookup (Source.name b) = some ⟨[x], k.type⟩) :
    ∃ w, w.rules = some rules ∧ NativeAt w s b k d.world.frame :=
  Proofs.installed d only job pending

/-- The check uses an actual job of the named inputs and its pending scheme.
No assumption about rule dispatch or the value of the export is needed. -/
theorem standard {t ss span ts pub x} (d : Lem.Standard.Linked t ss)
    (job : Job.install s ⟨span, .value (.recursive ts [b])⟩ pub ∈ d.development.files.jobs)
    (pending : s.pending.lookup (Source.name b) = some ⟨[x], k.type⟩) :
    Elaboration.InSources d.source.inputs s.path (.value (.recursive ts [b])) ∧
    Elaboration.selected t ts = true ∧
    ∃ w, w.rules = some d.prepared.rules ∧ NativeAt w s b k d.development.world.frame :=
  ⟨(d.development.install_origin job).1, (d.development.install_origin job).2.1,
    installed d.development (d.prepared.governsRecursion ts [b]) job pending⟩

/-- Validation of the original rows and identification of a shallow reference. -/
theorem NativeAt.shallow {t reg u fs path} {d : Elaboration.Build t reg u fs}
    (h : NativeAt w s b k d.world.frame) (v : Shallow.Value d path ⟨1, k.type⟩)
    (key : v.key = s.key (Source.name b)) :
    letI := w.types
    ∃ (o : Origin w s b) (eq : o.kind = k) (q : Program w.frag k),
      let e : Arms w.frag k := eq ▸ o.arms
      q.Validates w.runtime e ∧
      ∀ δ, HEq (v.apply δ) (q.value w.runtime δ) ∧
        Native.Determines (e.operator w.data) (w.runtime.sum Pattern.Primitives.model) δ (q.value w.runtime δ) :=
  Proofs.shallow h v key

end Silmaril.Logic.Lem.Recursion.NatMatch
