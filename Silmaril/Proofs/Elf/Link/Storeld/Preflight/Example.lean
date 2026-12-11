module

public import Silmaril.Elf.Link.Storeld.Preflight.ExampleDefs
public import Silmaril.Elf.Link.Storeld.Upstream.Thms
public import Silmaril.Proofs.Elf.Link.Storeld.Preflight.Fixture

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.Storeld.Preflight
open Silmaril.Elf.Link.Storeld.Preflight.Example
open Silmaril.Elf.Link.Storeld.SysLoader (sha256 DigestFn)
open Silmaril.Elf.Link.Storeld.SysLoader.Example
open Silmaril.Elf.Link.Dyn.Proc (Ghost PState)
open Silmaril.Machine.Execution (run)
open Silmaril.Process.LPS
open Silmaril.X86.Link (Blob)

def bases (i : certificate.Index) : Word :=
  (closure.node ⟨i.val, by change i.val < 3; exact i.isLt⟩).base

private theorem closure_eq : certificate.toClosure bases = closure := by
  have leaf : leafRead.blob = leafFile := repack leafFile (by decide +kernel)
  have counter : counterRead.blob = counterFile := repack counterFile (by decide +kernel)
  have root : rootRead.blob = rootFile := repack rootFile (by decide +kernel)
  change (⟨#[⟨leafRead.blob, leafImage, leafDigest, [], leafBase⟩,
    ⟨counterRead.blob, counterImage, counterDigest, [0], counterBase⟩,
    ⟨rootRead.blob, rootImage, rootDigest, [1], rootBase⟩], ⟨2, by decide⟩⟩ : Closure) = closure
  rw [leaf, counter, root]
  rfl

private theorem spans : SpanLayout certificate bases := by
  unfold SpanLayout Layout.SpanLayout
  decide +kernel

private theorem order_eq :
    certificate.closureOrder bases =
      upstreamOrder.map (fun j => Fin.cast (congrArg (fun c : Closure => c.nodes.size) closure_eq.symm) j) :=
  rfl

theorem execution (core : Silmaril.X86.State) (ghost : Ghost)
    (pc : core.rip = rootBase + BitVec.ofNat 64 codeOffset) (sp : core.read .rsp = initialSP) :
    ∃ entry out, Wrapper.Run sha256 filesystem rootImage.name (some rootDigest) [] [] initial
        returnFrame (.entered entry out) ∧ out.model.fsys.image = filesystem ∧
      ∃ (n : Nat) (t : PState), run Silmaril.X86.Open9.step n ⟨core, out.mem⟩ = some t.m ∧
        returnedSeven t ∧ counterValue t = some 1 := by
  let place' : (certificate.toClosure bases).Index → SysLoader.Placement :=
    fun i => place (Fin.cast (congrArg (fun c : Closure => c.nodes.size) closure_eq) i)
  have transfer : ∀ c (h : certificate.toClosure bases = c), ∀ order : List c.Index,
      ∀ whereAt : c.Index → SysLoader.Placement,
      SysLoader.plan .upstream (certificate.toClosure bases)
        (order.map (fun j => Fin.cast (congrArg (fun c : Closure => c.nodes.size) h.symm) j))
        (fun i => whereAt (Fin.cast (congrArg (fun c : Closure => c.nodes.size) h) i)) =
      SysLoader.plan .upstream c order whereAt := by
    intro c h
    subst c
    simp
  have placement : SysLoader.PlanPlacement .upstream (certificate.toClosure bases) place' returnFrame := by
    have lift : ∀ c (h : certificate.toClosure bases = c) (p : c.Index → SysLoader.Placement),
        SysLoader.PlanPlacement .upstream c p returnFrame →
        SysLoader.PlanPlacement .upstream (certificate.toClosure bases)
          (fun i => p (Fin.cast (congrArg (fun c : Closure => c.nodes.size) h) i)) returnFrame := by
      intro c h p hp
      subst c
      exact hp
    exact lift closure closure_eq place return_frame_placement
  obtain ⟨effects, out, loadedRun⟩ := exists_run
  have upstream : Upstream.Run sha256 [] (Upstream.wrapperArgs rootImage.name [])
      (certificate.toClosure bases) (certificate.closureOrder bases) place' initial
      (.entered (Upstream.entryAddress (certificate.toClosure bases)) out) := by
    apply Upstream.Run.entered (Upstream.wrapper_cli [] _ _) rfl (effects := effects)
    · rw [closure_eq]
      rfl
    · rw [Upstream.trace_eq_plan, order_eq]
      change SysLoader.Run sha256 (SysLoader.plan .upstream (certificate.toClosure bases)
        _ (fun i => place (Fin.cast (congrArg (fun c : Closure => c.nodes.size) closure_eq) i))) effects initial out
      rwa [transfer closure closure_eq upstreamOrder place]
    · rw [closure_eq]
      decide +kernel
  have wrapped := Wrapper.Run.dispatched accepted bases spans place' placement upstream
  obtain ⟨_, loaded, frame, disk⟩ := Wrapper.loaded_of_entered accepted bases spans place' placement
    rfl core upstream
  rw [closure_eq] at loaded
  obtain ⟨n, t, stepped, returned, count, _⟩ := execution_of_loaded core ghost pc sp loaded frame
  exact ⟨_, out, wrapped, disk, n, t, stepped, returned, count⟩

end Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example
