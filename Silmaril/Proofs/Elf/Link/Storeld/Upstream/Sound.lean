module

public import Silmaril.Elf.Link.Storeld.Upstream.Defs
public import Silmaril.Elf.Link.Storeld.Preflight.Thms
public import Silmaril.Elf.Link.Storeld.SysLoader.Thms

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Upstream

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Upstream
open Silmaril.Elf.Link.Storeld.Preflight (PreflightCert)
open Silmaril.Elf.Link.Storeld.SysLoader (DigestFn Placement State)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines (SameMemoryAt)

variable {digest : DigestFn} {fs : Fs.FileSystem} {root : Fs.Path} {pin : Option Digest}
variable {cert : PreflightCert digest fs root pin}

theorem discover_eq_preflight :
    discover digest fs root = .ok cert.discovery ∧
      cert.toLayout.bindings = Preflight.discoveryBindings cert.discovery := by
  refine ⟨?_, cert.bindings⟩
  have accepted := cert.discovered
  unfold discover
  unfold Preflight.preflightDiscovery Preflight.discover at *
  cases hr : Preflight.readFile digest fs root with
  | error err =>
    rw [hr] at accepted
    change Except.error err = Except.ok _ at accepted
    contradiction
  | ok file =>
    rw [hr] at accepted
    let visit := Preflight.visit Preflight.File.path Preflight.File.image Preflight.File.hash
      (Preflight.readFile digest fs) maxImages 0 #[file] #[]
    change Except.bind (Preflight.authenticate root file.hash pin) (fun _ => visit) =
      .ok cert.discovery at accepted
    change visit = .ok cert.discovery
    cases auth : Preflight.authenticate root file.hash pin with
    | error err =>
      rw [auth] at accepted
      contradiction
    | ok result =>
      rw [auth] at accepted
      exact accepted

theorem trace_eq_plan (c : Closure) (bfs : List c.Index) (place : c.Index → Placement) :
    program c bfs place = SysLoader.plan .upstream c bfs place := by
  have mapping (i : c.Index) : mapImage (c.node i) (place i) =
      SysLoader.mapNode .upstream (c.node i) (place i) := rfl
  have finishing (i : c.Index) : relocateImage c i = SysLoader.finishNode c i := by
    unfold relocateImage SysLoader.finishNode
    dsimp
    by_cases h : (c.node i).image.header.relroSize = 0
    · simp [h, Option.map_eq_bind]
    · simp [h, Nat.pos_of_ne_zero h, Option.map_eq_bind]
  simp only [program, SysLoader.plan, mapping, funext finishing]

theorem loaded_of_entered {env argv : List Fs.Path} {s out : State} {keep : Nat → Prop}
    {entry : Word} (checked : Preflight.check digest fs root pin = .ok cert)
    (bases : cert.Index → Word) (spans : Preflight.SpanLayout cert bases)
    (place : (cert.toClosure bases).Index → Placement)
    (placement : SysLoader.PlanPlacement .upstream (cert.toClosure bases) place keep)
    (image : s.model.fsys.image = fs) (core : Silmaril.X86.State)
    (run : Run digest env argv (cert.toClosure bases) (cert.closureOrder bases) place s
      (.entered entry out)) :
    entry = entryAddress (cert.toClosure bases) ∧
    StoreldLoaded (cert.toClosure bases) ⟨core, out.mem⟩ ∧
    (∀ a, keep a → SameMemoryAt s.mem out.mem a) ∧ out.model.fsys.image = fs := by
  cases run with
  | entered _ _ _ ran _ =>
    rw [trace_eq_plan] at ran
    obtain ⟨loaded, frame, disk⟩ :=
      SysLoader.plan_sound core (Preflight.check_sound checked bases spans)
        (Preflight.files_present bases image) .upstream _ place placement
        (Preflight.bfs_order bases) ran
    exact ⟨rfl, loaded, frame, disk.trans image⟩

theorem wrapper_sound {env args : List Fs.Path} {s : State} {keep : Nat → Prop}
    {outcome : Outcome} (image : s.model.fsys.image = fs) (core : Silmaril.X86.State)
    (run : Wrapper.Run digest fs root pin env args s keep outcome) :
    match outcome with
    | .exited status => status = 126 ∨ status = 127 ∨ status = 2
    | .entered entry out =>
      ∃ (cert : PreflightCert digest fs root pin) (bases : cert.Index → Word),
        Preflight.check digest fs root pin = .ok cert ∧
        entry = entryAddress (cert.toClosure bases) ∧
        StoreldLoaded (cert.toClosure bases) ⟨core, out.mem⟩ ∧
        (∀ a, keep a → SameMemoryAt s.mem out.mem a) ∧ out.model.fsys.image = fs := by
  cases run with
  | @rejected err checked =>
    exact (Preflight.error_exit_code err).elim Or.inl (fun h => Or.inr (Or.inl h))
  | dispatched checked bases spans place placement upstream =>
    cases upstream with
    | usage => exact Or.inr (Or.inr rfl)
    | @stopped _ failure _ _ _ _ =>
      change failure.exitCode = 126 ∨ failure.exitCode = 127 ∨ failure.exitCode = 2
      cases failure <;> decide
    | noEntry => exact Or.inr (Or.inl rfl)
    | entered parsed verify path ran entry =>
      exact ⟨_, bases, checked,
        loaded_of_entered checked bases spans place placement image core
          (.entered parsed verify path ran entry)⟩

end Silmaril.Proofs.Elf.Link.Storeld.Upstream
