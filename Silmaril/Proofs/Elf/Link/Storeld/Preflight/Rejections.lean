module

public import Silmaril.Elf.Link.Storeld.Preflight.ExampleDefs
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
open Silmaril.Process.LPS
open Silmaril.X86.Link (Blob)

private def rejectedBy {d : DigestFn} {fs : Fs.FileSystem} {path : Fs.Path} {pin : Option Digest}
    (result : Except Error (PreflightCert d fs path pin)) : Option Error :=
  match result with
  | .error e => some e
  | .ok _ => none

private theorem rejectedBy_eq {d : DigestFn} {fs : Fs.FileSystem} {path : Fs.Path} {pin : Option Digest}
    {result : Except Error (PreflightCert d fs path pin)} {error : Error}
    (h : rejectedBy result = some error) : result = .error error := by
  cases result <;> simp_all [rejectedBy]

theorem malformed_rejected :
    check sha256 malformedFs rootImage.name none = .error (.malformed rootImage.name) := by
  apply rejectedBy_eq
  decide +kernel

theorem cycle_rejected :
    check cycleDigest cyclicFs rootImage.name none = .error .cycle := by
  apply rejectedBy_eq
  decide +kernel

def atFs {d : DigestFn} {fs fs' : Fs.FileSystem} (file : File d fs)
    (present : Fs.lookup fs' file.path = some file.bytes) : File d fs' :=
  ⟨file.path, file.bytes, file.image, file.hash, present, file.parsed, file.valid, file.hashed⟩

private theorem read_missing {d : DigestFn} {fs : Fs.FileSystem} {path : Fs.Path}
    (wellFormed : (path.isEmpty || path.contains 0) = false)
    (lookup : Fs.lookup fs path = none) :
    readFile d fs path = .error (.notFound path) := by
  unfold readFile
  rw [wellFormed]
  simp only [Bool.false_eq_true, ite_false]
  split
  next => rfl
  next bytes found =>
    have impossible : (none : Option (List Byte)) = some bytes := lookup.symm.trans found
    cases impossible

theorem missing_rejected :
    check sha256 missingFs rootImage.name (some rootDigest) = .error (.notFound leafImage.name) := by
  let root : File sha256 missingFs := atFs rootRead (by decide +kernel)
  let counter : File sha256 missingFs := atFs counterRead (by decide +kernel)
  have hr : readFile sha256 missingFs rootImage.name = .ok root :=
    read_eq root (by decide +kernel) (by decide +kernel)
  have hc : readFile sha256 missingFs counterImage.name = .ok counter :=
    read_eq counter (by decide +kernel) (by decide +kernel)
  have hl : readFile sha256 missingFs leafImage.name = .error (.notFound leafImage.name) :=
    read_missing (by decide +kernel) (by decide +kernel)
  have found : preflightDiscovery sha256 missingFs rootImage.name (some rootDigest) =
      .error (.notFound leafImage.name) := by
    rw [discover_from_root hr rfl]
    rw [root_visits root counter rfl hc (by decide +kernel) rfl]
    apply visit_error (fuel := 254) (i := 1) (file := counter) rfl
    change loadRefs File.path File.hash (readFile sha256 missingFs) _ counterImage.refs = _
    rw [counter_refs]
    apply refs_error
    change loadOne File.path File.hash (readFile sha256 missingFs) #[root, counter]
      leafImage.name (some leafDigest) = _
    have fresh : (#[root, counter] : Array (File sha256 missingFs)).findIdx?
        (fun file => file.path == (leafImage.name : Fs.Path)) = none := by
      dsimp only [root, counter]
      decide +kernel
    unfold loadOne
    rw [fresh]
    change (do
      let file ← readFile sha256 missingFs leafImage.name
      authenticate leafImage.name file.hash (some leafDigest)
      pure (#[root, counter, file], 2)) = _
    rw [hl]
    rfl
  exact check_error found


private theorem leaf_digest_changed : sha256 tamperedLeaf.bytes.toList ≠ leafDigest := by
  decide +kernel

theorem tamper_rejected :
    check sha256 tamperedFs rootImage.name (some rootDigest) = .error (.hashMismatch leafImage.name) := by
  let root : File sha256 tamperedFs := atFs rootRead (by decide +kernel)
  let counter : File sha256 tamperedFs := atFs counterRead (by decide +kernel)
  let leaf : File sha256 tamperedFs :=
    ⟨leafImage.name, tamperedLeaf.bytes.toList, leafImage, sha256 tamperedLeaf.bytes.toList,
      by decide +kernel,
      by rw [repack tamperedLeaf (by decide +kernel)]; decide +kernel,
      by rw [repack tamperedLeaf (by decide +kernel)]; decide +kernel,
      rfl⟩
  have hr : readFile sha256 tamperedFs rootImage.name = .ok root :=
    read_eq root (by decide +kernel) (by decide +kernel)
  have hc : readFile sha256 tamperedFs counterImage.name = .ok counter :=
    read_eq counter (by decide +kernel) (by decide +kernel)
  have hl : readFile sha256 tamperedFs leafImage.name = .ok leaf :=
    read_eq leaf (by decide +kernel) (by decide +kernel)
  have digest : authenticate leafImage.name leaf.hash (some leafDigest) =
      .error (.hashMismatch leafImage.name) := by
    change authenticate leafImage.name (sha256 tamperedLeaf.bytes.toList) _ = _
    simp [authenticate, Ne.symm leaf_digest_changed]
    rfl
  have found : preflightDiscovery sha256 tamperedFs rootImage.name (some rootDigest) =
      .error (.hashMismatch leafImage.name) := by
    rw [discover_from_root hr rfl]
    rw [root_visits root counter rfl hc (by decide +kernel) rfl]
    apply visit_error (fuel := 254) (i := 1) (file := counter) rfl
    change loadRefs File.path File.hash (readFile sha256 tamperedFs) _ counterImage.refs = _
    rw [counter_refs]
    apply refs_error
    change loadOne File.path File.hash (readFile sha256 tamperedFs) #[root, counter]
      leafImage.name (some leafDigest) = _
    have fresh : (#[root, counter] : Array (File sha256 tamperedFs)).findIdx?
        (fun file => file.path == (leafImage.name : Fs.Path)) = none := by
      dsimp only [root, counter]
      decide +kernel
    unfold loadOne
    rw [fresh]
    change (do
      let file ← readFile sha256 tamperedFs leafImage.name
      authenticate leafImage.name file.hash (some leafDigest)
      pure (#[root, counter, file], 2)) = _
    rw [hl]
    change Except.bind (authenticate leafImage.name leaf.hash (some leafDigest))
      (fun _ => Except.ok (#[root, counter, leaf], 2)) = _
    rw [digest]
    rfl
  exact check_error found


end Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example
