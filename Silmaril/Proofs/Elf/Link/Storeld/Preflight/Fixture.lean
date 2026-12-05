module

public import Silmaril.Elf.Link.Storeld.Preflight.ExampleDefs
public import Silmaril.Elf.Link.Storeld.SysLoader.Example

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

theorem read_eq {d : DigestFn} {fs : Fs.FileSystem} (f : File d fs)
    (path : (f.path.isEmpty || f.path.contains 0) = false)
    (small : f.bytes.length < 2 ^ 63) :
    readFile d fs f.path = .ok f := by
  rcases f with ⟨path', bytes, im, hash, found, parsed, valid, hashed⟩
  subst hash
  change (path'.isEmpty || path'.contains 0) = false at path
  change bytes.length < 2 ^ 63 at small
  unfold readFile
  rw [path]
  simp only [Bool.false_eq_true, ite_false]
  split
  next h => rw [found] at h; contradiction
  next raw h =>
    have eq := Option.some.inj (h.symm.trans found)
    subst raw
    split
    next h' => rw [parsed] at h'; contradiction
    next image h' =>
      have eq := Option.some.inj (h'.symm.trans parsed)
      subst image
      rw [dite_eq_left ⟨valid, small⟩]

private theorem valueLE_bytesOf (n len : Nat) :
    Blob.valueLE (Blob.bytesOf n len).toList = n % 256 ^ len := by
  induction len generalizing n with
  | zero => simp [Blob.bytesOf, Blob.valueLE, Nat.mod_one]
  | succ len ih =>
    have h : (List.range (len + 1)).map (Blob.byteAt n) =
        Blob.byteAt n 0 :: (List.range len).map (Blob.byteAt (n >>> 8)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Blob.byteAt, Nat.succ_eq_add_one]
      rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add]
    simp only [Blob.bytesOf, List.toList_toArray] at ih ⊢
    rw [h, Blob.valueLE, ih, Nat.pow_succ', Nat.mod_mul]
    simp [Blob.byteAt, Nat.shiftRight_eq_div_pow]

theorem repack (file : Blob) (canonical : file.n < 256 ^ file.len) :
    Blob.ofBytes file.bytes.toList.toArray = file := by
  cases file with
  | mk n len =>
    change Blob.ofBytes (Blob.bytesOf n len).toList.toArray = ⟨n, len⟩
    simp only [Array.toArray_toList, Blob.ofBytes, valueLE_bytesOf, Nat.mod_eq_of_lt canonical]
    simp [Blob.bytesOf]

def rootRead : File sha256 filesystem :=
  ⟨rootImage.name, rootFile.bytes.toList, rootImage, rootDigest, by rfl,
    by rw [repack rootFile (by decide +kernel)]; exact closure_valid.parsed closure.root,
    by rw [repack rootFile (by decide +kernel)]; exact closure_valid.checked closure.root,
    root_sha256⟩

def counterRead : File sha256 filesystem :=
  ⟨counterImage.name, counterFile.bytes.toList, counterImage, counterDigest, by rfl,
    by rw [repack counterFile (by decide +kernel)]; exact closure_valid.parsed counterIndex,
    by rw [repack counterFile (by decide +kernel)]; exact closure_valid.checked counterIndex,
    counter_sha256⟩

def leafRead : File sha256 filesystem :=
  ⟨leafImage.name, leafFile.bytes.toList, leafImage, leafDigest, by rfl,
    by rw [repack leafFile (by decide +kernel)]; exact closure_valid.parsed leafIndex,
    by rw [repack leafFile (by decide +kernel)]; exact closure_valid.checked leafIndex,
    leaf_sha256⟩

private theorem readRoot : readFile sha256 filesystem rootImage.name = .ok rootRead :=
  read_eq rootRead (by decide +kernel) (by decide +kernel)

private theorem readCounter : readFile sha256 filesystem counterImage.name = .ok counterRead :=
  read_eq counterRead (by decide +kernel) (by decide +kernel)

private theorem readLeaf : readFile sha256 filesystem leafImage.name = .ok leafRead :=
  read_eq leafRead (by decide +kernel) (by decide +kernel)

def fixtureDiscovery : Discovery sha256 filesystem :=
  (#[rootRead, counterRead, leafRead], #[[1], [2], []])

private theorem visit_next {d : DigestFn} {fs : Fs.FileSystem}
    {fuel i : Nat} {images next : Array (File d fs)} {slots : Array (List Nat)}
    {file : File d fs} {targets : List Nat}
    (row : images[i]? = some file)
    (refs : loadRefs File.path File.hash (readFile d fs) images file.image.refs =
      .ok (next, targets)) :
    visit File.path File.image File.hash (readFile d fs) (fuel + 1) i images slots =
      visit File.path File.image File.hash (readFile d fs) fuel (i + 1) next (slots.push targets) := by
  rw [visit, row]
  change Except.bind (loadRefs File.path File.hash (readFile d fs) images file.image.refs) _ = _
  rw [refs]
  rfl

theorem visit_error {d : DigestFn} {fs : Fs.FileSystem}
    {fuel i : Nat} {images : Array (File d fs)} {slots : Array (List Nat)}
    {file : File d fs} {err : Error}
    (row : images[i]? = some file)
    (refs : loadRefs File.path File.hash (readFile d fs) images file.image.refs = .error err) :
    visit File.path File.image File.hash (readFile d fs) (fuel + 1) i images slots = .error err := by
  rw [visit, row]
  change Except.bind (loadRefs File.path File.hash (readFile d fs) images file.image.refs) _ = _
  rw [refs]
  rfl

private theorem load_fresh {d : DigestFn} {fs : Fs.FileSystem} {images : Array (File d fs)}
    {path : Fs.Path} {expected : Option Digest} {file : File d fs}
    (fresh : images.findIdx? (fun f => f.path == path) = none) (cap : images.size < maxImages)
    (loaded : readFile d fs path = .ok file)
    (hash : authenticate path file.hash expected = .ok ()) :
    loadOne File.path File.hash (readFile d fs) images path expected =
      .ok (images.push file, images.size) := by
  unfold loadOne
  rw [fresh]
  simp only [show ¬images.size ≥ maxImages from Nat.not_le.mpr cap]
  rw [loaded]
  change Except.bind (authenticate path file.hash expected) _ = _
  rw [hash]
  rfl

private theorem refs_single {d : DigestFn} {fs : Fs.FileSystem}
    {images next : Array (File d fs)} {ref : Ref} {target : Nat}
    (loaded : loadOne File.path File.hash (readFile d fs) images ref.path (some ref.hash) =
      .ok (next, target)) :
    loadRefs File.path File.hash (readFile d fs) images [ref] = .ok (next, [target]) := by
  rw [loadRefs, loaded]
  rfl

theorem refs_error {d : DigestFn} {fs : Fs.FileSystem}
    {images : Array (File d fs)} {ref : Ref} {err : Error}
    (loaded : loadOne File.path File.hash (readFile d fs) images ref.path (some ref.hash) = .error err) :
    loadRefs File.path File.hash (readFile d fs) images [ref] = .error err := by
  rw [loadRefs, loaded]
  rfl

def rootRef : Ref := rootImage.refs[0]'(by decide +kernel)
def counterRef : Ref := counterImage.refs[0]'(by decide +kernel)

private theorem root_refs : rootImage.refs = [rootRef] := by decide +kernel
theorem counter_refs : counterImage.refs = [counterRef] := by decide +kernel

theorem root_visits {fs : Fs.FileSystem} (root counter : File sha256 fs)
    (im : root.image = rootImage)
    (read : readFile sha256 fs counterImage.name = .ok counter)
    (fresh : (#[root] : Array (File sha256 fs)).findIdx?
      (fun f => f.path == (counterImage.name : Fs.Path)) = none)
    (hash : counter.hash = counterDigest) :
    visit File.path File.image File.hash (readFile sha256 fs) maxImages 0 #[root] #[] =
      visit File.path File.image File.hash (readFile sha256 fs) (maxImages - 1) 1
        #[root, counter] #[[1]] := by
  apply visit_next (file := root) rfl
  rw [im, root_refs]
  apply refs_single
  change loadOne File.path File.hash (readFile sha256 fs) #[root] counterImage.name (some counterDigest) = _
  apply load_fresh fresh (by change 1 < maxImages; decide) read
  rw [hash]
  rfl

theorem discover_from_root {d : DigestFn} {fs : Fs.FileSystem} {path : Fs.Path}
    {pin : Option Digest} {root : File d fs}
    (loaded : readFile d fs path = .ok root)
    (authenticated : authenticate path root.hash pin = .ok ()) :
    preflightDiscovery d fs path pin =
      visit File.path File.image File.hash (readFile d fs) maxImages 0 #[root] #[] := by
  unfold preflightDiscovery discover
  rw [loaded]
  change Except.bind (authenticate path root.hash pin) _ = _
  rw [authenticated]
  rfl

theorem check_error {d : DigestFn} {fs : Fs.FileSystem} {path : Fs.Path} {pin : Option Digest}
    {err : Error} (failed : preflightDiscovery d fs path pin = .error err) :
    check d fs path pin = .error err := by
  unfold check
  split
  next e h => exact congrArg Except.error (Except.error.inj (h.symm.trans failed))
  next got h => rw [failed] at h; contradiction

theorem found :
    preflightDiscovery sha256 filesystem rootImage.name (some rootDigest) = .ok fixtureDiscovery := by
  rw [discover_from_root readRoot rfl]
  rw [root_visits rootRead counterRead rfl readCounter (by decide +kernel) rfl]
  have counterStep : loadRefs File.path File.hash (readFile sha256 filesystem)
      #[rootRead, counterRead] counterRead.image.refs = .ok (#[rootRead, counterRead, leafRead], [2]) := by
    change loadRefs File.path File.hash (readFile sha256 filesystem) _ counterImage.refs = _
    rw [counter_refs]
    apply refs_single
    change loadOne File.path File.hash (readFile sha256 filesystem) _ leafImage.name (some leafDigest) = _
    exact load_fresh (by decide +kernel) (by decide) readLeaf rfl
  change visit File.path File.image File.hash (readFile sha256 filesystem) (254 + 1) 1
    #[rootRead, counterRead] #[[1]] = _
  exact (visit_next (fuel := 254) (i := 1) (file := counterRead) rfl counterStep).trans (by rfl)

def fixtureLayout : Layout sha256 filesystem :=
  ⟨#[⟨2, leafRead, []⟩, ⟨1, counterRead, [0]⟩, ⟨0, rootRead, [1]⟩],
    ⟨2, by decide⟩, [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]⟩

theorem fixtureValid : fixtureLayout.Valid rootImage.name (some rootDigest) := by
  decide +kernel

theorem fixtureBindings : fixtureLayout.bindings = discoveryBindings fixtureDiscovery := by
  decide +kernel

def certificate : PreflightCert sha256 filesystem rootImage.name (some rootDigest) :=
  ⟨fixtureLayout, fixtureDiscovery, found, fixtureValid, fixtureBindings⟩

private theorem check_ok {d : DigestFn} {fs : Fs.FileSystem} {path : Fs.Path} {pin : Option Digest}
    {found : Discovery d fs} {layout : Layout d fs}
    (walked : preflightDiscovery d fs path pin = .ok found)
    (ordered : makeLayout found = .ok layout)
    (valid : layout.Valid path pin) (bindings : layout.bindings = discoveryBindings found) :
    check d fs path pin = .ok ⟨layout, found, walked, valid, bindings⟩ := by
  unfold check
  split
  next e he => rw [walked] at he; contradiction
  next got he =>
    have eq := Except.ok.inj (he.symm.trans walked)
    subst got
    change Except.bind (makeLayout found) _ = _
    rw [ordered]
    change (if hv : layout.Valid path pin then
      if hb : layout.bindings = discoveryBindings found then
        Except.ok (⟨layout, found, walked, hv, hb⟩ : PreflightCert d fs path pin)
      else Except.error Error.binding else Except.error Error.binding) = _
    rw [dite_eq_left valid, dite_eq_left bindings]

theorem accepted : check sha256 filesystem rootImage.name (some rootDigest) = .ok certificate :=
  check_ok found (by rfl) fixtureValid fixtureBindings

end Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example
