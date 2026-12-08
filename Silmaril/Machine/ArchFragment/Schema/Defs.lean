module

public import Silmaril.Machine.RegisterLayout.Footprint.Thms

/-!
# Fixed register schemas from typed keys

The bridge from an architecture's typed register keys to the finite named layouts of
`Machine/RegisterLayout`. An architecture names its storage cells by an inductive type of keys
(`gpr r`, `flags`, `zmm i`, …) and gives each key a kind; the **schema** is the `Finmap` of all
keys with their kinds, and every footprint is a `RegisterLayout.Footprint` of it. Frames,
widening, carriers and promotion are the published ones (`Footprint.frame`, `Footprint.widen`,
`RegisterLayout.frame`, `LayoutFrag.promote`); this module adds only what typed keys need:

* `schemaOf kindOf keys`: the layout of a list of distinct keys, each with its kind;
  `lookup_schemaOf`, `mem_schemaOf` and `kind_schemaOf` (`Schema/Thms.lean`).
* `Schema`: the keys, kinds and values of one architecture, with a complete list of keys.
  `S.layout` is its `Finmap`, `S.Val k := V (kindOf k)` the values of key `k`.
* **Typed views of the schema's cells.** `kind S.layout r` is a `Finmap.lookup`, which does not
  compute for a symbolic key (`zmm i` for a variable `i`), while `Val (zmm i)` is `BitVec 512`
  by definition. `fileEquiv : RegisterSubset V S.layout ≃ ∀ k, S.Val k` and
  `localEquiv p : Footprint.Local V (S.fp p) ≃ S.Storage p` transport the cells along
  `kind_schemaOf`; `Schema/Thms.lean` proves that framing typed storage through a footprint is
  `RegisterFrame.subset` on the typed file (`frame_comp_localEquiv`). That is the only
  coherence needed: every instruction is defined and proved on typed storage.
* `S.fp p`: the footprint of the keys satisfying `p`, `Footprint.ofList` of those names.
* **The footprint as a layout of its own.** `S.sub p` is the schema restricted to `p`, with the
  renaming `S.incl p : Rename (S.sub p) S.layout` (`Rename.ofNames` with the identity on keys)
  and `subEquiv p : RegisterSubset V (S.sub p) ≃ S.Storage p`. `frame_incl` proves that the
  frame of this renaming is the footprint frame, so promoting a one-instruction fragment along
  `incl` is framing it by its footprint.
* `S.viewAt k v`: an alias of the cell `k`, as `RegisterLayout.view` of a lens `v` on `Val k`.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

open RegisterLayout

/-- The layout of a list of distinct keys, each with its kind. -/
def schemaOf {Key Kind : Type} [DecidableEq Key] (kindOf : Key → Kind) (keys : List Key)
    (h : keys.Nodup) : Finmap (fun _ : Key => Kind) :=
  AList.toFinmap ⟨keys.map fun k => ⟨k, kindOf k⟩, by
    simpa [List.NodupKeys, List.keys, List.map_map, Function.comp_def] using h⟩

/-- The fixed register schema of an architecture: typed keys, their kinds and values, and a
complete list of the keys. -/
structure Schema where
  /-- The storage cells. -/
  Key : Type
  [decEq : DecidableEq Key]
  /-- Register kinds. -/
  Kind : Type
  /-- The values of each kind. -/
  V : Kind → Type
  /-- The kind of each cell. -/
  kindOf : Key → Kind
  /-- Every cell, once. -/
  keys : List Key
  nodup : keys.Nodup
  complete : ∀ k, k ∈ keys

attribute [instance] Schema.decEq

namespace Schema

variable (S : Schema)

/-- The schema as a finite named layout. -/
def layout : Finmap (fun _ : S.Key => S.Kind) := schemaOf S.kindOf S.keys S.nodup

/-- The values of a key. -/
abbrev Val (k : S.Key) : Type := S.V (S.kindOf k)

/-- Typed storage for the keys satisfying `p`. -/
abbrev Storage (p : S.Key → Bool) : Type := ∀ k : {k // p k = true}, S.Val k.1

theorem mem_layout (k : S.Key) : k ∈ S.layout := by
  rw [layout, schemaOf, Finmap.mem_toFinmap, AList.mem_keys]
  simpa [AList.keys, List.keys, List.map_map, Function.comp_def] using S.complete k

/-- The schema register of a key. -/
def reg (k : S.Key) : Reg S.layout := ⟨k, S.mem_layout k⟩

theorem lookup_layout (k : S.Key) : S.layout.lookup k = some (S.kindOf k) := by
  rw [layout, schemaOf, Finmap.lookup_toFinmap]
  exact List.mem_dlookup (by simpa [List.NodupKeys, List.keys, List.map_map,
    Function.comp_def] using S.nodup) (List.mem_map.2 ⟨k, S.complete k, rfl⟩)

theorem kind_layout (r : Reg S.layout) : kind S.layout r = S.kindOf r.1 := by
  simp [kind, S.lookup_layout r.1]

/-- The values of a schema register are the values of its key. -/
theorem val_eq (r : Reg S.layout) : S.V (kind S.layout r) = S.Val r.1 :=
  congrArg S.V (S.kind_layout r)

/-- The schema's register values as a typed file. -/
def fileEquiv : RegisterSubset S.V S.layout ≃ ∀ k, S.Val k where
  toFun x k := cast (S.val_eq (S.reg k)) (x (S.reg k))
  invFun y r := cast (S.val_eq r).symm (y r.1)
  left_inv _ := funext fun _ => (cast_cast _ _ _).trans (cast_eq _ _)
  right_inv _ := funext fun _ => (cast_cast _ _ _).trans (cast_eq _ _)

/-- The footprint of the keys satisfying `p` (`Footprint.ofList` of those names). -/
def fp (p : S.Key → Bool) : Footprint S.layout := Footprint.ofList S.layout (S.keys.filter p)

theorem mem_fp {p : S.Key → Bool} {r : Reg S.layout} : r ∈ S.fp p ↔ p r.1 = true := by
  simp [fp, S.complete]

/-- The registers of a footprint as typed storage. -/
def localEquiv (p : S.Key → Bool) : Footprint.Local S.V (S.fp p) ≃ S.Storage p where
  toFun l k := cast (S.val_eq (S.reg k.1)) (l ⟨S.reg k.1, S.mem_fp.2 k.2⟩)
  invFun t r := cast (S.val_eq r.1).symm (t ⟨r.1.1, S.mem_fp.1 r.2⟩)
  left_inv _ := funext fun _ => (cast_cast _ _ _).trans (cast_eq _ _)
  right_inv _ := funext fun _ => (cast_cast _ _ _).trans (cast_eq _ _)

/-! ## The footprint as a layout of its own -/

/-- The schema restricted to the keys satisfying `p`. -/
def sub (p : S.Key → Bool) : Finmap (fun _ : S.Key => S.Kind) :=
  schemaOf S.kindOf (S.keys.filter p) (S.nodup.filter p)

theorem mem_sub {p : S.Key → Bool} {k : S.Key} : k ∈ S.sub p ↔ p k = true := by
  rw [sub, schemaOf, Finmap.mem_toFinmap, AList.mem_keys]
  simp [AList.keys, List.keys, List.map_map, Function.comp_def, S.complete k]

theorem lookup_sub {p : S.Key → Bool} {k : S.Key} (h : p k = true) :
    (S.sub p).lookup k = some (S.kindOf k) := by
  rw [sub, schemaOf, Finmap.lookup_toFinmap]
  exact List.mem_dlookup (by simpa [List.NodupKeys, List.keys, List.map_map,
    Function.comp_def] using S.nodup.filter p)
    (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨S.complete k, h⟩, rfl⟩)

theorem kind_sub {p : S.Key → Bool} (r : Reg (S.sub p)) : kind (S.sub p) r = S.kindOf r.1 := by
  simp [kind, S.lookup_sub (S.mem_sub.1 r.2)]

/-- The restricted schema inside the schema: the identity on keys. -/
def incl (p : S.Key → Bool) : Rename (S.sub p) S.layout :=
  Rename.ofNames id (fun r => by
      rw [id, S.lookup_layout, S.lookup_sub (S.mem_sub.1 r.2)])
    (fun _ _ h => Subtype.ext h)

/-- The registers of the restricted schema as typed storage. -/
def subEquiv (p : S.Key → Bool) : RegisterSubset S.V (S.sub p) ≃ S.Storage p where
  toFun x k := cast (congrArg S.V (S.kind_sub ⟨k.1, S.mem_sub.2 k.2⟩)) (x ⟨k.1, S.mem_sub.2 k.2⟩)
  invFun t r := cast (congrArg S.V (S.kind_sub r)).symm (t ⟨r.1, S.mem_sub.1 r.2⟩)
  left_inv _ := funext fun _ => (cast_cast _ _ _).trans (cast_eq _ _)
  right_inv _ := funext fun _ => (cast_cast _ _ _).trans (cast_eq _ _)

/-! ## Aliases -/

/-- An alias of the cell `k`: a lens `v` on its values, as a view of the schema register. -/
def viewAt {W : Type} (k : S.Key) (v : RegisterFrame (S.Val k) W) :
    RegisterFrame (RegisterSubset S.V S.layout) W :=
  view S.V S.layout (S.reg k) ((isoFrame (Equiv.cast (S.val_eq (S.reg k)))).comp v)

end Schema

end Silmaril.Machine.ArchFragment
