# Public control and strong protectors at read offsets

`Copy.match_freezing_control` restores `WithPublicHeap` at the actual
source and target successors of a freezing copy. It retains
`PublicRange`, source reducibility, and the admitted `UpdatingEntries`
relation. The source state stays fixed. The same world maps, program
tables, call and taint registries, and caller frame are returned.

`ReadPublicControl` supplies the remaining local view conditions. A
represented target byte inside the read range must have public kind.
Every item in the old tree at that represented offset must satisfy the
local permission condition Active implies initialized. The proof
requires no restriction on represented views outside the range.
`match_freezing_range` and `match_freezing` retain their previous
interfaces and derive these local conditions by excluding touched views.

- `Copy.read_public_inside` uses the actual Sparse item map to find each
  successor item's predecessor and read result. A successful read
  preserves initialized status and Disabled permission, preserves initialized
  Frozen entries, and introduces no Active entries. With the local
  permission condition it also introduces no Disabled entries.
  Consequently successor liveness gives predecessor liveness, and
  the public view's Frozen entry and the other-item restrictions
  carry over through the actual updates.
- `Copy.read_protector` preserves strong ensuring-access at any
  offset. Outside the interval it uses the unchanged effective
  entry. Inside, it transports the exact numeric-tag lookup and
  protector metadata, uses the old live call to enable the guard,
  and uses actual success to exclude initialized Disabled in the
  successor. `Copy.read_calls` restores every interpreted strong
  call entry through this rule, independent of the represented
  tag kinds.

The updated `Copy.Example.copy_freezes_child` exercises the public
control case. The target child is Active at offset zero and Frozen at
offsets one and two. Copying offsets zero and one through the root
freezes the Active entry. The paired public view carries integer 12
at the touched offset one and integer 25 at the untouched offset
two. Both target post-control facts are extracted from the restored
interpretation. The example retains the persistent view fragment and
the separate allocation's observation. Its call table is empty.
The strong protector case is supplied by the reusable physical
preservation theorem.

## Frozen anchors and scope

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/loc_controlled_laws.v:722–782` opens the touched
  public-view case using actual per-item updates and input state WF.
  It transports initialized Frozen, uses reverse lookup and preserved
  relative paths, and uses `lazy_perm_wf` for the other-item checks.
  The Lean fragment derives the lookup and path facts from the
  concrete Sparse item map and requires only the stated local
  permission condition. The non-public touched branches at
  lines 783–924 remain outside this interface.
- `tree_borrows/tag_protected_laws.v:14–51,83–93` transports an
  ensuring-access witness under actual successful access and a live
  call. For a touched strong witness the proof reuses the protector
  metadata and rejection condition. The Lean proof uses that case
  for Sparse reads. The frozen weak protector branch is separate
  from the represented strong call map.
- `tree_borrows/loc_controlled_laws.v:1186–1215` and
  `step_laws/steps_read_write_simple.v:193–213` exclude private
  ownership of a copied byte using a separate argument about the
  successful target access, the public accessing tag, and tag and
  call ownership. `PublicRange` remains an explicit premise here.
  Preserving a strong ensuring-access entry alone does not classify
  the loaded byte as public.

Touched private tag control, general post-read `Source.StateWF`,
writes, EndCall, full `state_interp`, and adequacy remain open.
