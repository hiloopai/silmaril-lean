# Tree Borrows source taint

`Ownership.Taint` implements the source-only ghost map from frozen
`tag_tainted_interp`. Its authority maps a numeric tag and signed location
to unit. The corresponding discarded fragment is persistent. The
interpretation gives each registered entry its token and the physical
`Disabled` predicate. Insertion allocates a persistent fragment for a new
entry and reuses its token if the entry already exists. Lookup checks the
token against the authority at the same key before recovering physical
evidence.

## Physical meaning

The tag must be strictly below the source tag counter in all cases. There
are three structural alternatives: the allocation is absent, the tag is
absent from a present allocation, or the tag has an inclusive ancestor
disabled in practice at that byte. The last case uses the existing
`ProtectedWrite.DisabledInPractice` interpretation over the projected
tree. It includes both actual Disabled permissions and the frozen lazy
case with a live, initialized Active cousin and a non-interior-mutable
permission. The projection identifies the accessed path by numeric lookup
within the selected block.

`copy_none` rules out the actual sparse one-byte copy, including when the
heap still contains a scalar at the address. An actual Disabled ancestor
rejects the local access. In the lazy cousin case the copy is foreign to
the cousin, whose initialized protected Active permission rejects the
read. Missing allocation and missing tag are handled by the physical
lookup. A missing byte alone is insufficient for taint: a live tree can
cover an offset through its lazy defaults. Conversely the domain invariant
of a valid sparse state makes every byte absent when the block is absent.

## Supported transitions

- An actual literal one-byte integer store preserves every registered
  entry. The proof frames other allocations and offsets. At the selected
  byte it uses the existing disabled-ancestor preservation theorem from
  the actual mapped write, including its lazy-cousin case.
- The same physical store can establish new taint by disabling a
  foreign, non-interior-mutable alias. Registration derives the Disabled
  permission and preserves the source authority and an arbitrary Iris
  frame. The rule applies at the original signed byte address.
- A physical singleton free preserves registered taint. At the deleted
  allocation it replaces a previous witness with the issued-tag,
  absent-allocation case. The rule transports the source interpretation
  without changing the registered token.
- The existing mixed tag-view fixture checks that alias `2` can be copied
  before protected activation. Its physical source store of `19` disables
  the alias, and a second physical source store of `23` preserves the
  taint token. The byte remains allocated and both copies through the
  disabled alias fail. The intermediate let leaves the state unchanged.

The sparse copy projection has no successor for a failed positive copy.
The frozen `ispoison` token interpretation and failed-copy candidate proof
are separate from this checked rejection rule. Literal poison produced by
a store's continuation does not supply taint evidence.

## Transport through physical steps

`PhysicalStep` collects the checked source heads and `transport` restores the
same Iris authority at the actual successor. Every persistent token keeps its
original ghost name and key.

- Positive copies use the actual `CopyBindHead.copyPositive` rule for any
  nonempty signed range. At a covered offset a successful read preserves a
  genuinely Disabled ancestor. In the lazy case the protected Active cousin
  forces the read to be local to that cousin. The disabled ancestor stays lazy
  with a non-interior-mutable permission. Outside the range the proof preserves
  the old effective permission, including its default. Zero copies and binds
  leave the state unchanged.
- The sparse write effect works at any range size. It preserves layout,
  retains old entries off the range, and applies the actual mapped write law
  at covered bytes. The exposed Example 18 language store is still one byte.
- The checked mutable function-entry retag inserts one fresh child and uses
  the same range-read theorem for its implicit read. The insertion retains
  every old witness and preserves the first numeric lookup for every issued tag.
- One-scalar physical allocation uses the old tag counter for its new root.
  Even if a formerly absent block is reused, an older registered tag is absent
  in the new singleton tree. This argument needs no address no-reuse invariant.
- Physical `EndCall` uses the covering snapshot fold and exact filtered call
  set. The checked exit class has an empty snapshot or a single activated
  protected write per byte, with the existing `ProtectorEnd.ActivatedExit`
  local Active and cousin conditions. An ending Active witness forces an
  implicit write that makes the pseudo-disabled cousin genuinely Disabled.
  Other points keep their surviving live witnesses. The general exit still
  needs old-call disabled transport through the arbitrary nonchildren-only
  access fold and the removal theorem that turns every pseudo-disabled
  witness owned by the ending call into literal Disabled. In particular the
  checked class omits initialized Reserved read snapshots and multiple
  snapshot events at the same byte. Filtering the calls alone cannot prove
  the removal theorem.

The composed physical client writes 19, discards the write result, allocates
at block 2, discards the returned place, and retags under the protected
writer in block 1. The same token for disabled alias 2 survives allocation
and retag. The client checks that alias 2 still cannot be copied at the
retag endpoint.

## Assembling the Iris interpretation

1. Initialize persistent program ownership from the actual target and source
   tables. Use those same tables in installed dispatch and its continuation.
   [Program ownership](pldi25-example18-program-ownership.md)
2. Allocate the call authority with the borrow world. Initialize public-call
   authority against that same call name. At public registration and
   `EndCall`, reconcile the issued ID and physical call sets with the
   full-empty public fragment. A strong call payload is consumed by its
   separate close rule. [Public call ownership](pldi25-example18-public-call-ownership.md)
3. Initialize one source taint authority. When opening the selected world,
   evaluate its evidence at the actual source state. Apply the per-step
   restoration rules before reclosing the world, including through fixed-target
   source replay. Register new entries only from disabled evidence. Program
   ownership and the unrelated ghost names can be framed.
4. Complete the directional borrow/tag/heaplet world and WF preservation for
   the remaining physical steps. Reestablish the same composite interpretation
   at the physical source pool and successor slot before using the guarded
   continuation. The bridge still needs the frozen resource-valued scalar
   relation, the missing world cases, and guarded whole-table correspondence
   before full `state_interp` or adequacy can follow.

## Frozen anchors

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/logical_state.v:740–788,805–824,1507–1532` gives the source
  authority, persistent token, insertion and lookup, interpretation
  placement, and empty initialization.
- `tree_borrows/trees_equal/disabled_in_practice.v:18–53` and
  `disabled_tag_rejects_read_precisely.v:20–115` give the inclusive ancestor,
  lazy cousin, missing-tag/block, and rejection cases.
- `tree_borrows/step_laws/steps_unique.v:404–409` and
  `tree_borrows/trees_equal/trees_equal_preserved_by_access_base.v:312–339`
  give the access preservation obligation.
- `tree_borrows/trees_equal/trees_equal_create_child.v:58–86` and
  `tree_borrows/step_laws/steps_retag.v:169–176` order fresh child insertion
  before access. `tree_borrows/step_laws/steps_refl.v:25–78` discharges old
  taint on a fresh block using the new root and the old tag bound.
- `tree_borrows/trees_equal/trees_equal_endcall_law_2.v:303–368` handles
  the old-call fold. `trees_equal_endcall_law.v:1185–1250` uses tree
  well-formedness, freshness counters, initialization/permission ordering,
  no active cousins and non-disabled protected parents for call removal.
- `tree_borrows/step_laws/steps_refl_delete.v:57–79` gives the absent-block
  case after deallocation. `steps_refl_endcall.v:125–131` uses the two-phase
  preservation law for protector exit.
- `tree_borrows/step_laws/steps_source_only.v:79–91,150–186` locates the
  commented failed-copy variants. The checked Lean copy rule follows the
  actual executable sparse projection.
