# Pinned-Go dictionary profiles

`Silmaril.Languages.Starlark.Lists.GoDictionary.Thms` exposes a separate
executable dictionary profile. `Bucket.empty` and `set` build an eight-slot
table with no deletion. `get` computes the query hash and selects the probe
candidates from the occupied slots. Keys and values use the existing heap
carriers. Tuple key fields must remain immutable for the lifetime of the
table. The resolved interpreter continues to use its canonical key cache.
[Definitions](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Defs.lean) · [Canonical profile](starlark-lists.md#dictionary-membership-and-lookup-profiles)

## Hashing

Keys in this profile are `None`, Booleans, integers, binary64 values and
nested tuples of those values. The integer hash uses the low 32 bits of the
signed value in the int32 range and of the magnitude outside it. The
binary64 path reuses the exact decoder. It applies Go's signed int64
conversion in range and rational division outside that range. Go hashes
infinities and NaNs to one constant. Tuples mix the raw field hashes, with
all arithmetic in 32 bits. The table reserves zero only after the whole key
has been hashed. A heap-sized bound on tuple reads admits the finite acyclic
keys of this profile and terminates on a malformed graph.
[Pinned integer hash][int-hash] · [Pinned float conversion][float-int] · [Pinned float hash][float-hash] · [Pinned tuple mixer][tuple-hash]

`intHash_toNat` states the modular formula. `hashesAt_iff` connects
successful executable hashing to independent field and mixer rules,
including binary64 decoding. The fixtures compare 25 exact raw hash words
with pinned Go, including signed int32 boundaries, a large negative integer,
fractional and out-of-int64 floats, and two unequal deep tuple keys with the
same hash.
[Theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Thms.lean) · [Lean fixtures](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Checks.lean) · [Go oracle](../../../scripts/starlark/go-dictionary/check.go)

## Slots and observations

The occupied suffix represents slots in ascending order. Insertion uses
the highest vacant slot. A probe compares only entries with the normalized
query hash, using the default depth for each reached key comparison.
`candidates_slots` identifies that traversal with filtering the physical
slots. `set_hit_slots` and `set_miss_slots` give the exact slot update after
a hit or a miss with room. A hit names a live row and replacement keeps its
key and hash. Iteration follows the reverse of occupied slot order, so
writing through an equivalent key preserves its displayed key and position.
A miss at capacity is a profile rejection. Go grows its table on that path.
[Pinned slot insertion][insert] · [Pinned lookup][lookup] · [Ordered agreement](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Thms.lean)

`looksUp_iff` proves exact raw lookup agreement with the independent hash
and ordered probe premises. Both `contains` and `equalWith` use that
lookup and observe a reached key-depth error as a miss. Excluded keys and
malformed model reads retain their errors. Outer dictionary equality checks
size and walks the left insertion order, passing the remaining depth to the
supplied value comparator. A deep key collision can produce a raw error
before the cyclic value is reached. The paired fixtures exercise this case.
[Pinned membership][membership] · [Pinned dictionary equality][equality] · [Lean fixtures](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Checks.lean)

## Growth and overflow chains

`GoDictionary.Growth.Thms` exposes a table starting at one bucket. Its
width is a power of two. Go hashes the query once, selects a home with the
32-bit mask, and walks the primary bucket and overflow links in ascending
slot order. It compares only matching full stored hashes. An error aborts
the insertion, and a hit replaces the value in place. Only a miss tests
overload. The exact predicate is at least eight entries and twice the entry
count at least thirteen times the bucket count. This is Go's 6.5 load test
on representable counts and power-of-two widths. The first thresholds are
eight, thirteen, and twenty-six entries. After doubling, the old count
always leaves room for the retried insert.
[Pinned insertion][insert] · [Pinned overload and rehash][grow]

The model derives each home chain from the chronological rows. A new entry
takes the last vacant slot in that chain. When every slot is occupied, the
first entry of a new overflow block goes in slot zero. Later entries fill
that block from its last slot down. `slots_wellFormed` proves the occupied
slots form a permutation of the indexed home rows and gives the exact
number of eight-slot blocks. The append theorems give the slot updates and
`probe_slots_iff` connects the executable probe to independent ordered
rules for hits, misses, and first reached comparison errors.
[Growth definitions](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Growth/Defs.lean) · [Growth theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Growth/Thms.lean)

Go rehashes in linked insertion order, recomputing each stored key's hash.
For every chronological prefix, `home_double` identifies the new home as
the old home's stable subsequence under the wider mask. `candidates_double`
lays out that subsequence before selecting full-hash matches. The second
split can change the order of collisions by moving an entry from overflow
back into the primary bucket. An exhausted miss still transfers between
widths because it already tested every matching hash and each test returned
false. Errors reached before overload propagate, and lookups after growth
follow the new slot order.
[Pinned rehash][grow] · [Growth theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Growth/Thms.lean)

`Replayable` records stable hashes and the comparisons required for
successful replay. Each later key must miss every earlier key with the
same stored hash. It holds for an empty table and successful inserts and
replacements preserve it in a fixed key heap. `reinserts_of_replayable`
gives the replay steps from any permitted prefix, and `reinserts_double`
lifts them to the wider mask. `rehash_run` proves that replay from an empty
wider table returns the exact widened table with the original stored
keys, values, and chronological order. `set_grow` connects this layout
to the overloaded miss and its retry.
[Growth theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Growth/Thms.lean)

The paired controls cover the second rehash, multiple overflow links, and
the reordered same-hash candidates when a different hash moves to the other
home. Ordinary numeric keys check iteration order and key identity after
float alias replacement. Oracle-only trace keys observe the actual probe
order and hash recomputation. The depth controls exercise errors at both
thresholds and verify that equality treats a reached lookup error as a miss
before comparing a cyclic value after the second rehash.
[Growth fixtures](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Growth/Checks.lean) · [Go fixture](../../../scripts/starlark/go-dictionary/check.go)

The profiles assume an unfrozen table without active iterators and stable
tuple key reads. The mathematical layout and replay proofs quantify over
every power-of-two width. Go correspondence assumes successful allocation
and representable Go widths and entry counts.

## Deletion and slot reuse

`GoDictionary.Deletion.Thms` exposes the standalone table with stable slot
addresses. The slot map stores rows, the insertion list links those same
addresses, and the overflow counts retain allocated chains. `WellFormed`
ties the two views together. Every occupied slot belongs to the correct
home, is within its allocated chain, and appears exactly once in the
insertion list. Every linked address is occupied. The live count stays
within the width's load threshold.
[Definitions](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Deletion/Defs.lean) · [Theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Deletion/Thms.lean)

Delete hashes the key and scans the selected chain in ascending slot order,
testing the full-hash candidates until the first match or comparison
error. A hit clears that one cell, returns its previous value, and unlinks
the same address. All surviving slots, stored keys, and chronological
positions relative to one another are preserved. Empty overflow links stay
allocated. The linked list is represented by its addresses in order.
`deletes_iff` proves exact agreement with the independent ordered rules,
including the unchanged table on a miss and the raw error on failure.
`unlink_candidates` shows that every post-delete probe sees the old order
with the cleared address removed. Membership and dictionary equality still
observe a reached key-depth failure as a miss.
[Pinned deletion][delete] · [Delete rules](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Deletion/Operational/Defs.lean) · [Theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Deletion/Thms.lean)

A later insert checks overload after its initial probe, using the live
count. With room it fills the highest vacant slot anywhere in the selected
chain, or allocates a new link at slot zero when the chain is full. Each
new key goes at the tail of the insertion list, including a key reinserted
through an alias. A replacement updates only its existing value.
`delete_replayable` preserves the stable-hash, pairwise-miss invariant
because surviving rows form a subsequence. `grow_replay` uses the
width-parametric replay rules to reconstruct the exact widened table from
an empty slot map, with survivor order and key identity preserved. The
retry uses the survivor candidates in their rebuilt physical order.
[Pinned insertion][insert] · [Pinned rehash][grow] · [Theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Deletion/Thms.lean)

The paired controls cover primary and overflow holes, reuse of an empty
retained link, alias reinsertion, and a second rehash with holes still
present. The Go guard controls confirm that freeze and active iteration
reject deletion before hashing, and that a never-initialized Go dictionary
returns a miss before hashing. The admitted profile starts with an
initialized table, as with `NewDict(0)`, and requires an unfrozen table
without active iterators. Mutable key reads, process-dependent string
hashing, callable keys, recursive Go-profile values, and canonical
interpreter integration remain separate.
[Pinned mutability guards][guards] · [Lean controls](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Deletion/Checks.lean) · [Go controls](../../../scripts/starlark/go-dictionary/check.go)

## Agreement with canonical dictionary operations

`GoDictionary.Abstraction.Thms` connects the explicit-slot table to the
canonical list of entries. The relation ties each live slot to one cached
entry at the same insertion position. It preserves the original key and
value, including a float's stored bits. The proof uses well-formed slots,
stable replayable rows, and unique canonical codes. The resolved
interpreter continues to use the canonical backend.
[Abstraction definitions](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Defs.lean) · [Canonical coverage](starlark-lists.md#dictionary-membership-and-lookup-profiles)

A coherent key profile validates each admitted key with both
`State.keyOf` and the pinned hash. Equal codes imply equal stored hashes.
Comparisons between candidates sharing a full hash are total and return
exactly the code test. `lookup_agrees` then selects the same full entry or
miss in both tables. The hash narrows the physical search, and the unique
canonical code identifies the result regardless of slot order. All scalar
keys satisfy these laws in any heap. The pinned scalar hash factors through
the canonical code, including signed zero, equal integers and floats,
NaNs, and infinities. Booleans retain their own code.
[Abstraction theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Thms.lean)

`set_agrees` relates both branches of physical assignment to
`putEntry`. A hit keeps the stored key and position. An insert appends
the key, including when it first rehashes the table. `readDict_agrees`
gives the canonical subscript value or missing-key error and its unchanged
state. `writeDict_agrees` gives the exact canonical cell update and
relates the successor tables when the key observations stay coherent.
Scalar coherence holds before and after any such update. The paired
controls cover same-hash integers, both rehashes, numeric values around
2^53, and alias replacement through negative zero and a different NaN
payload.
[Lean controls](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Checks.lean) · [Pinned Go controls](../../../scripts/starlark/go-dictionary/check.go)

The physical rules still preserve the first reached error. In the
separating control the canonical cache hits a ten-level tuple alias and
misses an unequal tuple with the same stored hash. Physical lookup reaches
a depth error in both cases, and Go membership observes a miss. The
bounded tuple profile below checks cache agreement and the depth
condition before admitting a key.
[Paired depth controls](../../../scripts/starlark/go-dictionary/check.go) · [Lean controls](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Checks.lean)

The read theorem permits frozen cells. The successful-write theorem
assumes a live unfrozen dictionary and no active iterator on its address.
The guard bridge below extends this result to rejected writes. Strings
use the explicit seeded profile below.
Functions and builtins need identity and hash laws covering their names
and bound receivers.
[Pinned mutability guards][guards] · [Pinned string hashing][string-hash] · [Pinned function hash][function-hash] · [Pinned builtin hash][builtin-hash]

## Mutation guards and allocation

`GoDictionary.Guards.Thms` adds a stateful wrapper for assignment and
direct deletion. A freeze flag and an active iterator count gate both
operations before hashing. Freeze wins when both guards apply.
`guard_agrees` proves the exact canonical write error and the unchanged
state on both sides. The canonical error carries the receiver address.
The Go wrapper observes the guard reason, and the oracle checks Go's
operation-specific error text. Entering an iterator preserves the
relation. A frozen Go dictionary leaves its count alone while the
canonical loop pushes the address. The shared guard still observes
freeze. Go iterator lifetime and shared-store execution remain separate
from this wrapper's mutation proofs.
[Pinned mutability guards][guards] · [Pinned iterator entry][go-iterators] · [Guard theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Guards/Thms.lean)

A zero-value Go dictionary has no allocated buckets and can represent a
live empty canonical cell. After the guards pass, Go assignment allocates
storage before hashing, so even a hash error leaves the empty buckets
allocated. A rejected guard leaves allocation and rows intact. Direct
deletion of unallocated storage misses before hashing. Direct deletion
of initialized empty storage hashes, and a reached hash error leaves
that table intact. The direct-delete proof also lifts the exact removed
value and state of an admitted deletion. Go's `popitem` checks emptiness
before calling `Delete`, and a frozen empty dictionary reports
`popitem: empty dict`.
[Pinned assignment][insert] · [Pinned deletion][delete] · [Pinned popitem][go-popitem]

`writeDict_lockstep` covers scalar insertion and replacement, including
initialization, and classifies shared unhashable list, dictionary and
range keys. Canonical key validation reports `unhashableKey`, and the
standalone hash reports `unsupportedKey` for those carriers. The paired
outcome records the exact state on each side. An uninitialized canonical
binding fails while evaluating the receiver, and a missing canonical
heap cell reports its address error. These failures are separate from
Go's zero-value dictionary. Canonical display insertion checks key and
duplicate entries before calling its cell edit. Its raw helper can
therefore report a key error on a frozen receiver. Actual displays
construct their own dictionary and follow a separate evaluation rule.
[Canonical coverage](starlark-lists.md#dictionary-mutation-guards) · [Pinned display instruction][go-display]

The denotation theorem starts the physical mutation after right-hand
side, receiver and key evaluation, in that order. A key-expression
error precedes the guards. Earlier effects are retained at the state
reached by the failing operand or guard. Both fixtures exercise keys
that fail if hashing or encoding is reached. The Go controls record
operand and hash calls, and the Lean controls observe allocation effects
retained on rejection. Canonical and standalone backends remain separate.
The bounded tuple and seeded text profiles below also use the guard
bridge. Callable keys remain separate.
[Pinned RHS compilation][go-assignment] · [Pinned target compilation][go-assignment-target] · [Pinned subscript instruction][go-setindex] · [Lean controls](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Guards/Checks.lean) · [Go controls](../../../scripts/starlark/go-dictionary/check.go)

## Bounded tuple coherence

`GoDictionary.Abstraction.Tuple.Thms` admits scalars and tuples built
from them. `observeAt` reads each live tuple cell, admits every field,
and checks the stored code against the bracketed concatenation of the
field codes. Missing or wrong-kind cells, missing or inconsistent
caches, unsupported leaves, and exhausted paths yield no admission.
The budget is `min 10 (heap.size + 1)` and each reached node consumes
one level. This allows nine tuple levels followed by a scalar when the
heap supplies the reads. Empty tuples also consume one level. A cycle
cannot finish the all-fields traversal within this budget.
[Tuple definitions](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Tuple/Defs.lean) · [Pinned tuple comparison](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1200-L1211)

The proof recovers field boundaries from well-bracketed codes. It
shows that Go's bounded comparison returns the code test for every
admitted pair, including collisions. Equal codes give equal raw hashes.
The tuple mixer consumes raw child words, including zero, and the table
reserves zero only on the final word. There is no agreement claim for
unadmitted comparisons. The ten-level separating control still reaches
a raw Go depth error even when the canonical cache can decide.
[Tuple theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Tuple/Thms.lean) · [Pinned tuple hash][tuple-hash] · [Separating control](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Checks.lean)

`StableReads` requires a nonshrinking heap and preservation of existing
tuple fields and caches at their original addresses. Freeze flags may
change. Heap append satisfies the condition and retains every earlier
observation and related live row, even when the new snapshot admits
more keys. Editing a dictionary cell preserves the entire profile.
The profile supports canonical lookup agreement and guarded insertion
and replacement, including preservation of original key identity and
iteration order. The guard proof uses the existing post-operand
mutation rule. The two backends remain separate.
[Heap and mutation theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Tuple/Thms.lean)

Paired fixtures exercise the nine-level boundary, a signed-zero alias,
an unequal same-hash tuple, Boolean separation, an empty child tuple,
and guarded updates. Lean also checks rejection of stale caches, cycles,
and dangling reads.
[Lean controls](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Tuple/Checks.lean) · [Go controls](../../../scripts/starlark/go-dictionary/check.go)

## Seeded text coherence

The standalone growing and slot-based tables accept an explicit
`TextHash.Seed` observation. The observation maps a byte sequence to the
64-bit result of `maphash` for one Go process and seed. A table and its
relation use the same observation throughout their lifetime, including
rehash. Omitting the observation selects the existing scalar and tuple
profile. Go's private `maphash.Seed` is process-local. The proof is
parametric in its byte-to-word observation and makes no claim about the
runtime algorithm or a portable seed representation.
[Pinned string hashing][string-hash] · [Go maphash seed contract][maphash] · [Hash definitions](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/TextHash/Defs.lean)

The hash uses 32-bit FNV-1a below 12 bytes. At 12 bytes or more it
XOR-folds the two halves of the observed word. Tuples mix the raw child
words and zero is reserved on the final key hash. Valid UTF-8 text is
the shared string carrier. `utf8_eq_iff` identifies equality of its
bytes with exact Lean string equality, which also decides equality
of canonical string codes. Unicode normalization does not enter this
test. The Starlark spec allows UTF-8 or UTF-16 elements and leaves
invalid sequences to the implementation. Pinned Go admits arbitrary
string bytes and distinguishes `bytes` keys, even though they share
the same hash function. This profile admits only valid UTF-8 strings.
[Starlark string spec][string-spec] · [Pinned Go string comparison][go-string] · [Pinned Go bytes hashing][go-bytes] · [Encoding theorem](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/TextHash/Thms.lean)

`profileWith` admits text as a leaf alongside scalars. The tuple budget
and stable-read condition apply unchanged. The theorems give total
comparison and equal raw hashes for equal codes, lookup and canonical
read agreement, and guarded insertion and replacement with original
stored keys and iteration order. The assignment theorem starts after
operand evaluation. A ten-level tuple with a text leaf can hash but
still reach a depth error in physical lookup. Callable keys and
interpreter backend integration remain separate.
[Bridge theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Tuple/Thms.lean)

The paired controls compare exact short raw hashes, including a real
FNV-1a collision, multibyte text, and an embedded NUL. Pinned Go
also checks same-process long hash equality, replacement through a
mixed tuple alias after growth, key order, guards, and the depth boundary. Its separate
public `maphash` seed checks byte/string consistency. Lean's long-path
fold words, forced collision, and zero reservation use synthetic
observations. The controls do not compare long raw hash words across
Lean and Go.
[Lean controls](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Tuple/Checks.lean) · [Pinned Go controls](../../../scripts/starlark/go-dictionary/check.go)

## Checked evaluator reads

`Evaluator.runChecked` accepts a resolved expression with an outer dictionary
subscript, `in`, or `not in` and uses the ordinary resolved validator.
`Evaluator.Source.runUtf8` checks a complete UTF-8 file through the existing
frontend and module resolver. It opts the right-hand side of the final
top-level assignment into the same operation and runs earlier commands and
both operands canonically. The source entry point uses an empty import
catalog. Ordinary checked execution still selects the canonical evaluator.
[Resolved entry and proofs](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Evaluator/Thms.lean) ·
[Source entry and proof](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Evaluator/Source/Thms.lean)

A read checks the receiver cell, then the canonical key error, in that
order. It admits the reached query against the bounded seeded profile and
replays the live dictionary rows with the same seed. The replay must
reproduce the canonical rows exactly, including cached codes, original
keys, values, and order. A stale cache, duplicate row, unsupported leaf,
or exhausted tuple path can exclude the query or table. Exclusion has
its own result. A physical lookup on admitted rows is total and selects
the identical full entry or records a miss. The read preserves the
reached state. Operand effects, terminal assignment, and ordinary module
publication use the existing rules. The refinement theorem compares the
complete result and store to canonical execution, including reached
runtime errors.
[Snapshot and lookup theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Evaluator/Thms.lean)

The seed is a stable byte-to-word observation supplied by the caller.
No initial physical table or external heap proof is required. The
snapshot rebuilds at each selected read, after operand effects, and
uses the existing tuple cache checks and depth budget. Maintaining a
persistent mirror would require synchronization through every path that
can modify the canonical dictionary. Nested reads in operands, writes,
and general expression traversal use the canonical evaluator.
[Seed assumptions](#seeded-text-coherence)

The shared fixture text runs through both Lean evaluators and pinned
Starlark-Go. It covers a real short-string collision, mixed numeric
tuple aliases, misses, and a key call that mutates the dictionary.
It also observes the state after an operand error. Go membership masks
a reached hash or depth error as a miss. The opt-in evaluator preserves
the canonical unhashable-key error and explicitly excludes an
out-of-budget tuple. Lean uses a synthetic observation for long strings,
while the Go interpreter uses its private process seed. These controls
compare the observable Starlark results.
[Same-source Lean controls](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Evaluator/Source/Checks.lean) ·
[Go fixture runner](../../../scripts/starlark/go-dictionary/evaluator/check.go) ·
[Pinned membership][membership]

## Checked evaluator writes

The opt-in source runner also selects a final ordinary subscript assignment.
It uses canonical operand evaluation in RHS, receiver, key order and
takes the snapshot from the state these operands reach. On a dictionary
target it checks the receiver address, freeze and iterator guards, cell
kind, and canonical key validity in that order. An operand error
precedes these checks. Freeze wins over iteration. Guards and key
validation errors retain the post-operand state. Excluded queries and
rows have distinct profile results. The final augmented assignment
remains outside this opt-in entry point.
[Write entry and theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Evaluator/Write/Thms.lean)

After admission the checked physical set returns the successor snapshot.
The evaluator projects its ordered live rows back into the original
dictionary address. Refinement identifies that cell update with canonical
`putEntry`, preserving original stored key bits and position on replacement
and appending a new key on insertion. It preserves other cells and the
reached bindings, slots, and iterator stack, so references to the same
dictionary and values retain their identity. The source theorem also
covers publication and caller restoration. Its catalog form handles a
previously frozen dictionary from a loaded module.
[Source refinement](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Evaluator/Source/Thms.lean)

The same source text exercises operand order and allocation, the first
growth boundary, a short-hash collision, and typed observation of the
original signed-zero key in a seeded tuple. Earlier read cases run
unchanged. Frozen and earlier key-expression failures use an identical
source fixture with a host-supplied frozen dictionary. A Lean check
compares the reached heap and iterator stack and inspects retained
allocations and shared references. The active-iterator path is tested
with explicit reached state since a terminal source assignment starts
outside iteration. The pinned Go controls check observable errors and
ordered entries. Lean supplies a synthetic observation of the long
hash, and the theorem is parametric in the caller-supplied seed.
[Same-source write controls](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Evaluator/Source/WriteChecks.lean) ·
[Pinned assignment and mutation][go-setindex]

The scope is one terminal operation. Operand reads and mutations execute
on the canonical path. The snapshot models logical rows and guards,
with fresh physical replay on the open path. Its temporary bucket layout,
Go host allocation, and runtime seed internals are outside the canonical
store observation.

## Checked top-level sequences

`Evaluator.Source.Sequence.runUtf8` validates a complete UTF-8 module and
selects commands in source order. A named assignment selects a read
when its outer expression is a subscript, `in`, or `not in`. An ordinary
subscript assignment selects the checked write. Read admission still
requires a dictionary receiver. A list write is excluded and an
invalid assignment target reaches the usual runtime error. A reached
profile rejection stops the sequence. Other commands execute
canonically, including loads, expression statements, function bodies,
compound commands, and augmented assignments. The selected commands
evaluate their operands canonically. The terminal-only entry point
remains available for its narrower selection policy.
[Dispatch definitions](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Evaluator/Source/Sequence/Defs.lean)

The entire run uses one explicit stable hash observation. Each selected
operation rebuilds its snapshot from the live rows reached after its
operands. There is no persistent physical table carried across commands.
`runCommand_refines` compares each projected result and full state with
the canonical command. `runCommands_refines` lifts that agreement to
the sequence. `first_failure` identifies the successful canonical
prefix and first failing command at the same store, including when the
failing command is excluded by this profile. The suffix is unreached
on either kind of failure. Source refinement includes successful
publication and runtime errors. Parsing and validation errors agree
before execution. Profile rejection skips publication and restores the
caller's frame with the reached heap.
[Sequence theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Evaluator/Source/Sequence/Thms.lean)

Four shared source cases exercise writes and reads through dictionary
aliases, an unequal short-hash collision and replacement, seeded text
replay, and a later runtime error or profile rejection after observable
writes. The prior read and write fixture sources also run unchanged.
Lean compares the projected outcomes and reached heaps, checks shared
addresses, and checks caller restoration on success and both failures.
Pinned Go observes the same admitted source results. It continues past
the callable-key membership that the opt-in profile excludes, so that
case records the Go result and the exact Lean stopping point separately.
The long-hash observation in Lean is synthetic.
[Same-source controls](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Evaluator/Source/Sequence/Checks.lean) ·
[Pinned Go runner](../../../scripts/starlark/go-dictionary/evaluator/check.go)

## Reproduction

```sh
lake build --wfail +Silmaril.Languages.Starlark.Lists.GoDictionary.Checks \
  +Silmaril.Languages.Starlark.Lists.GoDictionary.Growth.Checks \
  +Silmaril.Languages.Starlark.Lists.GoDictionary.Deletion.Checks \
  +Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Checks \
  +Silmaril.Languages.Starlark.Lists.GoDictionary.Guards.Checks \
  +Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Checks \
  +Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash.Thms
fixture="$(pwd)/scripts/starlark/go-dictionary/check.go"
oracle="$(mktemp -d)"
git clone https://github.com/google/starlark-go.git "$oracle"
git -C "$oracle" checkout --detach 4f4267fb140d1e8b91c9bce55cee2f809e8840dd
(cd "$oracle" && go run "$fixture")
```

To run the shared source cases using the pinned checkout from above:

```sh
lake build --wfail +Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.Checks
driver="$(pwd)/scripts/starlark/go-dictionary/evaluator"
fixtures="$(mktemp)"
lake env lean -DwarningAsError=true --run "$driver/Fixtures.lean" > "$fixtures"
(cd "$oracle" && go run "$driver/check.go" < "$fixtures")
```

[int-hash]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/int.go#L183-L193
[float-int]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/int.go#L447-L462
[float-hash]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L476-L491
[tuple-hash]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1186-L1199
[insert]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L78-L150
[grow]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L153-L175
[delete]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L285-L330
[guards]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L332-L340
[lookup]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L177-L201
[membership]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1030-L1048
[equality]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L921-L951
[string-hash]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L430-L450
[function-hash]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L759-L765
[builtin-hash]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L832-L851
[go-iterators]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L393-L427
[go-popitem]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1273-L1288
[go-display]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L469-L487
[go-assignment]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1093-L1098
[go-assignment-target]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1265-L1273
[go-setindex]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L427-L436
[string-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#strings
[maphash]: https://pkg.go.dev/hash/maphash#Seed
[go-string]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L580-L608
[go-bytes]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1764-L1771
