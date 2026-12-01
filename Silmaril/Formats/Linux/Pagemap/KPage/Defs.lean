module

@[expose] public section

namespace Silmaril.Formats.Linux.Pagemap

/-- The 27 flag positions in Linux's stable `kernel-page-flags.h` UAPI. -/
inductive KPageFlag where
  | locked | error | referenced | upToDate | dirty | lru | active | slab | writeback | reclaim
  | buddy | mmap | anon | swapCache | swapBacked | compoundHead | compoundTail | huge
  | unevictable | hwPoison | noPage | ksm | thp | offline | zeroPage | idle | pageTable
  deriving DecidableEq, BEq, Repr

namespace KPageFlag

/-- The least-significant-bit-based UAPI position of a flag. -/
def bit : KPageFlag → Fin 27
  | .locked => 0
  | .error => 1
  | .referenced => 2
  | .upToDate => 3
  | .dirty => 4
  | .lru => 5
  | .active => 6
  | .slab => 7
  | .writeback => 8
  | .reclaim => 9
  | .buddy => 10
  | .mmap => 11
  | .anon => 12
  | .swapCache => 13
  | .swapBacked => 14
  | .compoundHead => 15
  | .compoundTail => 16
  | .huge => 17
  | .unevictable => 18
  | .hwPoison => 19
  | .noPage => 20
  | .ksm => 21
  | .thp => 22
  | .offline => 23
  | .zeroPage => 24
  | .idle => 25
  | .pageTable => 26

/-- The stable flags in increasing bit order. -/
def all : List KPageFlag :=
  [.locked, .error, .referenced, .upToDate, .dirty, .lru, .active, .slab, .writeback, .reclaim,
   .buddy, .mmap, .anon, .swapCache, .swapBacked, .compoundHead, .compoundTail, .huge,
   .unevictable, .hwPoison, .noPage, .ksm, .thp, .offline, .zeroPage, .idle, .pageTable]

/-- Look up a stable flag by its bit position. -/
def ofBit? (index : Nat) : Option KPageFlag := all[index]?

end KPageFlag

/-- A `/proc/kpageflags` word. Each Boolean records the bit as read. Interpretation can depend
on the kernel version, configuration, folio state and observation time. -/
structure KPageFlags where
  /-- `LOCKED`. The page or folio is locked for exclusive access, for example during I/O. -/
  locked : Bool := false
  /-- `ERROR`. Historically an I/O error indicator. The pinned UAPI marks this bit unused. -/
  error : Bool := false
  /-- `REFERENCED`. The page or folio has been referenced since its last LRU enqueue or requeue. -/
  referenced : Bool := false
  /-- `UPTODATE`. The page holds up-to-date data. -/
  upToDate : Bool := false
  /-- `DIRTY`. The page has modified data, for example file data awaiting writeback. -/
  dirty : Bool := false
  /-- `LRU`. The page belongs to an LRU list. -/
  lru : Bool := false
  /-- `ACTIVE`. The page belongs to the active LRU list. -/
  active : Bool := false
  /-- `SLAB`. The page belongs to kernel slab allocator memory. Compound reporting is
  version-dependent. The guide describes head-only reporting, while the pinned code tests the
  containing folio and can expose the slab bit on a tail. -/
  slab : Bool := false
  /-- `WRITEBACK`. The page is undergoing writeback. -/
  writeback : Bool := false
  /-- `RECLAIM`. The page is marked for reclaim after pageout I/O completes. -/
  reclaim : Bool := false
  /-- `BUDDY`. A free page in a buddy allocator block. An order `n` block spans `2^n`
  contiguous pages. Before Linux 4.6, the guide says only the block's first PFN had this bit. -/
  buddy : Bool := false
  /-- `MMAP`. User page tables reference the page or its containing folio. In the pinned
  source a mapping of any part of the folio can set this bit for another constituent PFN. -/
  mmap : Bool := false
  /-- `ANON`. Anonymous memory, such as memory without a backing file. -/
  anon : Bool := false
  /-- `SWAPCACHE`. The page or folio is in the swap cache with an associated swap entry. -/
  swapCache : Bool := false
  /-- `SWAPBACKED`. The page is backed by swap or RAM. -/
  swapBacked : Bool := false
  /-- `COMPOUND_HEAD`. The first page in a physically contiguous compound allocation. The
  pinned implementation reports compound position from the folio snapshot. -/
  compoundHead : Bool := false
  /-- `COMPOUND_TAIL`. A constituent after the head in a compound allocation. -/
  compoundTail : Bool := false
  /-- `HUGE`. The page is part of a HugeTLB allocation. -/
  huge : Bool := false
  /-- `UNEVICTABLE`. The page is excluded from normal LRU reclaim, for example by `mlock`. -/
  unevictable : Bool := false
  /-- `HWPOISON`. The page is marked hardware-poisoned. The pinned export is gated by
  `CONFIG_MEMORY_FAILURE` and takes the folio flag for HugeTLB. -/
  hwPoison : Bool := false
  /-- `NOPAGE`. A pseudo-flag for a missing page frame. Some proc readers instead emit a zero
  word for unavailable PFNs, including the pinned proc reader's no-online-page branch. -/
  noPage : Bool := false
  /-- `KSM`. An anonymous page managed by Kernel Samepage Merging, which shares identical
  page contents. -/
  ksm : Bool := false
  /-- `THP`. The page belongs to a transparent huge page of any size or mapping granularity.
  In the pinned implementation the huge zero page can also carry this bit. -/
  thp : Bool := false
  /-- `OFFLINE`. The page has been marked logically offline. -/
  offline : Bool := false
  /-- `ZERO_PAGE`. A shared base zero page or huge zero page, identified by PFN. -/
  zeroPage : Bool := false
  /-- `IDLE`. Idle-page tracking reports no access since the page was marked idle. A PTE
  access can leave this bit stale until the relevant `/sys/kernel/mm/page_idle/bitmap` read. -/
  idle : Bool := false
  /-- `PGTABLE`. The page is in use as a page table. -/
  pageTable : Bool := false
  /-- Raw positions 27 through 63, with position 27 at the low end. Some positions have
  unstable kernel-internal meanings. All positions are preserved as opaque bits. -/
  unknownHighBits : BitVec 37 := 0
  deriving DecidableEq, BEq, Repr

namespace KPageFlags

/-- Read a named field through its UAPI flag identifier. -/
def get (flags : KPageFlags) : KPageFlag → Bool
  | .locked => flags.locked
  | .error => flags.error
  | .referenced => flags.referenced
  | .upToDate => flags.upToDate
  | .dirty => flags.dirty
  | .lru => flags.lru
  | .active => flags.active
  | .slab => flags.slab
  | .writeback => flags.writeback
  | .reclaim => flags.reclaim
  | .buddy => flags.buddy
  | .mmap => flags.mmap
  | .anon => flags.anon
  | .swapCache => flags.swapCache
  | .swapBacked => flags.swapBacked
  | .compoundHead => flags.compoundHead
  | .compoundTail => flags.compoundTail
  | .huge => flags.huge
  | .unevictable => flags.unevictable
  | .hwPoison => flags.hwPoison
  | .noPage => flags.noPage
  | .ksm => flags.ksm
  | .thp => flags.thp
  | .offline => flags.offline
  | .zeroPage => flags.zeroPage
  | .idle => flags.idle
  | .pageTable => flags.pageTable

/-- Decode the flag word, preserving every bit and every combination of fields. -/
def decode (word : UInt64) : KPageFlags :=
  let bit (flag : KPageFlag) := word.toBitVec.getLsbD flag.bit.val
  { locked := bit .locked
    error := bit .error
    referenced := bit .referenced
    upToDate := bit .upToDate
    dirty := bit .dirty
    lru := bit .lru
    active := bit .active
    slab := bit .slab
    writeback := bit .writeback
    reclaim := bit .reclaim
    buddy := bit .buddy
    mmap := bit .mmap
    anon := bit .anon
    swapCache := bit .swapCache
    swapBacked := bit .swapBacked
    compoundHead := bit .compoundHead
    compoundTail := bit .compoundTail
    huge := bit .huge
    unevictable := bit .unevictable
    hwPoison := bit .hwPoison
    noPage := bit .noPage
    ksm := bit .ksm
    thp := bit .thp
    offline := bit .offline
    zeroPage := bit .zeroPage
    idle := bit .idle
    pageTable := bit .pageTable
    unknownHighBits := word.toBitVec.extractLsb' 27 37 }

/-- Pack the stable flags below the opaque high field. -/
def encode (flags : KPageFlags) : UInt64 :=
  let bits := KPageFlag.all.map flags.get
  let low := BitVec.cast (n := bits.length) (m := 27) (by simp [bits, KPageFlag.all])
    (BitVec.ofBoolListLE bits)
  UInt64.ofBitVec (flags.unknownHighBits ++ low)

end KPageFlags

/-- A `/proc/kpagecount` word. The raw interface carries the reported number of mappings. Use
kernel and allocation context to select the corresponding count interpretation. -/
structure KPageCount where
  count : UInt64
  deriving DecidableEq, BEq, Repr

namespace KPageCount

def decode (word : UInt64) : KPageCount := ⟨word⟩

def encode (record : KPageCount) : UInt64 := record.count

/-- In the exact interpretation, the count equals the tracked mappings of this base page,
including mappings that cover it through a larger page-table entry. -/
def ExactFor (record : KPageCount) (pageMappings : Nat) : Prop :=
  record.count.toNat = pageMappings

/-- Coherent, non-overflowing reverse-map counters for a large folio in the pinned kernel's
averaged mapcount profile. Each tracked entry contributes once, including entries that cover
several base pages. `entireMappings` counts entries mapping the folio as a unit. -/
structure LargeFolioMapcounts where
  order : Nat
  orderPositive : 0 < order
  entireMappings : Nat
  partialMappings : Nat

/-- At least one constituent page is covered by a tracked mapping. -/
def LargeFolioMapcounts.AnyMapped (counts : LargeFolioMapcounts) : Prop :=
  0 < counts.entireMappings ∨ 0 < counts.partialMappings

/-- The reported count for each constituent PFN in this large-folio profile. At the pinned
revision `folio_average_page_mapcount` adds half the folio size before dividing the partial
entry count by that size, then adds the entire-folio count and enforces a minimum of one when
there are partial mappings. -/
def LargeFolioMapcounts.reportedAverage (counts : LargeFolioMapcounts) : Nat :=
  if counts.partialMappings = 0 then counts.entireMappings
  else
    let pages := 2 ^ counts.order
    max 1 (counts.entireMappings + (counts.partialMappings + pages / 2) / pages)

/-- The pinned averaged interpretation uses the same reported count for every constituent
PFN. A positive count can therefore accompany a constituent with zero mappings of its own. -/
def AverageFor (record : KPageCount) (counts : LargeFolioMapcounts) : Prop :=
  record.count.toNat = counts.reportedAverage

end KPageCount

/-- A `/proc/kpagecgroup` word containing a memory cgroup inode number or raw zero.
`CONFIG_MEMCG` controls whether the array is created. A caller can use `Option KPageCgroup`
for availability, where `some (decode 0)` records an actual zero word. -/
structure KPageCgroup where
  inode : UInt64
  deriving DecidableEq, BEq, Repr

namespace KPageCgroup

def decode (word : UInt64) : KPageCgroup := ⟨word⟩

def encode (record : KPageCgroup) : UInt64 := record.inode

/-- The inode reported by an available word, if nonzero. In the pinned source a zero word can
indicate no memory-cgroup charge or no online page for this PFN. A nonzero inode can identify
the closest online ancestor of the charged cgroup and can be reused after the observation. -/
def reportedInode? (record : KPageCgroup) : Option UInt64 :=
  if record.inode = 0 then none else some record.inode

end KPageCgroup

end Silmaril.Formats.Linux.Pagemap
