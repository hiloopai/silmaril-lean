module

public import Silmaril.X86.ABI.SysV.Defs
import Silmaril.Proofs.X86.ABI.SysV.Traversal

/-! Properties of the LP64 boundary. In particular, `entry_traversal`
transports the typed entry contract to the entire callee va_arg sequence. -/

public section
namespace Silmaril.X86.ABI.SysV

open Silmaril.Machine.SystemV.Abi

/-! ## Types and representation -/

theorem group_grid (size alignment : Nat) (fields : ClassMembers) (origin off : Nat)
    (grid : origin % 64 = 0) :
    let f := (ClassTree.group size alignment fields).place origin off
    (origin + f.offsetBits) % 64 = 0 ∧
      ∀ member, origin + f.offsetBits + (off % 64 + member) = origin + off + member :=
  @Silmaril.Proofs.X86.ABI.SysV.group_grid size alignment fields origin off grid

theorem group_at_origin (size alignment : Nat) (fields : ClassMembers) (sh : Shape)
    (offsets : List Nat) :
    let l := Layout.group size alignment fields sh offsets
    (l.tree.place 0 0).object.classes = l.object.classes :=
  @Silmaril.Proofs.X86.ABI.SysV.group_at_origin size alignment fields sh offsets

theorem promote_idempotent (t : Ty) : t.promote.promote = t.promote :=
  @Silmaril.Proofs.X86.ABI.SysV.promote_idempotent t

theorem isPromoted_iff (t : Ty) : t.isPromoted = true ↔ t.promote = t :=
  @Silmaril.Proofs.X86.ABI.SysV.isPromoted_iff t

theorem extra_promoted (t : Ty) (profile : Profile) (o : Object)
    (ok : t.extraObject profile = .ok o) : t.promote = t ∧ t.object profile = .ok o :=
  @Silmaril.Proofs.X86.ABI.SysV.extra_promoted t profile o ok

theorem canonical_matches (p : Pattern) : p.Matches ⟨p.mask, p.canonical⟩ :=
  @Silmaril.Proofs.X86.ABI.SysV.canonical_matches p

theorem fieldsAt_project (s : Shape) (tags : s.Tags) (raw : Nat) :
    s.FieldsAt (s.project tags raw) raw :=
  @Silmaril.Proofs.X86.ABI.SysV.fieldsAt_project s tags raw

theorem project_fieldsAt (s : Shape) (v : s.Value) (raw : Nat) (h : s.FieldsAt v raw) :
    s.project (s.tagsOf v) raw = v :=
  @Silmaril.Proofs.X86.ABI.SysV.project_fieldsAt s v raw h

theorem decode_sound (s : Shape) (tags : s.Tags) (p : Pattern) (v : s.Value)
    (h : s.decode tags p = some v) : s.Represents v p :=
  @Silmaril.Proofs.X86.ABI.SysV.decode_sound s tags p v h

theorem decode_complete (s : Shape) (v : s.Value) (p : Pattern) (h : s.Represents v p) :
    s.decode (s.tagsOf v) p = some v :=
  @Silmaril.Proofs.X86.ABI.SysV.decode_complete s v p h

/-! ## Allocation and frame -/

theorem alignUp_ge (x a : Nat) : x ≤ alignUp x a :=
  @Silmaril.Proofs.X86.ABI.SysV.alignUp_ge x a

theorem spill (c : Cursor) (named : Bool) (o : Object) (h : c.fits named o = false) :
    ∃ addr, (c.step named o).1.place = .stack addr ∧
      c.overflow ≤ addr ∧ addr % max 8 o.align = 0 ∧
      addr + o.size ≤ (c.step named o).2.overflow ∧
      (c.step named o).2.overflow % 8 = 0 ∧
      (c.step named o).2.gp = c.gp ∧ (c.step named o).2.fp = c.fp :=
  @Silmaril.Proofs.X86.ABI.SysV.spill c named o h

theorem step_bounds (c : Cursor) (named : Bool) (o : Object) (h : c.valid) :
    (c.step named o).2.valid ∧ c.overflow ≤ (c.step named o).2.overflow :=
  @Silmaril.Proofs.X86.ABI.SysV.step_bounds c named o h

theorem allocate_bounds (c : Cursor) (named : Bool) (os : List Object) (h : c.valid) :
    (c.allocate named os).2.valid ∧ c.overflow ≤ (c.allocate named os).2.overflow :=
  @Silmaril.Proofs.X86.ABI.SysV.allocate_bounds c named os h

theorem stack_bounds (c : Cursor) (named : Bool) (os : List Object) (h : c.valid)
    (a : Allocation) (ha : a ∈ (c.allocate named os).1) (addr : Nat)
    (stack : a.place = .stack addr) :
    c.overflow ≤ addr ∧ addr % max 8 a.object.align = 0 ∧
      addr + a.object.size ≤ (c.allocate named os).2.overflow :=
  @Silmaril.Proofs.X86.ABI.SysV.stack_bounds c named os h a ha addr stack

theorem stack_ordered (c : Cursor) (named : Bool) (os : List Object) (h : c.valid) :
    (c.allocate named os).1.Pairwise (fun a b => ∀ x y,
      a.place = .stack x → b.place = .stack y → x + a.object.size ≤ y) :=
  @Silmaril.Proofs.X86.ABI.SysV.stack_ordered c named os h

theorem plan_prefix (s : Signature) (base : Nat) (p : Plan) (ok : s.plan base = .ok p) :
    ({ s with mode := .fixed } : Signature).plan base =
      .ok { p with extras := [], finish := p.start, variadic := false } :=
  @Silmaril.Proofs.X86.ABI.SysV.plan_prefix s base p ok

theorem plan_traversal (s : Signature) (base : Nat) (p : Plan) (ok : s.plan base = .ok p) :
    p.start.valid ∧ p.finish.valid ∧ p.start.overflow ≤ p.finish.overflow ∧
    ∃ os, s.mode.extras.mapM (·.extraObject s.profile) = .ok os ∧
      p.start.allocate false os = (p.extras, p.finish) :=
  @Silmaril.Proofs.X86.ABI.SysV.plan_traversal s base p ok

theorem observeOutput_written (s : Ffi.State) (before : Silmaril.Process.Memory)
    (addr off : Nat) (bs : List Silmaril.Process.Byte)
    (written : before.writeBytes addr bs = some s.machine.memory) :
    observeOutput s ⟨off, bs.length, .memory addr⟩ =
      some (bs.foldr (fun b n => b.toNat + 256 * n) 0) :=
  @Silmaril.Proofs.X86.ABI.SysV.observeOutput_written s before addr off bs written

theorem unrestricted_frame (call : Ffi.Call) (final : Ffi.State) (extra : Ffi.Footprint) :
    Ffi.Frame (fun x => unrestrictedWrites x ∨ extra x) call final ↔
      final.machine.memory.regions = call.initial.machine.memory.regions :=
  @Silmaril.Proofs.X86.ABI.SysV.unrestricted_frame call final extra

theorem post_preserves (s : Signature) (v : ReturnValue s) (call : Ffi.Call)
    (final : Ffi.State) (writes : Ffi.Footprint) (ok : Postcondition s v call final writes)
    (reg : Silmaril.X86.Reg) (sp : reg ≠ .rsp) (h : mayClobber (.gp reg) = false) :
    final.machine.core.read reg = call.initial.machine.core.read reg :=
  @Silmaril.Proofs.X86.ABI.SysV.post_preserves s v call final writes ok reg sp h

theorem readValues_complete (read : Reader) (ts : List Ty) (vs : Values ts)
    (args : List Allocation) (ok : ValuesAt read ts vs args) :
    readValues read ts (tagsOf ts vs) args = some vs :=
  @Silmaril.Proofs.X86.ABI.SysV.readValues_complete read ts vs args ok

theorem precondition_reads (s : Signature) (args : Arguments s) (call : Ffi.Call)
    (unaliased : Nat → Nat → Prop) (ok : Precondition s args call unaliased) :
    readArguments s call (tagsOf s.named args.named) (tagsOf s.mode.extras args.extras) =
      some args :=
  @Silmaril.Proofs.X86.ABI.SysV.precondition_reads s args call unaliased ok

theorem readResult_complete (p : Plan) (call : Ffi.Call) (final : Ffi.State)
    (t : Option Ty) (v : ResultType t) (ok : ResultAt p call final t v) :
    readResult p call final t (resultTags t v) = some v :=
  @Silmaril.Proofs.X86.ABI.SysV.readResult_complete p call final t v ok

theorem postcondition_reads (s : Signature) (v : ReturnValue s) (call : Ffi.Call)
    (final : Ffi.State) (writes : Ffi.Footprint) (ok : Postcondition s v call final writes) :
    readReturn s call final (resultTags s.result v.value) = some v :=
  @Silmaril.Proofs.X86.ABI.SysV.postcondition_reads s v call final writes ok

/-! ## Caller and callee cursors -/

theorem va_valid (c : Cursor) (save : Nat) (h : c.valid) : (c.va save).valid :=
  @Silmaril.Proofs.X86.ABI.SysV.va_valid c save h

theorem vaStep_eq (c : Cursor) (save : Nat) (o : Object) :
    vaStep (c.va save) o = ((c.step false o).1, (c.step false o).2.va save) :=
  @Silmaril.Proofs.X86.ABI.SysV.vaStep_eq c save o

theorem vaWalk_eq (c : Cursor) (save : Nat) (os : List Object) :
    vaWalk (c.va save) os = ((c.allocate false os).1, (c.allocate false os).2.va save) :=
  @Silmaril.Proofs.X86.ABI.SysV.vaWalk_eq c save os

theorem vaLocate_step {t : Ty} {ts : List Ty} (profile : Profile) (o : Object)
    (c : Cursor) (save : Nat) (ht : t.extraObject profile = .ok o)
    (hv : VaRepresentable (c.va save)) (hn : VaRepresentable ((c.step false o).2.va save)) :
    vaLocate (⟨profile, some (c.va save)⟩ : VaHandle (t :: ts)) =
      some ((c.step false o).1, ⟨profile, some ((c.step false o).2.va save)⟩) :=
  @Silmaril.Proofs.X86.ABI.SysV.vaLocate_step t ts profile o c save ht hv hn

/-! ## Reconstruction from the queried ranges -/

theorem gather_congr (before after : Reader) (rs : List Range)
    (h : ∀ r ∈ rs, before r = after r) : gather before rs = gather after rs :=
  @Silmaril.Proofs.X86.ABI.SysV.gather_congr before after rs h

theorem saved_shape (r q : Range) (save : Nat) (h : r.saved save = some q) :
    q.offset = r.offset ∧ q.bytes = r.bytes ∧ ∃ addr, q.source = .memory addr :=
  @Silmaril.Proofs.X86.ABI.SysV.saved_shape r q save h

theorem gather_saved (rs : List Range) (save : Nat) (read : Reader) :
    gather (savedReader read save) rs =
      (rs.mapM (fun r => Range.saved r save)).bind (gather read) :=
  @Silmaril.Proofs.X86.ABI.SysV.gather_saved rs save read

theorem image_savedRanges (a : Allocation) (save : Nat) (read : Reader) :
    a.image (savedReader read save) = (a.savedRanges save).bind (gather read) :=
  @Silmaril.Proofs.X86.ABI.SysV.image_savedRanges a save read

theorem saved_image (before after : Reader) (save : Nat) (args : List Allocation)
    (h : SavedFor before after save args) (a : Allocation) (ha : a ∈ args) :
    a.image (savedReader after save) = a.image before :=
  @Silmaril.Proofs.X86.ABI.SysV.saved_image before after save args h a ha

theorem vaArg_ranges {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts))
    (read : Reader) (v : t.Value) (next : VaHandle ts) (ok : VaArgAt h read v next) :
    Encodes t v ((vaRanges h).bind (gather read)) :=
  @Silmaril.Proofs.X86.ABI.SysV.vaArg_ranges t ts h read v next ok

theorem vaArg_sound {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts)) (read : Reader)
    (tags : t.shape.Tags) (value : t.Value) (next : VaHandle ts)
    (ok : vaArg h read tags = some (value, next)) : VaArgAt h read value next :=
  @Silmaril.Proofs.X86.ABI.SysV.vaArg_sound t ts h read tags value next ok

theorem vaArg_complete {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts)) (read : Reader)
    (v : t.Value) (next : VaHandle ts) (ok : VaArgAt h read v next) :
    vaArg h read (t.shape.tagsOf v) = some (v, next) :=
  @Silmaril.Proofs.X86.ABI.SysV.vaArg_complete t ts h read v next ok

theorem vaReadAll_complete (read : Reader) (finish : VaList) (ts : List Ty) (vs : Values ts)
    (h : VaHandle ts) (ok : VaArgsAt read finish ts vs h) :
    vaReadAll read ts (tagsOf ts vs) h = some (vs, finish) :=
  @Silmaril.Proofs.X86.ABI.SysV.vaReadAll_complete read finish ts vs h ok

theorem traverse (profile : Profile) (ts : List Ty) (vs : Values ts) (os : List Object)
    (c : Cursor) (save : Nat) (before after : Reader)
    (types : ts.mapM (·.extraObject profile) = .ok os)
    (valid : c.valid) (addr : (c.allocate false os).2.overflow < 2 ^ 64)
    (base : save < 2 ^ 64)
    (values : ValuesAt before ts vs (c.allocate false os).1)
    (saved : SavedFor before after save (c.allocate false os).1) :
    VaArgsAt after ((c.allocate false os).2.va save) ts vs ⟨profile, some (c.va save)⟩ :=
  @Silmaril.Proofs.X86.ABI.SysV.traverse
    profile ts vs os c save before after types valid addr base values saved

theorem entry_traversal (s : Signature) (args : Arguments s) (call : Ffi.Call)
    (unaliased : Nat → Nat → Prop) (p : Plan) (entry : Entry s args call unaliased p)
    (variadic : p.variadic = true) (save : Nat) (after : Reader)
    (saved : SavedFor (readState call.initial) after save p.extras)
    (base : save < 2 ^ 64) (endAddr : p.finish.overflow < 2 ^ 64) :
    ∃ h, vaStart s (entrySP call + Silmaril.X86.sysv64.linkSize) save = some h ∧
      VaArgsAt after (p.finish.va save) s.mode.extras args.extras h :=
  @Silmaril.Proofs.X86.ABI.SysV.entry_traversal
    s args call unaliased p entry variadic save after saved base endAddr

theorem entry_reads (s : Signature) (args : Arguments s) (call : Ffi.Call)
    (unaliased : Nat → Nat → Prop) (p : Plan) (entry : Entry s args call unaliased p)
    (variadic : p.variadic = true) (save : Nat) (after : Reader)
    (saved : SavedFor (readState call.initial) after save p.extras)
    (base : save < 2 ^ 64) (endAddr : p.finish.overflow < 2 ^ 64) :
    (vaStart s (entrySP call + Silmaril.X86.sysv64.linkSize) save).bind
      (vaReadAll after s.mode.extras (tagsOf s.mode.extras args.extras)) =
        some (args.extras, p.finish.va save) :=
  @Silmaril.Proofs.X86.ABI.SysV.entry_reads
    s args call unaliased p entry variadic save after saved base endAddr

theorem vaCopy_live {ts : List Ty} (profile : Profile) (v : VaList) :
    vaCopy (⟨profile, some v⟩ : VaHandle ts) = some ⟨profile, some v⟩ := rfl

theorem vaEnd_noCopy {ts : List Ty} (h : VaHandle ts) : vaCopy (vaEnd h) = none := rfl

theorem vaEnd_noArg {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts))
    (read : Reader) (tags : t.shape.Tags) : vaArg (vaEnd h) read tags = none := rfl

end Silmaril.X86.ABI.SysV
