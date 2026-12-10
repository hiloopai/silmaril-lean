module

public import Silmaril.X86.ABI.SysV.Defs
import Silmaril.Machine.SystemV.Abi.Thms

public section
namespace Silmaril.Proofs.X86.ABI.SysV

open Silmaril.X86.ABI.SysV Silmaril.Machine.SystemV.Abi

theorem promote_idempotent (t : Ty) : t.promote.promote = t.promote := by
  cases t with
  | scalar s =>
    cases s with
    | integer k _ => cases k <;> rfl
    | floating f => cases f <;> rfl
    | _ => rfl
  | _ => rfl

theorem canonical_matches (p : Pattern) : p.Matches ⟨p.mask, p.canonical⟩ := by
  simp [Pattern.Matches, Pattern.canonical, Nat.and_assoc]

theorem fieldsAt_project (s : Shape) (tags : s.Tags) (raw : Nat) :
    s.FieldsAt (s.project tags raw) raw := by
  induction s generalizing raw with
  | unit => trivial
  | never => exact Empty.elim tags
  | boolean => rfl
  | bits w => exact (BitVec.toNat_ofNat raw w).symm
  | product off a b ia ib => exact ⟨ia _ _, ib _ _⟩
  | choice a b ia ib =>
    cases tags with
    | inl t => exact ia t raw
    | inr t => exact ib t raw
  | array n stride e ih => exact fun i => ih (tags i) _

theorem project_fieldsAt (s : Shape) (v : s.Value) (raw : Nat) (h : s.FieldsAt v raw) :
    s.project (s.tagsOf v) raw = v := by
  induction s generalizing raw with
  | unit => cases v; rfl
  | never => exact Empty.elim v
  | boolean => exact h
  | bits w => exact BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat raw w).trans h)
  | product off a b ia ib =>
    exact Prod.ext (ia v.1 _ h.1) (ib v.2 _ h.2)
  | choice a b ia ib =>
    cases v with
    | inl v => exact congrArg Sum.inl (ia v _ h)
    | inr v => exact congrArg Sum.inr (ib v _ h)
  | array n stride e ih => exact funext (fun i => ih (v i) _ (h i))

theorem decode_complete (s : Shape) (v : s.Value) (p : Pattern) (h : s.Represents v p) :
    s.decode (s.tagsOf v) p = some v := by
  simp only [Shape.decode, project_fieldsAt s v p.payload h.2, h.1, ↓reduceIte]

theorem decode_sound (s : Shape) (tags : s.Tags) (p : Pattern) (v : s.Value)
    (h : s.decode tags p = some v) : s.Represents v p := by
  simp only [Shape.decode] at h
  split at h
  · cases h
    exact ⟨by assumption, fieldsAt_project _ _ _⟩
  · contradiction

theorem alignUp_ge (x a : Nat) : x ≤ alignUp x a := by
  unfold alignUp
  split
  · exact Nat.le_refl _
  · have := Nat.mod_add_div' (x + a - 1) a
    have := Nat.mod_lt (x + a - 1) (show 0 < a by omega)
    omega

theorem spill (c : Cursor) (named : Bool) (o : Object) (h : c.fits named o = false) :
    ∃ addr, (c.step named o).1.place = .stack addr ∧
      c.overflow ≤ addr ∧ addr % max 8 o.align = 0 ∧
      addr + o.size ≤ (c.step named o).2.overflow ∧
      (c.step named o).2.overflow % 8 = 0 ∧
      (c.step named o).2.gp = c.gp ∧ (c.step named o).2.fp = c.fp := by
  simp only [Cursor.step, h, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl, alignUp_ge _ _, alignUp_mod _ _ (by omega),
    alignUp_ge _ _, alignUp_mod _ _ (by decide), trivial, trivial⟩

theorem step_bounds (c : Cursor) (named : Bool) (o : Object) (h : c.valid) :
    (c.step named o).2.valid ∧ c.overflow ≤ (c.step named o).2.overflow := by
  cases hf : c.fits named o
  · obtain ⟨_, _, hlo, _, hhi, _, hg, hv⟩ := spill c named o hf
    exact ⟨by simpa only [Cursor.valid, hg, hv] using h, by omega⟩
  · simp only [Cursor.step, hf, ↓reduceIte, Cursor.valid]
    simp only [Cursor.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact ⟨⟨hf.1.2, hf.2⟩, Nat.le_refl _⟩

theorem allocate_bounds (c : Cursor) (named : Bool) (os : List Object) (h : c.valid) :
    (c.allocate named os).2.valid ∧ c.overflow ≤ (c.allocate named os).2.overflow := by
  induction os generalizing c with
  | nil => exact ⟨h, Nat.le_refl _⟩
  | cons o os ih =>
    obtain ⟨hv, hlo⟩ := step_bounds c named o h
    obtain ⟨hv', hhi⟩ := ih _ hv
    exact ⟨hv', Nat.le_trans hlo hhi⟩

theorem va_valid (c : Cursor) (save : Nat) (h : c.valid) : (c.va save).valid := by
  unfold Cursor.valid at h
  simp only [VaList.valid, Cursor.va]
  omega

theorem vaStep_eq (c : Cursor) (save : Nat) (o : Object) :
    vaStep (c.va save) o = ((c.step false o).1, (c.step false o).2.va save) := by
  have gp : 8 * c.gp + 8 * gpCount o ≤ 48 ↔ c.gp + gpCount o ≤ 6 := by omega
  have fp : 48 + 16 * c.fp + 16 * vectorCount o ≤ 176 ↔ c.fp + vectorCount o ≤ 8 := by omega
  simp only [vaStep, VaList.next, Cursor.va, Cursor.step, Cursor.fits,
    Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, gp, fp]
  split_ifs <;> simp [Nat.mul_add, Nat.add_assoc]

theorem vaWalk_eq (c : Cursor) (save : Nat) (os : List Object) :
    vaWalk (c.va save) os = ((c.allocate false os).1, (c.allocate false os).2.va save) := by
  induction os generalizing c with
  | nil => rfl
  | cons o os ih => simp only [vaWalk, Cursor.allocate, vaStep_eq, ih]

theorem gather_congr (before after : Reader) (rs : List Range)
    (h : ∀ r ∈ rs, before r = after r) : gather before rs = gather after rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [gather, gather, h r (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem saved_image (before after : Reader) (save : Nat) (args : List Allocation)
    (h : SavedFor before after save args) (a : Allocation) (ha : a ∈ args) :
    a.image (savedReader after save) = a.image before := by
  unfold Allocation.image
  cases hr : a.ranges with
  | error _ => rfl
  | ok rs => exact gather_congr _ _ rs (h a ha rs hr)

theorem vaArg_sound {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts)) (read : Reader)
    (tags : t.shape.Tags) (value : t.Value) (next : VaHandle ts)
    (ok : vaArg h read tags = some (value, next)) : VaArgAt h read value next := by
  simp only [vaArg, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨v, hv, ⟨a, h'⟩, ha, p, hp, x, hx, he⟩ := ok
  cases he
  refine ⟨v, a, hv, ha, ?_⟩
  rw [hp]
  exact decode_sound _ _ _ _ hx

theorem vaLocate_step {t : Ty} {ts : List Ty} (profile : Profile) (o : Object)
    (c : Cursor) (save : Nat) (ht : t.extraObject profile = .ok o)
    (hv : VaRepresentable (c.va save)) (hn : VaRepresentable ((c.step false o).2.va save)) :
    vaLocate (⟨profile, some (c.va save)⟩ : VaHandle (t :: ts)) =
      some ((c.step false o).1, ⟨profile, some ((c.step false o).2.va save)⟩) := by
  simp [vaLocate, Except.toOption, ht, vaStep_eq, hv, hn]

theorem traverse (profile : Profile) (ts : List Ty) (vs : Values ts) (os : List Object)
    (c : Cursor) (save : Nat) (before after : Reader)
    (types : ts.mapM (·.extraObject profile) = .ok os)
    (valid : c.valid) (addr : (c.allocate false os).2.overflow < 2 ^ 64)
    (base : save < 2 ^ 64)
    (values : ValuesAt before ts vs (c.allocate false os).1)
    (saved : SavedFor before after save (c.allocate false os).1) :
    VaArgsAt after ((c.allocate false os).2.va save) ts vs ⟨profile, some (c.va save)⟩ := by
  induction ts generalizing c os with
  | nil =>
    cases types
    rfl
  | cons t ts ih =>
    rw [List.mapM_cons] at types
    cases ht : t.extraObject profile with
    | error e => rw [ht] at types; contradiction
    | ok o =>
      cases hs : ts.mapM (·.extraObject profile) with
      | error e => rw [ht, hs] at types; contradiction
      | ok rest =>
        rw [ht, hs] at types
        cases types
        obtain ⟨v, vs⟩ := vs
        let a := (c.step false o).1
        let d := (c.step false o).2
        change (d.allocate false rest).2.overflow < 2 ^ 64 at addr
        change Encodes t v (a.image before) ∧ ValuesAt before ts vs (d.allocate false rest).1 at values
        change SavedFor before after save (a :: (d.allocate false rest).1) at saved
        have step := step_bounds c false o valid
        have dvalid : d.valid := step.1
        have dhi := Nat.lt_of_le_of_lt (allocate_bounds d false rest dvalid).2 addr
        have chi := Nat.lt_of_le_of_lt step.2 dhi
        have hc : VaRepresentable (c.va save) := ⟨va_valid _ _ valid, chi, base⟩
        have hd : VaRepresentable (d.va save) := ⟨va_valid _ _ dvalid, dhi, base⟩
        refine ⟨⟨profile, some (d.va save)⟩, ?_, ?_⟩
        · refine ⟨c.va save, a, rfl, vaLocate_step profile o c save ht hc hd, ?_⟩
          change Encodes t v (a.image (savedReader after save))
          rw [saved_image _ _ _ _ saved a (by simp)]
          exact values.1
        · exact ih vs rest d hs dvalid addr values.2
            (fun b hb => saved b (List.mem_cons_of_mem _ hb))

private theorem plan_parts (s : Signature) (base : Nat) (p : Plan) (ok : s.plan base = .ok p) :
    ∃ named extras object result,
      s.named.mapM (·.object s.profile) = .ok named ∧
      s.mode.extras.mapM (·.extraObject s.profile) = .ok extras ∧
      s.result.mapM (·.object s.profile) = .ok object ∧
      planReturn object = .ok result ∧ p = planObjects result base p.variadic named extras := by
  unfold Signature.plan at ok
  cases hn : s.named.mapM (·.object s.profile) with
  | error _ => rw [hn] at ok; contradiction
  | ok named =>
    cases he : s.mode.extras.mapM (·.extraObject s.profile) with
    | error _ => rw [hn, he] at ok; contradiction
    | ok os =>
      cases hr : s.result.mapM (·.object s.profile) with
      | error _ => rw [hn, he, hr] at ok; contradiction
      | ok object =>
        rw [hn, he, hr] at ok
        simp only [bind, Except.bind] at ok
        cases hp : planReturn object with
        | error _ => rw [hp] at ok; contradiction
        | ok result =>
          rw [hp] at ok
          cases ok
          exact ⟨named, os, object, result, rfl, rfl, rfl, hp, rfl⟩

theorem plan_traversal (s : Signature) (base : Nat) (p : Plan) (ok : s.plan base = .ok p) :
    p.start.valid ∧ p.finish.valid ∧ p.start.overflow ≤ p.finish.overflow ∧
    ∃ os, s.mode.extras.mapM (·.extraObject s.profile) = .ok os ∧
      p.start.allocate false os = (p.extras, p.finish) := by
  obtain ⟨named, extras, _, result, _, he, _, _, eq⟩ := plan_parts s base p ok
  rw [eq]
  have h : (initialCursor result base).valid := by
    cases result <;> simp [initialCursor, Cursor.valid]
  have start := (allocate_bounds _ true named h).1
  have last := allocate_bounds _ false extras start
  exact ⟨start, last.1, last.2, extras, he, rfl⟩

theorem entry_traversal (s : Signature) (args : Arguments s) (call : Ffi.Call)
    (unaliased : Nat → Nat → Prop) (p : Plan) (entry : Entry s args call unaliased p)
    (variadic : p.variadic = true) (save : Nat) (after : Reader)
    (saved : SavedFor (readState call.initial) after save p.extras)
    (base : save < 2 ^ 64) (endAddr : p.finish.overflow < 2 ^ 64) :
    ∃ h, vaStart s (entrySP call + Silmaril.X86.sysv64.linkSize) save = some h ∧
      VaArgsAt after (p.finish.va save) s.mode.extras args.extras h := by
  have ok := entry.planned
  unfold Signature.atCall at ok
  obtain ⟨valid, _, mono, os, types, alloc⟩ := plan_traversal s _ p ok
  have hv : VaRepresentable (p.start.va save) :=
    ⟨va_valid _ _ valid, Nat.lt_of_le_of_lt mono endAddr, base⟩
  refine ⟨⟨s.profile, some (p.start.va save)⟩, ?_, ?_⟩
  · simp only [vaStart, ok]
    simp [Except.toOption, variadic, hv]
  · have tr := traverse s.profile s.mode.extras args.extras os p.start save
        (readState call.initial) after types valid
    rw [alloc] at tr
    exact tr endAddr base entry.extras saved

theorem saved_shape (r q : Range) (save : Nat) (h : r.saved save = some q) :
    q.offset = r.offset ∧ q.bytes = r.bytes ∧ ∃ addr, q.source = .memory addr := by
  simp only [Range.saved, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨addr, _, _, _, eq⟩ := h
  cases eq
  exact ⟨rfl, rfl, addr, rfl⟩

theorem gather_saved (rs : List Range) (save : Nat) (read : Reader) :
    gather (savedReader read save) rs =
      (rs.mapM (fun r => Range.saved r save)).bind (gather read) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [gather, ih, List.mapM_cons]
    cases hr : r.saved save with
    | none => simp [savedReader, hr]
    | some q =>
      obtain ⟨off, len, _⟩ := saved_shape r q save hr
      cases rest : rs.mapM (fun r => Range.saved r save) <;> cases hq : read q <;>
        simp [savedReader, hr, gather, hq, off, len]

theorem image_savedRanges (a : Allocation) (save : Nat) (read : Reader) :
    a.image (savedReader read save) = (a.savedRanges save).bind (gather read) := by
  unfold Allocation.image Allocation.savedRanges
  cases a.ranges.toOption with
  | none => rfl
  | some rs => exact gather_saved rs save read

theorem vaArg_ranges {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts))
    (read : Reader) (v : t.Value) (next : VaHandle ts) (ok : VaArgAt h read v next) :
    Encodes t v ((vaRanges h).bind (gather read)) := by
  obtain ⟨cursor, a, live, loc, enc⟩ := ok
  rw [image_savedRanges] at enc
  simpa [vaRanges, live, loc] using enc

theorem post_preserves (s : Signature) (v : ReturnValue s) (call : Ffi.Call)
    (final : Ffi.State) (writes : Ffi.Footprint) (ok : Postcondition s v call final writes)
    (reg : Silmaril.X86.Reg) (sp : reg ≠ .rsp) (h : mayClobber (.gp reg) = false) :
    final.machine.core.read reg = call.initial.machine.core.read reg := by
  obtain ⟨_, _, ret, _⟩ := ok
  apply ret.calleeSaved
  cases reg <;> simp_all [mayClobber, Silmaril.X86.sysv64]

theorem plan_prefix (s : Signature) (base : Nat) (p : Plan) (ok : s.plan base = .ok p) :
    ({ s with mode := .fixed } : Signature).plan base =
      .ok { p with extras := [], finish := p.start, variadic := false } := by
  obtain ⟨named, extras, object, result, hn, _, hr, hp, eq⟩ := plan_parts s base p ok
  rw [eq]
  simp only [Signature.plan, Mode.extras, List.mapM_nil, pure, Except.pure,
    bind, Except.bind, hn, hr, hp]
  rfl

theorem stack_bounds (c : Cursor) (named : Bool) (os : List Object) (h : c.valid)
    (a : Allocation) (ha : a ∈ (c.allocate named os).1) (addr : Nat)
    (stack : a.place = .stack addr) :
    c.overflow ≤ addr ∧ addr % max 8 a.object.align = 0 ∧
      addr + a.object.size ≤ (c.allocate named os).2.overflow := by
  induction os generalizing c with
  | nil => contradiction
  | cons o os ih =>
    have bounds := step_bounds c named o h
    cases List.mem_cons.mp ha with
    | inl eq =>
      subst a
      cases hf : c.fits named o
      · obtain ⟨x, place, lo, aligned, hi, _⟩ := spill c named o hf
        have eq : x = addr := Place.stack.inj (place.symm.trans stack)
        subst x
        have obj : (c.step named o).1.object = o := by simp [Cursor.step, hf]
        rw [obj]
        exact ⟨lo, aligned, Nat.le_trans hi (allocate_bounds _ named os bounds.1).2⟩
      · simp [Cursor.step, hf] at stack
    | inr mem =>
      obtain ⟨lo, aligned, hi⟩ := ih _ bounds.1 mem
      exact ⟨Nat.le_trans bounds.2 lo, aligned, hi⟩

theorem stack_ordered (c : Cursor) (named : Bool) (os : List Object) (h : c.valid) :
    (c.allocate named os).1.Pairwise (fun a b => ∀ x y,
      a.place = .stack x → b.place = .stack y → x + a.object.size ≤ y) := by
  induction os generalizing c with
  | nil => exact .nil
  | cons o os ih =>
    have valid := (step_bounds c named o h).1
    refine .cons ?_ (ih _ valid)
    intro b hb x y hx hy
    have hi := (stack_bounds c named [o] h _ (by simp [Cursor.allocate]) x hx).2.2
    have lo := (stack_bounds _ named os valid b hb y hy).1
    exact Nat.le_trans hi lo

theorem vaArg_complete {t : Ty} {ts : List Ty} (h : VaHandle (t :: ts)) (read : Reader)
    (v : t.Value) (next : VaHandle ts) (ok : VaArgAt h read v next) :
    vaArg h read (t.shape.tagsOf v) = some (v, next) := by
  obtain ⟨cursor, a, live, loc, enc⟩ := ok
  cases hp : a.image (savedReader read cursor.regSaveArea) with
  | none => rw [hp] at enc; contradiction
  | some image =>
    rw [hp] at enc
    simp [vaArg, live, loc, hp, decode_complete _ _ _ enc]

theorem vaReadAll_complete (read : Reader) (finish : VaList) (ts : List Ty) (vs : Values ts)
    (h : VaHandle ts) (ok : VaArgsAt read finish ts vs h) :
    vaReadAll read ts (tagsOf ts vs) h = some (vs, finish) := by
  induction ts with
  | nil =>
    cases vs
    change h.live = some finish at ok
    simp [vaReadAll, ok]
  | cons t ts ih =>
    obtain ⟨v, vs⟩ := vs
    obtain ⟨next, one, rest⟩ := ok
    simp [vaReadAll, tagsOf, vaArg_complete _ _ _ _ one, ih vs next rest]

theorem entry_reads (s : Signature) (args : Arguments s) (call : Ffi.Call)
    (unaliased : Nat → Nat → Prop) (p : Plan) (entry : Entry s args call unaliased p)
    (variadic : p.variadic = true) (save : Nat) (after : Reader)
    (saved : SavedFor (readState call.initial) after save p.extras)
    (base : save < 2 ^ 64) (endAddr : p.finish.overflow < 2 ^ 64) :
    (vaStart s (entrySP call + Silmaril.X86.sysv64.linkSize) save).bind
      (vaReadAll after s.mode.extras (tagsOf s.mode.extras args.extras)) =
        some (args.extras, p.finish.va save) := by
  obtain ⟨h, start, ok⟩ :=
    entry_traversal s args call unaliased p entry variadic save after saved base endAddr
  rw [start, Option.bind_some]
  exact vaReadAll_complete _ _ _ _ _ ok

theorem readValues_complete (read : Reader) (ts : List Ty) (vs : Values ts)
    (args : List Allocation) (ok : ValuesAt read ts vs args) :
    readValues read ts (tagsOf ts vs) args = some vs := by
  induction ts generalizing args with
  | nil =>
    cases vs
    cases args with
    | nil => rfl
    | cons => exact False.elim ok
  | cons t ts ih =>
    obtain ⟨v, vs⟩ := vs
    cases args with
    | nil => exact False.elim ok
    | cons a rest =>
      obtain ⟨one, tail⟩ := ok
      change ((a.image read).bind fun image =>
        (t.shape.decode (t.shape.tagsOf v) image).bind fun x =>
          (readValues read ts (tagsOf ts vs) rest).bind fun xs => some (x, xs)) = some (v, vs)
      cases hp : a.image read with
      | none => rw [hp] at one; exact False.elim one
      | some image =>
        rw [hp] at one
        have hv := decode_complete t.shape v image one
        simp only [Option.bind_some, hv, ih vs rest tail]

theorem precondition_reads (s : Signature) (args : Arguments s) (call : Ffi.Call)
    (unaliased : Nat → Nat → Prop) (ok : Precondition s args call unaliased) :
    readArguments s call (tagsOf s.named args.named) (tagsOf s.mode.extras args.extras) =
      some args := by
  obtain ⟨p, entry⟩ := ok
  simp [readArguments, entry.planned, Except.toOption,
    readValues_complete _ _ _ _ entry.named, readValues_complete _ _ _ _ entry.extras]

theorem readResult_complete (p : Plan) (call : Ffi.Call) (final : Ffi.State)
    (t : Option Ty) (v : ResultType t) (ok : ResultAt p call final t v) :
    readResult p call final t (resultTags t v) = some v := by
  cases t with
  | none =>
    cases v
    change p.result = .void at ok
    simp [readResult, ok]
  | some t =>
    obtain ⟨one, echo⟩ := ok
    cases hi : (p.resultRanges call.resultStorage).toOption.bind (gather (observeOutput final)) with
    | none => rw [hi] at one; contradiction
    | some image =>
      rw [hi] at one
      simp only [readResult, resultTags, hi]
      cases hs : call.resultStorage with
      | none => simp [decode_complete _ _ _ one]; rfl
      | some addr => simp [echo addr hs, decode_complete _ _ _ one]; rfl

theorem postcondition_reads (s : Signature) (v : ReturnValue s) (call : Ffi.Call)
    (final : Ffi.State) (writes : Ffi.Footprint) (ok : Postcondition s v call final writes) :
    readReturn s call final (resultTags s.result v.value) = some v := by
  obtain ⟨p, plan, _, _, result, _⟩ := ok
  simp [readReturn, plan, Except.toOption, readResult_complete _ _ _ _ _ result]

theorem isPromoted_iff (t : Ty) : t.isPromoted = true ↔ t.promote = t := by
  cases t with
  | scalar s =>
    cases s with
    | integer k _ => cases k <;> simp [Ty.isPromoted, Ty.promote, Ty.parameter, Ty.int]
    | floating f => cases f <;> simp [Ty.isPromoted, Ty.promote, Ty.parameter, Ty.double]
    | boolean => simp [Ty.isPromoted, Ty.promote, Ty.int]
    | bitInt => simp [Ty.isPromoted, Ty.promote, Ty.parameter]
  | _ => simp [Ty.isPromoted, Ty.promote, Ty.parameter]

theorem extra_promoted (t : Ty) (profile : Profile) (o : Object)
    (ok : t.extraObject profile = .ok o) : t.promote = t ∧ t.object profile = .ok o := by
  cases hp : t.isPromoted with
  | false => simp [Ty.extraObject, hp] at ok; cases ok
  | true => exact ⟨(isPromoted_iff t).mp hp, by simpa [Ty.extraObject, hp] using ok⟩

theorem observeOutput_written (s : Ffi.State) (before : Silmaril.Process.Memory)
    (addr off : Nat) (bs : List Silmaril.Process.Byte)
    (written : before.writeBytes addr bs = some s.machine.memory) :
    observeOutput s ⟨off, bs.length, .memory addr⟩ =
      some (bs.foldr (fun b n => b.toNat + 256 * n) 0) := by
  have mapped := (Silmaril.Process.Memory.writeBytes_writesOnly written).1
  have permitted := Silmaril.Process.Memory.writeBytes_permitted written
  have valid : s.machine.memory.Permitted .write addr bs.length := by
    simpa only [Silmaril.Process.Memory.Permitted, Silmaril.Process.Memory.checkSpan,
      Silmaril.Process.Memory.permits, mapped] using permitted
  have stored := Silmaril.Process.Memory.readWith_eq _ _ _ bs valid
    (Silmaril.Process.Memory.writeBytes_get written)
  simp only [observeOutput, stored, Option.map_some]

theorem unrestricted_frame (call : Ffi.Call) (final : Ffi.State) (extra : Ffi.Footprint) :
    Ffi.Frame (fun x => unrestrictedWrites x ∨ extra x) call final ↔
      final.machine.memory.regions = call.initial.machine.memory.regions := by
  constructor
  · exact fun frame => frame.1
  · exact fun mapped => ⟨mapped, fun _ outside => (outside (.inl trivial)).elim⟩

theorem group_grid (size alignment : Nat) (fields : ClassMembers) (origin off : Nat)
    (grid : origin % 64 = 0) :
    let f := (ClassTree.group size alignment fields).place origin off
    (origin + f.offsetBits) % 64 = 0 ∧
      ∀ member, origin + f.offsetBits + (off % 64 + member) = origin + off + member := by
  simp only [ClassTree.place]
  split <;> dsimp only <;> exact ⟨by omega, fun _ => by omega⟩

theorem group_at_origin (size alignment : Nat) (fields : ClassMembers) (sh : Shape)
    (offsets : List Nat) :
    let l := Layout.group size alignment fields sh offsets
    (l.tree.place 0 0).object.classes = l.object.classes := by
  simp [Layout.group, ClassTree.place]
  split_ifs <;> simp only [aggregate, Object.memory]
  split_ifs <;> rfl

end Silmaril.Proofs.X86.ABI.SysV
