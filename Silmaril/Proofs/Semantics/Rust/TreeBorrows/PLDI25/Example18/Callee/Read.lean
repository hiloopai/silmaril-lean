module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
open OpenCall (Program ScalarRel PreservesCaller seq callExpr)
open ProtectedWrite (writeAt writeItem)
open Concurrent (LocalSteps)

theorem foreign_reserved_conflicts {calls : List CallId} {i : Sparse.Item} {via : Tag} {off : Int}
    (foreign : (accessRelation i.info.path via).isLocal = false)
    (live : protectorActive calls i.info.protector = true)
    (old : i.effective off = ⟨.initialized, .reserved false⟩) :
    i.readAt calls via off = some ⟨.initialized, .reserved true⟩ ∧
      applyAccessPerm .write .self true ⟨.initialized, .reserved true⟩ = none := by
  constructor
  · simp [Sparse.Item.readAt, old, live, applyAccessPerm, applyAccessPermInner, afterAccessInit, foreign]
  · rfl

theorem foreign_active_read_blocked {calls : List CallId} {i : Sparse.Item} {via : Tag} {off : Int}
    (foreign : (accessRelation i.info.path via).isLocal = false)
    (live : protectorActive calls i.info.protector = true)
    (old : i.effective off = ⟨.initialized, .active⟩) :
    i.readAt calls via off = none := by
  simp [Sparse.Item.readAt, old, live, applyAccessPerm, applyAccessPermInner, afterAccessInit, foreign]

private theorem read_permission_of_fixed_write {rel : Relation} {live : Bool} {entry : LazyPermission}
    (fixed : applyAccessPerm .write rel live entry = some entry) :
    applyAccessPerm .read rel live entry = some entry := by
  obtain ⟨init, permission⟩ := entry
  cases localAccess : rel.isLocal <;> cases live <;> cases init <;> cases permission <;>
    simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit]
  all_goals
    rename_i b
    cases b <;> simp_all

private theorem read_item_of_fixed_write {calls : List CallId} {via : Tag} {off : Int} {item : Sparse.Item}
    (fixed : writeItem calls via [off] item = some item) :
    item.read calls via [off] = some item := by
  cases access : writeAt calls via item off with
  | none => simp [writeItem, access] at fixed
  | some entry =>
    have updated : { item with entries := fun k =>
        if k = off then writeAt calls via item k else item.entries k } = item := by
      simpa [writeItem, access] using fixed
    have lookup : item.entries off = some entry := by
      have h := congrArg (fun i : Sparse.Item => i.entries off) updated
      simpa [access] using h.symm
    have old : item.effective off = entry := by simp [Sparse.Item.effective, lookup]
    have read : item.readAt calls via off = some entry := by
      unfold Sparse.Item.readAt
      rw [← old]
      apply read_permission_of_fixed_write
      exact access.trans (congrArg some old.symm)
    have entries : (fun k => if k ∈ [off] then item.readAt calls via k else item.entries k) =
        item.entries := by
      funext k
      by_cases here : k = off <;> simp [here, read, lookup]
    simp only [Sparse.Item.read, List.all_cons, List.all_nil, read, Option.isSome_some, Bool.and_true,
      ↓reduceIte, entries]

private theorem map_fixed {f : Sparse.Item → Option Sparse.Item} {items : Sparse.Tree}
    (fixed : items.mapM f = some items) : ∀ i ∈ items, f i = some i := by
  induction items with
  | nil => simp
  | cons head tail ih =>
    cases fHead : f head <;> cases rest : tail.mapM f <;>
      simp [List.mapM_cons, fHead, rest] at fixed
    rcases fixed with ⟨rfl, rfl⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact fHead
    · exact ih rest i inTail

private theorem map_reads_fixed {calls : List CallId} {via : Tag} {off : Int} {items : Sparse.Tree}
    (each : ∀ i ∈ items, i.read calls via [off] = some i) :
    items.mapM (fun i => i.read calls via [off]) = some items := by
  induction items with
  | nil => rfl
  | cons i tail ih =>
    rw [List.mapM_cons, each i List.mem_cons_self, ih (fun j mem => each j (List.mem_cons_of_mem _ mem))]
    rfl

theorem blocks_read_of_fixed_write {blocks : Sparse.Blocks} {calls : List CallId} {p : Sparse.Place}
    {tree : Sparse.Tree} (size : p.size = 1) (lookup : blocks p.location.1 = some tree)
    (fixed : ProtectedWrite.write tree calls p = some tree) :
    blocks.read calls p = some blocks := by
  have offsets : p.offsets = [p.location.2] := by simp [Sparse.Place.offsets, size, List.range_succ]
  have found : ∃ writer, tree.find? (fun i => i.info.tag == p.tag) = some writer := by
    by_cases no : tree.find? (fun i => i.info.tag == p.tag) = none
    · simp [ProtectedWrite.write, size, no] at fixed
    · exact Option.ne_none_iff_exists'.mp no
  obtain ⟨writer, found⟩ := found
  have info : (tree.map Sparse.Item.info).find? (fun i => i.tag == p.tag) = some writer.info := by
    simp [List.find?_map, Function.comp_def, found]
  have present : ∃ i ∈ tree, i.info.tag = p.tag := by
    exact ⟨writer, List.mem_of_find?_eq_some found, by
      simpa using (List.find?_some (p := fun i : Sparse.Item => i.info.tag == p.tag) found)⟩
  have path : Sparse.tagPath (tree.map Sparse.Item.info) p.tag = writer.info.path := by
    simp [Sparse.tagPath, info]
  have mapped : tree.mapM (writeItem calls writer.info.path [p.location.2]) = some tree := by
    simpa [ProtectedWrite.write, size, found, offsets] using fixed
  have reads := map_reads_fixed fun item mem => read_item_of_fixed_write (map_fixed mapped item mem)
  have update : (fun b => if b = p.location.1 then some tree else blocks b) = blocks := by
    funext b
    by_cases h : b = p.location.1 <;> simp [h, lookup]
  simp [Sparse.Blocks.read, lookup, present, path, offsets, reads, update]

private theorem public_load_data {view : HeapletView} {owners : CallMap} {loc : Location}
    {scalarRel : ScalarRel} {t s : Sparse.State} {p : Sparse.Place}
    (related : StateRel scalarRel view owners t s)
    (store : PublicStore view owners loc t s p) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ scalarRel vt vs ∧
      t.blocks.read t.calls p = some t.blocks ∧ s.blocks.read s.calls p = some s.blocks := by
  obtain ⟨vt, hv⟩ := Option.isSome_iff_exists.mp store.allocatedT
  obtain ⟨vs, hs, rel⟩ := ((related.heap _ store.allocatedT).resolve_right store.writable) vt hv
  obtain ⟨_, treeT, fixedT⟩ := store.treeT
  obtain ⟨_, treeS, fixedS⟩ := store.treeS
  exact ⟨vt, vs, hv, hs, rel, blocks_read_of_fixed_write store.size treeT fixedT,
    blocks_read_of_fixed_write store.size treeS fixedS⟩

private theorem under_frames (program : Program) {s : Sparse.State}
    {p : Sparse.Place} {v : Sparse.Scalar} (size : p.size = 1)
    (heap : s.heap p.location = some v) (access : s.blocks.read s.calls p = some s.blocks)
    (frames : List Source.Frame) :
    Activation.Step program s (Source.fill frames (.copy (.place p)))
      (asThread (Source.fill frames (.val [v]))) s := by
  have read : Source.readMem s.heap p.location.1 p.location.2 p.size = some [v] := by
    simp [size, Source.readMem, heap]
  exact Or.inr (Or.inr ⟨_, ⟨frames, _, _, rfl, rfl, .copyBind (.copyPositive (by simp [size]) read access)⟩, rfl⟩)

theorem paired_callee_load {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {p : Sparse.Place}
    {restT restS : Source.Expr}
    (world : World allowed scalarRel view owners call tag cell loc phase t s) (permitted : allowed p) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ scalarRel vt vs ∧
      Activation.Step programT t (seq (body p) restT) (.inl (seq (loaded vt) restT)) t ∧
      Activation.Step programS s (seq (body p) restS) (.inl (seq (loaded vs) restS)) s ∧
      World allowed scalarRel view owners call tag cell loc phase t s ∧
      rank (loaded vt) < rank (body p) := by
  let site := world.writes p permitted
  obtain ⟨vt, vs, heapT, heapS, rel, readT, readS⟩ := public_load_data world.framed.related site
  refine ⟨vt, vs, heapT, heapS, rel, ?_, ?_, world, show 1 < 2 by decide⟩
  · exact under_frames programT site.size heapT readT [.letRhs (some "loaded") (.var "loaded"), .letRhs none restT]
  · exact under_frames programS site.size heapS readS [.letRhs (some "loaded") (.var "loaded"), .letRhs none restS]

private def Head (program : Program) : Source.HeadRelation :=
  fun e s e' s' fs => OpenCall.Head program e s e' s' fs ∨
    SuffixHead e s e' s' fs ∨ LoadHead e s e' s' fs

private theorem bounds (program : Program) : Source.HeadBounds (Head program) := by
  refine ⟨fun step => Or.inr (Or.inr (.copyBind step)), ?_⟩
  intro e s e' s' fs step
  rcases step with step | (step | step) | step
  · cases step with
    | pure rule =>
      cases rule with
      | callPS => exact Or.inr (.call _ _)
      | refPS => exact Or.inr (.ref _)
      | casePS => exact Or.inr (.caseE ..)
      | letPS result => exact Or.inl (.bind result)
    | write => exact Or.inr (.write _ _)
  · cases step with
    | letPS result => exact Or.inl (.bind result)
    | headImpure exp _ =>
      cases exp with
      | writeBS => exact Or.inr (.write _ _)
      | deallocBS => exact Or.inr (.free _)
  · cases step with
    | letPS result => exact Or.inl (.bind result)
    | headImpure exp _ => cases exp; exact Or.inr (.endCall _)
  · cases step with
    | copyBind copy => exact Or.inl copy
    | derefPS => exact Or.inr (.deref _ _ _)

private theorem prim_of_step {program : Program} {s s' : Sparse.State} {e : Source.Expr}
    {next : Thread} (step : Activation.Step program s e next s') :
    ∃ out, Source.PrimStep (Head program) e s out s' [] ∧ next = asThread out := by
  rcases step with ⟨out, ⟨k, a, b, h, j, rule⟩, rfl⟩ |
    ⟨out, ⟨k, a, b, h, j, rule⟩, rfl⟩ | ⟨out, ⟨k, a, b, h, j, rule⟩, rfl⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inl rule⟩, rfl⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inr (Or.inl rule)⟩, rfl⟩
  · exact ⟨out, ⟨k, a, b, h, j, Or.inr (Or.inr rule)⟩, rfl⟩

private theorem let_inner {program : Program} {s s' : Sparse.State} {binder : Option String}
    {inner rest out : Source.Expr} (running : inner.toResult = none)
    (prim : Source.PrimStep (Head program) (.letE binder inner rest) s out s' []) :
    ∃ rhs, Source.PrimStep (Head program) inner s rhs s' [] ∧ out = .letE binder rhs rest := by
  obtain ⟨rhs, _, step, eq⟩ :=
    ((Source.prim_step_let_iff (bounds program) binder inner rest out s s' []).mp prim).resolve_left (by simp [running])
  exact ⟨rhs, step, eq⟩

private theorem copy_step_inv {program : Program} {s s' : Sparse.State} {p : Sparse.Place}
    {rest : Source.Expr} {next : Thread}
    (step : Activation.Step program s (seq (body p) rest) next s') :
    ∃ v, s.copy p = some (v, s') ∧
      next = .inl (seq (.letE (some "loaded") (.val v) (.var "loaded")) rest) := by
  obtain ⟨_, prim, rfl⟩ := prim_of_step step
  obtain ⟨rhs, inner, rfl⟩ := let_inner rfl prim
  unfold body at inner
  obtain ⟨out, copy, rfl⟩ := let_inner rfl inner
  obtain ⟨v, run, rfl, _⟩ :=
    (Source.prim_step_copy_iff (bounds program) p s s' out []).mp copy
  exact ⟨v, run, rfl⟩

private theorem copy_result {s : Sparse.State} {p : Sparse.Place} {v : Sparse.Scalar}
    (size : p.size = 1) (heap : s.heap p.location = some v) (access : s.blocks.read s.calls p = some s.blocks) :
    s.copy p = some ([v], s) := by
  obtain ⟨⟨block, off⟩, tag, n⟩ := p
  change n = 1 at size
  subst n
  simp [Sparse.State.copy, Sparse.Place.locations, Sparse.Place.offsets, List.range_succ, heap, access]

theorem callee_load_match {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s t' : Sparse.State} {p : Sparse.Place}
    {restT restS : Source.Expr} {next : Thread}
    (world : World allowed scalarRel view owners call tag cell loc phase t s) (permitted : allowed p)
    (actual : Activation.Step programT t (seq (body p) restT) next t') :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ scalarRel vt vs ∧ next = .inl (seq (loaded vt) restT) ∧ t' = t ∧
      Activation.Step programS s (seq (body p) restS) (.inl (seq (loaded vs) restS)) s ∧
      World allowed scalarRel view owners call tag cell loc phase t' s ∧
      PreservesCaller view owners loc t s t' s ∧ rank (loaded vt) < rank (body p) := by
  let site := world.writes p permitted
  obtain ⟨vt, vs, heapT, heapS, rel, readT, readS⟩ := public_load_data world.framed.related site
  obtain ⟨bytes, access, rfl⟩ := copy_step_inv actual
  rw [copy_result site.size heapT readT] at access
  cases access
  refine ⟨vt, vs, heapT, heapS, rel, rfl, rfl, ?_, world, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, rfl, rfl⟩,
    show 1 < 2 by decide⟩
  exact under_frames programS site.size heapS readS [.letRhs (some "loaded") (.var "loaded"), .letRhs none restS]

private theorem apply_read_fn (p : Sparse.Place) (arg : Source.Result) :
    (fn p).apply arg = body p := by
  simp [fn, body, OpenCall.Function.apply, Expr.subst]

private theorem dispatch (program : Program) {s : Sparse.State} {name : String} {p : Sparse.Place}
    (installed : program name = some (fn p)) (arg : Source.Result) (rest : Source.Expr) :
    Activation.Step program s (seq (callExpr name arg) rest) (.inl (seq (body p) rest)) s := by
  exact Or.inl ⟨_, ⟨[.letRhs none rest], _, _, rfl,
    congrArg (fun e => seq e rest) (apply_read_fn p arg).symm, .pure (.callPS installed)⟩, rfl⟩

private theorem return_loaded (program : Program) (s : Sparse.State) (value : Sparse.Scalar) (rest : Source.Expr) :
    Activation.Step program s (seq (loaded value) rest) (.inl (seq (.val [value]) rest)) s := by
  have result : (.var "loaded" : Source.Expr).bindResult (some "loaded") (.val [value]) = .val [value] := by
    simp [Expr.bindResult, Expr.subst, Result.toExpr]
  exact Or.inl ⟨_, ⟨[.letRhs none rest], _, _, rfl,
    congrArg (fun e => seq e rest) result.symm, .pure (.letPS (r := .val [value]) rfl)⟩, rfl⟩

private theorem discard_result (program : Program) (s : Sparse.State) (value : Sparse.Scalar) (rest : Source.Expr) :
    Activation.Step program s (seq (.val [value]) rest) (asThread rest) s :=
  Or.inl ⟨_, ⟨[], _, _, rfl, rfl, .pure (.letPS (r := .val [value]) rfl)⟩, rfl⟩

theorem complete_read_call {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {p : Sparse.Place}
    {name : String} (argT argS : Source.Result) (restT restS : Source.Expr)
    (installedT : programT name = some (fn p)) (installedS : programS name = some (fn p))
    (world : World allowed scalarRel view owners call tag cell loc phase t s) (permitted : allowed p) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ scalarRel vt vs ∧
      LocalSteps (Activation.Step programT) 3 (.inl (seq (callExpr name argT) restT)) t
        (.inl (seq (.val [vt]) restT)) t ∧
      LocalSteps (Activation.Step programS) 3 (.inl (seq (callExpr name argS) restS)) s
        (.inl (seq (.val [vs]) restS)) s ∧
      Activation.Step programT t (seq (.val [vt]) restT) (asThread restT) t ∧
      Activation.Step programS s (seq (.val [vs]) restS) (asThread restS) s ∧
      World allowed scalarRel view owners call tag cell loc phase t s := by
  obtain ⟨vt, vs, heapT, heapS, rel, copyT, copyS, kept, _⟩ :=
    paired_callee_load (programT := programT) (programS := programS) (restT := restT) (restS := restS)
      world permitted
  exact ⟨vt, vs, heapT, heapS, rel,
    .cons (dispatch programT installedT argT restT) (.cons copyT (.cons (return_loaded programT t vt restT) .refl)),
    .cons (dispatch programS installedS argS restS) (.cons copyS (.cons (return_loaded programS s vs restS) .refl)),
    discard_result programT t vt restT, discard_result programS s vs restS, kept⟩

theorem read_body_not_admitted {allowed : Sparse.Place → Prop} {scalarRel : ScalarRel}
    {resultRel : OpenCall.ResultRel} {p : Sparse.Place} {source : Source.Expr} :
    ¬ Body allowed scalarRel resultRel (body p) source := by
  intro admitted
  generalize exactBody : body p = tgt at admitted
  induction admitted with
  | @ret rt rs holds => cases rt <;> cases exactBody
  | store => simp [body, seq] at exactBody
  | targetLet => simp [body, seq] at exactBody
  | sourceLet _ ih => exact ih exactBody

theorem callee_loaded_return_match {programT programS : Program} {t s t' : Sparse.State}
    {vt vs : Sparse.Scalar} {restT restS : Source.Expr} {next : Thread} {scalarRel : ScalarRel}
    (related : scalarRel vt vs)
    (step : Activation.Step programT t (seq (loaded vt) restT) next t') :
    next = .inl (seq (.val [vt]) restT) ∧ t' = t ∧
      Activation.Step programS s (seq (loaded vs) restS) (.inl (seq (.val [vs]) restS)) s ∧
      scalarRel vt vs ∧ rank (.val [vt]) < rank (loaded vt) := by
  obtain ⟨_, primitive, rfl⟩ := prim_of_step step
  obtain ⟨out, bind, rfl⟩ := let_inner rfl primitive
  unfold loaded at bind
  have casesBind := (Source.prim_step_let_iff (bounds programT) (some "loaded")
    (.val [vt]) (.var "loaded") out t t' []).mp bind
  rcases casesBind with ⟨result, has, shape, rfl, _⟩ | ⟨_, impossible, _, _⟩
  · have resultEq : result = .val [vt] := Option.some.inj has.symm
    subst result
    have expression : out = .val [vt] := by
      simpa [Expr.bindResult, Expr.subst, Result.toExpr] using shape
    refine ⟨?_, rfl, return_loaded programS s vs restS, related, show 0 < 1 by decide⟩
    rw [expression]
    rfl
  · cases impossible

theorem installed_reader_excluded {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : OpenCall.ResultRel} {p : Sparse.Place} {name : String}
    {argT argS : Source.Result}
    (installedT : programT name = some (fn p)) (installedS : programS name = some (fn p))
    (args : resultRel argT argS) :
    ¬ ProgramRel programT programS allowed scalarRel resultRel := by
  intro tables
  obtain ⟨target, lookup, related⟩ := tables name (fn p) installedS
  rw [installedT] at lookup
  cases lookup
  have admitted := related argT argS args
  rw [apply_read_fn p argT] at admitted
  exact read_body_not_admitted admitted

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
