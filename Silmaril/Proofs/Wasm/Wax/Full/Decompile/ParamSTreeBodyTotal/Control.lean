module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElab.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

abbrev Synth := Instr Loc → ElabM TypedInstr
abbrev Check := IValType → Synth

/-- For `block` and `if`, a successful result from the first control lane ends dispatch. -/
theorem desc_of_control (fr : List (String × String × Bool)) (cd : Bool)
    (ei : Synth) (ec : Check) (i : Instr Loc) (env : ModuleEnv) (s s' : State)
    (r : TypedInstr) (hd : (match i.desc with | .block .. | .if_ .. => true | _ => false) = true)
    (h : ((Control.elabLane (hooksOf (configWith fr cd) ei ec) i).run env).run s =
      .ok (some r, s')) :
    ((elabDescWith (configWith fr cd) ei ec i).run env).run s = .ok (r, s') := by
  have hcfg : (configWith fr cd).lanes = Control.lane :: (configWith fr cd).lanes.tail := rfl
  simp only [ReaderT.run, StateT.run] at h
  cases i with
  | mk d loc hints =>
    cases d <;> simp [Instr.desc] at hd
    all_goals
      unfold elabDescWith
      rw [hcfg]
      simp only [Instr.desc, List.forIn_cons, Control.lane, ReaderT.run, StateT.run, bind,
        ReaderT.bind, StateT.bind, Except.bind, h, pure, ReaderT.pure, StateT.pure, Except.pure]

/-- The registered control check mode runs first. A successful control result ends dispatch. -/
private theorem checkedDesc_of_control (fr : List (String × String × Bool)) (cd : Bool)
    (ei : Synth) (ec : Check) (T : IValType) (i : Instr Loc) (env : ModuleEnv) (s s' : State)
    (r : TypedInstr)
    (h : ((Control.checked (hooksOf (configWith fr cd) ei ec) T i).run env).run s =
      .ok (some r, s')) :
    ((elabCheckedDescWith (configWith fr cd) ei ec T i).run env).run s = .ok (r, s') := by
  have hcfg : (configWith fr cd).checked = Control.checked :: (configWith fr cd).checked.tail := rfl
  unfold elabCheckedDescWith
  rw [hcfg]
  simp only [ReaderT.run, StateT.run] at h
  simp only [List.forIn_cons, ReaderT.run, StateT.run, bind, ReaderT.bind,
    StateT.bind, Except.bind, h, pure, ReaderT.pure, StateT.pure, Except.pure]

private theorem checkWith_value (h : Hooks) (loc : Loc) (c : Cell) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (env : ModuleEnv) (s : State)
    (hc : s.store.get c = .valtype T) :
    ((checkWith h loc c T).run env).run s = .ok ((), s) := by
  rcases T with ⟨tt, ta⟩
  simp only at hT
  rcases hT with rfl | rfl <;>
  simp [checkWith, check, getT, hc, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same]

/-- Synthesis descriptor for a singleton value block, for arbitrary recursive elaborators. -/
theorem desc_block (fr : List (String × String × Bool)) (cd : Bool) (ei : Synth) (ec : Check)
    (t : Wasm.IntType) (j : Instr Loc) (body : Located (List (Instr Loc)))
    (hbody : body.desc = [j]) (info : Loc) (hints : Hints) (env : ModuleEnv) (s s2 : State)
    (j' : TypedInstr) (v : Cell) (L' : LabelInfo)
    (hseq : ((seqWith ei [j] (some (⟨Convert.numType (.int t), none⟩, ec))).run env).run
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                 labels := ⟨none, some #[s.store.nodes.size], [], false⟩ :: s.labels } =
      .ok (([j'], #[v], true), s2))
    (hcells : j'.info.cells = #[v]) (hlab : s2.labels = L' :: s.labels)
    (hv : s2.store.get v = .valtype ⟨Convert.numType (.int t), none⟩)
    (hc : s2.store.get s.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabDescWith (configWith fr cd) ei ec
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ⟨[j'], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s2 with labels := s.labels, reachable := true }) := by
  have hblk := elabBlock_value (configWith fr cd) ei ec t j none env s s2 j' v L'
    (by simpa using hseq) hcells hlab hv hc
  apply desc_of_control _ _ _ _ _ _ _ _ _ rfl
  simp only [ReaderT.run, StateT.run] at hblk
  simp only [Instr.desc, Instr.info, Instr.hints, Control.elabLane, hbody, ReaderT.run,
    StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, hblk, pure, ReaderT.pure,
    StateT.pure, Except.pure]

/-- Check descriptor for a singleton value block. A nested last statement synthesizes. -/
theorem checkedDesc_block (fr : List (String × String × Bool)) (cd : Bool) (ei : Synth) (ec : Check)
    (t : Wasm.IntType) (j : Instr Loc) (body : Located (List (Instr Loc)))
    (hbody : body.desc = [j]) (info : Loc) (hints : Hints) (env : ModuleEnv) (s s2 : State)
    (j' : TypedInstr) (v : Cell) (L' : LabelInfo)
    (hseq : ((seqWith ei [j] (if Control.nestedBlock j.desc then none
          else some (⟨Convert.numType (.int t), none⟩, ec))).run env).run
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                 labels := ⟨none, some #[s.store.nodes.size], [], false⟩ :: s.labels } =
      .ok (([j'], #[v], true), s2))
    (hcells : j'.info.cells = #[v]) (hlab : s2.labels = L' :: s.labels)
    (hv : s2.store.get v = .valtype ⟨Convert.numType (.int t), none⟩)
    (hc : s2.store.get s.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabCheckedDescWith (configWith fr cd) ei ec ⟨Convert.numType (.int t), none⟩
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ⟨[j'], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s2 with labels := s.labels, reachable := true }) := by
  have hblk := elabBlock_value (configWith fr cd) ei ec t j
    (some ⟨Convert.numType (.int t), none⟩) env s s2 j' v L' (by
      rcases Bool.eq_false_or_eq_true (Control.nestedBlock j.desc) with hn | hn <;>
        simpa [hn] using hseq) hcells hlab hv hc
  have hw := checkWith_value (hooksOf (configWith fr cd) ei ec) info s.store.nodes.size _
    (by cases t <;> simp [Convert.numType]) env { s2 with labels := s.labels, reachable := true } hc
  apply checkedDesc_of_control
  simp only [ReaderT.run, StateT.run] at hblk hw
  simp only [Instr.desc, Instr.info, Instr.hints, Control.checked, Control.elabLane, hbody,
    List.isEmpty_nil, List.isEmpty_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, hblk, pure,
    ReaderT.pure, StateT.pure, Except.pure]
  simp only [one, annot, Instr.info, List.toList_toArray, ReaderT.pure, pure,
    StateT.pure, Except.pure, hw]

/-- The declared-result `if` falls through to synthesis of the same instruction in check position. -/
theorem checkedDesc_ite (fr : List (String × String × Bool)) (cd : Bool) (ei : Synth) (ec : Check)
    (t : Wasm.IntType) (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints)
    (env : ModuleEnv) (s s' : State) (r : TypedInstr) (cr : Cell)
    (hr : ((ei (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩
      (some ⟨[ib], el⟩)) info hints)).run env).run s = .ok (r, s'))
    (hcells : r.info.cells = #[cr])
    (hcr : s'.store.get cr = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabCheckedDescWith (configWith fr cd) ei ec ⟨Convert.numType (.int t), none⟩
        (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩))
          info hints)).run env).run s = .ok (r, s') := by
  have hcfg : (configWith fr cd).checked = [Control.checked, GC.checkedMode cd, Handlers.checked] := rfl
  let h := hooksOf (configWith fr cd) ei ec
  have hd := checked_decline_ite fr cd h ⟨Convert.numType (.int t), none⟩ t ic ia ib tl el info
    hints env s
  have h1 := hd Control.checked (by simp [hcfg])
  have h2 := hd (GC.checkedMode cd) (by simp [hcfg])
  have h3 := hd Handlers.checked (by simp [hcfg])
  have hw := checkWith_value h info cr _ (by cases t <;> simp [Convert.numType]) env s' hcr
  have hone : ((one r).run env).run s' = .ok (cr, s') := by simp only [one, hcells]; rfl
  simp only [ReaderT.run, StateT.run] at h1 h2 h3 hr hw hone
  unfold elabCheckedDescWith
  rw [hcfg, show hooksOf (configWith fr cd) ei ec = h from rfl]
  simp only [List.forIn_cons, List.forIn_nil, bind, ReaderT.bind, StateT.bind, Except.bind,
    ReaderT.run, StateT.run, h1, h2, h3, hr, hone, Instr.info, pure, ReaderT.pure, StateT.pure,
    Except.pure]
  rw [hw]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal
