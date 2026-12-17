module

import Silmaril.SSA.OfferNI.Thms
import Silmaril.SSA.RoundNames.CachedName.Thms
import Silmaril.SSA.RoundNames.PayloadSwap.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms

/-! In Neel Krishnaswami's SC semantics, two acquisitions take the
identical heap cell. Only the first is an external input. -/

open SSA SSA.Pool SSA.Nom SSA.SepAlg SSA.Pool.RoundNames SSA.Pool.RoundNames.Receipt
open SSA.Pool.RoundNames.Receipt.Cache SSA.Pool.OfferNI
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat

private abbrev v : Val Nat := .name 4
private abbrev test := collect.test reserve
private noncomputable abbrev here := collect.atPos reserve 0
private noncomputable abbrev again := acquireN 1 (releaseN 1 finish)
private noncomputable abbrev twice := acquireN 1 (releaseN 1 again)
private noncomputable abbrev begin := initial v twice

private theorem twice_same_payload :
    ∃ a b c y K, Trail machine test [] [a, b, c] (reserve, begin, here) y K ∧
      a.input 4 ∧ c.turn.took Std.Fml.sem 4 ∧ ¬ c.input 4 := by
  have out : Join (Std.statePart (Heap.single 3 (.num 0))) key (output (.num 0)) :=
    ⟨join_emp _, join_comm (join_emp _)⟩
  have start : begin.lk.val 1 = some (invariant, .free (cache v)) := rfl
  have hit : begin.pool.val 0 = some (twice, output (.num 0)) := rfl
  obtain ⟨whole, fit⟩ := fits v twice
  obtain ⟨_, _, part, _, _, take⟩ := fit.acquire hit (cm := LCell.full false invariant) rfl out start
  obtain ⟨_, held, was, _⟩ := Held.of_acquire take fit.good
  cases was.symm.trans start
  have st := Step.acquire (M := machine) (g := frame) (κ := fun _ => releaseN 1 again) hit take
  let mid := (begin.withTbl (begin.toTbl.lkIns 1 (invariant, .held))).setThr 0 (releaseN 1 again) part
  have first := Trail.step (Trail.refl (M := machine) (E := test) (reserve, begin, here)) fit st
    (Finset.disjoint_empty_left _)
  have locked : mid.lk.val 1 = some (invariant, .held) := rfl
  have ready : mid.pool.val 0 = some (releaseN 1 again, part) := rfl
  have send := Step.release (M := machine) (g := frame) (κ := fun _ => again) ready (held.release locked)
  have fitsHeld := st.fits ⟨_, fit⟩
  have second := Trail.step first fitsHeld.choose_spec send (Finset.disjoint_empty_left _)
  let back := (mid.withTbl (mid.toTbl.lkIns 1 (invariant, .free (cache v)))).setThr 0 again (output (.num 0))
  have next : back.pool.val 0 = some (again, output (.num 0)) := rfl
  have restored : back.lk.val 1 = some (invariant, .free (cache v)) := rfl
  obtain ⟨z, fit'⟩ := send.fits fitsHeld
  obtain ⟨_, _, _, _, _, take'⟩ := fit'.acquire next (cm := LCell.full false invariant) rfl out restored
  have re := Step.acquire (M := machine) (g := frame) (κ := fun _ => releaseN 1 finish) next take'
  have third := Trail.step second fit' re (Finset.disjoint_empty_left _)
  have has : 4 ∈ supp (cache v) := by
    rw [PayloadSwap.payload_support (fit.good.free _ _ _ start), PayloadSwap.formula_names]
    decide
  refine ⟨_, _, _, _, _, third, ?_, ?_, ?_⟩
  · exact ⟨_, _, _, _, _, _, .lock 1, invariant, cache v, hit, .acquire, take, rfl, rfl, by simp, start,
      by rw [PayloadSwap.formula_names]; decide, has⟩
  · exact ⟨_, _, _, _, _, _, next, .acquire, take', rfl, has⟩
  · rintro ⟨_, _, _, _, _, _, i, Q, r, _, _, _, _, _, outside, holding, _, _⟩
    have key : i = .lock 1 := by
      change PayloadSwap.Holds back.toTbl i Q r at holding
      cases i with
      | lock a =>
        dsimp only [PayloadSwap.Holds] at holding
        by_cases h : a = 1
        · simp [h]
        · simp [back, mid, begin, initial, Cfg.one, Cfg.setThr, Cfg.withTbl,
            table, Tbl.lkIns, Tbl.thIns, Tbl.nil, h] at holding
      | ent a =>
        dsimp only [PayloadSwap.Holds] at holding
        by_cases h : a = 0 <;>
          simp [back, mid, begin, initial, Cfg.one, Cfg.setThr, Cfg.withTbl,
            table, Tbl.lkIns, Tbl.thIns, Tbl.nil, h] at holding
      | _ => cases holding
    subst i
    exact outside ((writers_vacant (T := mid.toTbl) true (by dsimp only [PayloadSwap.Holds]; simp [locked])).mpr rfl)

-- A valid lookup publishes the pointer at a different address. A real
-- outside join consumes the output. No cache clearance premise is given.
private theorem input_before_join :
    ∃ D vs K, Trail machine test [] vs (reserve, initial v lookup, here) (D, stopped v, here) K ∧
      (∃ s ∈ vs, s.input 4) ∧
      ∃ y L, Trail machine test [collect.readEvent reserve (fun π => ∀ a ∈ reserve, π a = a) 0] vs
        (reserve, initial v lookup, here) y L := by
  have begin := supported (v := v) (by decide)
  obtain ⟨_, get⟩ := log (prelude (v := v) (by decide) begin.env begin.state rfl)
  obtain ⟨_, D, send, z, fit⟩ := publication v
  obtain ⟨vs, K, path, _⟩ := record (get.trans send)
  have stored : PayloadSwap.Holds (stopped v).toTbl (.ent 0) result (output v) := rfl
  have mine : Slot.ent 0 ∈ K := by
    by_contra h
    rcases (path.origin stored).2 h with old | ⟨_, impossible, _⟩
    · cases old
    · cases impossible
  have act : TAct Std.Fml.sem (stopped v).toTbl frame (.join 0 (output v))
      ((stopped v).toTbl.thDel 0) (output v) :=
    .join 0 result _ (join_comm (join_emp _)) stored (join_comm (join_emp _))
  have mv : Move Std.Fml.sem (stopped v) frame (.node (.join 0 (output v)))
      ((stopped v).withTbl ((stopped v).toTbl.thDel 0)) (output v) :=
    .node (.node trivial act) (Finset.disjoint_empty_left _)
  have post := act.fitsAt_env trivial fit
  have signal : Output 4 K (stopped v).toTbl (.node (.join 0 (output v)) : MvLbl _ _ _ PUnit) := by
    refine ⟨?_, .ent 0, result, _, rfl, mine, stored, by rw [PayloadSwap.formula_names]; decide⟩
    change 4 ∈ supp (output v)
    rw [PayloadSwap.payload_support (PayloadSwap.holds_good fit.good stored), PayloadSwap.formula_names]
    decide
  have pers := Designated.Ref.Model.mt_persAct (I := Designated.SC.Std.model Nat) Std.localActD16 Heap.w1
  have got := leR_protected pers Designated.SC.Std.mt_noInvent (LeR.refl target_valid)
    (Finset.Subset.refl _) (by decide) begin (fits _ _) (fun _ => subset_rfl) (apart _) path
  have rd := PoolScripts.Read.literal (w := collect) (D := reserve) (i := 0)
    (allow := fun π => ∀ a ∈ reserve, π a = a) (fun _ _ => rfl) rfl
  let e := collect.readEvent reserve (fun π => ∀ a ∈ reserve, π a = a) 0
  have done := Trail.move e path (.mk fit ⟨rd, rfl⟩ mv post (Finset.disjoint_empty_left _))
  exact ⟨D, vs, K, path, got.resolve_right (fun h => h.move mv post signal), _, _, done⟩
