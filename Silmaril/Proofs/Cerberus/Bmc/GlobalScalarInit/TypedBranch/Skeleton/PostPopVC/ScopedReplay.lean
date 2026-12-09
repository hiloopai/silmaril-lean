module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Replay
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.BooleanReplay
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.CoClock
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.PnviIndex
import Std.Data.String.ToInt
import Std.Data.String.ToNat
import all Init.Data.Nat.ToString

public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ScopedReplay

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Silmaril.Logic.Smt (SE)
open Replay Replay.Scoped

private theorem lookup_mem {α : Type} {n : Nat} {e : α} {t : List (Nat × α)}
    (h : t.lookup n = some e) : (n,e) ∈ t := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    obtain ⟨k,v⟩ := a
    by_cases he : n = k
    · subst k
      simp [List.lookup] at h
      simp [h]
    · have hb : (n == k) = false := by simpa using he
      exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,hb] using h))

private theorem available_member {t : Table} {ctx : Context} {n ref : Nat}
    (hf : (available ctx t).lookup n = some ref) :
    ∃ e, (n,e) ∈ t ∧ usable ctx e = true ∧ e.ref = ref := by
  induction t with
  | nil => simp [available] at hf
  | cons a t ih =>
    obtain ⟨k,v⟩ := a
    have tail (h : (available ctx t).lookup n = some ref) :
        ∃ e, (n,e) ∈ (k,v)::t ∧ usable ctx e = true ∧ e.ref = ref := by
      obtain ⟨e,mem,u,eq⟩ := ih h
      exact ⟨e,List.mem_cons_of_mem _ mem,u,eq⟩
    by_cases u : usable ctx v = true
    · by_cases he : n = k
      · subst n
        exact ⟨v,by simp,u,by simpa [available,u] using hf⟩
      · have hb : (n == k) = false := by simpa using he
        exact tail (by simpa [available,u,List.lookup,hb] using hf)
    · exact tail (by simpa [available,u] using hf)

private theorem inherited {p : LinkedPacket} {ns : Array Node} {m : Model} {t : Table} {ctx : Context}
    {out n : Nat} {e : Entry} {ev : Scoped.Checked p ns t out ctx}
    (inputs : InputsOn p m ev.dependencies) (mem : (n,e) ∈ t) (used : n ∈ ev.parents) :
    InputsOn p m e.sources := by
  intro s hs
  apply inputs s
  simp only [Scoped.Checked.dependencies,List.mem_eraseDups,List.mem_append]
  exact .inr (List.mem_flatMap.mpr ⟨(n,e),List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr used⟩,hs⟩)

private theorem obtain_value {ns : Array Node} {m : Model} {ref : Nat} {s : SE}
    (h : Replay.Holds ns m ref) (eq : meaning ns ref = some s) : eval m s := by
  obtain ⟨t,ht,h⟩ := h
  rw [eq] at ht
  cases ht
  exact h

private theorem at_parent {p : LinkedPacket} {ns : Array Node} {m : Model} {t : Table} {s : SE}
    {ctx : Context} {out : Nat} {ev : Scoped.Checked p ns t out ctx}
    (earlier : SupportedTable p ns m t) (inputs : InputsOn p m ev.dependencies)
    (e : Parent t) (used : e.ordinal ∈ ev.parents) (local_ : Context.Holds ns m e.entry.context)
    (eq : meaning ns e.entry.ref = some s) : eval m s :=
  obtain_value (earlier e.ordinal e.entry (lookup_mem e.found) local_ (inherited inputs (lookup_mem e.found) used)) eq

private theorem left_ctx {ns : Array Node} {m : Model} {l r : Context}
    (h : Context.Holds ns m (l ++ r)) : Context.Holds ns m l :=
  fun e he => h e (List.mem_append_left _ he)

private theorem right_ctx {ns : Array Node} {m : Model} {l r : Context}
    (h : Context.Holds ns m (l ++ r)) : Context.Holds ns m r :=
  fun e he => h e (List.mem_append_right _ he)

private theorem bool_eq (m : Model) (x y : SE) : eval m (eqTerm boolSort x y) ↔ (eval m x ↔ eval m y) := by
  change (if boolSort = boolSort then (eval m x ↔ eval m y) else _) ↔ _
  simp

private theorem loaded_eq (m : Model) (x y : SE) :
    eval m (eqTerm loadedSort x y) ↔ loadedDenote m x = loadedDenote m y := by
  change (if loadedSort = boolSort then _ else equalObjects m loadedSort x y) ↔ _
  have h : loadedSort ≠ boolSort := by decide
  simp [h,equalObjects]

private theorem int_eq (m : Model) (x y : SE) :
    eval m (eqTerm intSort x y) ↔ intDenote m x = intDenote m y := by
  change (if intSort = boolSort then _ else equalObjects m intSort x y) ↔ _
  have hb : intSort ≠ boolSort := by decide
  have hl : intSort ≠ loadedSort := by decide
  simp [hb,hl,equalObjects]

private theorem get_int (m : Model) (x : SE) :
    intDenote m (getIntTerm x) = (loadedDenote m x).field m.getUnspecifiedInt := by
  simp [getIntTerm,intSort,intDenote]

private theorem pnvi_eq (m : Model) (x y : SE) :
    eval m (eqTerm pnviSort x y) ↔ pnviDenote m x = pnviDenote m y := by
  change (if pnviSort = boolSort then _ else equalObjects m pnviSort x y) ↔ _
  have hb : pnviSort ≠ boolSort := by decide
  have hi : pnviSort ≠ intSort := by decide
  have hl : pnviSort ≠ loadedSort := by decide
  simp [hb,hi,hl,equalObjects]

theorem event_eq (m : Model) (x y : SE) :
    eval m (eqTerm eventSort x y) ↔ eventDenote m x = eventDenote m y := by
  change (if eventSort = boolSort then _ else equalObjects m eventSort x y) ↔ _
  have hb : eventSort ≠ boolSort := by decide
  have hl : eventSort ≠ loadedSort := by decide
  have hi : eventSort ≠ intSort := by decide
  have hp : eventSort ≠ pnviSort := by decide
  have ha : eventSort ≠ pnviAddrSort := by decide
  simp [hb,hl,hi,hp,ha,equalObjects]

private theorem recognize (m : Model) (x : SE) : eval m (recognized x) ↔ (loadedDenote m x).isSpecified = true := Iff.rfl
private theorem negate (m : Model) (x : SE) : eval m (notTerm x) ↔ ¬ eval m x := Iff.rfl

private theorem coClock_zero_le (m : Model) (x : SE) :
    eval m (Scoped.coClockLEZero x) ↔ m.coClock (eventDenote m x) ≤ 0 := Iff.rfl

private theorem aligned_sound {ns : Array Node} {prev : Table} {m : Model} {xs ys : List SE}
    (a : BoolAlignment ns prev xs ys)
    (parents : ∀ e ∈ a.parents, Replay.Holds ns m e.entry.ref) :
    (evalAll m xs ↔ evalAll m ys) ∧ (evalAny m xs ↔ evalAny m ys) := by
  induction a with
  | nil => exact ⟨Iff.rfl,Iff.rfl⟩
  | same x tl ih =>
      have sub := ih parents
      exact ⟨and_congr Iff.rfl sub.1,or_congr Iff.rfl sub.2⟩
  | proved x y e he tl ih =>
      have sub := ih (fun p hp => parents p (List.mem_cons_of_mem _ hp))
      have same := (bool_eq m x y).mp (obtain_value (parents e (by simp [BoolAlignment.parents])) he)
      exact ⟨and_congr same sub.1,or_congr same sub.2⟩

private theorem step_sound {p : LinkedPacket} {ns : Array Node} {prev : Table} {out : Nat}
    {m : Model} {ctx : Context} (ev : Scoped.Checked p ns prev out ctx) (inputs : InputsOn p m ev.dependencies)
    (prior : SupportedTable p ns m prev) (local_ : Context.Holds ns m ctx) : Replay.Holds ns m out := by
  cases ev with
  | core checked =>
      apply Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Replay.checked_sound_on checked
      · intro s member
        apply inputs s
        simp [Scoped.Checked.dependencies,Scoped.Checked.directSources,member]
      · intro n used ref h
        obtain ⟨e,mem,u,rfl⟩ := available_member h
        apply prior n e mem
        · intro hd hm
          exact local_ hd (List.contains_iff_mem.mp (List.all_eq_true.mp u hd hm))
        · exact inherited (ev := .core checked) inputs mem used
  | hyp n => exact local_ (n,out) (by simp)
  | congr e x y hp hr =>
      have same := (loaded_eq m x y).mp (at_parent prior inputs e (by simp [Scoped.Checked.parents]) local_ hp)
      refine ⟨_, hr, (bool_eq m _ _).mpr ?_⟩
      rw [recognize, recognize, same]
  | clockLtNotLe a b hr =>
      refine ⟨_,hr,(bool_eq m _ _).mpr ?_⟩
      change m.sbRfClock (eventDenote m a) < m.sbRfClock (eventDenote m b) ↔
        ¬ m.sbRfClock (eventDenote m b) ≤ m.sbRfClock (eventDenote m a)
      omega
  | coClockSign a b hr =>
      refine ⟨_, hr, ?_⟩
      change (eval m (Scoped.coClockLEZero a) ∨ ¬ eval m (Scoped.coClockLEZero b) ∨
        ¬ eval m (coClockDiffLE a b) ∨ False)
      rw [coClock_zero_le, coClock_zero_le, CoClock.difference_le]
      omega
  | coClockZeroTriangle a hr =>
      refine ⟨_,hr,?_⟩
      change ¬ eval m (eqTerm intSort (intLitTerm "0") (coClockTerm a)) ∨
        eval m (Scoped.coClockLEZero a) ∨ False
      rw [int_eq, coClock_zero_le]
      have parsed : "0".toInt? = some 0 := by
        apply String.toInt?_eq_some_of_toNat?_eq_some
        rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by decide) (by simp))]
        decide +kernel
      have hz : intDenote m (intLitTerm "0") = 0 := by
        change ("0".toInt?).getD _ = 0
        simp [parsed]
      have ha : intDenote m (coClockTerm a) = m.coClock (eventDenote m a) := rfl
      rw [hz, ha]
      omega
  | coClockGtNotLe a hr =>
      refine ⟨_,hr,(bool_eq m _ _).mpr ?_⟩
      rw [negate, coClock_zero_le]
      change (0 < m.coClock (eventDenote m a)) ↔ ¬ (m.coClock (eventDenote m a) ≤ 0)
      exact not_le.symm
  | pnviDifferenceOrder x y p hr =>
      refine ⟨_,hr,?_⟩
      change ¬ eval m (pnviIndexBound "ge" x p) ∨ ¬ eval m (pnviIndexBound "le" y p) ∨
        eval m (pnviIndexBound "ge" x y) ∨ False
      rw [PnviIndex.normGE, PnviIndex.normLE, PnviIndex.normGE, PnviIndex.direct, PnviIndex.direct, PnviIndex.direct]
      omega
  | pnviIndexTriangleLE x y hr =>
      refine ⟨_,hr,?_⟩
      change ¬ eval m (eqTerm intSort (pnviIndexTerm x) (pnviIndexTerm y)) ∨
        eval m (pnviIndexBound "le" x y) ∨ False
      rw [int_eq, PnviIndex.normLE, PnviIndex.direct]
      have den (a : SE) : intDenote m (pnviIndexTerm a) = pnviAddrDenote m a := rfl
      rw [den, den]
      omega
  | pnviIndexTriangleGE x y hr =>
      refine ⟨_,hr,?_⟩
      change ¬ eval m (eqTerm intSort (pnviIndexTerm x) (pnviIndexTerm y)) ∨
        eval m (pnviIndexBound "ge" x y) ∨ False
      rw [int_eq, PnviIndex.normGE, PnviIndex.direct]
      have den (a : SE) : intDenote m (pnviIndexTerm a) = pnviAddrDenote m a := rfl
      rw [den, den]
      omega
  | pnviOffsetOrder x p u hr =>
      refine ⟨_,hr,?_⟩
      change ¬ eval m (pnviIndexBound "le" x p) ∨ ¬ eval m (pnviIndexOffsetGE u p) ∨
        eval m (pnviIndexBound "le" x u) ∨ False
      have offset : eval m (pnviIndexOffsetGE u p) ↔
          0 ≤ pnviAddrDenote m u + -(3 + pnviAddrDenote m p) := Iff.rfl
      rw [PnviIndex.normLE, PnviIndex.normLE, PnviIndex.direct, PnviIndex.direct, offset]
      omega
  | pnviOffsetTriangleGE u p hr =>
      refine ⟨_,hr,?_⟩
      change ¬ eval m (eqTerm intSort (pnviIndexTerm u) (pnviIndexOffset p)) ∨
        eval m (pnviIndexOffsetGE u p) ∨ False
      rw [int_eq]
      change ¬ pnviAddrDenote m u = 3 + pnviAddrDenote m p ∨
        0 ≤ pnviAddrDenote m u + -(3 + pnviAddrDenote m p) ∨ False
      omega
  | pnviAddressEta a hr =>
      refine ⟨_,hr,?_⟩
      change pnviAddrDenote m a = pnviAddrDenote m a
      rfl
  | pnviAddressIndexCtor i hr =>
      refine ⟨_,hr,(int_eq m _ _).mpr ?_⟩
      change intDenote m i = intDenote m i
      rfl
  | clockLeRefl a hr =>
      refine ⟨_,hr,(bool_eq m _ _).mpr ?_⟩
      change m.sbRfClock (eventDenote m a) ≤ m.sbRfClock (eventDenote m a) ↔ True
      simp
  | getIntReduce z hr =>
      refine ⟨_, hr, (int_eq m _ _).mpr ?_⟩
      rw [get_int]
      simp [specifiedTerm,loadedDenote]
  | getIntCongr e x y hp hr =>
      have same := (loaded_eq m x y).mp (at_parent prior inputs e (by simp [Scoped.Checked.parents]) local_ hp)
      exact ⟨_,hr,(int_eq m _ _).mpr (by rw [get_int,get_int,same])⟩
  | conflict h e x z hn he hr =>
      have neg := (negate m _).mp (at_parent prior inputs h (by simp [Scoped.Checked.parents]) (left_ctx local_) hn)
      have eq := (loaded_eq m _ _).mp (at_parent prior inputs e (by simp [Scoped.Checked.parents]) (right_ctx local_) he)
      have hc : eval m (recognized x) := by
        rw [recognize, ← eq]
        simp [ctorTerm, loadedDenote]
        rfl
      exact (neg hc).elim
  | discharge e x localId localRef only localTerm hp hr =>
      refine ⟨_,hr,?_⟩
      by_contra neg
      have loc : Context.Holds ns m e.entry.context := by
        rw [only]
        intro pair he
        have eq : pair = (localId,localRef) := by simpa using he
        subst pair
        exact ⟨_,localTerm,(negate m _).mpr neg⟩
      exact at_parent prior inputs e (by simp [Scoped.Checked.parents]) loc hp
  | eventTesterReflect i x hr =>
      refine ⟨_,hr,?_⟩
      change eval m (eqTerm eventSort x (eventCtor (toString i))) ∨
        (¬ eval m (eventTester (toString i) x)) ∨ False
      by_cases ht : eval m (eventTester (toString i) x)
      · obtain ⟨n, hn, hx⟩ := ht
        apply Or.inl ((event_eq m _ _).mpr _)
        change eventDenote m x = ((toString i).toNat?).getD _
        rw [hn]
        exact hx
      · exact Or.inr (Or.inl ht)
  | dischargeTwo e n t x y only hn ht hp hr =>
      refine ⟨_,hr,?_⟩
      change (¬ eval m y) ∨ eval m x ∨ False
      by_cases hy : eval m y
      · by_cases hx : eval m x
        · exact Or.inr (Or.inl hx)
        · have loc : Context.Holds ns m e.entry.context := by
            intro a ha
            rw [← List.mem_eraseDups, only] at ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact ⟨_,hn,(negate m _).mpr hx⟩
            · exact ⟨_,ht,hy⟩
          have bad := at_parent prior inputs e (by simp [Scoped.Checked.parents]) loc hp
          exact False.elim bad
      · exact Or.inl hy
  | loadedCoverage s u x hs hu _ =>
      have sFalse := (negate m _).mp (at_parent prior inputs s (by simp [Scoped.Checked.parents])
        (left_ctx local_) hs)
      have uFalse := (negate m _).mp (at_parent prior inputs u (by simp [Scoped.Checked.parents])
        (right_ctx local_) hu)
      change ¬ (loadedDenote m x).isSpecified = true at sFalse
      change ¬ (loadedDenote m x).isSpecified = false at uFalse
      cases h : (loadedDenote m x).isSpecified
      · exact (uFalse h).elim
      · exact (sFalse h).elim
  | dischargeNegated e x localId localRef only localTerm hp hr =>
      refine ⟨_,hr,?_⟩
      by_contra neg
      have loc : Context.Holds ns m e.entry.context := by
        intro pair he
        have hd : pair ∈ e.entry.context.eraseDups := List.mem_eraseDups.mpr he
        rw [only] at hd
        have eq : pair = (localId,localRef) := by simpa using hd
        subst pair
        exact ⟨_,localTerm,(negate m _).mpr neg⟩
      exact at_parent prior inputs e (by simp [Scoped.Checked.parents]) loc hp
  | pnviTransThree a b c w x y z ha hb hc hr =>
      have h₁ := (pnvi_eq m _ _).mp (at_parent prior inputs a (by simp [Scoped.Checked.parents])
        (left_ctx (left_ctx local_)) ha)
      have h₂ := (pnvi_eq m _ _).mp (at_parent prior inputs b (by simp [Scoped.Checked.parents])
        (right_ctx (left_ctx local_)) hb)
      have h₃ := (pnvi_eq m _ _).mp (at_parent prior inputs c (by simp [Scoped.Checked.parents])
        (right_ctx local_) hc)
      exact ⟨_,hr,(pnvi_eq m w z).mpr (h₁.trans (h₂.trans h₃))⟩
  | pnviDisjoint e prov addr hp hr =>
      have h := (pnvi_eq m _ _).mp (at_parent prior inputs e (by simp [Scoped.Checked.parents]) local_ hp)
      change Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1.Pointer.allocated
        (intDenote m prov) (pnviAddrDenote m addr) = .null at h
      cases h
  | dischargeNot e x localId localRef only hlocal hp hr =>
      refine ⟨_,hr,(negate m x).mpr ?_⟩
      intro hx
      have loc : Context.Holds ns m e.entry.context := by
        rw [only]
        intro pair he
        have eq : pair = (localId,localRef) := by simpa using he
        subst pair
        exact ⟨_,hlocal,hx⟩
      exact at_parent prior inputs e (by simp [Scoped.Checked.parents]) loc hp
  | iffTrue e x hp hr =>
      exact ⟨_,hr,(bool_eq m _ _).mpr ⟨fun _ => trivial, fun _ => at_parent prior inputs e (by simp [Scoped.Checked.parents]) local_ hp⟩⟩
  | rewriteTrue x hr =>
      exact ⟨_,hr,(bool_eq m _ _).mpr ((bool_eq m _ _).trans ⟨fun h => h.mpr trivial, fun h => ⟨fun _ => trivial, fun _ => h⟩⟩)⟩
  | mp f e x y hf he hr =>
      exact ⟨_,hr,((bool_eq m _ _).mp (at_parent prior inputs e (by simp [Scoped.Checked.parents]) (right_ctx local_) he)).mp
        (at_parent prior inputs f (by simp [Scoped.Checked.parents]) (left_ctx local_) hf)⟩
  | boolCongr op xs ys a hr =>
      have same := aligned_sound (m := m) a (fun e mem =>
        prior e.ordinal e.entry (lookup_mem e.found)
          (fun h hh => local_ h (List.mem_flatMap.mpr ⟨e,mem,hh⟩))
          (inherited (ev := .boolCongr op xs ys a hr) inputs (lookup_mem e.found)
            (List.mem_map.mpr ⟨e,mem,rfl⟩)))
      refine ⟨_,hr,(bool_eq m _ _).mpr ?_⟩
      cases op
      · exact same.2
      · exact same.1
  | propositional split ps result accepted =>
      have premises : ∀ f ∈ ps.map (fun r => r.quoted.quoted.form),
          f.eval (Boolean.bits m) = true := by
        intro f member
        obtain ⟨e, mem, rfl⟩ := List.mem_map.mp member
        apply (BooleanReplay.reify_sound e.quoted m).mpr
        apply prior e.parent.ordinal e.parent.entry (lookup_mem e.parent.found)
        · intro assumption h
          exact local_ assumption (List.mem_flatMap.mpr ⟨e,mem,h⟩)
        · exact inherited (ev := .propositional split ps result accepted) inputs (lookup_mem e.parent.found)
            (List.mem_map.mpr ⟨e,mem,rfl⟩)
      apply (BooleanReplay.reify_sound result m).mp
      cases split
      · exact BooleanReplay.check_sound accepted premises
      · exact BooleanReplay.checkSplit_sound accepted premises

private theorem run_sound {p : LinkedPacket} {a : Asserted.Projection} {ns : Array Node} {m : Model}
    {prev result : Table} {rows : List Scoped.Row} (h : Scoped.run p a ns prev rows = some result)
    (earlier : SupportedTable p ns m prev) : SupportedTable p ns m result := by
  induction rows generalizing prev with
  | nil => simp [Scoped.run] at h; cases h; exact earlier
  | cons r rs ih =>
    cases hc : Scoped.certify p a ns prev r with
    | none => simp [Scoped.run,hc] at h
    | some edge =>
      obtain ⟨ctx,ev⟩ := edge
      apply ih (by simpa [Scoped.run,hc] using h)
      intro n e mem local_ inputs
      rcases List.mem_cons.mp mem with he | ht
      · cases he
        exact step_sound ev inputs earlier local_
      · exact earlier n e ht local_ inputs

private theorem selected {p : LinkedPacket} {ns : Array Node} {t : Table} {g : Nat}
    {r : Scoped.Result} (sel : selectGoal p ns t g = some r) :
    r.packet = p ∧ r.terms = ns ∧ r.table = t := by
  unfold selectGoal at sel
  cases h : t.lookup g with
  | none => simp [h] at sel
  | some e =>
    simp [h] at sel
    obtain ⟨_, rfl⟩ := sel
    exact ⟨rfl,rfl,rfl⟩

theorem validate_table {dag asserted table : ByteArray} {r : Scoped.Result} {m : Model}
    (h : Scoped.validate dag asserted table = some r) : SupportedTable r.packet r.terms m r.table := by
  cases hp : decodeLinked true dag with
  | none => simp [Scoped.validate,hp] at h
  | some p =>
    cases ha : Asserted.decode asserted with
    | none => simp [Scoped.validate,hp,ha] at h
    | some a =>
      by_cases ac : Asserted.check p a = true ∧ loadedSchema ∈ p.packet.datatypes
      · cases hd : Scoped.decode p table with
        | none => simp [Scoped.validate,hp,ha,ac,hd] at h
        | some data =>
          obtain ⟨ns,rows,goal⟩ := data
          cases hr : Scoped.run p a ns [] rows with
          | none => simp [Scoped.validate,hp,ha,ac,hd,hr] at h
          | some t =>
            have s := selected (by simpa [Scoped.validate,hp,ha,ac,hd,hr] using h)
            have sound : SupportedTable p ns m t := run_sound hr (fun _ _ bad => nomatch bad)
            simpa [s.1,s.2.1,s.2.2] using sound
      · simp [Scoped.validate,hp,ha,ac] at h

theorem validate_row {dag asserted table : ByteArray} {r : Scoped.Result} {m : Model}
    {ord : Nat} {entry : Entry} (h : Scoped.validate dag asserted table = some r)
    (row : r.table.lookup ord = some entry)
    (locals : ∀ a ∈ entry.context, Replay.Holds r.terms m a.2)
    (inputs : InputsOn r.packet m entry.sources) : Replay.Holds r.terms m entry.ref :=
  validate_table h ord entry (lookup_mem row) locals inputs

theorem validate_sound_on {dag asserted table : ByteArray} {r : Scoped.Result} {m : Model}
    (h : Scoped.validate dag asserted table = some r) (inputs : InputsOn r.packet m r.sources) :
    Replay.Holds r.terms m r.ref :=
  validate_table h r.goal _ (lookup_mem r.closedGoal) (fun _ bad => nomatch bad) inputs

theorem validate_sound {dag asserted table : ByteArray} {r : Scoped.Result} {m : Model}
    (h : Scoped.validate dag asserted table = some r) (inputs : InputsHold r.packet m) :
    Scoped.TableHolds r.terms m r.table ∧ Replay.Holds r.terms m r.ref :=
  ⟨fun n e mem local_ => validate_table h n e mem local_ (fun s _ => inputs s),
    validate_sound_on h (fun s _ => inputs s)⟩

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ScopedReplay
