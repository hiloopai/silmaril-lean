module

public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Defs
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.Forward.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

open Cat
variable {n : Nat} {c : Carrier n} {x : Fixed (n+1)}

private theorem readOp (h : SerialStructure c x) {r : Rank n} (hr : (x.kind r).isRead = true) : c.op r = .read := by
  rw [h.toLinked.role] at hr
  cases eq : c.op r <;> simp_all [kindOf, BaseWitness.Kind.isRead]

private theorem readNotZero (h : SerialStructure c x) {r : Rank n} (hr : (x.kind r).isRead = true) : r ≠ 0 := by
  intro eq
  subst r
  rw [h.toLinked.role] at hr
  contradiction

private theorem writeClock (h : SerialStructure c x) (i : Rank n) :
    if x.initial i then (canonical c x).clock i = 0 else 0 < (canonical c x).clock i := by
  by_cases eq : i = 0
  · simp [canonical, eq, h.initialRank]
  · have pos : 0 < i.val := Fin.pos_iff_ne_zero.mpr eq
    simpa [canonical, eq, h.initialRank] using (Int.ofNat_lt.mpr pos)

/-- Unfold the base checker only through its per-clause reflection lemmas. -/
theorem canonicalBaseProof (h : Serial c x) : (x.witness (canonical c x)).check x.active x.initial = true := by
  apply (BaseWitness.check_iff ..).mpr
  refine ⟨?_, ?_, writeClock h.toSerialStructure⟩
  · intro r ⟨reader,act⟩
    change (x.kind r).isRead = true at reader
    let s := (canonical c x).rf r
    have latest := h.toLinked.prefixSource (w := canonical c x) r (readNotZero h.toSerialStructure reader)
    have actS : x.active s = true := latest.active
    have writer : (x.kind s).isWrite = true := latest.write
    have payload := h.writeOperand actS writer
    have eq : h.readValue r = h.writeValue s := by
      rw [h.computedReads act (readOp h.toSerialStructure reader), prefixValue,
        Carrier.finalValue_eq_payload, payload.2]
      rfl
    refine ⟨writer, h.sameSlot act actS, ?_, actS⟩
    change x.value.Allows r s
    simp [BaseWitness.ValueFacts.Allows, h.scalarIndex act actS reader writer, payload.1,
      h.valueOperand act actS reader writer, eq]
  · intro a b distinct equal
    apply distinct.2.2.2.2.1
    apply Fin.ext
    exact Int.ofNat.inj equal

private theorem rfData {a b : Rank n} (e : (x.env (canonical c x)).rel .rf a b = true) :
    (x.kind b).isRead = true ∧ (canonical c x).rf b = a :=
  (BaseWitness.rf_iff ..).mp e

private theorem coData {a b : Rank n} (e : (x.env (canonical c x)).rel .co a b = true) :
    a < b ∧ (x.kind b).isWrite = true := by
  obtain ⟨lt,_,write,_⟩ := (BaseWitness.co_iff (x.witness (canonical c x)) a b).mp e
  exact ⟨Int.ofNat_lt.mp lt, write⟩

private theorem ordinaryInputs (h : SerialStructure c x) : RC11.ForwardInputs (x.env (canonical c x)) where
  po := by
    intro a b actA actB edge
    change x.structural .po a b = true at edge
    rw [h.exactPo actA actB] at edge
    exact (of_decide_eq_true edge).2.2
  initial := by
    intro a b _ _ ia ib
    change x.initial a = true at ia
    change x.initial b = false at ib
    have za : a = 0 := by simpa [h.initialRank] using ia
    have zb : b ≠ 0 := by simpa [h.initialRank] using ib
    rw [za]
    exact Fin.pos_iff_ne_zero.mpr zb
  rf := by
    intro a b _ _ edge
    obtain ⟨reader,sel⟩ := rfData edge
    have latest := h.toLinked.prefixSource (w := canonical c x) b (readNotZero h reader)
    exact sel ▸ latest.prior
  co := fun _ _ e => (coData e).1
  fr := by
    -- If the co successor also preceded the read, it would intervene between
    -- the selected latest write and the read. CAT excludes the diagonal.
    intro a b s _ actB _ rf co ne
    obtain ⟨reader,sel⟩ := rfData rf
    obtain ⟨lt,writer⟩ := coData co
    have latest := h.toLinked.prefixSource (w := canonical c x) a (readNotZero h reader)
    by_cases back : b < a
    · rw [← sel] at lt
      exact (latest.noIntervening actB writer lt back).elim
    · exact (Fin.lt_or_eq_of_le (Fin.not_lt.mp back)).resolve_right ne
  noAsw := h.noAsw
  noRelease := by
    intro a _
    change (x.event a).inSet .rel = false ∧ (x.event a).inSet .acqRel = false
    simp only [ConcreteRC11.Event.inSet, h.form]
    cases c.op a <;> exact ⟨rfl,rfl⟩
  noSC := by
    intro a _
    change (x.event a).inSet .sc = false
    simp only [ConcreteRC11.Event.inSet, h.form]
    cases c.op a <;> rfl

theorem canonicalCatProof (h : SerialStructure c x) :
    RC11.program.evalChecks (x.env (canonical c x)) = .ok [true,true,true,true,true] :=
  RC11.acceptsForward (ordinaryInputs h)

theorem canonicalPassesProof (h : Serial c x) : Passes x (canonical c x) :=
  ⟨canonicalBaseProof h, _, canonicalCatProof h.toSerialStructure, rfl⟩

theorem canonicalHoldsProof (h : Serial c x) : (script x).Holds (encode (canonical c x)) :=
  (script_holds_iff x (encode_wellTyped _) (encode_represents _)).mpr (canonicalPassesProof h)

theorem canonicalSatProof (h : Serial c x) : (script x).Sat :=
  (script_sat_iff x).mpr ⟨_,canonicalPassesProof h⟩

theorem readsOfPassesProof (h : SerialStructure c x) {w : Choices (n+1)} (pass : Passes x w) : h.ReadsAgree := by
  intro r ar read
  have nz : r ≠ 0 := by
    intro eq
    subst r
    contradiction
  have mem := (Carrier.activeProjection (x := x)).2 r |>.mpr ⟨nz,ar⟩
  obtain ⟨pre,post,split⟩ := List.append_of_mem mem
  have operands := (h.toLinked.readAt pass pre post r split read).2.2
  simpa only [prefixValue, Carrier.prefix_eq_of_split split] using operands

theorem existsPassesIffProof (h : SerialStructure c x) : (∃ w, Passes x w) ↔ h.ReadsAgree :=
  ⟨fun ⟨_,p⟩ => readsOfPassesProof h p, fun reads => ⟨_,canonicalPassesProof ⟨h,reads⟩⟩⟩

def synthesizedProof (c : Carrier n) (active : Rank n → Bool) (tid : Nat) (init : active 0 = true) :
    Serial c (synthesize c active tid) where
  readValue := prefixValue c (synthesize c active tid)
  writeValue := c.payload
  initialActive := init
  initialRank i := by
    change ((if i = 0 then ConcreteRC11.Thread.initial else .ordinary tid) == .initial) = (i == 0)
    by_cases eq : i = 0 <;> simp [eq]
  form _ := rfl
  ordinaryOrder {i j} nz _ _ lt := by
    change decide (i ≠ 0 ∧ j ≠ 0 ∧ i < j) = true
    exact decide_eq_true ⟨nz,Fin.pos_iff_ne_zero.mp (Fin.lt_of_le_of_lt (Fin.zero_le _) lt),lt⟩
  oneSlot _ _ _ _ _ _ := rfl
  specifiedRead _ _ := rfl
  writeOperand _ _ := ⟨rfl,rfl⟩
  scalarIndex _ _ _ _ := rfl
  valueOperand _ _ _ _ := rfl
  oneThread := ⟨tid, by
    intro i nz _
    change (if i = 0 then ConcreteRC11.Thread.initial else .ordinary tid) = .ordinary tid
    simp [nz]⟩
  exactPo _ _ := rfl
  sameSlot _ _ := rfl
  noAsw _ _ := rfl
  computedReads _ _ := rfl

theorem synthesisReadProof (c : Carrier n) (active : Rank n → Bool) (tid : Nat) (init : active 0 = true)
    (r : Rank n) : (synthesizedProof c active tid init).readValue r = prefixValue c (synthesize c active tid) r := by
  unfold synthesizedProof
  exact Eq.symm (Eq.refl _)

theorem synthesisWriteProof (c : Carrier n) (active : Rank n → Bool) (tid : Nat) (init : active 0 = true)
    (r : Rank n) : (synthesizedProof c active tid init).writeValue r = c.payload r := by
  unfold synthesizedProof
  exact Eq.symm (Eq.refl _)

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay
