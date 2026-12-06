module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Canonical.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch

open Preexec PreexecCat Cat

private theorem idInjective (s : Shape) : Function.Injective (actionId s.preexec) := by
  intro i j h
  apply Fin.ext
  exact (List.Nodup.getElem_inj s.ids_unique).mp h

private theorem rowsEdge (s : Shape) (edges : List (Fin Rows × Fin Rows)) (i j : Fin Rows) :
    rawB (edges.map (fun (a,b) => (actionId s.preexec a, actionId s.preexec b)))
      (actionId s.preexec i) (actionId s.preexec j) = edges.contains (i,j) := by
  by_cases h : (i,j) ∈ edges
  · have hin : (actionId s.preexec i, actionId s.preexec j) ∈
        (edges.map (fun (a,b) => (actionId s.preexec a, actionId s.preexec b))) :=
      List.mem_map.mpr ⟨(i,j), h, rfl⟩
    simp [rawB, h, hin]
  · have hn : (actionId s.preexec i, actionId s.preexec j) ∉
        (edges.map (fun (a,b) => (actionId s.preexec a, actionId s.preexec b))) := by
      intro h'
      obtain ⟨⟨a,b⟩, inEdges, eq⟩ := List.mem_map.mp h'
      have ha := idInjective s (congrArg Prod.fst eq)
      have hb := idInjective s (congrArg Prod.snd eq)
      subst a b
      exact h inEdges
    simp [rawB, h, hn]

private theorem po_normal (s : Shape) (t : ThreadId) (v : ReadValues) (a b : Fin Rows) :
    (s.fixed t v).structural .po a b = poRows.contains (a,b) := rowsEdge s poRows a b
private theorem ctrl_normal (s : Shape) (t : ThreadId) (v : ReadValues) (a b : Fin Rows) :
    (s.fixed t v).structural .ctrl a b = ctrlRows.contains (a,b) := rowsEdge s ctrlRows a b

private theorem set_normal (t : ThreadId) (i : Fin Rows) (tag : BaseSet) :
    (rowEvent t i).inSet tag = (rowEvent 0 i).inSet tag := by
  cases tag <;> try rfl
  simp only [rowEvent, ConcreteRC11.Event.inSet]
  split <;> rfl

private theorem internal_normal (t : ThreadId) (a b : Fin Rows) :
    ((rowEvent t a).thread == (rowEvent t b).thread) = ((rowEvent 0 a).thread == (rowEvent 0 b).thread) := by
  simp only [rowEvent]
  split <;> split <;> simp [BEq.beq]

theorem canonical_envProof (s : Shape) (t : ThreadId) (v : ReadValues) :
    (s.fixed t v).env (canonicalChoices (s.body.taken v)) = canonicalEnv (s.body.taken v) := by
  have active : (s.fixed t v).active = rowActive (s.body.taken v) := funext (s.alternate_activity t v)
  have tags : (fun tag a => ((s.fixed t v).event a).inSet tag) = (fun tag a => (rowEvent 0 a).inSet tag) :=
    funext fun tag => funext fun a => set_normal t a tag
  let w := canonicalChoices (s.body.taken v)
  let f := s.fixed t v
  let g := canonicalFixed (s.body.taken v)
  have internal : ∀ a b, f.internal a b = g.internal a b := internal_normal t
  have rf : ∀ a b, (f.witness w).rf a b = (g.witness w).rf a b := fun _ _ => rfl
  have loc : ∀ a b, f.sameLoc a b = true := fun _ _ => rfl
  have rel : ∀ r a b, (f.env w).rel r a b = (g.env w).rel r a b := by
    intro r a b
    cases r <;> try rfl
    all_goals simp [WitnessSmt.Fixed.env, WitnessSmt.prim, internal, rf, loc, f, g, canonicalFixed, po_normal, ctrl_normal]
  change f.env w = g.env w
  unfold WitnessSmt.Fixed.env
  congr 1
  exact funext fun r => funext fun a => funext fun b => rel r a b

private theorem canonical_cat (taken : Bool) : RC11.program.evalChecks (canonicalEnv taken) = .ok [true,true,true,true,true] := by
  rw [← Cat.Cached.evalChecks_eq]
  cases taken <;> rfl

private theorem six (i : Fin Rows) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  simp only [Fin.ext_iff]
  have h := i.isLt
  change i.val < 6 at h
  change i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5
  omega

private theorem canonical_base (s : Shape) (t : ThreadId) :
    let x := s.fixed t s.canonicalValues
    (x.witness s.canonicalWitness).check x.active x.initial = true := by
  dsimp only
  let v := s.canonicalValues
  let x := s.fixed t v
  let w := s.canonicalWitness
  let arm : Fin Rows := if s.body.taken v then 3 else 4
  let old := s.global.sourceDecl.shape.literal
  have lo : s.global.observed.lo ≤ old := s.global.checked.2.2.2.1
  have hi : old ≤ s.global.observed.hi := s.global.checked.2.2.2.2.1
  have ranges : s.global.observed.lo ≤ s.global.observed.hi := lo.trans hi
  have payload : s.global.payload .store = some old := s.global.checked.2.2.2.2.2
  have loY : s.global.observed.lo ≤ s.body.yesValue := s.admitted.2.2.2.2.1.1
  have hiY : s.body.yesValue ≤ s.global.observed.hi := s.admitted.2.2.2.2.1.2
  have loN : s.global.observed.lo ≤ s.body.noValue := s.admitted.2.2.2.2.2.1
  have hiN : s.body.noValue ≤ s.global.observed.hi := s.admitted.2.2.2.2.2.2
  have a1 : x.active 1 = true := s.alternate_activity t v 1
  have armActive : x.active arm = true := by
    change (s.fixed t v).active arm = true
    rw [s.alternate_activity]
    cases h : s.body.taken v <;> simp [arm,h,Row.ofIndex,Rows]
  have guardValue : x.value.Allows 2 1 := by
    apply (BaseWitness.value_iff x.value 2 1).mp
    change (s.fixed t v).value.check 2 1 = true
    simp [Shape.fixed, ScalarRfSmt.decodedFixed, BaseWitness.ValueFacts.check, BaseWitness.ValueFacts.unspecified,
      ScalarRfSmt.eligible, ScalarRfSmt.pairValue, ScalarRfSmt.within, WitnessSmt.Fixed.kind,
      Shape.metadata, PreexecSmt.Metadata.fixed, Shape.sites, Shape.event, Shape.scalarValues, Row.ofIndex,
      Row.form, Rows, Shape.storePayload, v, Shape.canonicalValues, ← show old = s.global.sourceDecl.shape.literal from rfl,
      lo, hi, ranges, payload, ConcreteRC11.Form.kind]
  have resultValue : x.value.Allows 5 arm := by
    apply (BaseWitness.value_iff x.value 5 arm).mp
    change (s.fixed t v).value.check 5 arm = true
    have take : s.body.taken v = (old == s.body.compare) := rfl
    cases h : s.body.taken v
    · have h' : (old == s.body.compare) = false := take ▸ h
      have idx : arm = 4 := by simp [arm,h]
      rw [idx]
      simp [Shape.fixed, ScalarRfSmt.decodedFixed, BaseWitness.ValueFacts.check, BaseWitness.ValueFacts.unspecified,
        ScalarRfSmt.eligible, ScalarRfSmt.pairValue, ScalarRfSmt.within, WitnessSmt.Fixed.kind,
        Shape.metadata, PreexecSmt.Metadata.fixed, Shape.sites, Shape.event, Shape.scalarValues, Row.ofIndex,
        Row.form, Rows, Shape.storePayload, v, Shape.canonicalValues, ← show old = s.global.sourceDecl.shape.literal from rfl,
        h', loN, hiN, ranges, ConcreteRC11.Form.kind]
    · have h' : (old == s.body.compare) = true := take ▸ h
      have idx : arm = 3 := by simp [arm,h]
      rw [idx]
      simp [Shape.fixed, ScalarRfSmt.decodedFixed, BaseWitness.ValueFacts.check, BaseWitness.ValueFacts.unspecified,
        ScalarRfSmt.eligible, ScalarRfSmt.pairValue, ScalarRfSmt.within, WitnessSmt.Fixed.kind,
        Shape.metadata, PreexecSmt.Metadata.fixed, Shape.sites, Shape.event, Shape.scalarValues, Row.ofIndex,
        Row.form, Rows, Shape.storePayload, v, Shape.canonicalValues, ← show old = s.global.sourceDecl.shape.literal from rfl,
        h', loY, hiY, ranges, ConcreteRC11.Form.kind]
  change (x.witness w).check x.active x.initial = true
  apply (BaseWitness.check_iff _ _ _).mpr
  constructor
  · intro i h
    rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (Bool.noConfusion h.1)
    · exact False.elim (Bool.noConfusion h.1)
    · exact ⟨rfl,rfl,guardValue,a1⟩
    · exact False.elim (Bool.noConfusion h.1)
    · exact False.elim (Bool.noConfusion h.1)
    · have wa : (x.kind arm).isWrite = true := by cases h' : s.body.taken v <;> simp [arm,h'] <;> rfl
      exact ⟨wa,rfl,resultValue,armActive⟩
  constructor
  · intro i j h eq
    apply h.2.2.2.2.1
    apply Fin.ext
    change (i.val : Int) = (j.val : Int) at eq
    exact Int.ofNat.inj eq
  · intro i
    rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (show (0 : Int) < 1 by decide)
    · exact (show (0 : Int) < 2 by decide)
    · exact (show (0 : Int) < 3 by decide)
    · exact (show (0 : Int) < 4 by decide)
    · exact (show (0 : Int) < 5 by decide)

/-- Every admitted six-row shape accepts its canonical choices. Only the two
normalized CAT cases are closed computations; the source value/base checks
are proved parametrically from admission. -/
theorem Shape.canonicalBoundedProof (s : Shape) (t : ThreadId) : s.Bounded t s.canonicalValues s.canonicalWitness := by
  refine ⟨canonical_base s t, [true,true,true,true,true], ?_, rfl⟩
  rw [Shape.canonicalWitness, canonical_envProof]
  exact canonical_cat _

end Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch
