module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.OperandTerms
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.ProfileCertificate
import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}
variable {v : OperandBodies}

private theorem payloadEq {i : Rank} {x : Term .lint} (row : RowFacts s c u i)
    (h : eval c (payloadAt s i x) = true) : (u.row i).payload = eval c x := by
  have eq := (Complete.equality .payload _ _).mp h
  change (eval c (.call₁ (if reader i then s.rval else s.wval) (e i))).meaning =
    (Payload.base (.integer (eval c x))).meaning at eq
  rw [row.payload] at eq
  simpa only [Payload.meaning,Sum.inl.injEq,Base.integer.injEq] using eq

theorem payloadEquations (a : OperandAdmits s d v fs) (sat : Satisfied fs c operandRows)
    (rows : ∀ i, RowFacts s c u i) : PayloadEquations s d v c u := by
  obtain ⟨f,l,z,i,w,y,n⟩ := payloadTerms s d v
  exact ⟨payloadEq (x := .call₀ v.first) (rows 3) (operandTruth a sat f),
    payloadEq (x := .call₀ v.last) (rows 6) (operandTruth a sat l),
    payloadEq (rows 0) (operandTruth a sat z),payloadEq (rows 1) (operandTruth a sat i),
    payloadEq (rows 2) (operandTruth a sat w),payloadEq (rows 4) (operandTruth a sat y),
    payloadEq (rows 5) (operandTruth a sat n)⟩

private theorem fetchEq {off : T} {arg : Term .lint} {k : Conversion} {z : Int}
    (ok : eval c (fetched off arg k) = true) (on : eval c off = false)
    (spec : eval c arg = .specified z) : eval c k.n = z := by
  unfold eval Term.eval at *
  simpa [fetched,got,Term.run,on,spec,Unary.act,Loaded.spec,Loaded.payload,Ty.equal] using ok

/-- In range, neither signedness nor either adjustment candidate matters. -/
theorem inRange {arg : Term .lint} {k : Conversion} {z : Int} (bit : T)
    (spec : eval c arg = .specified z) (num : eval c k.n = z)
    (lo : eval c s.lower ≤ z) (hi : z ≤ eval c s.upper) :
    eval c (k.term s bit arg) = .specified z := by
  unfold eval Term.eval at *
  simp [Conversion.term,Conversion.narrow,Term.run,spec,Unary.act,Loaded.spec,num,lo,hi]

theorem literals (a : OperandAdmits s d v fs) (sat : Satisfied fs c operandRows)
    (h : Sites s d fs c) (bs : Satisfied fs c signedLimits) (eq : PayloadEquations s d v c u) :
    (u.row 1).payload = .specified 17 ∧
    (eval c d.branch = true → (u.row 4).payload = .specified 23) ∧
    (eval c d.branch = false → (u.row 5).payload = .specified 31) := by
  obtain ⟨no,yes,start,init⟩ := fetchTerms s d v
  obtain ⟨lo,hi⟩ := limitsAt a.profile.order bs
  change eval c s.lower = -2147483648 at lo
  change eval c s.upper = 2147483647 at hi
  refine ⟨eq.init.trans ?_,fun on => eq.yes.trans ?_,fun on => eq.no.trans ?_⟩
  · have arg : eval c v.init = .specified 17 :=
      (Complete.equality .lint _ _).mp (operandTruth a sat init)
    have num : eval c v.start.n = 17 := by
      have ok := operandTruth a sat start
      unfold eval Term.eval at *
      simpa [got,Term.run,arg,Unary.act,Loaded.spec,Loaded.payload,Ty.equal] using ok
    exact inRange v.unsigned arg num (by rw [lo]; decide) (by rw [hi]; decide)
  · have arg : eval c d.arg4 = .specified 23 :=
      (Complete.equality .lint _ _).mp (enabledYes h on).2
    have num := fetchEq (operandTruth a sat yes) (by change (!eval c d.branch) = false; rw [on]; rfl) arg
    exact inRange v.unsigned arg num (by rw [lo]; decide) (by rw [hi]; decide)
  · have arg : eval c d.arg5 = .specified 31 :=
      (Complete.equality .lint _ _).mp (enabledNo h on).2
    have num := fetchEq (operandTruth a sat no) on arg
    exact inRange v.unsigned arg num (by rw [lo]; decide) (by rw [hi]; decide)

/-- Rank adjacency for the guard, and adjacency after ignoring the
disabled arm for the reload. Neither candidate inspects any payload. -/
theorem candidates {b : Bool} (act : ∀ i, u.fixed.active i = mask b (symbol i))
    (rows : ∀ i, RowFacts s c u i) :
    Cat.RC11.LatestWrite (u.fixed.env u.choices) 3 2 ∧
    Cat.RC11.LatestWrite (u.fixed.env u.choices) 6 (if b then 4 else 5) := by
  constructor
  · refine ⟨act 2,(rows 2).writes,by decide,?_⟩
    intro j _ _ left right
    omega
  · have gap : ∀ (f : Bool) (j : Rank), mask f (symbol j) = true →
        (if f then 4 else 5) < j → j < 6 → False := by decide +kernel
    refine ⟨?_,?_,?_,fun {j} on _ => gap b j ((act j).symm.trans on)⟩
    · cases b
      · exact act 5
      · exact act 4
    · cases b
      · exact (rows 5).writes
      · exact (rows 4).writes
    · cases b <;> decide

theorem derive (a : OperandAdmits s d v fs) (link : attachedProfile rs = true)
    (ps : Satisfied fs c (selectProfile rs)) (sat : Satisfied fs c operandRows)
    (p : project fs c = some u) :
    PayloadEquations s d v c u ∧ ReaderValues u (eval c d.branch) := by
  obtain ⟨vl,sl⟩ := Bool.and_eq_true_iff.mp link
  obtain ⟨ss,vs⟩ := supports ps
  rw [(of_decide_eq_true sl).2] at ss
  have h : Sites s d fs c := ⟨a.profile,ss⟩
  have rows := siteRows h p
  have act := fun i => (geometry h p i).1
  have eq := payloadEquations a sat rows
  have bs : Satisfied fs c (selectLimits rs) := fun r hr => vs r (List.mem_append_left _ hr)
  obtain ⟨ol,bl⟩ := Bool.and_eq_true_iff.mp vl
  rw [of_decide_eq_true bl] at bs
  obtain ⟨init,yes,no⟩ := literals a sat h bs eq
  have latest := (transport a.profile link ps p).2.2.1
  obtain ⟨g,r⟩ := candidates act rows
  have guardSrc := (latest 3 (act 3) (rows 3).reads).unique g
  have lastSrc := (latest 6 (act 6) (rows 6).reads).unique r
  have agree := interpreted a.profile.order ol (toOrder vs) p
  refine ⟨eq,act,init,yes,no,guardSrc,lastSrc,?_,?_⟩
  · have v3 := agree 3 (act 3) (rows 3).reads
    rw [guardSrc,eq.store] at v3
    exact v3
  · have v6 := agree 6 (act 6) (rows 6).reads
    rw [lastSrc] at v6
    unfold eval
    cases on : d.branch.eval c e0 e0
    · rw [on,ite_eq_right (by decide),no on] at v6
      exact v6
    · rw [on,ite_eq_left rfl,yes on] at v6
      exact v6

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
