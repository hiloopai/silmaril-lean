module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Projection
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Scalar

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

private theorem andEval (c : Extension) (a b : T) :
    eval c (.conj a b) = (eval c a && eval c b) := rfl
private theorem orEval (c : Extension) (a b : T) :
    eval c (.disj a b) = (eval c a || eval c b) := rfl
private theorem guardEval (c : Extension) (s : Bodies) (i j : Rank) (t : T) :
    eval c (guardT s i j t) = (eval c (live s i) && eval c (live s j) && eval c t) := by
  simp only [guardT,andEval,Bool.and_assoc,Bool.and_comm]
private theorem ltEval (c : Extension) (x y : Term .int) :
    eval c (.lt x y) = decide (eval c x < eval c y) := rfl
private theorem boolean (c : Extension) (a b : T) (h : eval c (.eq a b) = true) :
    eval c a = eval c b := (Complete.equality .bool _ _).mp h

private theorem foldEval (c : Extension) (xs : List T) (p : T) :
    eval c (xs.foldl Term.disj p) = (eval c p || xs.any (eval c)) := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,orEval,List.any_cons,Bool.or_assoc]

private theorem anyEval (c : Extension) (xs : List T) :
    eval c (anyT xs) = xs.any (eval c) := by
  cases xs with
  | nil => rfl
  | cons x xs => exact foldEval c xs x

private theorem equalEvent (i j : Rank) : (symbol i == symbol j) = (i == j) := by
  revert i j
  decide +kernel

private theorem different (c : Extension) (i j : Rank) :
    eval c (.neg (.eq (e i) (e j))) = decide (i ≠ j) := by
  change (!(symbol i == symbol j)) = _
  rw [equalEvent]
  simp [Bool.beq_eq_decide_eq]

variable {s : Bodies} {c : Extension} {fs : Table} {u : View}
  (h : Evidence s fs c) (r : ∀ i, RowFacts s c u i) (d : ∀ i j, EdgeFacts s c u i j)

include r in
private theorem selected (i k : Rank) :
    eval c (.eq (.call₁ s.inv (e i)) (e k)) = (u.choices.rf i == k) := by
  change (eval c (.call₁ s.inv (e i)) == symbol k) = _
  rw [(r i).inv,equalEvent]

include r in
private theorem raw (i j : Rank) :
    eval c (rfT s i j) = (u.fixed.witness u.choices).rf i j := by
  rw [rfT,andEval,(r j).load,selected r]
  rfl

include h r d

theorem cells (i j : Rank) : InstalledOrder.Cells u.fixed u.choices u.layers i j := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eq := boolean _ _ _ (truth h (by simp [families]) (sb_at s i j))
    rw [(d i j).sb,guardEval,(r i).active,(r j).active,orEval,(d i j).po] at eq
    rw [(r i).initial,(r j).initial]
    exact eq
  · have eq := boolean _ _ _ (truth h (by simp [families]) (hb_at s i j))
    rw [(d i j).hb,guardEval,(r i).active,(r j).active,foldEval] at eq
    simp only [pathT,stepT,List.any_map,Function.comp_def,andEval,orEval,
      fun a b => (d a b).sb,fun a b => (d a b).sw,fun a b => (d a b).hb,
      fun a => (r a).active] at eq
    exact eq
  · have eq := boolean _ _ _ (truth h (by simp [families]) (mo_at s i j))
    rw [(d i j).mo] at eq
    change _ = (_ && (decide (u.choices.clock i < u.choices.clock j) &&
      (u.fixed.kind i).isWrite && (u.fixed.kind j).isWrite && u.fixed.sameLoc i j))
    rw [eq,(r i).writes,(r j).writes]
    split
    · rw [guardEval,(r i).active,(r j).active,andEval,andEval,andEval,
        ltEval,(r i).clk,(r j).clk,(r i).store,(r j).store,(r i).writes,(r j).writes,(d i j).loc]
    · rename_i no
      cases wi : writer i <;> cases wj : writer j <;> simp [wi,wj,eval,Term.eval,Term.run] at no ⊢
  · have eq := boolean _ _ _ (truth h (by simp [families]) (fr_at s i j))
    rw [(d i j).fr] at eq
    rw [eq]
    split
    · rw [guardEval,(r i).active,(r j).active,andEval,anyEval,different]
      simp only [List.any_map,Function.comp_def,andEval,(r i).load,selected r,
        fun k => (d k j).mo,fun a => (r a).active]
      simp only [via,BaseWitness.Witness.rf,Fixed.witness,Bool.and_assoc,
        Bool.and_left_comm,Bool.and_comm]
    · rename_i no
      simp [via,BaseWitness.Witness.rf,Fixed.witness,(r i).reads,no]
      rw [show ((Cat.vertices 7).any fun _ => false) = false by rfl,Bool.and_false]
      rfl
  · have eq := boolean _ _ _ (truth h (by simp [families]) (eco_at s i j))
    rw [(d i j).eco,guardEval,(r i).active,(r j).active,List.foldl_append,foldEval,foldEval] at eq
    simp only [List.any_map,Function.comp_def,andEval,orEval,raw r,
      fun a => (r a).active,fun a b => (d a b).mo,fun a b => (d a b).fr] at eq
    exact eq

theorem diagonal (i : Rank) (a : u.fixed.active i = true) :
    via u.fixed u.layers.hb u.layers.eco i i = false := by
  have eq := truth h (by simp [families]) (diag_at s i)
  change (!(eval c (live s i) && eval c (anyT _))) = true at eq
  rw [(r i).active,a,Bool.true_and,Bool.not_eq_true',anyEval] at eq
  simp only [pathT,List.any_map,Function.comp_def,andEval,fun k => (r k).active,
    fun k => (d i k).hb,fun k => (d k i).eco] at eq
  exact eq

omit d in
theorem sign (i : Rank) :
    if u.fixed.initial i then u.choices.clock i = 0 else 0 < u.choices.clock i := by
  have eq := truth h (by simp [families]) (sign_at s i)
  rw [(r i).initial,← (r i).clk]
  unfold signT at eq
  split
  · rename_i yes
    rw [ite_eq_left yes] at eq
    exact (Complete.equality .int _ _).mp eq
  · rename_i no
    rw [ite_eq_right no] at eq
    exact of_decide_eq_true eq

theorem distinct (i j : Rank) (wi : (u.fixed.kind i).isWrite = true)
    (wj : (u.fixed.kind j).isWrite = true) (ai : u.fixed.active i = true)
    (aj : u.fixed.active j = true) (ne : i ≠ j) (loc : u.fixed.sameLoc i j = true) :
    u.choices.clock i ≠ u.choices.clock j := by
  rw [(r i).writes] at wi
  rw [(r j).writes] at wj
  have eq := truth h (by simp [families]) (tie_at s i j wi wj)
  change (!(eval c (live s i) && eval c (live s j) && eval c (.neg (.eq (e i) (e j))) &&
    eval c (rel s.loc i j)) || !(eval c (tick s i) == eval c (tick s j))) = true at eq
  simpa [(r i).active,(r j).active,ai,aj,different,ne,(d i j).loc,loc,
    (r i).clk,(r j).clk] using eq

/-- A resolved inverse application denotes the same Event as the
literal at its projected rank, also when nested inside another call.
The payload condition is still present at the point of inversion. -/
theorem read (i : Rank) (ai : u.fixed.active i = true) (rd : (u.fixed.kind i).isRead = true) :
    (u.fixed.kind (u.choices.rf i)).isWrite = true ∧
    u.fixed.sameLoc i (u.choices.rf i) = true ∧ u.fixed.active (u.choices.rf i) = true ∧
    eval c (payloadT s i) = true := by
  rw [(r i).reads] at rd
  obtain ⟨root,mem,ok⟩ := rf_at s i rd
  have eq := rfTruth h mem ok
  let w := Term.call₁ s.inv (e i)
  let k := u.choices.rf i
  change (!eval c (live s i) || (eval c (roleT s .store w) &&
    eval c (.call₂ s.loc (e i) w) && eval c (payloadT s i) && eval c (.call₁ s.active w))) = true at eq
  have hit : eval c w = eval c (e k) := (r i).inv
  have store : eval c (roleT s .store w) = eval c (roleT s .store (e k)) :=
    congrArg (fun a => (s.kind.eval c a .e0 == Action.store) || (s.kind.eval c a .e0 == Action.rmw)) hit
  have loc : eval c (.call₂ s.loc (e i) w) = eval c (rel s.loc i k) :=
    congrArg (s.loc.eval c (symbol i)) hit
  have active : eval c (.call₁ s.active w) = eval c (live s k) :=
    congrArg (fun a => s.active.eval c a .e0) hit
  rw [(r i).active,ai,store,loc,active,(r k).store,(d i k).loc,(r k).active] at eq
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true] at eq
  exact ⟨eq.1.1.1,eq.1.1.2,eq.2,eq.1.2⟩

/-- The writer's field is selected by the actual inverse Event. Only
the read and write roles justify the respective payload lookups. -/
theorem agreement (i : Rank) (ai : u.fixed.active i = true) (rd : (u.fixed.kind i).isRead = true) :
    ScalarAgreement (eval c (.call₀ s.lower)) (eval c (.call₀ s.upper))
      (u.row i).payload (u.row (u.choices.rf i)).payload := by
  obtain ⟨wr,_,_,holds⟩ := read h r d i ai rd
  let k := u.choices.rf i
  have rr := (r i).payload
  have ww := (r k).payload
  rw [(r i).reads] at rd
  rw [(r k).writes] at wr
  have no : reader k = false := by
    rw [partition,Bool.not_eq_true'] at wr
    exact wr
  rw [ite_eq_left rd] at rr
  rw [ite_eq_right (by simp [no])] at ww
  have hit : eval c (.call₁ s.inv (e i)) = eval c (e k) := (r i).inv
  have nested : eval c (.call₁ s.wval (.call₁ s.inv (e i))) = eval c (.call₁ s.wval (e k)) :=
    congrArg (fun a => s.wval.eval c a .e0) hit
  unfold payloadT at holds
  exact (condition_iff _ _ _ rr (nested.trans ww)).mp holds

omit r d in
theorem laws (p : project fs c = some u) : Equations u.fixed u.choices u.layers := by
  have a := rows h p
  have b := edges h.admitted p
  refine ⟨fun i => ⟨?_,sign h a i,diagonal h a b i⟩,
    fun i j => ⟨cells h a b i j,distinct h a b i j⟩⟩
  intro ai rd
  obtain ⟨w,l,t,_⟩ := read h a b i ai rd
  exact ⟨w,l,t⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
