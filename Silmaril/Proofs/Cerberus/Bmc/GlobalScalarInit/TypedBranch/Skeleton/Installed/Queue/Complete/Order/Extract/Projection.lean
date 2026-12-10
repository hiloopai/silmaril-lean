module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Resolve
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Leaves

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {fs : Table} {c : Extension} {u : View}

structure RowFacts (s : Bodies) (c : Extension) (u : View) (i : Rank) : Prop where
  active : eval c (live s i) = u.fixed.active i
  clk : eval c (tick s i) = u.choices.clock i
  inv : eval c (.call₁ s.inv (e i)) = symbol (u.choices.rf i)
  initial : u.fixed.initial i = init i
  reads : (u.fixed.kind i).isRead = reader i
  writes : (u.fixed.kind i).isWrite = writer i
  load : eval c (roleT s .load (e i)) = (u.fixed.kind i).isRead
  store : eval c (roleT s .store (e i)) = (u.fixed.kind i).isWrite
  thread : (u.fixed.event i).thread = (if i.val = 0 then .initial else .ordinary 0)
  form : (u.fixed.event i).form = (if reader i then .load .na else .store .na)
  payload : eval c (.call₁ (if reader i then s.rval else s.wval) (e i)) =
    Payload.base (.integer (u.row i).payload)

structure EdgeFacts (s : Bodies) (c : Extension) (u : View) (i j : Rank) : Prop where
  po : eval c (rel s.po i j) = u.fixed.structural .po i j
  loc : eval c (rel s.loc i j) = u.fixed.sameLoc i j
  sb : eval c (rel s.sb i j) = u.layers.sb i j
  sw : eval c (rel s.sw i j) = u.layers.sw i j
  hb : eval c (rel s.hb i j) = u.layers.hb i j
  mo : eval c (rel s.mo i j) = u.layers.mo i j
  fr : eval c (rel s.fr i j) = u.layers.fr i j
  eco : eval c (rel s.eco i j) = u.layers.eco i j

theorem projected (p : project fs c = some u) (i : Rank) :
    vertex fs c i = some (u.row i) ∧ ∀ j, edge fs c i j = some (u.edge i j) := by
  unfold project at p
  split at p
  · cases p
    exact ⟨(Option.some_get _).symm, fun _ => (Option.some_get _).symm⟩
  · contradiction

theorem edges (a : Admits s fs) (p : project fs c = some u) (i j : Rank) :
    EdgeFacts s c u i j := by
  have h := (projected p i).2 j
  obtain ⟨po,loc,sb,sw,hb,mo,fr,eco⟩ := edgeTerms s i j
  simp only [edge,lookup a c po,lookup a c loc,lookup a c sb,lookup a c sw,lookup a c hb,
    lookup a c mo,lookup a c fr,lookup a c eco,Bind.bind,Option.bind_eq_some_iff,Option.some.injEq,
    Option.bind_some,Pure.pure] at h
  obtain ⟨_,_,eq⟩ := h
  constructor <;> simp only [View.fixed,View.layers,← eq]

private theorem invSymbol (v : Event) : symbol (rank v) = v := by cases v <;> rfl

theorem partition (i : Rank) : writer i = !reader i := by
  revert i
  decide +kernel

theorem staticRows (a : Admits s fs) (ts : Satisfied fs c tids) (ks : Satisfied fs c roles)
    (p : project fs c = some u) (i : Rank) :
    RowFacts s c u i := by
  have tid := atTruth a ts (tids_at s i)
  have kind := atTruth a ks (roles_at s i)
  have t : eval c (.call₁ s.tid (e i)) = (if init i then (-1 : Int) else 0) := by
    split <;> rename_i h' <;> simp [tidT,h',eval,Term.eval,Term.run,Ty.equal] at tid ⊢ <;> exact tid
  have k : eval c (.call₁ s.kind (e i)) = (if reader i then Action.load else .store) := by
    exact (Complete.equality .kind _ _).mp kind
  obtain ⟨act,ty,inv,clk,id,rv,wv⟩ := rowTerms s i
  have v := (projected p i).1
  simp only [vertex,lookup a c act,lookup a c ty,lookup a c inv,lookup a c clk,lookup a c id,
    t,k,Bind.bind,Option.bind_eq_some_iff,Option.bind_some,Pure.pure] at v
  obtain ⟨_,_,_,_,_,_,_,_,v⟩ := v
  have load : eval c (roleT s .load (e i)) = reader i := by
    change ((eval c (.call₁ s.kind (e i)) == Action.load) ||
      (eval c (.call₁ s.kind (e i)) == Action.rmw)) = _
    rw [k]
    cases reader i <;> rfl
  have store : eval c (roleT s .store (e i)) = writer i := by
    change ((eval c (.call₁ s.kind (e i)) == Action.store) ||
      (eval c (.call₁ s.kind (e i)) == Action.rmw)) = _
    rw [k,partition]
    cases reader i <;> rfl
  cases r : reader i <;> rw [r] at v <;>
    obtain ⟨_,hit,eq⟩ := Option.bind_eq_some_iff.mp v <;>
    split at eq <;> try contradiction
  all_goals
    have row := (Option.some.inj eq).symm
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    case refine_11 =>
      simp only [r, Bool.false_eq_true, ite_true, ite_false, row]
      first | rw [lookup a c rv] at hit | rw [lookup a c wv] at hit
      exact Option.some.inj hit
    all_goals simp only [View.fixed,View.choices,Fixed.initial,Fixed.kind,row,load,store,partition,r]
    all_goals first
      | rfl
      | exact (invSymbol _).symm
      | (cases init i <;> rfl)
      | by_cases hz : i.val = 0 <;> simp [init,hz]

theorem rows (h : Evidence s fs c) (p : project fs c = some u) (i : Rank) :
    RowFacts s c u i :=
  staticRows h.admitted
    (fun r hr => h.sat r (List.mem_flatten.mpr ⟨tids,by simp [families],hr⟩))
    (fun r hr => h.sat r (List.mem_flatten.mpr ⟨roles,by simp [families],hr⟩)) p i

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
