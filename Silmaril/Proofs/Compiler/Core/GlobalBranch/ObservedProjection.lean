module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Projection.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection.Proofs

open Preexec Producer

private theorem lookup (s : Layout) (ws : Bindings) (i : Nat)
    (valid : ∀ w ∈ ws, w.2.role = ⟨w.1,s.thread w.1⟩) (present : i ∈ ws.map Prod.fst) :
    (ws.lookup i).map Row.role = some ⟨i,s.thread i⟩ := by
  induction ws with
  | nil => simp at present
  | cons w ws ih =>
    obtain ⟨j,r⟩ := w
    by_cases h : i = j
    · subst j
      rw [List.lookup_cons_self,Option.map_some]
      exact congrArg some (valid (i,r) (by simp))
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr h]
      exact ih (fun w hw => valid w (List.mem_cons_of_mem _ hw)) (by simpa [h] using present)

variable (s : Layout) (x : Cut)

theorem roles (h : Assembly s x) (i : Nat) (hi : i ∈ s.ids) :
    x.final i = some ⟨i,s.thread i⟩ ∧ (x.snapshot.lookup i).map Row.role = x.final i := by
  refine ⟨lookup s x.updates.reverse i ?_ ?_, by rw [h.last i hi]; rfl⟩
  · exact fun w hw => (h.writes w (List.mem_reverse.mp hw)).2
  · simpa using h.total i hi

private theorem keep (h : Assembly s x) :
    ((cartesian [s.create,s.init] s.reader.supplied).filter fun e => s.thread e.1 == 0) =
      cartesian [s.init] s.reader.supplied := by
  have diff : s.init ≠ s.create := fun e => (List.nodup_cons.mp h.distinct).1 (by simp [e])
  simp [cartesian,List.filter_map,Function.comp_def,Layout.thread,diff]

theorem ordered (h : Assembly s x) : x.run = some s.prediction := by
  have distinct := (List.nodup_cons.mp h.distinct).1
  have diff : s.init ≠ s.create := fun e => distinct (by simp [e])
  have init : s.thread s.init = 0 := by simp [Layout.thread,diff]
  have create : s.thread s.create = -1 := by simp [Layout.thread]
  have reader : ∀ i ∈ s.reader.supplied, x.final i = some ⟨i,0⟩ := by
    intro i hi
    have ne : i ≠ s.create := fun e => distinct (by simp [← e,hi])
    simpa [Layout.thread,ne] using (roles s x h i (by simp [Layout.ids,hi])).1
  -- project_reader uses only ids and po. No local activity is inferred here.
  let r : Output := ⟨s.reader.supplied.map (·,true),s.reader.po⟩
  have ids : r.ids = s.reader.supplied := by simp [r,Output.ids,Function.comp_def]
  have ends : ∀ e ∈ s.ctrl, x.final e.1 = some ⟨e.1,0⟩ ∧ x.final e.2 = some ⟨e.2,0⟩ := by
    intro e he
    obtain ⟨hl,hr⟩ := h.ends e (h.control e he)
    exact ⟨reader _ hl,reader _ hr⟩
  obtain ⟨o,project,initial,ordinary,po⟩ := project_reader x.final (fun _ => none)
    [s.create,s.init] [(s.create,s.init)] r (-1) 0 s.thread ⟨[],[],s.ctrl⟩ (by decide)
    (by simp) (by rw [ids]; exact h.ends)
    (fun i hi => (roles s x h i (by simp [Layout.ids] at hi ⊢; tauto)).1)
    (by rw [ids]; exact reader) (by
      intro i j he
      obtain ⟨hl,hr⟩ := ends (i,j) (by simpa using he)
      simp only [hl,hr,Option.isSome_some, and_self])
  have run : x.run = some o := by
    unfold Cut.run
    rw [h.supply,h.raw,h.deps]
    simpa [readerInput,ids,init,create] using project
  have hp : o.po = cartesian [s.init] s.reader.supplied ++ s.reader.po := by
    rw [ids,keep s x h] at po
    simpa [init,create] using po
  have ctrl := ActionMap.resolve_roles x.final s.ctrl (fun _ => 0)
    (fun i j he => ends (i,j) he)
  have full : s.ctrl.filter o.po.contains = s.ctrl := by
    apply List.filter_eq_self.mpr
    intro e he
    simp [hp,h.control e he]
  obtain ⟨_,_,_,_,_,ha,hd,hc,_,_,_,hw,hs⟩ :=
    (ActionMap.project_eq_some_iff x.final (fun _ => none) (-1) _ _ _ o).mp run
  rw [h.deps] at ha hd hc
  change some [] = some _ at ha hd
  obtain rfl := Option.some.inj ha
  obtain rfl := Option.some.inj hd
  obtain rfl := Option.some.inj (ctrl.symm.trans hc)
  simp [ActionMap.related] at hw
  simp [ActionMap.ids,Function.comp_def,full] at hs
  simp [init,create,ids] at ordinary initial
  rw [run]
  cases o
  simp_all only [Layout.prediction]

open CoreAdapter Replay

private theorem inverse (es : List (Path × Nat)) (p : Path) (i : Nat)
    (unique : (es.map Prod.snd).Nodup) (entry : es.lookup p = some i) :
    (es.map fun (path,j) => (j,leaf path)).lookup i = some (leaf p) := by
  induction es with
  | nil => simp at entry
  | cons e es ih =>
    obtain ⟨q,j⟩ := e
    by_cases h : p = q
    · subst q
      simp at entry
      simp [entry]
    · simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr h] at entry
      simp only [List.map_cons,List.nodup_cons] at unique
      have ne : i ≠ j := by
        intro eq
        obtain ⟨l,r,he,_⟩ := List.lookup_eq_some_iff.mp entry
        exact unique.1 (by simp [he,eq])
      simpa only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih unique.2 entry

variable {p : TypedProfile.FileProjection} {fuel n : Nat} (q : Selected p fuel)
  (a : EndOf q n) (b : Bool) (es : List Skeleton.Emission) (ws : List WriteRow)

private theorem controls (src : layout q x es ws = some s) (h : Match q a b s.reader) :
    rename s.reader s.ctrl = some [(guardId q,noId q),(guardId q,yesId q)] := by
  have hu := h.unique
  rw [← h.rows] at hu
  unfold layout at src
  split at src
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at src
    obtain ⟨g,hg,y,hy,z,hz,rfl⟩ := src
    simp only at hu
    simp [-List.map_map,rename,Layout.ctrl,ReaderLog.links,List.mapM_cons,Option.bind_eq_bind,
      inverse _ _ _ hu hg,inverse _ _ _ hu hy,inverse _ _ _ hu hz,guardId,yesId,noId]
  · contradiction

theorem aligned (leaves : List Row) (c : Certificate q a b x es ws leaves) :
    ∃ o, x.run = some o ∧ Aligned q a b c.names o := by
  obtain ⟨hs,_,hn,_,_,out,hp,ho,hi,ha⟩ := association q a b _ c.replay
  refine ⟨_,ordered _ _ c.input,rfl,?_,hn,controls _ _ _ _ _ _ _ c.source c.replay,
    out,hp,?_,hi,ha⟩
  · simp [Layout.prediction,hs,Function.comp_def]
  · simpa [Layout.prediction,rename,ReaderLog.localPo] using ho

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection.Proofs
