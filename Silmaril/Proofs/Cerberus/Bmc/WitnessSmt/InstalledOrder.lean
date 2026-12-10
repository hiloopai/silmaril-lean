module

public import Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.Forward.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms

public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder.Proofs

open Cat
variable {n tid : Nat} {x : Fixed n} {z : Choices n} {d : Layers n}
  (p : Profile x tid) (h : Equations x z d) {i j : Fin n}

include p in
private theorem initial (a : Fin n) : x.initial a = decide (a.val = 0) := by
  unfold Fixed.initial
  rw [(p.2.1 a).1]
  split <;> simp_all only [decide_true, decide_false] <;> rfl

private theorem pivot {f g : Matrix n} {a b k : Fin n} (ak : x.active k = true)
    (l : f a k = true) (r : g k b = true) : via x f g a b = true :=
  List.any_eq_true.mpr ⟨k,mem_vertices k,by simp [ak,l,r]⟩

include p h in
private theorem hb (ai : x.active i = true) (aj : x.active j = true) (lt : i < j) :
    d.hb i j = true := by
  obtain ⟨sb,recEq,_⟩ := (h.2 i j).1
  have nj : j.val ≠ 0 := by omega
  have seq : d.sb i j = true := by
    rw [sb,(p.2.2 i j ai aj).2.2,initial p,initial p]
    by_cases hi : i.val = 0 <;> simp [ai,aj,lt,hi,nj]
  rw [recEq]
  simp [step,ai,aj,seq]

include p h in
private theorem forwardEdge (ai : x.active i = true) (aj : x.active j = true) (ne : i ≠ j)
    (edge : (x.witness z).rf i j = true ∨ d.mo i j = true ∨ d.fr i j = true) : i < j := by
  have eco : d.eco i j = true := by
    rw [(h.2 i j).1.2.2.2.2]
    rcases edge with e | e | e <;> simp [ai,aj,e]
  apply Decidable.byContradiction
  intro bad
  have rev : j < i := by omega
  have cycle := pivot ai (hb p h aj ai rev) eco
  exact Bool.false_ne_true ((h.1 j).2.2 aj |>.symm.trans cycle)

include h in
private theorem mo (ai : x.active i = true) (aj : x.active j = true)
    (co : (x.witness z).co i j = true) : d.mo i j = true := by
  rw [(h.2 i j).1.2.2.1]
  simp [ai,aj,co]

include p h in
theorem forward : RC11.ForwardInputs (x.env z) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b aa ab edge
    change x.structural .po a b = true at edge
    rw [(p.2.2 a b aa ab).2.2] at edge
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp edge).2
  · intro a b _ _ ia ib
    change x.initial a = true at ia
    change x.initial b = false at ib
    rw [initial p] at ia ib
    simp at ia ib
    omega
  · intro a b aa ab rf
    refine forwardEdge p h aa ab ?_ (.inl rf)
    obtain ⟨rd,sel⟩ := (BaseWitness.rf_iff (x.witness z) a b).mp rf
    have wr := ((h.1 b).1 ab rd).1
    change z.rf b = a at sel
    rw [sel] at wr
    intro same
    rw [same] at wr
    change (x.kind b).isRead = true at rd
    unfold Fixed.kind at rd wr
    rcases (p.2.1 b).2.1 with e|e <;> simp [e,ConcreteRC11.Form.kind,
      BaseWitness.Kind.isRead,BaseWitness.Kind.isWrite] at rd wr
  · intro a b aa ab co
    refine forwardEdge p h aa ab ?_ (.inr (.inl (mo h aa ab co)))
    have lt : z.clock a < z.clock b := ((BaseWitness.co_iff (x.witness z) a b).mp co).1
    intro eq
    rw [eq] at lt
    omega
  · intro a b s aa ab act rf co ne
    refine forwardEdge p h aa ab ne (.inr (.inr ?_))
    have path : via x (fun i j => (x.witness z).rf j i) d.mo a b = true :=
      pivot (k := s) act rf (mo h act ab co)
    rw [(h.2 a b).1.2.2.2.1]
    exact Bool.and_eq_true_iff.mpr ⟨by simp [show x.active a = true from aa,
      show x.active b = true from ab,ne],path⟩
  · exact fun {a b} aa ab => (p.2.2 a b aa ab).2.1
  · intro a _
    change ((x.event a).form.order == .release) = false ∧ ((x.event a).form.order == .acqRel) = false
    rcases (p.2.1 a).2.1 with e|e <;> rw [e] <;> exact ⟨rfl,rfl⟩
  · intro a _
    change ((x.event a).form.order == .seqCst) = false
    rcases (p.2.1 a).2.1 with e|e <;> rw [e] <;> rfl

include p h in
theorem latest (ar : x.active i = true) (rd : (x.kind i).isRead = true) :
    RC11.LatestWrite (x.env z) i (z.rf i) := by
  obtain ⟨wr,_,aw⟩ := (h.1 i).1 ar rd
  have rf := (BaseWitness.rf_iff (x.witness z) (z.rf i) i).mpr ⟨rd,rfl⟩
  have f := forward p h
  refine ⟨aw,wr,f.rf aw ar rf,?_⟩
  intro j aj wj earlier later
  have loc := (p.2.2 _ _ aw aj).1
  have distinct := (h.2 _ j).2 wr wj aw aj (by omega) loc
  have clock : z.clock (z.rf i) < z.clock j := by
    apply Decidable.byContradiction
    intro bad
    have rev := (BaseWitness.co_iff (x.witness z) j (z.rf i)).mpr
      ⟨show z.clock j < z.clock (z.rf i) by omega,wj,wr,(p.2.2 _ _ aj aw).1⟩
    have := f.co aj aw rev
    omega
  have co := (BaseWitness.co_iff (x.witness z) (z.rf i) j).mpr ⟨clock,wr,wj,loc⟩
  have := f.fr ar aj aw rf co (by omega)
  omega

include p h in
theorem ordinary (ar : x.active i = true) (rd : (x.kind i).isRead = true) :
    0 < (z.rf i).val := by
  have last := latest p h ar rd
  have cut : 2 ≤ i.val := by
    apply Decidable.byContradiction
    intro bad
    have wr := ((p.2.1 i).2.2 (by omega)).2
    unfold Fixed.kind at rd wr
    rcases (p.2.1 i).2.1 with e|e <;> simp [e,ConcreteRC11.Form.kind,
      BaseWitness.Kind.isRead,BaseWitness.Kind.isWrite] at rd wr
  let init : Fin n := ⟨1,by omega⟩
  have facts := (p.2.1 init).2.2 (show 1 < 2 by decide)
  apply Decidable.byContradiction
  intro bad
  exact last.noIntervening facts.1 facts.2 (show (z.rf i).val < 1 by omega) (show 1 < i.val by omega)

include p h in
theorem passes (values : ∀ r, x.active r = true → (x.kind r).isRead = true → x.value.Allows r (z.rf r)) :
    Passes x z := by
  refine ⟨(BaseWitness.check_iff _ _ _).mpr ⟨?_,?_,fun a => (h.1 a).2.1⟩,
    _,RC11.acceptsForward (forward p h),rfl⟩
  · rintro r ⟨rd,ar⟩
    obtain ⟨wr,loc,aw⟩ := (h.1 r).1 ar rd
    exact ⟨wr,loc,values r ar rd,aw⟩
  · rintro a b ⟨wa,wb,aa,ab,ne,loc⟩
    exact (h.2 a b).2 wa wb aa ab ne loc

end Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder.Proofs
