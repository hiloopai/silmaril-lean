module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Transition
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Macro
public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
open Vex

theorem identity (f : Transition X Y) : seq Sum.inl f = f ∧ seq f Sum.inl = f := by
  refine ⟨rfl, funext fun x => ?_⟩
  unfold seq
  cases f x <;> rfl

theorem assoc (f g h : Transition X Y) : seq (seq f g) h = seq f (seq g h) := by
  funext x
  unfold seq
  cases f x <;> rfl

theorem compose (h : Commutes A T f g) (k : Commutes A T u v) :
    Commutes A T (seq f u) (seq g v) := by
  intro x w hw
  have rel := h x w hw
  unfold seq
  generalize f x = a at rel ⊢
  generalize g w = b at rel ⊢
  cases a <;> cases b <;> first | exact k _ _ rel | exact rel | contradiction

theorem walkAdd (f : Transition X Y) (m n : Nat) :
    walk f (m+n) = seq (walk f m) (walk f n) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, walk, ih, walk, assoc]

private theorem persists (h : walk f n x = .inr y) (le : n ≤ m) :
    walk f m x = .inr y := by
  rw [← Nat.add_sub_of_le le, walkAdd, seq, h]

theorem reverseChunks (h : Chunks A T a b f g) :
    Chunks (fun w x => A x w) (fun z y => T y z) b a g f := by
  intro w x hx
  obtain ⟨i,j,hi,ha,hj,hb,r⟩ := h x w hx
  refine ⟨j,i,hj,hb,hi,ha,?_⟩
  generalize walk f i x = p at r ⊢
  generalize walk g j w = q at r ⊢
  cases p <;> cases q <;> exact r

theorem terminal (h : Chunks A T a b f g) (hx : A x w) (hy : walk f n x = .inr y) :
    ∃ z, walk g (b*n) w = .inr z ∧ T y z := by
  induction n using Nat.strongRecOn generalizing x w with
  | ind n ih =>
    have pos : 0 < n := by cases n <;> first | contradiction | omega
    obtain ⟨i,j,hi,_,hj,hb,r⟩ := h x w hx
    have full := persists hy (show n ≤ i+(n-i) by omega)
    rw [walkAdd, seq] at full
    cases hf : walk f i x <;> cases hg : walk g j w <;>
      simp only [hf,hg,Related] at r full
    all_goals try contradiction
    · obtain ⟨z,hz,ht⟩ := ih (n-i) (by omega) r full
      have bound := Nat.mul_le_mul_left b (show (n-i)+1 ≤ n by omega)
      rw [Nat.mul_succ] at bound
      refine ⟨z, persists (n := j+b*(n-i)) ?_ (by omega), ht⟩
      rw [walkAdd, seq, hg]; exact hz
    · cases full
      have bound := Nat.mul_le_mul_left b pos
      exact ⟨_, persists hg (by omega), r⟩

theorem outcomes (h : Chunks A T a b f g) (hx : A x w)
    (agree : ∀ y z, T y z → left y = right z) :
    Outcomes f left x o ↔ Outcomes g right w o := by
  constructor
  · rintro ⟨n,y,hy,rfl⟩
    obtain ⟨z,hz,ht⟩ := terminal h hx hy
    exact ⟨_,z,hz,(agree y z ht).symm⟩
  · rintro ⟨n,z,hz,rfl⟩
    obtain ⟨y,hy,ht⟩ := terminal (reverseChunks h) hx hz
    exact ⟨_,y,hy,agree y z ht⟩

theorem vExecute (bs : List Raw.Block) (l : Codec.Layout) (n p : Nat) (g : Guest) (s : Codec.State) :
    execute .withMemory bs l n p g s =
      finish (.error .exhausted) (walk (vMove bs l) n (p,g,s)) := by
  induction n generalizing p g s with
  | zero => rfl
  | succ n ih =>
    rw [vRun, walk, seq, vMove]
    rcases vstep bs l p g s with e | (⟨q,t,u⟩ | ⟨t,u⟩) <;> first | rfl | exact ih q t u

theorem cExecute (is : List Codec.Instr) (l : Codec.Layout) (n p : Nat) (r : Codec.Regs) (s : Codec.State) :
    Codec.execute is l n p r s =
      finish (.error .exhausted) (walk (cMove is l) n (p,r,s)) := by
  induction n generalizing p r s with
  | zero => rfl
  | succ n ih =>
    rw [cRun, walk, seq, cMove]
    rcases cstep is l p r s with e | (⟨q,t,u⟩ | ⟨t,u⟩) <;> first | rfl | exact ih q t u

theorem pathWalk (h : Path is l k p r s out) :
    walk (cMove is l) k (p,r,s) = cOut out := by
  induction h with
  | one => rw [walk, walk, (identity _).2]; rfl
  | more he _ ih => rw [walk, seq, cMove, he]; exact ih

theorem chunksOfMacro (h : Macro B R k bs is l) : Blocks B R 1 k bs is l := by
  rintro ⟨p,g,s⟩ ⟨q,r,t⟩ ⟨hb,hp,hr,hs⟩
  change p = q at hp
  change s = t at hs
  subst q; subst t
  obtain ⟨j,out,hj,hk,path,bound,rel⟩ := h p g r s hb hr
  refine ⟨1,j,by decide,by decide,hj,hk,?_⟩
  rw [pathWalk path, walk, walk, (identity _).2, vMove]
  generalize vstep bs l p g s = v at bound rel ⊢
  rcases v with e | (⟨_,_,_⟩ | ⟨_,_⟩) <;>
    rcases out with d | (⟨_,_,_⟩ | ⟨_,_⟩) <;>
    first | exact rel | exact ⟨bound,rel⟩ | exact False.elim rel

set_option maxRecDepth 8192 in
theorem splitVex (l : Codec.Layout) :
    Blocks (· = 0) (fun g r => regs g = r) 2 1
      [(Node.mk 0 1 (.jump 1)).vex,(Node.mk 1 1 .ret).vex] [(Node.mk 0 1 .ret).codec] l := by
  rintro ⟨p,g,s⟩ ⟨q,r,t⟩ ⟨hb,hp,hr,hs⟩
  change p = 0 at hb
  change p = q at hp
  change s = t at hs
  subst q; subst p; subst t
  exact ⟨2,1,by decide,by decide,by decide,by decide,hr,rfl⟩

private theorem finished (f : Transition X Y) (obs : Y → O) (x : X) (o : O) (timeout : Y) :
    (∃ n, obs (finish timeout (walk f n x)) = o) ↔ obs timeout = o ∨ Outcomes f obs x o := by
  constructor
  · rintro ⟨n,h⟩
    cases he : walk f n x <;> rw [he] at h
    · exact .inl h
    · exact .inr ⟨n,_,he,h⟩
  · rintro (h | ⟨n,y,hy,h⟩)
    · exact ⟨0,h⟩
    · exact ⟨n,by rw [hy]; exact h⟩

theorem executionSets (h : Blocks B R a b bs is l) (hp : B p) (hr : R g r)
    (left : Exit Fault Guest → O) (right : Exit Codec.Fault Codec.Regs → O)
    (agree : ∀ y z, Result R y z → left y = right z) (s : Codec.State) (o : O) :
    (∃ n, left (execute .withMemory bs l n p g s) = o) ↔
    (∃ m, right (Codec.execute is l m p r s) = o) := by
  have hx : At B R (p,g,s) (p,r,s) := ⟨hp,rfl,hr,rfl⟩
  simp only [vExecute, cExecute, finished, outcomes h hx agree,
    agree (.error .exhausted) (.error .exhausted) rfl]

theorem projectedSets (h : Blocks B (fun g r => f g = r) a b bs is l) (hp : B p)
    (g : Guest) (s : Codec.State) (o : Exit Codec.Fault Codec.Regs) :
    (∃ n, observe f (execute .withMemory bs l n p g s) = o) ↔
    (∃ m, Codec.execute is l m p (f g) s = o) := by
  apply executionSets h hp rfl (observe f) id
  rintro (e | ⟨v,u⟩) (d | ⟨t,w⟩) rel <;> simp_all [Result, observe]

set_option maxRecDepth 8192 in
theorem setReturn (l : Codec.Layout) :
    Blocks (· = 0) (fun g r => regs g = r) 2 3
      [(Node.mk 0 1 (.set 7)).vex,(Node.mk 1 1 .ret).vex]
      [(Node.mk 0 1 (.set 7)).codec,⟨1,1,[]⟩,(Node.mk 2 1 .ret).codec] l := by
  rintro ⟨p,g,s⟩ ⟨q,r,t⟩ ⟨hb,hp,hr,hs⟩
  change p = 0 at hb
  change p = q at hp
  change s = t at hs
  change regs g = r at hr
  subst q; subst p; subst t; subst r
  exact ⟨2,3,by decide,by decide,by decide,by decide,rfl,rfl⟩
theorem successfulV (h : Blocks B R a b bs is l) (hp : B p) (hr : R g r)
    (hv : execute .withMemory bs l n p g s = .ok (v,u)) :
    ∃ t, Codec.execute is l (b*n) p r s = .ok (t,u) ∧ R v t := by
  have hx : At B R (p,g,s) (p,r,s) := ⟨hp,rfl,hr,rfl⟩
  rw [vExecute] at hv
  cases he : walk (vMove bs l) n (p,g,s) <;> rw [he] at hv
  · contradiction
  · simp only [finish] at hv
    rw [hv] at he
    obtain ⟨z,hz,rel⟩ := terminal h hx he
    rcases z with e | ⟨t,w⟩
    · contradiction
    · exact ⟨t, by rw [cExecute,hz,← rel.2]; rfl, rel.1⟩

theorem successfulC (h : Blocks B R a b bs is l) (hp : B p) (hr : R g r)
    (hc : Codec.execute is l n p r s = .ok (t,u)) :
    ∃ v, execute .withMemory bs l (a*n) p g s = .ok (v,u) ∧ R v t := by
  have hx : At B R (p,g,s) (p,r,s) := ⟨hp,rfl,hr,rfl⟩
  rw [cExecute] at hc
  cases he : walk (cMove is l) n (p,r,s) <;> rw [he] at hc
  · contradiction
  · simp only [finish] at hc
    rw [hc] at he
    obtain ⟨z,hz,rel⟩ := terminal (reverseChunks h) hx he
    rcases z with e | ⟨v,w⟩
    · contradiction
    · exact ⟨v, by rw [vExecute,hz,rel.2]; rfl, rel.1⟩

theorem lockstep (h : Chunks A T 1 1 f g) : Commutes A T f g := by
  intro x w hx
  obtain ⟨i,j,hi,ha,hj,hb,rel⟩ := h x w hx
  have : i = 1 := by omega
  have : j = 1 := by omega
  subst i; subst j
  simpa only [walk, (identity _).2] using rel
end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
