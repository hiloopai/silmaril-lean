module

public import Silmaril.Proofs.SSA.StandardReset.Projection

/-! For a fixed final bit, lifting and projection are inverse on observations. -/

@[expose] public noncomputable section
namespace SSA.StandardReset.Proofs
open Ref Nom SepAlg Machine
variable {X : Type} [Nominal ℕ X]

def Ends (c : I.T X) (i j : Bool) : Prop :=
  ∀ {w D x v}, aux.Exits c (.at w i) D x v → ∃ r, v = .at r j

theorem Ends.ret (x : X) (i) : Ends (.ret x) i i := by
  intro w D y v h
  generalize e : Tree.ret x = c at h
  cases h with
  | ret => exact ⟨_,rfl⟩
  | step s _ =>
    obtain ⟨_,_,_,_,he,_⟩ := s
    exact (Tree.ret_ne_node _ _ _ (e.trans he)).elim

theorem Ends.op {a : A} {f : I.sig.R a → I.T X} {i j}
    (h : ∀ x, Ends (f x) (next a i) j) : Ends ((Tree.op a).bind f) i j := by
  rw [←Tree.node_eq_bind]
  intro w D y v hh
  generalize eq : Tree.node a f = c at hh
  cases hh with
  | ret => exact (Tree.ret_ne_node _ _ _ eq.symm).elim
  | step s k =>
    obtain ⟨b,g,O,x,he,hO,hx,_,_,_,rfl⟩ := s
    obtain rfl := Tree.node_act_inj (eq.trans he)
    obtain rfl := Tree.node_inj (eq.trans he)
    obtain rfl := Option.some.inj hO
    obtain ⟨r,_,rfl,_⟩ := result_projects hx
    exact h x k

theorem Ends.two (a b : A) (f : I.sig.R a → I.sig.R b → X) (i) :
    Ends (Machine.two a b f) i (next b (next a i)) :=
  Ends.op fun _ => Ends.op fun _ => Ends.ret _ _

theorem next_true (a : A) : next a true = true := by unfold next; split <;> rfl

theorem next_comm (a b : A) (i) : next a (next b i) = next b (next a i) := by
  unfold next
  split <;> split <;> rfl

theorem project_exitsTo {c : I.T X} {w i j B x r}
    (h : aux.ExitsTo c (.at w i) (Res.mk B (x,World.at r j))) : I.M.ExitsTo c w (Res.mk B (x,r)) := by
  obtain ⟨D,y,v,hy,eq⟩ := h
  obtain ⟨u,k,rfl,he⟩ := exits_project hy
  exact ⟨D,y,u,he,(splitRes eq).2⟩

theorem Ends.lift {c : I.T X} {w i j B x r} (e : Ends c i j)
    (h : I.M.ExitsTo c w (Res.mk B (x,r))) : aux.ExitsTo c (.at w i) (Res.mk B (x,World.at r j)) := by
  obtain ⟨D,y,u,hy,eq⟩ := h
  obtain ⟨k,hk⟩ := exits_lift hy i
  obtain ⟨v,he⟩ := e hk
  obtain rfl := (World.at.inj he).2
  exact ⟨D,y,_,hk,liftRes eq _⟩

theorem Ends.transfer {c d : I.T X} {w i j} (hc : Ends c i j) (hd : Ends d i j)
    (he : ∀ o, I.M.ExitsTo c w o ↔ I.M.ExitsTo d w o) (o) :
    aux.ExitsTo c (.at w i) o ↔ aux.ExitsTo d (.at w i) o := by
  constructor
  · rintro ⟨D,x,v,hx,rfl⟩
    obtain ⟨r,rfl⟩ := hc hx
    exact hd.lift ((he _).mp (project_exitsTo ⟨_,_,_,hx,rfl⟩))
  · rintro ⟨D,x,v,hx,rfl⟩
    obtain ⟨r,rfl⟩ := hd hx
    exact hc.lift ((he _).mpr (project_exitsTo ⟨_,_,_,hx,rfl⟩))

theorem Ends.agree {c d : I.T X} {w i j} (hc : Ends c i j) (hd : Ends d i j)
    (nf : ¬ I.M.Faults c w) (h : I.M.out c w = I.M.out d w) :
    aux.out c (.at w i) = aux.out d (.at w i) := by
  obtain ⟨he,hv⟩ := (out_eq_iff'.mp h).2 nf
  refine out_eq_iff'.mpr ⟨iff_of_false (safe _ _) (safe _ _),fun _ => ⟨hc.transfer hd he,?_⟩⟩
  exact ⟨fun h => divergence_lifts (hv.mp (divergence_projects h)) i,
    fun h => divergence_lifts (hv.mpr (divergence_projects h)) i⟩

def free (a : A) := ¬ Mark a
def Plain (c : I.T X) := Acts free c

theorem free.same {a} (h : free a) (i) : next a i = i := ite_eq_right h

theorem invariant_bit {c : I.T X} {i} (h : Acts (fun a => next a i = i) c) : Ends c i i := by
  intro w D x v s
  generalize e : World.at w i = z at s
  induction s generalizing w with
  | ret => exact ⟨w,e.symm⟩
  | step t _ ih =>
    obtain ⟨a,f,O,y,rfl,ho,hx,_,_,_,rfl⟩ := t
    obtain ⟨hf,hf'⟩ := Acts.node h
    rw [←e] at ho
    obtain rfl := Option.some.inj ho
    obtain ⟨r,_,hr,_⟩ := result_projects hx
    rw [hf] at hr
    exact ih (hf' y) hr.symm

theorem Plain.ends {c : I.T X} (h : Plain c) (i) : Ends c i i :=
  invariant_bit (h.mono fun _ p => p.same i)

theorem sticky (c : I.T X) : Ends c true true :=
  invariant_bit ⟨fun _ => True,trivial,fun _ a _ _ _ => ⟨next_true a,fun _ => trivial⟩⟩

theorem Plain.keeps {c : I.T X} (h : Plain c) {w i D x v}
    (e : aux.Exits c (.at w i) D x v) : ∃ r, v = .at r i := h.ends i e

theorem lift_exitsTo {c : I.T X} {w i B x r} (p : Plain c)
    (h : I.M.ExitsTo c w (Res.mk B (x,r))) : aux.ExitsTo c (.at w i) (Res.mk B (x,World.at r i)) :=
  Ends.lift (p.ends i) h

theorem plain_agree {c d : I.T X} (hc : Plain c) (hd : Plain d) {w} (nf : ¬ I.M.Faults c w)
    (h : I.M.out c w = I.M.out d w) (i) : aux.out c (.at w i) = aux.out d (.at w i) :=
  Ends.agree (hc.ends i) (hd.ends i) nf h

end SSA.StandardReset.Proofs
