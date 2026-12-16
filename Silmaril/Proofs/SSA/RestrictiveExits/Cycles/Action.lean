module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Ghost

/-! The standard specifications, including the fresh allocation postcondition. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
variable {γ : (model 𝔸).env Γ} {z : Box 𝔸} {s : State 𝔸} {A : sig.Ty}
  {P Q F : CAssn (thr 𝔸) Γ} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}
local notation "Sg" => specs 𝔸

theorem action {o : SEOp} (v : Tm sig .pure Γ (sig.esrc o)) (e : Tm sig .pure Γ ((Sg).sp o).G)
    (h : Here γ z (((liftA T (((Sg).sp o).preAt v e)).star F).sat γ) s) :
    Prefix ((liftA T (((Sg).sp o).postAt v e)).star F.wk) γ z a (actFx o).ro s
      (run (tick o) (act o ((I).val v γ))) := by
  obtain ⟨u, m, w, j, k⟩ := h.split
  have hv := knows_val v h.1
  obtain ⟨E, i⟩ := s.1.next
  cases o with
  | read =>
    have r := (of_join_single (join_comm (show Join (Heap.single _ _) w s.2 from m ▸ j))).1
    apply readable (y := (I).val e γ)
    · apply sing
      intro B x g
      change (B = ∅ ∧ s.2.val _ = some x ∧ _) ↔ _
      rw [r]; exact and_congr_right fun _ => and_congr ⟨fun p => (Option.some.inj p).symm, fun p => congrArg some p.symm⟩ Iff.rfl
    · exact (k.push (knows_val e h.1)).add j ⟨rfl, m⟩ h.heap
  | write =>
    obtain ⟨r, mu⟩ := m
    let l := ((I).val v γ).1
    let y := ((I).val v γ).2
    have c := of_join_single (join_comm (show Join (Heap.single l r) w s.2 from mu ▸ j))
    have d := Heap.mem_dom_of_eq_some c.1
    apply nonread
    · rintro _ _ ⟨D, g⟩ ⟨_, b, _, _, _, _, rfl⟩
      have p : Join (Heap.single l y) w (s.2.set l y) := by
        rw [c.2.2.1, set_set]; exact join_comm (Heap.join_single c.2.1 y)
      have t := known_set h.heap (known_dom h.heap d) ((knows_pair ..).mp hv).2
      exact (((k.up (t := (D, w)) ⟨b.1, rfl⟩).push (A := .unit) (knows_unit ())).add p rfl (t.up b))
    · exact fun _ => .inr ⟨false, ((), E, s.2.set l y), rfl, i, ∅, World.empty, rfl, d, rfl⟩
  | free =>
    obtain ⟨r, mu⟩ := m
    have c := of_join_single (join_comm (mu ▸ j))
    apply nonread
    · rintro _ _ ⟨D, g⟩ ⟨_, b, _, _, _, _, rfl⟩
      have t := (k.up (t := (D, w)) ⟨b.1, rfl⟩).push (A := .unit) (knows_unit ())
      rw [← c.2.2.2]
      exact t.add (join_comm (join_emp w)) rfl t.heap
    · exact fun _ => .inr ⟨false, ((), E, _), rfl, i, ∅, World.empty, rfl, Heap.mem_dom_of_eq_some c.1, rfl⟩
  | alloc =>
    have eq := join_func (m ▸ j) (join_comm (join_emp w))
    subst w
    apply nonread
    · rintro _ y ⟨D, g⟩ ⟨_, b, _, f, rfl, r⟩
      change g = s.2.set y ((I).val v γ) at r
      subst g
      obtain ⟨t, n⟩ := f (Finset.mem_singleton_self y)
      have p := (k.up (t := (D, s.2)) ⟨b.1, rfl⟩).push (A := .base .loc) ((knows_name y).mpr t)
      exact p.add (join_comm (Heap.join_single (fun q => n (known_dom h.heap q)) _))
        rfl (known_set (h.heap.up b) t (hv.up b))
    · obtain ⟨y, t⟩ := i.2.nonempty
      exact fun _ => .inr ⟨false, (y, E, s.2.set y ((I).val v γ)), rfl, i, {y}, by simpa [World.Binds], rfl, rfl⟩
  | ch =>
    apply nonread
    · rintro _ _ ⟨D, g⟩ ⟨_, b, _, _, _, rfl, rfl⟩
      have t := (k.up (t := (D, w)) ⟨b.1, rfl⟩).push (A := .sum .unit .unit)
        ((knows_inl ()).mpr (knows_unit ()))
      exact t.add j m (h.heap.up b)
    · exact fun _ => .inr ⟨true, (Sum.inl (), E, s.2), rfl, i, ∅, World.empty, rfl, rfl, rfl⟩

theorem actionFresh {o : SEOp} (v : Tm sig .pure Γ (sig.esrc o)) (e : Tm sig .pure Γ ((Sg).sp o).G)
    (f : (Sg).fresh o) (h : Here γ z (((liftA T (((Sg).sp o).preAt v e)).star F).sat γ) s) :
    Prefix (((liftA T (((Sg).sp o).postAt v e)).star F.wk).and Assn.fresh) γ z a (actFx o).ro s
      (run (tick o) (act o ((I).val v γ))) := by
  change o = .alloc at f
  subst o
  have p := action (a := a) v e h
  apply nonread _ p.has
  intro c y t q
  have k := p.safe c y t q
  obtain ⟨_, _, _, j, rfl, _⟩ := q
  exact Here.map k (fun _ m => ⟨m, isFresh h.1 (j (Finset.mem_singleton_self y)).2⟩)

end SSA.HeapTest
