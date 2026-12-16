module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Prefix

/-! Ghost steps beside arbitrary frames. -/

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
variable {H : Assn (model 𝔸) (A :: Γ)} {v : Tm sig .pure Γ A}

theorem inhale (h : Here γ z (F.sat γ) s) (k : a → H.Avail) :
    Prefix ((liftA T H).star F.wk) γ z a False s (run false (takeIn (H.fam γ))) := by
  apply nonread
  · rintro _ y ⟨E, w⟩ ⟨_, i, B, j, u, m, n, e⟩
    have d : s.1.Knows (H.fam γ) := fun _ l => h.1 (H.supp_fam γ l)
    obtain ⟨r, t⟩ := known_take i j d e
    exact ((h.up (t := (E, s.2)) ⟨i.1, rfl⟩).push r).add n m ((known_join n).mpr ⟨t, h.heap.up i⟩)
  · intro p
    obtain ⟨E, i⟩ := s.1.next
    obtain ⟨B, y, u, j, m⟩ := supply (P := H.fam γ) i h.heap (k p γ s.2)
    exact .inr ⟨false, (y, E, u), rfl, i, B, j, m⟩

theorem exhale (h : Here γ z (((liftA T (H.subst v)).star F).sat γ) s)
    (d : (H.fam γ).Determinate) :
    Prefix (F.wk.and (Assn.eqTop v)) γ z a False s (run false (giveOut (H.fam γ))) := by
  obtain ⟨u, m, w, j, k⟩ := h.split
  apply nonread
  · rintro _ y ⟨E, g⟩ ⟨_, i, B, _, _, u', n, l⟩
    obtain ⟨rfl, rfl⟩ := d (join_comm l) (join_comm j) n m
    exact (k.up ⟨i.1, rfl⟩).bindVal v
  · intro _
    obtain ⟨E, i⟩ := s.1.next
    exact .inr ⟨false, ((I).val v γ, E, w), rfl, i, ∅, World.empty, rfl, u, m, j⟩

theorem seen (h : Here γ z (((liftA T (H.subst v)).star F).sat γ) s)
    (d : (H.fam γ).Functional) : Same s (run false (see (H.fam γ))) (pureC ((I).val v γ)) := by
  obtain ⟨u, m, w, j, _⟩ := h.split
  apply sing
  intro B y g
  constructor
  · rintro ⟨p, r, _, _, u', n, l⟩
    exact ⟨p, d (join_comm l) (join_comm j) n m, r⟩
  · rintro ⟨p, rfl, r⟩
    exact ⟨p, r, w, rfl, u, m, j⟩

theorem observe (h : Here γ z (((liftA T (H.subst v)).star F).sat γ) s)
    (d : (H.fam γ).Functional) :
    Prefix (((liftA T (H.subst v)).star F).wk.and (Assn.eqTop v)) γ z a True s (run false (see (H.fam γ))) :=
  readable (seen h d) (h.bindVal v)

theorem isFresh {D : World 𝔸} {l : 𝔸} (k : D.Knows γ) (f : l ∉ D.names) :
    Disjoint (supp (𝔸 := 𝔸) l) (supp γ) := by
  rw [supp_name, Finset.disjoint_singleton_left]
  exact fun j => f (k j)

theorem new (h : Here γ z (P.sat γ) s) :
    Prefix (A := .base .loc) (P.wk.and Assn.fresh) γ z a False s (run false fresh) := by
  apply nonread _ (fun _ => fresh_has s)
  rintro _ y ⟨E, g⟩ ⟨_, i, _, b, rfl, rfl⟩
  obtain ⟨u, v⟩ := b (Finset.mem_singleton_self y)
  have p := (h.up (t := (E, s.2)) ⟨i.1, rfl⟩).push (A := .base .loc) ((knows_name y).mpr u)
  exact p.map (fun _ m => ⟨m, isFresh h.1 v⟩)

end SSA.HeapTest
