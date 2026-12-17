module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Defs

/-! Check the instantiated code, even if the proof uses ghost variables
which are themselves protected. In particular, an existential or loop
variant need not satisfy any freshness assumption. -/

@[expose] public section

namespace SSA.BasePreservation.ProtectedNames.Proofs
open Ref Nom SSA.Std BaseStructure.Standard Footprints
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {i : sig.CTy} {l : sig.LTy}
  {A : sig.Ty} {D : Finset N} {nb : Bool}

def Safe (D : Finset N) {X : Type} [Nominal N X] (x : X) := Disjoint (supp x) D

theorem cons {γ : (model N).env Γ} {a : (model N).ty A} (h : Safe D γ) (ha : Safe D a) :
    Safe D ((γ, a) : (model N).env (A :: Γ)) := by
  rw [Safe, supp_cons, Finset.disjoint_union_left]
  exact ⟨h, ha⟩

/-- A functional observation or determinate exhale can only extract names
from its parameters and the heap it examines. -/
private theorem witness {P : Assn (model N) (A :: Γ)} {γ : (model N).env Γ} {a : (model N).ty A} {w : Heap N}
    (hu : ∀ b, w ∈ P.sat (γ, b) → b = a) (he : Safe D γ) (hw : Safe D w) (hp : w ∈ P.sat (γ, a)) :
    Safe D a := by
  refine (Finset.disjoint_union_left.mpr ⟨he, hw⟩).mono_left (supp_subset ?_)
  intro π hs
  have eg : π • γ = γ := smul_eq_of_fixes_supp (fun x h => hs x (Finset.mem_union_left _ h))
  have ew : π • w = w := smul_eq_of_fixes_supp (fun x h => hs x (Finset.mem_union_right _ h))
  apply hu
  have e := P.smul_mem π (γ, a) w hp
  change π • w ∈ P.sat (π • γ, π • a) at e
  rwa [eg, ew] at e

/-- A heap condition that can be distributed over separated parts.
A safe address can be read without revealing a protected name. -/
structure Guard (N : Type) [DecidableEq N] [Infinite N] where
  heap : Finset N → Heap N → Prop
  /-- Whether to skip parallel code in a total-only replay. -/
  par : Prop
  of_safe : ∀ {D w}, Safe D w → heap D w
  join : ∀ {u v w} D, SepAlg.Join u v w → (heap D w ↔ heap D u ∧ heap D v)
  smul : ∀ {D w} (π : FinPerm N), heap D w → heap (D.map π.toEmbedding) (π • w)
  read : ∀ {D k v}, Safe D k → heap D (Heap.single k v) → Safe D v

def Guard.full : Guard N where
  heap D w := Safe D w
  par := True
  of_safe := id
  join _ h := by rw [Safe, Heap.w1 _ _ _ h, Finset.disjoint_union_left]; rfl
  smul π h := by rw [Safe, ← map_supp]; exact (Finset.disjoint_map _).mpr h
  read _ h := by
    rw [Safe, Heap.supp_single] at h
    exact h.mono_left (Finset.subset_insert ..)

variable {G : Guard N}

def Extracts (G : Guard N) (P : Assn (model N) (A :: Γ)) (D : Finset N) (γ : (model N).env Γ) :=
  (P.fam γ).Functional → ∀ a w, G.heap D w → w ∈ P.sat (γ, a) → Safe D a

private theorem extracts_full {P : Assn (model N) (A :: Γ)} {γ : (model N).env Γ}
    (e : Safe D γ) : Extracts .full P D γ := by
  intro hf a w hw hp
  have j := SepAlg.join_comm (SepAlg.join_emp w)
  exact witness (fun _ k => hf j j k hp) e hw hp

def SafeAt (G : Guard N) (nb : Bool) (D : Finset N) : {Γ : Ctx sig} → {l : sig.LTy} → {k : sig.CTy} →
    RTm (model N) Γ l k → (model N).env Γ → Prop
  | _, _, _, .stoup, _ | _, _, _, .top, _ | _, _, _, .abort _, _ => True
  | _, _, _, .par .., _ => G.par
  | _, _, _, .fst t, γ | _, _, _, .snd t, γ => SafeAt G nb D t γ
  | _, _, _, .slet t u, γ | _, _, _, .fix t u, γ | _, _, _, .pair t u, γ =>
      SafeAt G nb D t γ ∧ SafeAt G nb D u γ
  | _, _, _, .app t v, γ => SafeAt G nb D t γ ∧ Safe D ((model N).val v γ)
  | _, _, _, .lam r, γ | _, _, _, .new r, γ => ∀ a, Safe D a → SafeAt G nb D r (γ, a)
  | _, _, _, .op _ v r, γ | _, _, _, .let_ v r, γ =>
      Safe D ((model N).val v γ) ∧ ∀ a, Safe D a → SafeAt G nb D r (γ, a)
  | _, _, _, .letpair v r, γ => Safe D ((model N).val v γ) ∧
      ∀ a b, Safe D a → Safe D b → SafeAt G nb D r ((γ, a), b)
  | _, _, _, .case v r s, γ => Safe D ((model N).val v γ) ∧
      (∀ a, Safe D a → SafeAt G nb D r (γ, a)) ∧ ∀ b, Safe D b → SafeAt G nb D s (γ, b)
  | _, _, _, .exhale _ P r, γ => Extracts G P D γ ∧ ∀ a, Safe D a → SafeAt G nb D r (γ, a)
  | _, _, _, .observe _ P r, γ => Extracts G P D γ ∧
      (¬ Jump r → ∀ a w v, Safe D a → w ∈ P.sat (γ, a) → G.heap D w →
        v ∈ P.sat (γ, a) → G.heap D v) ∧ ∀ a, Safe D a → SafeAt G nb D r (γ, a)
  | _, _, _, .inhale _ P r, γ => nb = false ∧
      (∀ a w, w ∈ P.sat (γ, a) → G.heap D w) ∧ ∀ a, (P.sat (γ, a)).Nonempty → SafeAt G nb D r (γ, a)

theorem relayed (u : RTm (model N) Γ l i) (h : Check nb u) : Relayed nb u := by
  induction u with
  | inhale _ _ _ a => exact ⟨h.1, h.2.1, a h.2.2⟩
  | _ => simp_all [Check, Relayed]

theorem check_safe (u : RTm (model N) Γ l i) (h : Relayed nb u) (γ : (model N).env Γ) (e : Safe D γ) :
    SafeAt .full nb D u γ := by
  induction u with
  | stoup | top | abort | par => exact trivial
  | fst _ a | snd _ a => exact a h γ e
  | slet _ _ a b | fix _ _ a b | pair _ _ a b => exact ⟨a h.1 γ e, b h.2 γ e⟩
  | app _ v a => exact ⟨a h γ e, e.mono_left (supp_val v γ)⟩
  | lam _ a | new _ a => exact fun _ k => a h _ (cons e k)
  | op _ v _ a | let_ v _ a => exact ⟨e.mono_left (supp_val v γ), fun _ k => a h _ (cons e k)⟩
  | @letpair Γ _ A _ v _ a => exact ⟨e.mono_left (supp_val v γ), fun _ _ j k => a h _ (cons (Γ := A :: Γ) (cons e j) k)⟩
  | case v _ _ a b =>
    exact ⟨e.mono_left (supp_val v γ), fun _ k => a h.1 _ (cons e k), fun _ k => b h.2 _ (cons e k)⟩
  | exhale _ _ _ a => exact ⟨extracts_full e, fun _ k => a h _ (cons e k)⟩
  | observe _ _ _ a =>
    exact ⟨extracts_full e, fun no _ _ _ k _ _ p => (cons e k).mono_left ((h.1.resolve_right no) _ _ p),
      fun _ k => a h.2 _ (cons e k)⟩
  | inhale _ _ _ a =>
    exact ⟨h.1, fun _ _ p => e.mono_left (h.2.1 _ _ _ p).2,
      fun _ ⟨_, p⟩ => a h.2.2 _ (cons e (e.mono_left (h.2.1 _ _ _ p).1))⟩

private theorem jump_subst (u : RTm (model N) Γ l .reg) (σ : Subst Γ Δ) :
    Jump (u.subst σ) ↔ Jump u := by
  constructor
  · intro h
    cases u with
    | app t v =>
      cases t with
      | stoup => exact .direct v
      | _ => simp only [RTm.subst] at h; cases h
    | _ => simp only [RTm.subst] at h; cases h
  · intro h
    cases h
    exact .direct _

theorem safe_subst (u : RTm (model N) Γ l i) (σ : Subst Γ Δ) (δ : (model N).env Δ) :
    SafeAt G nb D (u.subst σ) δ ↔ SafeAt G nb D u ((model N).substEnv σ δ) := by
  induction u generalizing Δ <;>
    simp only [SafeAt, Extracts, Fam.Functional, Assn.fam, jump_subst, RTm.subst, *, Model.val_subst,
      Assn.substS, Assn.map, Model.substEnv_lift (model N)]

theorem heap_check (u : RTm (model N) Γ l i) (h : HeapCode u) : Check true u := by
  induction u <;> simp_all [Check, HeapCode]

theorem bounded_check (u : RTm (model N) Γ l i) (h : Bounded u) : Check false u := by
  induction u <;> simp_all [Check, Bounded]

end SSA.BasePreservation.ProtectedNames.Proofs
