module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Defs

@[expose] public section

namespace Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured

open Silmaril.SSA.LambdaRTL Silmaril.SSA.LambdaRTL.Version
open Silmaril.SSA.LambdaRTL.Version.Equivalence
open Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

universe v w
variable {V L : Type w} {F : Type v} [DecidableEq V]

omit [DecidableEq V] in
private theorem skeleton_embed (r : Region V L F) : skeleton (.ofAcyclic r) = r := by
  induction r <;> simp [skeleton, Loop.Region.ofAcyclic, *]

omit [DecidableEq V] in
private theorem unpack_embed (ys : List V) (p : V × ℕ) (d : ℕ) (b : Region (V × ℕ) L F) :
    Structured.unpack ys p d (.ofAcyclic b) = .ofAcyclic (Version.unpack ys p d b) := by
  induction ys generalizing p d <;> simp [Structured.unpack, Version.unpack, Loop.Region.ofAcyclic, *]

theorem version_embed [DecidableEq L] (r : Region V L F) env live cur d :
    Structured.version env live cur d (Loop.Region.ofAcyclic r) =
      .ofAcyclic (Version.version env live cur d r) := by
  induction r generalizing env live cur d <;>
    simp only [Loop.Region.ofAcyclic, Structured.version, Version.version, handler, skeleton_embed,
      unpack_embed, *]

section Renaming

variable {G : Type v} (h : F → G)

omit [DecidableEq V] in
private theorem skeleton_map (r : Loop.Region V L F) :
    skeleton (r.mapOp h) = (skeleton r).mapOp h := by
  induction r <;> simp only [skeleton, Loop.Region.mapOp, Region.mapOp, *]

omit [DecidableEq V] in
private theorem unpack_map (ys : List V) (p : V × ℕ) (d : ℕ) (b : Loop.Region (V × ℕ) L F) :
    (Structured.unpack ys p d b).mapOp h = Structured.unpack ys p d (b.mapOp h) := by
  induction ys generalizing p d <;> simp only [Structured.unpack, Loop.Region.mapOp, Op.mapOp, *]

theorem version_map [DecidableEq L] (r : Loop.Region V L F) env live cur d :
    Structured.version env live cur d (r.mapOp h) = (Structured.version env live cur d r).mapOp h := by
  have op (c : V → ℕ) (o : Op V F) : rnOp c (o.mapOp h) = (rnOp c o).mapOp h := by cases o <;> rfl
  have layout (t : Loop.Region V L F) (x : V) (xs : List V) :
      liveIns (skeleton (t.mapOp h)) x xs = liveIns (skeleton t) x xs := by
    simp only [skeleton_map, liveIns, Version.fvList_mapOp]
  induction r generalizing env live cur d with
  | br ℓ a =>
    simp only [Loop.Region.mapOp, Structured.version, Loop.Region.mapOp_ofAcyclic, ← Version.version_mapOp]
    rfl
  | let1 _ _ _ ih | let2 _ _ _ _ ih => simp only [Loop.Region.mapOp, Structured.version, op, ih]
  | case _ _ _ _ _ ir is => simp only [Loop.Region.mapOp, Structured.version, op, ir, is]
  | join _ _ _ _ ir it | loop _ _ _ _ ir it =>
    simp only [Loop.Region.mapOp, Structured.version, handler, Op.mapOp, layout, ir, it, unpack_map]

end Renaming

def covers (env : L → Option (List V)) (live : List V) : Prop :=
  ∀ ℓ ys, env ℓ = some ys → ∀ y ∈ ys, y ∈ live

theorem covers.push [DecidableEq L] {env : L → Option (List V)} {live : List V}
    (h : covers env live) (ℓ : L) (ys : List V) : covers (setl env ℓ ys) (ys ++ live).dedup := by
  intro l zs e z hz
  unfold setl at e
  split at e
  · cases e; simp [hz]
  · simp [h _ _ e z hz]

def needs (r : Loop.Region V L F) (live : List V) (y : V) : Prop :=
  y ∈ (skeleton r).fvList ∨ y ∈ live

theorem needs_body (r t : Loop.Region V L F) (ℓ : L) (x : V) (live : List V) (y : V) :
    needs r (liveIns (skeleton t) x live ++ live).dedup y → needs (.join r ℓ x t) live y := by
  simp [needs, liveIns, skeleton, Region.fvList]
  tauto

theorem needs_handler (t : Loop.Region V L F) (x : V) (live : List V) (y : V)
    (h : needs t (liveIns (skeleton t) x live ++ live).dedup y ∨ needs t live y) :
    y = x ∨ y ∈ liveIns (skeleton t) x live := by
  simp [needs, liveIns] at *
  tauto

def depth (d : ℕ) (Γ : Finset (V × ℕ)) : Prop := ∀ p ∈ Γ, p.2 ≤ d

omit [DecidableEq V] in
private theorem depth.fresh {d k : ℕ} {Γ : Finset (V × ℕ)} (h : depth d Γ) (x : V) (lt : d < k) :
    (x, k) ∉ Γ := fun mem => Nat.not_le.mpr lt (h _ mem)

private theorem depth.add {d : ℕ} {Γ : Finset (V × ℕ)} (h : depth d Γ) (x : V) :
    depth (d + 1) (insert (x, d + 1) Γ) := by
  intro p mem
  rcases Finset.mem_insert.mp mem with rfl | old
  · exact le_rfl
  · exact Nat.le_succ_of_le (h p old)

private theorem put (cur : V → ℕ) (Γ : Finset (V × ℕ)) (x z : V) (k : ℕ)
    (h : z ≠ x → (z, cur z) ∈ Γ) :
    (z, setv cur x k z) ∈ insert (x, k) Γ := by
  by_cases e : z = x <;> simp [setv, e, h]

private theorem unpack_scope (ys : List V) (cur : V → ℕ) (d : ℕ) (p : V × ℕ)
    (Γ : Finset (V × ℕ)) (b : Loop.Region (V × ℕ) L F) (hd : depth d Γ) (hp : p ∈ Γ)
    (hb : ∀ Δ, depth (d + 2 * ys.length) Δ →
      (∀ z, z ∈ ys ∨ (z, cur z) ∈ Γ → (z, unpackCur ys cur d z) ∈ Δ) → b.IsSSA Δ) :
    (Structured.unpack ys p d b).IsSSA Γ := by
  induction ys generalizing cur d p Γ with
  | nil => exact hb Γ hd (by simp [unpackCur])
  | cons y ys ih =>
    refine ⟨by simpa [Op.fv, Val.fv] using hp, hd.fresh _ (by omega), hd.fresh _ (by omega),
      by simp, ih (setv cur y (d + 1)) _ _ _ ((hd.add y).add y) (by simp) ?_⟩
    intro Δ hd' h
    refine hb Δ (by convert hd' using 1; simp; omega) fun z hz => h z ?_
    by_cases e : z ∈ ys
    · exact Or.inl e
    · right
      exact Finset.mem_insert_of_mem (put _ _ _ _ _ fun ne => by simpa [ne, e] using hz)

private theorem handler_scope (x : V) (ys : List V) (cur : V → ℕ) (d : ℕ)
    (Γ : Finset (V × ℕ)) (b : Loop.Region (V × ℕ) L F) (hd : depth d Γ)
    (hb : ∀ Δ, depth (d + 3 + 2 * ys.length) Δ →
      (∀ z, z = x ∨ z ∈ ys → (z, unpackCur ys (setv cur x (d + 2)) (d + 3) z) ∈ Δ) → b.IsSSA Δ) :
    (handler x ys d b).IsSSA (insert (x, d + 1) Γ) := by
  refine ⟨by simp [Op.fv, Val.fv], (hd.add x).fresh _ (by omega), (hd.add x).fresh _ (by omega),
    by simp, unpack_scope _ (setv cur x (d + 2)) _ _ _ _ (((hd.add x).add x).add x) (by simp) ?_⟩
  intro Δ hd' h
  apply hb Δ hd'
  rintro z (rfl | hz)
  · exact h _ (by simp [setv])
  · exact h z (Or.inl hz)

theorem version_isSSA [DecidableEq L] (r : Loop.Region V L F) env live cur d Γ
    (hl : covers env live) (hd : depth d Γ) (hc : ∀ z, needs r live z → (z, cur z) ∈ Γ) :
    (Structured.version env live cur d r).IsSSA Γ := by
  induction r generalizing env live cur d Γ with
  | br ℓ a =>
    exact (Loop.Region.isSSA_ofAcyclic _ _).2 (Version.version_isSSA _ _ _ _ _ _ hl hd hc)
  | let1 x o r ih =>
    have head := Version.version_isSSA (skeleton (.let1 x o r)) _ _ _ _ _ hl hd hc
    refine ⟨head.1, head.2.1, ih _ _ _ _ _ hl (hd.add x) ?_⟩
    exact fun z h => put _ _ _ _ _ fun ne => hc z (by simp [needs, skeleton, Region.fvList, ne] at h ⊢; tauto)
  | let2 x y o r ih =>
    have head := Version.version_isSSA (skeleton (.let2 x y o r)) _ _ _ _ _ hl hd hc
    refine ⟨head.1, head.2.1, head.2.2.1, head.2.2.2.1, ih _ _ _ _ _ hl ((hd.add x).add y) ?_⟩
    exact fun z h => put _ _ _ _ _ fun ny => put _ _ _ _ _ fun nx =>
        hc z (by simp [needs, skeleton, Region.fvList, nx, ny] at h ⊢; tauto)
  | case o x r y s ir is =>
    have head := Version.version_isSSA (skeleton (.case o x r y s)) _ _ _ _ _ hl hd hc
    refine ⟨head.1, head.2.1, head.2.2.1, ir _ _ _ _ _ hl (hd.add x) ?_, is _ _ _ _ _ hl (hd.add y) ?_⟩
    all_goals
      exact fun z h => put _ _ _ _ _ fun ne =>
        hc z (by simp [needs, skeleton, Region.fvList, ne] at h ⊢; tauto)
  | join r ℓ x t ir it =>
    refine ⟨ir _ _ _ _ _ (hl.push ℓ _) hd (fun z h => hc z (needs_body r t ℓ x live z h)),
      hd.fresh _ (by omega), handler_scope x _ cur _ _ _ hd ?_⟩
    exact fun Δ hd' h => it _ _ _ _ Δ hl hd' fun z hz => h z (needs_handler t x live z (Or.inr hz))
  | loop r ℓ x t ir it =>
    refine ⟨ir _ _ _ _ _ (hl.push ℓ _) hd (fun z h => hc z (needs_body r t ℓ x live z h)),
      hd.fresh _ (by omega), handler_scope x _ cur _ _ _ hd ?_⟩
    exact fun Δ hd' h => it _ _ _ _ Δ (hl.push ℓ _) hd' fun z hz => h z (needs_handler t x live z (Or.inl hz))

end Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured
