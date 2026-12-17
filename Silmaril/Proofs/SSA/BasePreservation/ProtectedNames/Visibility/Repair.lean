module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Visibility.Outputs

/-! Reserve a fresh key by the standard allocation contract. Consume
the precise old output and scratch cell together. The total refill
rule now has room to install an output of the restricted contract. -/

@[expose] public section
namespace SSA.BasePreservation.Visibility.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

local notation "E" => HeapTypicality.effects N

def PrecisePart (P : Assn (model N) Γ) :=
  ∀ γ w v f g t, w ∈ P.sat γ → v ∈ P.sat γ → Join f w t → Join g v t → w = v

def Fits (P : Assn (model N) Γ) (L : LTyR (model N) Γ (.arr A)) :=
  ∀ γ w (z : N), w ∈ P.sat γ → z ∉ supp γ → z ∉ w.dom →
    ∃ (b : (model N).ty A) (u : Heap N), u ∈ L.at γ b ∧ u.dom ⊆ insert z w.dom

variable {P : Assn (model N) Γ} {L : LTyR (model N) Γ (.arr A)}

theorem Fits.wk (h : Fits P L) (B : sig.Ty) : Fits (P.wk (A := B)) L.wk := by
  rintro ⟨γ, a⟩ w z hp hz hu
  rw [supp_cons] at hz
  obtain ⟨b, u, hb, k⟩ := h γ w z hp (fun e => hz (Finset.mem_union_left _ e)) hu
  exact ⟨b, u, by rw [LTyR.at_wk]; exact hb, k⟩

private noncomputable def reserved (P : Assn (model N) Γ) : Assn (model N) (Addr :: Γ) :=
  ((((specs N).sp SEOp.alloc).postAt (numT 0) .unit).star P.wk).and .fresh

private theorem determinate (p : PrecisePart P) :
    ∀ γ, ((reserved P).wk (A := .unit) |>.fam γ).Determinate := by
  rintro ⟨γ, z⟩ t f w g u _ _ i j ⟨⟨c, v, hc, hv, h⟩, _⟩ ⟨⟨d, r, hd, hr, k⟩, _⟩
  have e : c = d := hc.trans hd.symm
  obtain ⟨_, _, hi⟩ := join_assoc' i h
  obtain ⟨_, _, hj⟩ := join_assoc' j k
  have eq := p γ v r _ _ _ hv hr hi hj
  subst r
  rw [← e] at k
  exact ⟨rfl, join_cancel i (join_func k h ▸ j)⟩

private noncomputable def accept (L : LTyR (model N) Γ (.arr A)) : Assn (model N) (A :: .unit :: Addr :: Γ) :=
  match L with
  | .arr _ U _ => U.map (fun δ => (δ.1.1.1, δ.2)) (fun _ _ => rfl)

private theorem room (fit : Fits P L) : Assn.Room (reserved P).wk (accept L) := by
  rintro ⟨⟨γ, z⟩, _⟩ t ⟨⟨c, w, hc, hw, j⟩, hz⟩ f _ hf
  have cd : c.dom = {z} := by rw [show c = Heap.single z _ from hc, Heap.single_dom]
  have fresh : z ∉ supp γ := by
    change Disjoint (supp (𝔸 := N) z) (supp γ) at hz
    rwa [supp_name, Finset.disjoint_singleton_left] at hz
  have unused : z ∉ w.dom := Finset.disjoint_left.mp j.1 (cd.symm ▸ Finset.mem_singleton_self _)
  obtain ⟨b, u, hu, sub⟩ := fit γ w z hw fresh unused
  have part : u.dom ⊆ t.dom := by rw [Heap.join_dom j, cd, Finset.singleton_union]; exact sub
  exact ⟨b, u, by cases L; exact hu, f.union u, hf.1.mono_right part, rfl⟩

theorem repair (p : PrecisePart P) (fit : Fits P L) :
    ∃ r, Proven (.reg .tot L r P Fx.none) := by
  let H := (reserved P).wk (A := .unit)
  let Q := accept L
  let M := L.wk (A := Addr)
  let ret : RTm (model N) (A :: .unit :: Addr :: Γ) (.arr A) .reg := .app .stoup (.var .z)
  have jump : Proven (.reg .tot M.wk.wk ret ((Q.star Assn.emp.wk.wk).and (Assn.eqTop .unit).wk) Fx.none) := by
    cases L with
    | arr _ U φ =>
      refine .conseq (.app .stoup (.var .z) (Fx.le_none φ)) ?_
      rintro ⟨⟨⟨γ, z⟩, b⟩, a⟩ t ⟨⟨w, _, hw, rfl, j⟩, _⟩
      rw [join_func j (join_emp w)]
      change w ∈ U.sat (γ, (model N).val (Γ := A :: .unit :: Addr :: Γ) (.var .z) (((γ, z), b), a))
      rw [Model.val_var]
      exact hw
  have step := Der.refillTotal (𝓔 := E) (P := H) (F := .emp) (ε := Fx.none) .unit (determinate p) (room fit) jump
  rw [Std.star_emp] at step
  have u := Der.opFresh (𝓔 := E) (L := L) (f := SEOp.alloc) (ε := Fx.none) (F := P)
    (numT 0) .unit rfl (Der.subEffectReg step (Fx.le_none _))
  refine ⟨_, .subEffectReg (.conseq u ?_) (Fx.le_none _)⟩
  exact fun _ w h => ⟨emp, w, rfl, h, join_comm (join_emp w)⟩

end SSA.BasePreservation.Visibility.Proofs
