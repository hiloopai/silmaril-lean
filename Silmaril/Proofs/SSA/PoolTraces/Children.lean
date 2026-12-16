module

import Silmaril.SSA.PoolTraces.Contexts.Thms

/-! Regression for Neel Krishnaswami's example in *ssa-v2*,
`notes/concurrent/theorems.md` (P4). The initial parent returns. Each
successive child runs a hole, forks the next child and stops with the
handle. The final return postcondition of every child is empty. -/

namespace SSA.Pool.PoolTraces.Children

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

inductive Site | root | child | again | done | stop

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S H : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

local instance : Nominal 𝔸 Site := Nominal.discrete _ _
local instance : Nominal 𝔸 Bool := Nominal.discrete _ _

def pred : Bool → Set (Part 𝔸 W Bool)
  | false => {emp}
  | true => Set.univ

def branch (parent : Site) : 𝔸 ⊕ PUnit → Site := Sum.elim (fun _ => parent) (fun _ => .child)

def program (j : H.Kind) (γ : H.Arg j) : Site → Head 𝔸 Bool S H PUnit Site
  | .root => .node ⟨.inr .fork, (false, true)⟩ (branch .done)
  | .child => .hole j γ (fun _ => .again)
  | .again => .node ⟨.inr .fork, (false, true)⟩ (branch .stop)
  | .done => .ret .unit
  | .stop => .node ⟨.inr .stop, PUnit.unit⟩ PEmpty.elim

/-- One invariant for the initial thread and all its descendants. -/
inductive Route (s : Finset 𝔸) : Inv 𝔸 W Bool PUnit Site
  | root {D} : s ⊆ D → Route s (fun _ => Set.univ) (fun _ => ∅) D .root emp
  | child {D} : s ⊆ D → Route s (fun _ => ∅) (fun _ => Set.univ) D .child emp
  | again {D} : s ⊆ D → Route s (fun _ => ∅) (fun _ => Set.univ) D .again emp
  | done {D p} : s ⊆ D → Route s (fun _ => Set.univ) (fun _ => ∅) D .done p
  | stop {D p} : s ⊆ D → Route s (fun _ => ∅) (fun _ => Set.univ) D .stop p

variable {M : Machine 𝔸 S W} {s D : Finset 𝔸} {j : H.Kind} {γ : H.Arg j}

omit [Infinite 𝔸] in
theorem forkSupport (parent : Site) :
    Supports (↑D : Set 𝔸)
      (Tree.node (R := (thrSigF 𝔸 Bool S).R) (⟨.inr .fork, (false, true)⟩ : (thrSigF 𝔸 Bool S).Act)
        (fun z => Tree.ret (Sum.inr (branch parent z) : PUnit ⊕ Site))) := by
  refine supports_node_fun (fun _ _ => rfl) ?_ subset_rfl
  intro π _ z
  cases z <;> rw [Tree.smul_ret] <;> rfl

omit [Infinite 𝔸] in
theorem stopSupport {X : Type} [Nominal 𝔸 X] (k : PEmpty.{1} → Tr 𝔸 Bool S X) :
    Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Bool S).R) (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Bool S).Act) k) :=
  supports_node_fun (fun _ _ => rfl) (fun _ _ z => PEmpty.elim z) subset_rfl

theorem support {r : Fill 𝔸 S Bool H} (hγ : supp γ ⊆ s) (hr : Fill.Supports s r) :
    FunSupports (↑s : Set 𝔸) (fun a => body r (program j γ a)) := by
  intro π hπ a
  change π • body r (program j γ a) = body r (program j γ a)
  cases a with
  | root => exact forkSupport .done π hπ
  | again => exact forkSupport .stop π hπ
  | done => exact Tree.smul_ret _ _
  | stop => exact stopSupport _ π hπ
  | child =>
    simp only [body, program, Tree.smul_bind, hr j π hπ, (supports_iff_supp.2 hγ) π hπ,
      Tree.smul_ret]
    rfl

variable {ty : HoleTy 𝔸 W Bool H}

theorem typed (hγ : supp γ ⊆ s) (hin : emp ∈ ty.pre j γ)
    (hout : ∀ i z p, (z, p) ∈ ty.post j γ i → p = emp) :
    Typed M pred ty (Route s) s (program j γ) := by
  refine ⟨fun _ hr => support hγ hr, ?_, fun _ _ _ => rfl, ?_, ?_⟩
  · intro Q Sp D a p h
    cases h <;> assumption
  · intro Q Sp D a p h
    cases h <;> exact ⟨fun _ _ _ => subset_rfl, fun _ _ _ => subset_rfl⟩
  · intro Q Sp D a p h
    have hp : Precise (pred (𝔸 := 𝔸) (W := W)) false := fun _ _ _ h₁ h₂ _ _ => h₁.trans h₂.symm
    cases h with
    | root hd =>
      refine .fork hp rfl (join_emp _) (forkSupport .done) ?_ ?_
      · rintro b _ pc _ rfl _
        exact .child (hd.trans (Finset.subset_insert b _))
      · exact fun b _ _ _ _ _ _ _ => .done (hd.trans (Finset.subset_insert b _))
    | again hd =>
      refine .fork hp rfl (join_emp _) (forkSupport .stop) ?_ ?_
      · rintro b _ pc _ rfl _
        exact .child (hd.trans (Finset.subset_insert b _))
      · exact fun b _ _ _ _ _ _ _ => .stop (hd.trans (Finset.subset_insert b _))
    | done => exact .ret (fun _ _ => rfl) trivial
    | stop =>
      exact .node (P := fun _ => ∅) (fun _ _ _ => subset_rfl)
        (Machine.safeD_stop (stopSupport _) trivial) (fun _ _ _ _ _ h => h.elim)
    | child hd =>
      refine .hole (P := fun _ => {e | e.2 = emp}) (join_emp _) hin (hγ.trans hd)
        (by rw [supp_emp]; exact Finset.empty_subset _) (fun _ _ _ => subset_rfl) ?_
        (fun _ _ _ => rfl) ?_
      · rintro i ⟨z, p⟩ ⟨q, hj, hq⟩
        exact (join_func hj (join_emp q)).trans (hout i z q hq)
      · rintro i z p hi _ rfl
        exact .again (hd.trans hi)

example (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hγ : supp γ ⊆ s) (hin : emp ∈ ty.pre j γ)
    (hout : ∀ i z p, (z, p) ∈ ty.post j γ i → p = emp) {r r' : Fill 𝔸 S Bool H}
    (hr : Fill.Has M pred ty s r) (hr' : Fill.Has M pred ty s r')
    (hh : Fill.Equiv M pred ty s r r') :
    Pool.Equiv M pred s (plug (program j γ) r .root) (plug (program j γ) r' .root) emp := by
  apply plug_equiv hw hm he hi _ (typed hγ hin hout) hr hr' hh (.root subset_rfl)
  rintro π (_ | _) p hp
  · obtain rfl : p = emp := hp
    exact NomSepAlg.smul_emp π
  · exact trivial

/-- An infinite, acyclic chain of immediately returning holes. -/
def chain (j : H.Kind) (γ : H.Arg j) : ℕ → Head 𝔸 Bool S H PUnit ℕ :=
  fun n => .hole j γ (fun _ => n + 1)

example {r : Fill 𝔸 S Bool H} {z : H.Ret j} (hz : r j γ = Tree.ret z) (n : ℕ) :
    plug (chain j γ) r n = ⊥ := by
  apply plug_silent r Set.univ (Set.mem_univ n)
  intro b _
  exact ⟨b + 1, Set.mem_univ _, by rw [chain, body, hz, Tree.ret_bind]⟩

end SSA.Pool.PoolTraces.Children
