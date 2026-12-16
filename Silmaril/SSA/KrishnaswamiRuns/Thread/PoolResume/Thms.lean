module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolResume

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolResume.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

variable {Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [Nominal 𝔸 Z] in
/-- **A step of a thread of the pool beside `E`.**  It is a move of the environment that goes on.  Of
the thread it is asked what `Step.split_right_of` asks. -/
theorem resume_split_b_of (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D₁ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {D₀ : Finset 𝔸}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hs₂ : σ₂.pool.val s = some (c, p))
    (hnofault : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y),
      c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none)
    (hsup : Supports (↑D₀ : Set 𝔸) c) (hdB : Disjoint B D₀) (hd₁ : Disjoint B (D₁ ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁', (W3r M sem E d).b (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧ Split σ' ρ₁' σ₂' ∧
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ N ∧
      σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ σ₁.pool.dom ∪ σ₁.out.dom :=
  proof_resume_split_b_of hW hP hsp hside hF hs hs₂ hnofault hsup hdB hd₁

omit [Nominal 𝔸 Z] in
/-- **A step of a thread of the pool beside `E`**, for a thread that is safe. -/
theorem resume_split_b_via_sound (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D₁ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hs₂ : σ₂.pool.val s = some (c, p))
    (hsafe : M.SafeDRev sem Q Sp D₀ c p) (hdB : Disjoint B D₀) (hd₁ : Disjoint B (D₁ ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁', (W3r M sem E d).b (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧ Split σ' ρ₁' σ₂' ∧
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ N ∧
      σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ σ₁.pool.dom ∪ σ₁.out.dom :=
  resume_split_b_of hW hP hsp hside hF hs hs₂
    (fun k v κ e => (hsafe.unfold.base k v κ e emp p.1 (join_emp p.1)).1) hsafe.unfold.sup hdB hd₁

omit [Nominal 𝔸 Z] in
/-- **From the pool that goes on, to the pool beside the environment that goes on.**  A step of a
thread of the first is a step of the second; before it, a thread that has come to `ret` returns
and its result goes on. -/
theorem resume_split_sound (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} :
    Sys.WSim (sys M sem E) (W3r M sem E d).joined (FRelOf sem E (Sound M sem E) d) (fun _ => 0) :=
  proof_resume_split_sound hW

/-! ## The environment that goes on has names -/

omit [Nominal 𝔸 Z] in
/-- **From the pool that goes on, to the pool beside the environment that goes on**, for a good
pool: `resume_split_sound`, with the invariant that each thread is safe. -/
theorem resume_split_via_sound (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} :
    Sys.WSim (sys M sem E) (W3r M sem E d).joined (FRelGood M sem E d) (fun _ => 0) :=
  proof_resume_split_via_sound hW

end Pool

end SSA
