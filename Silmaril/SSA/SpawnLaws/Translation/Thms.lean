module

public import Silmaril.SSA.SpawnLaws.Translation.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Translation.Close
import Silmaril.Proofs.SSA.SpawnLaws.Translation.Lift
import Silmaril.Proofs.SSA.SpawnLaws.Translation.Collapse
import Silmaril.Proofs.SSA.SpawnLaws.Translation.Fork
import Silmaril.Proofs.SSA.SpawnLaws.Translation.Terms

/-! # Neel Krishnaswami’s two spawn interpretations and the joined fragment -/

public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u}

attribute [local instance] Machine.instNominalPUnit

variable (s : M.Sched)

/-- Run up to the main return, then interleave the residual child with the continuation. -/
theorem inter_bind_right [Nominal 𝔸 X] (t : Tree S.R X) (d : Tree S.R Y)
    (k : Y → Tree S.R Y') (ht : Tree.FinSupp 𝔸 t) :
    s.inter t (d.bind k) = (s.race t d).bind (fun p => s.inter p.2.1 (k p.1)) :=
  Proofs.inter_bind_right s t d k ht

/-- Close any sequential composition of spawn regions. -/
theorem close_seq (c : Tree S.R (X × Th 𝔸 S)) (k : X → Tree S.R (Y × Th 𝔸 S)) :
    Sched.close (s.seqS c k) = c.bind (fun p =>
      (s.inter p.2.1 (Sched.close (k p.1))).bind fun r => Tree.ret r.2) :=
  Proofs.close_seq s c k

/-- The main region can itself spawn. -/
theorem close_spawn (t : Tree S.R PUnit.{u+1}) (d : Tree S.R (Y × Th 𝔸 S))
    (ht : Tree.FinSupp 𝔸 t) :
    Sched.close (s.seqS (Sched.spawnR 𝔸 t) fun _ => d) =
      (s.inter t (Sched.close d)).bind (fun p => Tree.ret p.2) :=
  Proofs.close_spawn s t d ht

/-- Interleaving is natural in both return values. -/
theorem inter_map (a : Tree S.R X) (b : Tree S.R Y) (f : X → X') (g : Y → Y') :
    s.inter (a.bind fun x => Tree.ret (f x)) (b.bind fun y => Tree.ret (g y)) =
      (s.inter a b).bind (fun p => Tree.ret (f p.1, g p.2)) :=
  Proofs.inter_map s a b f g

/-- Joining two lifted regions is ordinary interleaving under lift. -/
theorem joinP_lift (a : Tree S.R X) (b : Tree S.R Y) :
    s.joinP (Sched.lift 𝔸 a) (Sched.lift 𝔸 b) = Sched.lift 𝔸 (s.inter a b) :=
  Proofs.joinP_lift s a b

/-- Iteration with no live threads is ordinary least iteration under lift. -/
theorem iterS_lift (c : X → Tree S.R (Y ⊕ X)) (x : X) :
    s.iterS (fun i => Sched.lift 𝔸 (c i)) (x, Tree.fs 𝔸 (Tree.ret PUnit.unit)) =
      Sched.lift 𝔸 (Tree.dagger c x) :=
  Proofs.iterS_lift s c x

end Silmaril.SSA.SpawnLaws

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom SepAlg Machine
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Fml : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

attribute [local instance] Machine.instNominalPUnit

omit [Infinite 𝔸] [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- Erasure is the original fork-and-detach tree. -/
theorem forget_detached (P Q : Fml) (c r : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree.forget (detached P Q c r) = Tree.spawn (Tree.forget c) (Tree.forget r) :=
  Proofs.forget_detached P Q c r

variable {D : Finset 𝔸} {h f w : W} {c : Tree S.R PUnit.{u+1}} {r : Tree S.R X}
  {Q : Finset 𝔸 → Set (X × W)}

/-- Preserve partial safety, the main memory postcondition and its initial tokens. -/
theorem forkSpawn_safe (child : M.Safe {emp} D c h (thPost 𝔸 W))
    (main : M.Safe {emp} D r f Q) (mono : Monotone Q) (known : supp h ⊆ D)
    (split : Join h f w) (τ : Tok 𝔸 W) :
    M.SafeD exactPart (fun d => {p | p.2.2 = τ ∧ (p.1, p.2.1) ∈ Q d})
      (fun _ => ∅) D (forkSpawn h c r) (w, τ) :=
  Proofs.forkSpawn_safe child main mono known split τ

end Silmaril.SSA.SpawnLaws

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg

attribute [local instance] Machine.instNominalPUnit

/-- Exact decomposition for nested closed regions. -/
theorem close_spawn_terms (e : STm I Γ (.arr .unit)) (r : STm I Γ l) (γ : I.env Γ) :
    Sched.close ((STm.spawn e r).den γ) =
      (I.sch.inter (Sched.close (e.den γ)) (Sched.close (r.den γ))).bind
        (fun p => Tree.ret p.2) :=
  Proofs.close_spawn_terms e r γ

/-- Valid source premises discharge the decorated fork rule at this split. -/
theorem fork_terms {e : STm I Γ (.arr .unit)} {r : STm I Γ l} {P F : Assn I Γ}
    {L : LTyR I Γ l} {φ : Fx} (child : ValidS (.arr .unit .emp φ) e P) (main : ValidS L r F)
    (γ : I.env Γ) {h f w : W} (hc : h ∈ P.sat γ) (hm : f ∈ F.sat γ) (split : Join h f w)
    {D : Finset 𝔸} (known : supp γ ∪ supp h ⊆ D) (τ : Tok 𝔸 W) :
    I.M.SafeD exactPart (fun _ => {p | p.2.2 = τ ∧ (p.1, p.2.1) ∈ L.post γ})
      (fun _ => ∅) D (forkSpawn h (Sched.close (e.den γ)) (Sched.close (r.den γ))) (w, τ) :=
  Proofs.fork_terms child main γ hc hm split known τ

/-- The negative spawn effect gives equality with a lifted first-layer term. -/
theorem collapse_eq (t : STm I Γ l) (hn : maySpawn t = false) (γ : I.env Γ) :
    t.den γ = Sched.lift 𝔸 ((collapse t).den γ) :=
  Proofs.collapse_eq t hn γ

theorem joined_of_effect (t : STm I Γ l) (hn : maySpawn t = false) (γ : I.env Γ) :
    Sched.Joined (t.den γ) := ⟨_, collapse_eq t hn γ⟩

end Silmaril.SSA.SpawnLaws
