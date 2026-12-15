module

public import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Thms
public import Silmaril.SSA.Krishnaswami.Par.Spawn.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.SpawnSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SpawnSeq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A spawned thread first (lab-assertions-par.md 10.12)

A closed program that spawns a local thread `t` and goes on with `d` has the `out` of
`t ; (_ ↦ d)`, if `t` is never blocked.  This is `spawn-seq` for trees.  It is 10.6 (a), which
says that the program has the runs of the pool of `t` and `d`, and the sequential image of
that pool (`Par/Seq.lean`, `Par/SeqDiv.lean`).

* `Sched.exitsD_close_spawn_seq`: the runs that exit, with names apart.
* `Sched.diverges_close_spawn_seq`: the runs that diverge.
* `Sched.out_close_spawn_seq`: so the two trees have the same `out`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Y : Type u} [Nominal 𝔸 Y]

/-- The result of a thread has no name. -/
local instance instNominalPUnit' : Nominal 𝔸 PUnit.{u + 1} := Nominal.discrete 𝔸 PUnit

namespace Sched

variable (𝒮 : M.Sched)

/-- The runs that exit of a closed program that spawns a local thread are those of the
thread followed by the rest. -/
theorem exitsD_close_spawn_seq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R Y → W → Prop} {L : Tree S.R PUnit.{u + 1} → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}} {d : Tree S.R Y}
    {w w' : W} {B : Finset 𝔸} {y : Y} {h₁ h₂ u r₁ : W} (hd : J d h₁) (ht : L t h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (g : Known D t d w) :
    M.ExitsD D (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w B y w' ↔
      M.ExitsD D (t.bind fun _ => d) w B y w' :=
  proof_exitsD_close_spawn_seq 𝒮 hI hW hJ hL hd ht hu hw g

/-- A closed program that spawns a local thread that is never blocked diverges exactly when
the thread followed by the rest does. -/
theorem diverges_close_spawn_seq (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R Y → W → Prop}
    {L : Tree S.R PUnit.{u + 1} → W → Prop} (hJ : M.PersInv J) (hL : M.LocalInv L)
    (hnb : M.Unblocked L) {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}} {d : Tree S.R Y}
    {w h₁ h₂ u r₁ : W} (hd : J d h₁) (ht : L t h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (g : Known D t d w) :
    M.Diverges (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w ↔
      M.Diverges (t.bind fun _ => d) w :=
  proof_diverges_close_spawn_seq 𝒮 hE hI hW hJ hL hnb hd ht hu hw g

/-- `spawn-seq`, for trees: a closed program that spawns a local thread that is never
blocked has the `out` of the thread followed by the rest. -/
theorem out_close_spawn_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R Y → W → Prop} {L : Tree S.R PUnit.{u + 1} → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}}
    {d : Tree S.R Y} {w h₁ h₂ u r₁ : W} (hd : J d h₁) (ht : L t h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (g : Known D t d w) :
    M.out (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w = M.out (t.bind fun _ => d) w :=
  proof_out_close_spawn_seq 𝒮 hE hI hW hJ hL hnb hd ht hu hw g

end Sched

end Machine

end SSA
