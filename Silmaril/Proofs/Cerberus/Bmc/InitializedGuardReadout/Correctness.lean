module

public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Defs
import Silmaril.Cerberus.Bmc.ConcreteSelection.Thms
import Silmaril.Cerberus.Bmc.CoreGuard.Thms
import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms
import Silmaril.Cerberus.Bmc.ScopedBody.Thms
import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Thms
import Silmaril.Cerberus.Bmc.Preexec.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout

open Silmaril.Cerberus Core Core.Dynamics
open Bmc Bmc.CoreAdapter Bmc.CorePreexec Bmc.CoreVariadic Bmc.Preexec Bmc.PreexecCat Bmc.InitializedGuardReadout
open Bmc.ConcreteSelection (Evaluates Erases)

variable {σ a : Type}

theorem collects_unique {file : Program} {fuel : Nat} {results : ReadResults} {env : Env}
    {p : Path} {e : E Codec.wireModel a} {xs ys : List ActionId}
    (h : Collects file fuel results env p e xs) (h' : Collects file fuel results env p e ys) : xs = ys := by
  refine Collects.rec
    (motive_1 := fun env p e xs _ => ∀ ys, Collects file fuel results env p e ys → xs = ys)
    (motive_2 := fun env p i es xs _ => ∀ ys, CollectsArms file fuel results env p i es ys → xs = ys)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h ys h'
  · intro _ _ _ _ _ hh
    cases hh
    rfl
  · intro _ _ _ _ _ hh
    cases hh
    rfl
  · intro _ _ _ _ _ _ _ _ he _ ih _ hh
    cases hh with
    | branch he' hh => cases Evaluates.unique he he'; exact ih _ hh
  · intro _ _ _ _ _ _ _ _ _ _ he hm _ ih _ hh
    cases hh with
    | let_ he' hm' hh =>
      cases Evaluates.unique he he'
      rw [hm] at hm'
      cases hm'
      exact ih _ hh
  · intro _ _ _ _ _ _ _ _ _ hm _ _ ihl ihr _ hh
    cases hh with
    | weak hm' hl hr =>
      rw [hm] at hm'
      cases hm'
      rw [ihl _ hl, ihr _ hr]
  · intro _ _ _ _ _ _ _ _ _ hm _ _ ihl ihr _ hh
    cases hh with
    | strong hm' hl hr =>
      rw [hm] at hm'
      cases hm'
      rw [ihl _ hl, ihr _ hr]
  · intro _ _ _ _ _ _ ih _ hh
    cases hh with | bound hh => exact ih _ hh
  · intro _ _ _ _ _ _ ih _ hh
    cases hh with | par hh => exact ih _ hh
  · intro _ _ _ _ hh
    cases hh
    rfl
  · intro _ _ _ _ _ _ _ _ _ ihl ihr _ hh
    cases hh with | cons hl hr => rw [ihl _ hl, ihr _ hr]

private theorem collect_seq {file : Program} {fuel : Nat} {results : ReadResults} {env body : Env} {p : Path}
    {ann : List Annot} {pat : Pattern Sym} {x y : E Codec.wireModel a} {xs ys : List ActionId} (mode : SeqMode)
    (hm : sequenceEnv results p env pat = some body) (hl : Collects file fuel results env (child p 0) x xs)
    (hr : Collects file fuel results body (child p 1) y ys) :
    Collects file fuel results env p (.mk ann (CoreDirectData.seqNode mode pat x y)) (xs ++ ys) := by
  cases mode
  · exact .weak hm hl hr
  · exact .strong hm hl hr

private def selected (v : σ) (acts : List (Preexec.Action σ)) : List ActionId :=
  (acts.filter (fun a => a.guard v)).map Preexec.Action.id

private theorem selected_append (v : σ) (l r : List (Preexec.Action σ)) :
    selected v (l ++ r) = selected v l ++ selected v r := by simp [selected]

private theorem selected_guard (v : σ) (g : Guard σ) (acts : List (Preexec.Action σ)) :
    selected v (acts.map (guardAction g)) = if g v then selected v acts else [] := by
  induction acts with
  | nil => simp [selected]
  | cons a as ih =>
    cases hg : g v <;> cases ha : a.guard v <;>
      simp_all [selected, guardAction]

private theorem selected_branch (v : σ) (g : Guard σ) (l r : Result σ) :
    selected v (Result.branch g l r).plan.actions =
      if g v then selected v l.plan.actions else selected v r.plan.actions := by
  change selected v (l.plan.actions.map (guardAction g) ++
    r.plan.actions.map (guardAction (fun v => !(g v)))) = _
  rw [selected_append, selected_guard, selected_guard]
  cases g v <;> simp

private theorem selected_action {p : Path} {act : PolarizedAction Codec.wireModel a BaseType Sym}
    {entry : CoreActionMetadata.Entry} (h : CoreActionMetadata.classify (pathId p) act = some entry) (v : σ) :
    selected v (Result.action (σ := σ) p entry).plan.actions = [pathId p] := by
  have hc := (CoreActionMetadata.classify_iff _ _ _).mp h
  cases hc <;> rfl

private def Agrees (ρ : CoreGuard.Bindings Sym σ) (env : Env) (v : σ) : Prop :=
  ∀ s g, ρ s = some g → env.lookup s = some (boolean (g v))

private def Readout (ρ : CoreGuard.Bindings Sym σ) (p : Path) (e : E Codec.wireModel a) (r : Result σ) : Prop :=
  ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat) (results : ReadResults), n ≤ fuel → Agrees ρ env v →
    Collects file fuel results env p e (selected v r.plan.actions)

private def ArmsReadout (ρ : CoreGuard.Bindings Sym σ) (p : Path) (i : Nat)
    (xs : List (E Codec.wireModel a)) (rs : List (Result σ)) : Prop :=
  ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat) (results : ReadResults), n ≤ fuel → Agrees ρ env v →
    CollectsArms file fuel results env p i xs (selected v (rs.flatMap (fun r => r.plan.actions)))

private theorem readout_discard {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann pann : List Annot} {ty : BaseType}
    {x y : E Codec.wireModel a} {l r : Result σ} (mode : SeqMode)
    (hl : Readout ρ (child p 0) x l) (hr : Readout ρ (child p 1) y r) :
    Readout ρ p (.mk ann (CoreDirectData.seqNode mode (.mk pann (.base (none, ty))) x y)) (l.seq mode r) := by
  obtain ⟨nl, hl⟩ := hl
  obtain ⟨nr, hr⟩ := hr
  refine ⟨max nl nr, fun file env v fuel results hn he => ?_⟩
  change Collects file fuel results env p _ (selected v (l.plan.actions ++ r.plan.actions))
  rw [selected_append]
  exact collect_seq mode rfl (hl file env v fuel results (by omega) he) (hr file env v fuel results (by omega) he)

private theorem store_readout {ρ : CoreGuard.Bindings Sym σ} {p : Path} {e : E Codec.wireModel a} {r : Result σ}
    {shape : IntegerBaseType × Sym × Sym} (hs : CoreDirectData.storeShape e = some shape)
    (h : Lowers ρ p e r) (file : Program) (env : Env) (v : σ) (fuel : Nat) (results : ReadResults) :
    Collects file fuel results env p e (selected v r.plan.actions) := by
  unfold CoreDirectData.storeShape at hs
  split at hs
  · cases h with
    | action hc => rw [selected_action hc]; exact .action
  · contradiction

private theorem readout_direct {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann pann : List Annot} {s : Sym}
    {x y : E Codec.wireModel a} {l r : Result σ} {keys : CoreDirectData.InputKeys} (mode : SeqMode)
    (hw : CoreDirectData.Link keys s x y) (hl : Readout ρ (child p 0) x l) (hr : Lowers ρ (child p 1) y r) :
    Readout ρ p (.mk ann (CoreDirectData.seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y))
      (l.seq mode r) := by
  unfold CoreDirectData.Link at hw
  split at hw
  next _ hs =>
    obtain ⟨n, hl⟩ := hl
    refine ⟨n, fun file env v fuel results hn he => ?_⟩
    change Collects file fuel results env p _ (selected v (l.plan.actions ++ r.plan.actions))
    rw [selected_append]
    exact collect_seq mode rfl (hl file env v fuel results hn he)
      (store_readout hs hr file (extendEnv [(s, DirectScalarCandidate.specifiedInt (results (child p 0)))] env) v fuel results)
  next => contradiction

private theorem lowers_readout {ρ : CoreGuard.Bindings Sym σ} {p : Path} {e : E Codec.wireModel a} {r : Result σ}
    (h : Lowers ρ p e r) : Readout ρ p e r := by
  refine Lowers.rec (motive_1 := fun ρ p e r _ => Readout ρ p e r)
    (motive_2 := fun ρ p i xs rs _ => ArmsReadout ρ p i xs rs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros; exact ⟨0, fun _ _ _ _ _ _ _ => .pure⟩
  · intro ρ p ann act entry hc
    exact ⟨0, fun _ _ v _ _ _ _ => by rw [selected_action hc v]; exact .action⟩
  · intro ρ p ann pann ty x y l r _ _ hl hr
    exact readout_discard .weak hl hr
  · intro ρ p ann pann ty x y l r _ _ hl hr
    exact readout_discard .strong hl hr
  · intro ρ p ann pann s x y l r keys hlink _ hright hl _
    exact readout_direct .weak hlink hl hright
  · intro ρ p ann pann s x y l r keys hlink _ hright hl _
    exact readout_direct .strong hlink hl hright
  · intro ρ p ann c x y l r g hguard _ _ hl hr
    obtain ⟨c', nc, hc, heval⟩ := CoreGuard.produce_sound ρ c g hguard
    obtain ⟨nl, hl⟩ := hl
    obtain ⟨nr, hr⟩ := hr
    refine ⟨max nc (max nl nr), fun file env v fuel results hn he => ?_⟩
    have hv : Evaluates file fuel env c (g v) := ⟨c', .of_lowers hc, heval file env v fuel (by omega) he⟩
    rw [selected_branch]
    exact .branch hv (by
      cases hb : g v with
      | false => exact hr file env v fuel results (by omega) he
      | true => exact hl file env v fuel results (by omega) he)
  · intro ρ p ann pann s rhs x r g hguard _ ih
    obtain ⟨rhs', ng, hg, hs⟩ := ScopedBody.let_rhs_sound ρ s pann rhs g hguard
    obtain ⟨nx, ih⟩ := ih
    refine ⟨max ng nx, fun file env v fuel results hn he => ?_⟩
    obtain ⟨hv, hp, hchild⟩ := hs file env v fuel (by omega) he
    exact .let_ ⟨rhs', .of_lowers hg, hv⟩ hp (ih file _ v fuel results (by omega) hchild)
  · intro ρ p ann x r _ hx
    obtain ⟨n, hx⟩ := hx
    exact ⟨n, fun file env v fuel results hn he => .bound (hx file env v fuel results hn he)⟩
  · intro ρ p ann xs rs _ _ hx
    obtain ⟨n, hx⟩ := hx
    refine ⟨n, fun file env v fuel results hn he => .par ?_⟩
    simpa [Result.par, Plan.par, List.flatMap_map, Function.comp_def] using hx file env v fuel results hn he
  · intros; exact ⟨0, fun _ _ _ _ _ _ _ => .nil⟩
  · intro ρ p i x xs r rs _ _ hx hrs
    obtain ⟨nx, hx⟩ := hx
    obtain ⟨nr, hrs⟩ := hrs
    refine ⟨max nx nr, fun file env v fuel results hn he => ?_⟩
    rw [List.flatMap_cons, selected_append]
    exact .cons (hx file env v fuel results (by omega) he) (hrs file env v fuel results (by omega) he)

theorem profile_readout {param : Bmc.ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
    {keys : CoreDirectData.InputKeys} {e : E Codec.wireModel a}
    (p : InitializedCandidate.Profile σ param input keys e) :
    ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat) (results : ReadResults), n ≤ fuel →
      Collects file fuel results env [] e (ordinaryIds p v) := by
  have hd := (generate_direct_closed _ _ _ p.body.checked).1
  obtain ⟨n, hn⟩ := lowers_readout hd
  refine ⟨n, fun file env v fuel results hf => ?_⟩
  have hall := source_carrier p.body.generated.val.body.plan (CoreDirectData.candidates p.body.generated.val.data)
  have hactions : p.metadata.preexec.actions = p.body.generated.val.body.plan.actions := by
    rw [p.ordinary_actions]
    change p.body.generated.val.preexec.actions = _
    unfold DirectResult.preexec
    simpa [allActions, hall.1] using hall.2
  rw [ordinaryIds, hactions]
  exact hn file env v fuel results hf (by simp [Agrees])

theorem ordinary_active_iff {param : ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
    {keys : CoreDirectData.InputKeys} {e : E Codec.wireModel a}
    (p : InitializedCandidate.Profile σ param input keys e) (v : σ) (obs : InitializedCandidate.Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (i : Vertex p.body.metadata.preexec) :
    actionId p.metadata.preexec (p.lift i) ∈ ordinaryIds p v ↔ (p.fixed v obs loc).active (p.lift i) = true := by
  change _ ↔ activeB p.metadata.preexec v (actionId p.metadata.preexec (p.lift i)) = true
  rw [p.lift_active, p.lift_action, activeB_iff, ordinaryIds, p.ordinary_actions]
  have hin : p.body.metadata.preexec.initialActions = [] :=
    (source_carrier p.body.generated.val.body.plan (CoreDirectData.candidates p.body.generated.val.data)).1
  simp only [List.mem_map, List.mem_filter, Active, allActions, hin, List.nil_append]
  constructor
  · rintro ⟨a, ⟨ha, hg⟩, hi⟩
    exact ⟨a, ha, hi, hg⟩
  · rintro ⟨a, ha, hi, hg⟩
    exact ⟨a, ⟨ha, hg⟩, hi⟩

theorem motif_pointer_frame {keys : CoreDirectData.InputKeys} {s ptr : Sym} {x y : E Codec.wireModel a}
    (h : CoreDirectData.Link keys s x y) (hptr : keys ptr.key = true) (p : Path) (pann : List Annot)
    (results : ReadResults) (env body : Env)
    (hb : sequenceEnv results p env (.mk pann (.base (some s, .loaded .integer))) = some body) :
    body.lookup ptr = env.lookup ptr := by
  unfold CoreDirectData.Link at h
  split at h <;> try contradiction
  have hne : ptr.key ≠ s.key := fun he => by rw [he, h.2.2.2.2] at hptr; contradiction
  change some (extendEnv [(s, DirectScalarCandidate.specifiedInt (results (child p 0)))] env) = some body at hb
  cases hb
  exact InitializedPointerEnv.named_scope_frame env ptr s pann (.loaded .integer) _ _ rfl hne

end Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout
