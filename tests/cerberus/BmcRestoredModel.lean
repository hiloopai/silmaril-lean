module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredModel.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredModel.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredModel

private def replay := decode (
  (include_str "fixtures/global-reader-branch-post-pop-vc-slice-v1.sexp") ++
  (include_str "fixtures/global-reader-branch-restored-model-v1.sexp"))

#guard (do
  let (c,s) ← replay
  let t ← table c s
  pure (s.queue.length, s.body.length, s.memory.length, t[c.conjunction]?, t[c.negation]?,
    t[c.payload]?, t[c.tracker]?, t[c.installed]?)) ==
  some (1315, 25, 0, some (some true), some (some false), some (some false), some none, some none)

private def changed (f : Sample → Sample) := replay.map fun (c,s) => (table c (f s)).isSome

#guard changed (fun s => {s with queue := s.queue.drop 1}) == some false
#guard changed (fun s => {s with queue := match s.queue with
  | a :: b :: rest => b :: a :: rest
  | xs => xs}) == some false
#guard changed (fun s => {s with
  queue := (s.queue.take 1).map (fun (r,_) => (r, false)) ++ s.queue.drop 1}) == some false
#guard changed (fun s => {s with simplified := (s.simplified.1, true)}) == some false

-- The first body item also occurs in the validated prefix. Adjust the
-- aggregate bits with its mutation: the shared term must still agree.
#guard changed (fun s =>
  let body := match s.body with
    | (r, _) :: rest => (r, false) :: rest
    | xs => xs
  {s with
    body := body
    conjunction := (s.conjunction.1, false)
    negation := (s.negation.1, true)
    simplified := (s.simplified.1, true)}) == some false

#guard readout (.list [.atom "0"]) == none
#guard readout (.list [.atom "0", .atom "17"]) == none
