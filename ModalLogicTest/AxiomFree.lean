/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ModalLogic
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! The modules `ModalLogic.Frame` and `ModalLogic.Formula` say that their definitions and theorems
use no axiom. This checks it. The only exceptions are the lemmas `injEq`, which Lean generates for
the constructors. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless module == `ModalLogic.Frame || module == `ModalLogic.Formula do continue
    for name in data.constNames do
      if name.getString! == "injEq" then continue
      checked := checked + 1
      let used ← liftCoreM (collectAxioms name)
      unless used.isEmpty do throwError "{name} uses {used.toList}"
  if checked < 50 then throwError "only {checked} declarations were found"
