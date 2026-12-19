import Erdos791
open Lean Elab Command
run_meta do
  let env ← getEnv
  let mut cnt : NameMap Nat := {}
  for nm in env.header.moduleNames do
    cnt := cnt.insert nm.getRoot (1 + (cnt.find? nm.getRoot).getD 0)
  IO.println s!"Loaded modules by root {cnt.toList}"
