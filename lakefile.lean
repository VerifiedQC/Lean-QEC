import Lake
open System Lake DSL

package «LeanQEC»{
  -- Large reflected distance certificates need a deeper kernel-checking stack.
  moreLeanArgs := #["-s262144"]
}

require physlib from git
  "https://github.com/leanprover-community/physlib.git" @ "d0ee4af6f490ce3811842fe874463bea8a33f4be"

@[default_target]
lean_lib LeanQEC
