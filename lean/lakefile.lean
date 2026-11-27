import Lake
open Lake DSL

package «proofPaddock» where
  version := v!"0.1.0"

@[default_target]
lean_lib EncloseHorseVerified where
  globs := #[.submodules `EncloseHorseVerified]

@[default_target]
lean_lib Paddock where
  globs := #[.submodules `Paddock]
