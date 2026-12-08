import Lake
open Lake DSL

package cursorDelivery where
  version := v!"0.1.0"
  -- Zero external dependencies: only the Lean 4 core library is used.

@[default_target]
lean_lib CursorDelivery where
  globs := #[.andSubmodules `CursorDelivery]

@[default_target]
lean_exe cursor_delivery where
  root := `Main
