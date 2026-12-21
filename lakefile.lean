import Lake
open Lake DSL

package «proof-kernel-m0» where
  version := v!"0.1.0"
  description := "M0: certificate → independent prescreen → Lean kernel verdict → negative control"

lean_lib «Kernel» where
  srcDir := "lean"
  roots := #[`Kernel]
