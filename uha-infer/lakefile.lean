import Lake
open Lake DSL
package «uha-infer»
@[default_target] lean_lib UHAInfer
lean_lib Weights
@[default_target] lean_exe uhainfer where root := `Main
