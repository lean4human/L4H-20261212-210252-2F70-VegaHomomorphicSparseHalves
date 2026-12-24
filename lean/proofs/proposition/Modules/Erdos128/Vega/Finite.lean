import Erdos128.Vega.Data.R000
import Erdos128.Vega.Data.R064
import Erdos128.Vega.Data.R102
import Erdos128.Vega.Data.R128
import Erdos128.Vega.Data.R154
import Erdos128.Vega.Data.R179
import Erdos128.Vega.Data.R192
import Erdos128.Vega.Data.R205
import Erdos128.Vega.Data.R218

/-!
# The finite system has no solution

The certificates in `Erdos128.Vega.Data` cover the possible values of the mass `h` of the border:
`h ∈ [a/256, b/256]` for consecutive terms `a, b` of `0, 64, 102, 128, 154, 179, 192, 205, 218, 256`.
-/

namespace Erdos128.Vega

theorem Bad.mono {p q : List ℕ} (h : Bad p) (hpq : ∀ c ∈ p, c ∈ q) : Bad q :=
  fun v e hP hc => h v e hP fun c hcp => hc c (hpq c hcp)

/-- Gluing at one value of `h`: `c` is the code of a lower bound, `c'` the code of the opposite upper
bound and `p` the list of the lower bounds which are already known. -/
private theorem Bad.glue {p : List ℕ} (c c' : ℕ) (h : negCode c c' = true) (h1 : Bad [c])
    (h2 : Bad (p ++ [c'])) : Bad p :=
  Bad.split c c' h (h1.mono fun _ hd => List.mem_append_right p hd) h2

open Data in
/-- No list of inequalities is needed for the contradiction. -/
theorem bad_nil : Bad [] :=
  .glue 0x840840840840840840840840800800680680680 0x7c07c07c07c07c07c07c07c0800800980980980
    (by decide)
  (.glue 0x8668668668668668668668668008006cc6cc6cc 0x79a79a79a79a79a79a79a79a800800934934934
    (by decide)
  (.glue 0x900900900900900900900900800800600600600 0x700700700700700700700700800800a00a00a00
    (by decide)
  (.glue 0x934934934934934934934934800800668668668 0x6cc6cc6cc6cc6cc6cc6cc6cc800800998998998
    (by decide)
  (.glue 0x9669669669669669669669668008006cc6cc6cc 0x69a69a69a69a69a69a69a69a800800934934934
    (by decide)
  (.glue 0x980980980980980980980980800800700700700 0x680680680680680680680680800800900900900
    (by decide)
  (.glue 0x99a99a99a99a99a99a99a99a800800734734734 0x6666666666666666666666668008008cc8cc8cc
    (by decide)
  (.glue 0x9b49b49b49b49b49b49b49b4800800768768768 0x64c64c64c64c64c64c64c64c800800898898898
    (by decide) r218 r205) r192) r179) r154) r128) r102) r64) r0

/-- The finite system satisfied by a counterexample has no solution. -/
theorem not_P2 {w : Fin 14 → ℝ} {e : Fin 6 → ℝ} : ¬ P2 w e := by
  intro h
  obtain ⟨v, rfl⟩ := h.exists_mass
  exact bad_nil v e h fun c hc => absurd hc List.not_mem_nil

end Erdos128.Vega
