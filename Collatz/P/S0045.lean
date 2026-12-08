import Collatz.P.S0022
import Collatz.S.S0045
import Collatz.Known.Sol2

namespace Collatz.P.S0045Aux

open Collatz

/-- The first contraction is the first actual drop whenever the short CST holds. -/
theorem drop_at_first (cst : Collatz.S.S0022) {n k : ℕ} (hn : 2 ≤ n)
    (hk : k ≤ 100000) (gap : 3 ^ oddCount T n k < 2 ^ k)
    (first : ∀ j, j < k → 2 ^ j ≤ 3 ^ oddCount T n j) : T^[k] n < n := by
  obtain ⟨j, hj, drop⟩ := cst n k hn hk gap
  rcases lt_or_eq_of_le hj with before | rfl
  · have scaled : 2 ^ j * n ≤ 2 ^ j * T^[j] n :=
      (Nat.mul_le_mul_right n (first j before)).trans (pow_oddCount_mul_le n j)
    exact False.elim (drop.not_ge (Nat.le_of_mul_le_mul_left scaled (by positivity)))
  · exact drop

end Collatz.P.S0045Aux

theorem Collatz.P.S0045 : Collatz.S.S0045 := by
  intro n k hn hk gap first rising
  exact False.elim ((Collatz.P.S0045Aux.drop_at_first Collatz.P.S0022 hn hk gap first).not_ge rising)
