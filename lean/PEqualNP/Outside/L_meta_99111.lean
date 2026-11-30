import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99111

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩
    ],
    output := 18 }

theorem fits : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro gate membership
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem backFin : ∀ k < 13, ∀ g ∈ ckt.gates[k]?, ∀ a ∈ g.inputs, a < 6 + k := by
  decide

theorem back : ∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), ckt.gates[k]? = some g →
    ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hk
  by_cases h : k < 13
  · exact backFin k h g (Option.mem_def.mpr hk)
  · have hlen : ckt.gates.length = 13 := by decide
    rw [List.getElem?_eq_none (by omega)] at hk
    cases hk

end PEqualNP.Outside.L_meta_99111

theorem PEqualNP.Outside.L_meta_99111 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (23942274243043167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16764896594454700192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99111.ckt, PEqualNP.Outside.L_meta_99111.fits, by decide, PEqualNP.Outside.L_meta_99111.back, 18, 15, by decide, by decide, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
