import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147030 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13816762185012936704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
