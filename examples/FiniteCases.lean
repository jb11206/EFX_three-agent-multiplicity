import MinimumMultiplicity

theorem six_goods : IsLeast (LiteralEFX.Counts (Fin 6)) 3 :=
  MinimumMultiplicity.literal_answer (Fin 6) (by decide)

theorem seven_goods : IsLeast (LiteralEFX.Counts (Fin 7)) 3 :=
  MinimumMultiplicity.literal_answer (Fin 7) (by decide)

theorem eight_goods : IsLeast (LiteralEFX.Counts (Fin 8)) 3 :=
  MinimumMultiplicity.literal_answer (Fin 8) (by decide)

theorem nine_goods : IsLeast (LiteralEFX.Counts (Fin 9)) 3 :=
  MinimumMultiplicity.literal_answer (Fin 9) (by decide)
