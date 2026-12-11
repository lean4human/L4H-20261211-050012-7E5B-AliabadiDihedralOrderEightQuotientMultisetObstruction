import Mathlib

def wishpool_target_prop : Prop :=
  ∃ A : Multiset (DihedralGroup 4),
    A.card = 8 ∧
    (A.map (Abelianization.of : DihedralGroup 4 → Abelianization (DihedralGroup 4))).prod = 1 ∧
    ¬ ∃ b c : Fin 8 → DihedralGroup 4,
      Function.Bijective b ∧ Function.Bijective c ∧
        A = Finset.univ.val.map (fun i => b i * (c i)⁻¹)
