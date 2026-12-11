-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.FiniteGroups.AliabadiQuotientObstruction

theorem wishpool_solution : wishpool_target_prop := by
  have hOrder : Fintype.card (DihedralGroup 4) = 8 := by
    first
    | decide
    | simpa [Nat.card_eq_fintype_card] using (DihedralGroup.card (n := 4))
  have hNoncomm : ¬ IsMulCommutative (DihedralGroup 4) := by
    intro hComm
    letI : IsMulCommutative (DihedralGroup 4) := hComm
    have hDifferent :
        DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr (0 : ZMod 4) ≠
          DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r (1 : ZMod 4) := by
      decide
    exact hDifferent (mul_comm _ _)
  unfold wishpool_target_prop
  rw [← hOrder]
  exact D5.S3.FiniteGroups.AliabadiQuotientObstruction.exists_obstructed_multiset (DihedralGroup 4) hNoncomm
