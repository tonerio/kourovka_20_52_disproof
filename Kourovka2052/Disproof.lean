module

public import Kourovka2052.TopData
public import Kourovka2052.Exclusions
public import Kourovka2052.Case263169
public import Kourovka2052.Power
public import Kourovka2052.Last

@[expose] public section

/-!
# MacHale's Kourovka 20.52: negative answer at m = 16384

The residual orders are excluded individually before applying the order bound.
-/
namespace Kourovka2052

def AllExcluded (xs : List ℕ) := ∀ n ∈ xs, Excluded n

theorem nilExcluded : AllExcluded [] := by intro n h; simp at h

theorem consExcluded {n : ℕ} {xs : List ℕ} (m : Excluded n) (ms : AllExcluded xs) : AllExcluded (n::xs) := by
  intro j hj
  rcases List.mem_cons.mp hj with e|e
  · exact e.symm ▸ m
  exact ms _ e

private theorem no_residual_tail_7 : AllExcluded [295119, 295191, 295275, 295281, 295659, 296571, 297297, 297675] :=
  consExcluded m295119 (consExcluded m295191 (consExcluded m295275 (consExcluded m295281 (consExcluded m295659 (consExcluded m296571 (consExcluded m297297 (consExcluded m297675 (nilExcluded))))))))

private theorem no_residual_tail_6 : AllExcluded [279075, 280041, 280665, 280917, 281775, 281961, 282747, 282807, 286443, 287469, 288369, 290163, 293907, 294849, 295029, 295119, 295191, 295275, 295281, 295659, 296571, 297297, 297675] :=
  consExcluded m279075 (consExcluded m280041 (consExcluded m280665 (consExcluded m280917 (consExcluded m281775 (consExcluded m281961 (consExcluded m282747 (consExcluded m282807 (consExcluded m286443 (consExcluded m287469 (consExcluded m288369 (consExcluded m290163 (consExcluded m293907 (consExcluded m294849 (consExcluded m295029 (no_residual_tail_7)))))))))))))))

private theorem no_residual_tail_5 : AllExcluded [273735, 273885, 274683, 274701, 274725, 274995, 275157, 275169, 275415, 275427, 275625, 276705, 277365, 277725, 277875, 279075, 280041, 280665, 280917, 281775, 281961, 282747, 282807, 286443, 287469, 288369, 290163, 293907, 294849, 295029, 295119, 295191, 295275, 295281, 295659, 296571, 297297, 297675] :=
  consExcluded m273735 (consExcluded m273885 (consExcluded m274683 (consExcluded m274701 (consExcluded m274725 (consExcluded m274995 (consExcluded m275157 (consExcluded m275169 (consExcluded m275415 (consExcluded m275427 (consExcluded m275625 (consExcluded m276705 (consExcluded m277365 (consExcluded m277725 (consExcluded m277875 (no_residual_tail_6)))))))))))))))

private theorem no_residual_tail_4 : AllExcluded [270945, 271089, 271377, 271737, 271755, 271803, 271839, 272025, 272061, 272355, 272415, 272727, 273075, 273375, 273699, 273735, 273885, 274683, 274701, 274725, 274995, 275157, 275169, 275415, 275427, 275625, 276705, 277365, 277725, 277875, 279075, 280041, 280665, 280917, 281775, 281961, 282747, 282807, 286443, 287469, 288369, 290163, 293907, 294849, 295029, 295119, 295191, 295275, 295281, 295659, 296571, 297297, 297675] :=
  consExcluded m270945 (consExcluded m271089 (consExcluded m271377 (consExcluded m271737 (consExcluded m271755 (consExcluded m271803 (consExcluded m271839 (consExcluded m272025 (consExcluded m272061 (consExcluded m272355 (consExcluded m272415 (consExcluded m272727 (consExcluded m273075 (consExcluded m273375 (consExcluded m273699 (no_residual_tail_5)))))))))))))))

private theorem no_residual_tail_3 : AllExcluded [268671, 268983, 269103, 269139, 269175, 269325, 269361, 269607, 269757, 269775, 270075, 270375, 270729, 270891, 270921, 270945, 271089, 271377, 271737, 271755, 271803, 271839, 272025, 272061, 272355, 272415, 272727, 273075, 273375, 273699, 273735, 273885, 274683, 274701, 274725, 274995, 275157, 275169, 275415, 275427, 275625, 276705, 277365, 277725, 277875, 279075, 280041, 280665, 280917, 281775, 281961, 282747, 282807, 286443, 287469, 288369, 290163, 293907, 294849, 295029, 295119, 295191, 295275, 295281, 295659, 296571, 297297, 297675] :=
  consExcluded m268671 (consExcluded m268983 (consExcluded m269103 (consExcluded m269139 (consExcluded m269175 (consExcluded m269325 (consExcluded m269361 (consExcluded m269607 (consExcluded m269757 (consExcluded m269775 (consExcluded m270075 (consExcluded m270375 (consExcluded m270729 (consExcluded m270891 (consExcluded m270921 (no_residual_tail_4)))))))))))))))

private theorem no_residual_tail_2 : AllExcluded [266805, 266931, 267159, 267501, 267531, 267813, 267843, 267903, 267933, 268119, 268125, 268149, 268203, 268275, 268569, 268671, 268983, 269103, 269139, 269175, 269325, 269361, 269607, 269757, 269775, 270075, 270375, 270729, 270891, 270921, 270945, 271089, 271377, 271737, 271755, 271803, 271839, 272025, 272061, 272355, 272415, 272727, 273075, 273375, 273699, 273735, 273885, 274683, 274701, 274725, 274995, 275157, 275169, 275415, 275427, 275625, 276705, 277365, 277725, 277875, 279075, 280041, 280665, 280917, 281775, 281961, 282747, 282807, 286443, 287469, 288369, 290163, 293907, 294849, 295029, 295119, 295191, 295275, 295281, 295659, 296571, 297297, 297675] :=
  consExcluded m266805 (consExcluded m266931 (consExcluded m267159 (consExcluded m267501 (consExcluded m267531 (consExcluded m267813 (consExcluded m267843 (consExcluded m267903 (consExcluded m267933 (consExcluded m268119 (consExcluded m268125 (consExcluded m268149 (consExcluded m268203 (consExcluded m268275 (consExcluded m268569 (no_residual_tail_3)))))))))))))))

private theorem no_residual_tail_1 : AllExcluded [264771, 264915, 265125, 265275, 265335, 265515, 265527, 265905, 265923, 266085, 266175, 266409, 266445, 266511, 266625, 266805, 266931, 267159, 267501, 267531, 267813, 267843, 267903, 267933, 268119, 268125, 268149, 268203, 268275, 268569, 268671, 268983, 269103, 269139, 269175, 269325, 269361, 269607, 269757, 269775, 270075, 270375, 270729, 270891, 270921, 270945, 271089, 271377, 271737, 271755, 271803, 271839, 272025, 272061, 272355, 272415, 272727, 273075, 273375, 273699, 273735, 273885, 274683, 274701, 274725, 274995, 275157, 275169, 275415, 275427, 275625, 276705, 277365, 277725, 277875, 279075, 280041, 280665, 280917, 281775, 281961, 282747, 282807, 286443, 287469, 288369, 290163, 293907, 294849, 295029, 295119, 295191, 295275, 295281, 295659, 296571, 297297, 297675] :=
  consExcluded m264771 (consExcluded m264915 (consExcluded m265125 (consExcluded m265275 (consExcluded m265335 (consExcluded m265515 (consExcluded m265527 (consExcluded m265905 (consExcluded m265923 (consExcluded m266085 (consExcluded m266175 (consExcluded m266409 (consExcluded m266445 (consExcluded m266511 (consExcluded m266625 (no_residual_tail_2)))))))))))))))

theorem no_residual : AllExcluded residual :=
  consExcluded m262353 (consExcluded m262521 (consExcluded m262605 (consExcluded m262683 (consExcluded m263055 (consExcluded m263169 (consExcluded m263277 (consExcluded m263289 (consExcluded m263325 (consExcluded m263403 (consExcluded m263625 (consExcluded m263655 (consExcluded m263835 (consExcluded m264435 (consExcluded m264627 (no_residual_tail_1)))))))))))))))

theorem no_262144 (G : Type) [Group G] [Finite G] (ho : Odd (Nat.card G)) :
    Nat.card G ≠ Nat.card (ConjClasses G) + 262144 := by
  intro he
  have := target_solvable ho he
  exact no_residual _ (top_census ho he) G ho rfl (Nat.sub_eq_of_eq_add he).symm

theorem no_16384 :
    ¬ ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * 16384 := by
  rintro ⟨G,_,_,_,ho,he⟩
  exact no_262144 G ho he

end Kourovka2052
