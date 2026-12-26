-- Copyright (c) 2026 dIHlHIb. MIT.
import Span

namespace Pivot

-- Zero-based. The dot product with column i of 4L includes a
-- correction for the extra bottom row only at h=m/2 in odd order.
def extra (m b i : Nat) (y : Vec) :=
  if b=m+1 ∧ i=m/2 then y m else 0

def Perp (m b : Nat) (v y : Vec) : Prop :=
  ∀ i, i < m →
    4*(v i - (total v m - total v (i+1))) - 4*total y b +
      7*y i + 7*extra m b i y = 0

theorem difference {m b : Nat} {v y : Vec} (p : Perp m b v y)
    (i : Nat) (hi : i+1 < m) :
    4*v i - 8*v (i+1) + 7*y i - 7*y (i+1) +
    7*(extra m b i y - extra m b (i+1) y) = 0 := by
  have h := p i (by omega)
  have k := p (i+1) hi
  rw [total] at k
  omega

private theorem ordinary (a d e f E : Int) (link : 4*a-8*d+7*e-7*f = 0)
    (bound : a*a+d*d+e*e+f*f ≤ E) :
    100*(e*e) ≤ 74*E ∧ 100*(f*f) ≤ 74*E := by
  have := sq a
  have := sq d
  have := sq e
  have := sq f
  refine ⟨short e E 7 [(-4,a),(8,d),(7,f)] ?_ ?_ ?_ ?_,
          short f E 7 [(4,a),(-8,d),(7,e)] ?_ ?_ ?_ ?_⟩
  all_goals simp only [dot,norm,weight]; omega

private theorem repeated (a d c e f g r E : Int)
    (link : 4*a-12*d+8*c+7*e-14*f+7*g-14*r = 0)
    (bound : a*a+d*d+c*c+e*e+f*f+g*g+r*r ≤ E) (pos : 0 ≤ E) :
    100*(f*f) ≤ 74*E ∧ 100*(r*r) ≤ 74*E := by
  refine ⟨short f E 14 [(4,a),(-12,d),(8,c),(7,e),(7,g),(-14,r)] ?_ ?_ ?_ ?_,
          short r E 14 [(4,a),(-12,d),(8,c),(7,e),(7,g),(-14,f)] ?_ ?_ ?_ ?_⟩
  all_goals simp only [dot,norm,weight]; omega

theorem perpColumns {m b : Nat} (hm : 6 ≤ m) (shape : b=m ∨ b=m+1)
    {v y : Vec} (p : Perp m b v y) :
    let E := mass v m + mass y b
    (∀ i, 0 < i → i < m → 100*(v i*v i) ≤ 74*E) ∧
    (∀ i, i < b → 100*(y i*y i) ≤ 74*E) := by
  let E := mass v m + mass y b
  have pos : 0 ≤ E := Int.add_nonneg (positiveMass _ _) (positiveMass _ _)
  have mon := grow y (show m ≤ b by omega)
  constructor
  · intro j hj hj'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    let r := extra m b i y - extra m b (i+1) y
    have cost : mass y m + r*r ≤ mass y b := by
      unfold r extra
      split <;> split
      · omega
      · rw [show b=m+1 by omega, mass, Int.sub_zero]
        omega
      · rw [show b=m+1 by omega, mass, Int.zero_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      · simp only [Int.sub_zero,Int.zero_mul]; omega
    apply short (v (i+1)) E 8 [(4,v i),(7,y i),(-7,y (i+1)),(7,r)]
    · have h := difference p i hj'
      simp only [dot,r]
      omega
    · simp only [weight]; omega
    · simp only [weight]; omega
    · have := two v hj'
      have := two y hj'
      simp only [norm]
      unfold E at *
      omega
  · have plain : ∀ i, i+1 < m → (b=m ∨ (i ≠ m/2 ∧ i+1 ≠ m/2)) →
        100*(y i*y i) ≤ 74*E ∧ 100*(y (i+1)*y (i+1)) ≤ 74*E := by
      intro i hi avoid
      apply ordinary (v i) (v (i+1))
      · have h := difference p i hi
        unfold extra at h
        rw [if_neg (by omega),if_neg (by omega)] at h
        omega
      · have := two v hi
        have := two y hi
        unfold E
        omega
    intro i hi
    by_cases special : b=m+1 ∧ (i=m/2 ∨ i=m)
    · let j := m/2-1
      have hj : j+2 < m := by unfold j; omega
      have eq : j+1=m/2 := by unfold j; omega
      have h := difference p j (by omega)
      have k := difference p (j+1) hj
      unfold extra at h k
      rw [if_neg (by omega),if_pos (by omega)] at h
      rw [if_pos (by omega),if_neg (by omega)] at k
      rw [show j+1+1=j+2 by omega] at k
      have t := three v hj
      have u := three y hj
      have c := repeated (v j) (v (j+1)) (v (j+2)) (y j) (y (j+1)) (y (j+2)) (y m)
        E (by omega) (by unfold E; rw [special.1,mass]; omega) pos
      rcases special.2 with e|e
      · rw [e,← eq]; exact c.1
      · rw [e]; exact c.2
    · by_cases right : i+1 < m ∧ (b=m ∨ (i ≠ m/2 ∧ i+1 ≠ m/2))
      · exact (plain i right.1 right.2).1
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        exact (plain j (by omega) (by omega)).2

#print axioms difference
#print axioms perpColumns
end Pivot
