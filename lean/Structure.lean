import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
open Finset
noncomputable section
namespace Allocation

def H (x : ℝ) := (max x 0)^2

theorem hinge (x y : ℝ) : 2*H ((x+y)/2) ≤ H x + H y := by
  unfold H
  have t : max ((x+y)/2) 0 ≤ (max x 0 + max y 0)/2 :=
    max_le (by linarith [le_max_left x (0:ℝ), le_max_left y (0:ℝ)])
      (by linarith [le_max_right x (0:ℝ), le_max_right y (0:ℝ)])
  nlinarith [sq_le_sq' (by linarith [le_max_right ((x+y)/2) (0:ℝ)] :
    -((max x 0 + max y 0)/2) ≤ max ((x+y)/2) 0) t, sq_nonneg (max x 0-max y 0)]

theorem splitH (x : ℝ) : H x + H (-x) = x^2 := by
  unfold H
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -x)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith : -x ≤ 0)]
    ring

-- c = p/w, b = 1/(w+penalty), s = dual price plus penalty times plan
def score (R w b s c x : ℝ) := w*x^2-b*H (s-w*x)-R*w*(max c x)^2

theorem low (R w b s c x y : ℝ) (hw : 0 < w) (hb : 0 ≤ b)
    (h : b*w ≤ 1) (hx : x ≤ c) (hy : y ≤ c) :
    2*score R w b s c ((x+y)/2) ≤ score R w b s c x + score R w b s c y := by
  unfold score
  rw [max_eq_left hx,max_eq_left hy,max_eq_left (by linarith : (x+y)/2 ≤ c)]
  have g : H (s-w*x)+H (s-w*y)-2*H (s-w*((x+y)/2)) ≤ w^2*(x-y)^2/2 := by
    have q := hinge (-(s-w*x)) (-(s-w*y))
    rw [show (-(s-w*x)+ -(s-w*y))/2 = -(s-w*((x+y)/2)) by ring] at q
    linarith only [q,splitH (s-w*x),splitH (s-w*y),splitH (s-w*((x+y)/2))]
  linarith only [mul_le_mul_of_nonneg_left g hb,
    mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr h)) (sq_nonneg (x-y))]

theorem high (R w b s c x y : ℝ) (hw : 0 < w) (hb : 0 ≤ b)
    (h : 1 < R) (hx : c ≤ x) (hy : c ≤ y) (hne : x ≠ y) :
    score R w b s c x + score R w b s c y < 2*score R w b s c ((x+y)/2) := by
  unfold score
  rw [max_eq_right hx,max_eq_right hy,max_eq_right (by linarith : c ≤ (x+y)/2)]
  have q := hinge (s-w*x) (s-w*y)
  rw [show (s-w*x+(s-w*y))/2 = s-w*((x+y)/2) by ring] at q
  linarith only [mul_le_mul_of_nonneg_left q hb,
    mul_pos (mul_pos hw (sub_pos.mpr h)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def change (d : ι → ℝ) (i j : ι) (x y : ℝ) (l : ι) :=
  if l=i then x else if l=j then y else d l

theorem pairSum (f : ι → ℝ → ℝ) (d : ι → ℝ) (i j : ι) (x y : ℝ) (ne : i ≠ j) :
    (∑ l, f l (change d i j x y l)) =
    (∑ l, f l (d l)) + (f i x-f i (d i)) + (f j y-f j (d j)) := by
  have E : ∀ l, f l (change d i j x y l) = f l (d l) +
      (if i=l then f i x-f i (d i) else 0) + (if j=l then f j y-f j (d j) else 0) := by
    intro l
    by_cases h : l=i
    · subst l
      simp [change,Ne.symm ne]
    by_cases g : l=j
    · subst l
      simp [change,ne,Ne.symm ne]
    simp [change,h,g,Ne.symm h,Ne.symm g]
  simp_rw [E, sum_add_distrib]
  simp

def feasible (c : ι → ℝ) (M B : ℝ) (d : ι → ℝ) :=
  (∀ i, 0 ≤ d i ∧ d i ≤ M) ∧ (∑ i, max (c i-d i) 0) = B
def value (f : ι → ℝ → ℝ) (d : ι → ℝ) := ∑ i, f i (d i)
def energy (d : ι → ℝ) := ∑ i, (d i)^2

theorem swapOK {c d : ι → ℝ} {M B : ℝ} (hd : feasible c M B d)
    {i j : ι} (ne : i ≠ j) {x y : ℝ} (X : 0 ≤ x ∧ x ≤ M) (Y : 0 ≤ y ∧ y ≤ M)
    (eq : max (c i-x) 0 + max (c j-y) 0 = max (c i-d i) 0 + max (c j-d j) 0) :
    feasible c M B (change d i j x y) := by
  constructor
  · intro l
    unfold change
    split
    · exact X
    split
    · exact Y
    exact hd.1 l
  · have e := pairSum (fun l t => max (c l-t) 0) d i j x y ne

    linarith only [e,hd.2,eq]

theorem structureOfMax (R M B : ℝ) (w b s c d : ι → ℝ)
    (hr : 1 < R) (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, b i*w i ≤ 1) (hd : feasible c M B d)
    (opt : ∀ e, feasible c M B e →
      value (fun i => score R (w i) (b i) (s i) (c i)) d ≤
      value (fun i => score R (w i) (b i) (s i) (c i)) e → energy e ≤ energy d)
    (best : ∀ e, feasible c M B e →
      value (fun i => score R (w i) (b i) (s i) (c i)) e ≤
      value (fun i => score R (w i) (b i) (s i) (c i)) d) :
    (∀ i j, 0 < d i → d i < min M (c i) → 0 < d j → d j < min M (c j) → i=j) ∧
    (∀ i j, w i=w j → b i=b j → s i=s j → c i=c j →
      c i ≤ d i → c j ≤ d j → d i=d j) := by
  let f := fun i => score R (w i) (b i) (s i) (c i)
  change ∀ e, feasible c M B e → value f e ≤ value f d at best
  change ∀ e, feasible c M B e → value f d ≤ value f e → energy e ≤ energy d at opt
  constructor
  · intro i j pi qi pj qj
    by_contra ne
    obtain ⟨mi,ci⟩ := lt_min_iff.mp qi
    obtain ⟨mj,cj⟩ := lt_min_iff.mp qj
    let t := min (min (d i) (min (M-d i) (c i-d i))) (min (d j) (min (M-d j) (c j-d j)))
    have tp : 0 < t := by unfold t; simp only [lt_min_iff]; exact ⟨⟨pi,sub_pos.mpr mi,sub_pos.mpr ci⟩,pj,sub_pos.mpr mj,sub_pos.mpr cj⟩
    have bd : t ≤ d i ∧ t ≤ M-d i ∧ t ≤ c i-d i := by
      exact ⟨(min_le_left _ _).trans (min_le_left _ _),((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _),((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
    have be : t ≤ d j ∧ t ≤ M-d j ∧ t ≤ c j-d j := by
      exact ⟨(min_le_right _ _).trans (min_le_left _ _),((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
    obtain ⟨a1,a2,a3⟩ := bd
    obtain ⟨a4,a5,a6⟩ := be
    have step : ∀ z : ℝ, -t ≤ z → z ≤ t →
        f i (d i+z)+f j (d j-z) ≤ f i (d i)+f j (d j) ∧
        (f i (d i)+f j (d j) ≤ f i (d i+z)+f j (d j-z) →
        (d i+z)^2+(d j-z)^2 ≤ (d i)^2+(d j)^2) := by
      intro z zl zh
      have ok := swapOK hd ne (x:=d i+z) (y:=d j-z) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by
        repeat rw [max_eq_left (by linarith)]
        ring)
      have g := best _ ok
      unfold value at g
      rw [pairSum f d i j _ _ ne] at g
      refine ⟨by linarith only [g], ?_⟩
      intro E
      have u := opt _ ok (by unfold value; rw [pairSum f d i j _ _ ne]; linarith only [E])
      unfold energy at u
      have vv := pairSum (fun _ x => x^2) d i j (d i+z) (d j-z) ne

      linarith only [u,vv]
    obtain ⟨up,ep⟩ := step t (by linarith) le_rfl
    obtain ⟨um,em⟩ := step (-t) le_rfl (by linarith)
    have I : 2*f i (d i) ≤ f i (d i+t)+f i (d i+ -t) := by
      have A := low R (w i) (b i) (s i) (c i) (d i+t) (d i+ -t) (hw i) (hb i) (hc i) (by linarith) (by linarith)
      rw [show (d i+t+(d i+ -t))/2 = d i by ring] at A
      exact A
    have J : 2*f j (d j) ≤ f j (d j-t)+f j (d j- -t) := by
      have A := low R (w j) (b j) (s j) (c j) (d j-t) (d j- -t) (hw j) (hb j) (hc j) (by linarith) (by linarith)
      rw [show (d j-t+(d j- -t))/2 = d j by ring] at A
      exact A
    specialize ep (by linarith only [I,J,um])
    specialize em (by linarith only [I,J,up])
    linarith only [ep,em,sq_pos_of_pos tp]
  · intro i j ew eb es ec hi hj
    by_contra h
    have ne : i ≠ j := by intro e; exact h (congrArg d e)
    have m := hd.1 i
    have n := hd.1 j
    let z := (d i+d j)/2
    have hz : 0 ≤ z ∧ z ≤ M := by unfold z; constructor <;> linarith
    have ok := swapOK hd ne hz hz (by
      unfold z
      repeat rw [max_eq_right (by linarith)])
    have g := best _ ok
    unfold value at g
    rw [pairSum f d i j _ _ ne] at g
    have G : f i z + f j z ≤ f i (d i)+f j (d j) := by linarith only [g]
    unfold f z at G
    rw [ew,eb,es,ec] at G
    exact (high R (w j) (b j) (s j) (c j) (d i) (d j) (hw j) (hb j) hr (by linarith) hj h).not_ge (by linarith only [G])

-- A two-sided price perturbation rules out a low interior coordinate.
-- g = online cost, o = offline cost. Costs at +/- steps have suffix P,N.
theorem noInterior (R eps a b g gP gN o oP oN : ℝ)
    (hr : 0 ≤ R) (he : 0 < eps) (gap : R*b < a)
    (online : 2*g + 2*a*eps^2 ≤ gP+gN)
    (offline : oP+oN ≤ 2*o + 2*b*eps^2) :
    g-R*o < gP-R*oP ∨ g-R*o < gN-R*oN := by
  by_contra h
  have P : gP-R*oP ≤ g-R*o := le_of_not_gt (fun z => h (Or.inl z))
  have N : gN-R*oN ≤ g-R*o := le_of_not_gt (fun z => h (Or.inr z))
  linarith only [P,N,online,mul_le_mul_of_nonneg_left offline hr,
    mul_pos (sub_pos.mpr gap) (sq_pos_of_pos he)]

-- Vanishing of the two centered and two mean squares gives the plateau.
theorem varianceCertificate (R A D H v m V Z : ℝ)
    (hr : 0 < R) (hd : 0 < D)
    (hh : H^2 = R*D*(1+1/A)) :
    R*(V-v)^2 + D*(1+1/A)*(Z-m)^2 + 2*H*(V-v)*(Z-m) +
    (R*(1+1/A)*(v-1/(A+1))^2 + D*m^2 +
      2*H*(v-1/(A+1))*m) ≥ 0 := by
  have q : R*(V-v)^2 + D*(1+1/A)*(Z-m)^2 + 2*H*(V-v)*(Z-m) =
      (R*(V-v)+H*(Z-m))^2/R := by
    apply (eq_div_iff hr.ne').2
    linarith only [congrArg (fun t => t*(Z-m)^2) hh]
  have z : R*(1+1/A)*(v-1/(A+1))^2 + D*m^2 +
      2*H*(v-1/(A+1))*m = (H*(v-1/(A+1))+D*m)^2/D := by
    apply (eq_div_iff hd.ne').2
    linarith only [congrArg (fun t => t*(v-1/(A+1))^2) hh]
  rw [q,z]
  exact add_nonneg (div_nonneg (sq_nonneg _) hr.le) (div_nonneg (sq_nonneg _) hd.le)

end Allocation
#print axioms Allocation.hinge
#print axioms Allocation.splitH
#print axioms Allocation.low
#print axioms Allocation.high
#print axioms Allocation.pairSum
#print axioms Allocation.swapOK
#print axioms Allocation.structureOfMax
#print axioms Allocation.noInterior
#print axioms Allocation.varianceCertificate
