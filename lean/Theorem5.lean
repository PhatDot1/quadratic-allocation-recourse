import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace Scheme

-- Rounding up the budget before flooring keeps enough integer ticks.
theorem ticks {ι : Type} (s : Finset ι) (x : ι → ℝ) (j : ι → ℕ)
    (N : ℕ) (e : ℝ) (size : (s.card:ℝ) ≤ e*N)
    (budget : ∑ i ∈ s, x i = 1)
    (floorBound : ∀ i ∈ s, (1+e)*N*x i ≤ (j i:ℝ)+1) :
    N ≤ ∑ i ∈ s, j i := by
  have g := sum_le_sum floorBound
  rw [← mul_sum,budget,sum_add_distrib] at g
  simp only [sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum] at g
  exact_mod_cast (show (N:ℝ) ≤ ((∑ i ∈ s, j i : ℕ):ℝ) by linarith)

theorem inflate (x d y e : ℝ) (ex : 0 ≤ e) (dx : 0 ≤ d)
    (lo : 0 ≤ y) (hi : y ≤ (1+e)*x) :
    (y+d)^2 ≤ (1+e)^2*(x+d)^2 := by
  rw [← mul_pow]
  exact sq_le_sq' (by nlinarith) (by nlinarith)

-- Dual lower approximant when the optimal multiplier is rounded downward.
theorem geometric (eta t F0 Fstar Fgrid : ℝ)
    (ep : 0 ≤ eta) (tf : t ≤ 1)
    (close : 1 ≤ (1+eta)*t) (zero : 0 ≤ F0) (opt : 0 ≤ Fstar)
    (conc : t*Fstar+(1-t)*F0 ≤ Fgrid) :
    (1-eta)*Fstar ≤ Fgrid := by
  have l : 1-eta ≤ t := by
    by_contra hh
    have h := lt_of_not_ge hh
    nlinarith [mul_lt_mul_of_pos_left h (show 0 < 1+eta by linarith)]
  linarith only [conc,mul_nonneg (sub_nonneg.mpr tf) zero,mul_le_mul_of_nonneg_right l opt]

theorem nearZero (eta L A F0 : ℝ) (ep : 0 ≤ eta) (lower : L ≤ A)
    (loss : A ≤ F0 + eta*L) : (1-eta)*A ≤ F0 := by
  linarith [mul_le_mul_of_nonneg_left lower ep]

def localCost (w k l d v r : ℝ) := w*(r+d)^2+k*(r-v)^2+2*l*(v-r)

-- Subgradient at an active or inactive nonnegative recourse optimum.
theorem cut (w k l d v r V s : ℝ) (hw : 0 ≤ w) (hk : 0 ≤ k)
    (hs : 0 ≤ s) (dual : 0 ≤ w*(r+d)+k*(r-v)-l)
    (comp : (w*(r+d)+k*(r-v)-l)*r = 0) :
    localCost w k l d v r + (2*l+2*k*(v-r))*(V-v) ≤ localCost w k l d V s := by
  unfold localCost
  linarith only [comp,mul_nonneg dual hs,mul_nonneg hw (sq_nonneg (s-r)),
    mul_nonneg hk (sq_nonneg ((s-r)-(V-v)))]

theorem sandwich (eta A B F C R : ℝ) (rp : 0 ≤ R)
    (dual : (1-eta)*A ≤ F) (round : C ≤ (1+eta)^2*B) :
    (1-eta)*A-R*(1+eta)^2*B ≤ F-R*C := by
  linarith only [dual,mul_le_mul_of_nonneg_left round rp]

-- Budget for rounding, policy feasibility slack and outer search.
theorem loss (e : ℝ) (ep : 0 ≤ e) (eh : e ≤ 1/10) :
    (1+e)^4 ≤ (1+10*e)*(1-e) := by
  have t : 0 ≤ 5-16*e-4*e^2-e^3 := by
    have e2 : e^2 ≤ 1/100 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e2 ep]
  linarith only [mul_nonneg ep t]


-- Eliminate unused ticks without enlarging any coordinate.
theorem trim {ι : Type} [DecidableEq ι] (s : Finset ι) (j : ι → ℕ)
    (N : ℕ) (h : N ≤ ∑ i ∈ s, j i) :
    ∃ k : ι → ℕ, (∑ i ∈ s, k i) = N ∧ ∀ i ∈ s, k i ≤ j i := by
  induction s using Finset.induction_on generalizing N with
  | empty => exact ⟨j, by simp at h; simp [h], fun _ _ => le_rfl⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    obtain ⟨k,eq,hk⟩ := ih (N-j i) (by omega)
    refine ⟨Function.update k i (min N (j i)),?_,?_⟩
    · rw [sum_insert hi,Function.update_self]
      have a : ∑ l ∈ s, Function.update k i (min N (j i)) l = ∑ l ∈ s, k l :=
        sum_congr rfl (fun l hl => Function.update_of_ne (by intro e; exact hi (e ▸ hl)) _ _)
      rw [a,eq]
      omega
    · intro l hl
      rcases mem_insert.mp hl with e|e
      · subst l; rw [Function.update_self]; exact min_le_right _ _
      rw [Function.update_of_ne (by intro he; exact hi (he ▸ e))]
      exact hk l e

-- Per-coordinate maximizing demand and supporting plane from the KKT system.
def term (w k l d v r x R : ℝ) := localCost w k l d v r - R*w*(x+d)^2

theorem saddle (w k l v x R d r D s : ℝ) (hw : 0 < w) (hk : 0 ≤ k)
    (hr : 1 ≤ R) (hs : 0 ≤ s)
    (dual : 0 ≤ w*(r+d)+k*(r-v)-l)
    (comp : (w*(r+d)+k*(r-v)-l)*r = 0)
    (normal : (D-d)*(r+d-R*(x+d)) ≤ 0) :
    term w k l D v r x R ≤ term w k l d v r x R ∧
    term w k l d v r x R ≤ term w k l d v s x R := by
  constructor
  · unfold term localCost
    linarith only [mul_le_mul_of_nonneg_left normal hw.le,
      mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr hr)) (sq_nonneg (D-d))]
  · have g := cut w k l d v r v s hw.le hk hs dual comp
    unfold term
    linarith

theorem normalAtClip (M w k l v x R D : ℝ) (hw : 0 < w) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hx : 0 ≤ x) (hR : 1 ≤ R)
    (hD : 0 ≤ D) (hm : D ≤ M) :
    let b := w+(R-1)*(w+k)
    let t := l+k*v
    let d := min M (max 0 ((t-R*(w+k)*x)/b))
    let r := (t-w*d)/(w+k)
    0 ≤ r ∧ 0 ≤ d ∧ d ≤ M ∧ w*(r+d)+k*(r-v)-l = 0 ∧
      (D-d)*(r+d-R*(x+d)) ≤ 0 := by
  let b := w+(R-1)*(w+k)
  let t := l+k*v
  let z := (t-R*(w+k)*x)/b
  let d := min M (max 0 z)
  let r := (t-w*d)/(w+k)
  have wp : 0 < w+k := by linarith
  have bw : w ≤ b := by unfold b; nlinarith
  have bp : 0 < b := hw.trans_le bw
  have tp : 0 ≤ t := add_nonneg hl (mul_nonneg hk hv)
  have X : 0 ≤ R*(w+k)*x := mul_nonneg (mul_nonneg (by linarith) wp.le) hx
  have bz : z*b = t-R*(w+k)*x := div_mul_cancel₀ _ bp.ne'
  have dp : 0 ≤ d := le_min (hD.trans hm) (le_max_left _ _)
  have dm : d ≤ M := min_le_left _ _
  have small : d*b ≤ t := by
    have H := mul_le_mul_of_nonneg_right (min_le_right M (max 0 z)) bp.le
    change d*b ≤ max 0 z*b at H
    rcases le_total z 0 with h|h
    · rw [max_eq_left h] at H; linarith
    rw [max_eq_right h] at H; linarith
  have rp : 0 ≤ r := div_nonneg (by nlinarith) wp.le
  have eq : r*(w+k)=t-w*d := div_mul_cancel₀ _ wp.ne'
  have q : (D-d)*(z-d) ≤ 0 := by
    unfold d
    rcases le_total z 0 with h|h
    · rw [max_eq_left h,min_eq_right (hD.trans hm)]
      nlinarith
    rw [max_eq_right h]
    rcases le_total z M with j|j
    · rw [min_eq_right j]; simp
    rw [min_eq_left j]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  refine ⟨rp,dp,dm,?_,?_⟩
  · change w*(r+d)+k*(r-v)-l=0
    unfold t at eq
    linarith
  · change (D-d)*(r+d-R*(x+d)) ≤ 0
    apply le_of_mul_le_mul_right _ wp
    have g : (r+d-R*(x+d))*(w+k)=(z-d)*b := by
      rw [sub_mul z d,bz]
      unfold b
      linarith only [eq]
    rw [mul_assoc,g,← mul_assoc,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg q bp.le

-- A trial is evaluated on all grid prices and comparator tick vectors.
structure Model (X D P Y : Type) where
  online : X → D → ℝ
  offline : D → ℝ
  dual : X → D → P → ℝ
  ticksCost : D → Y → ℝ
  mix : X → X → X


-- Coverage by a finite geometric grid, without logarithms.
theorem bracket (a e t : ℝ) (n : ℕ) (ap : 0 < a) (ep : 0 ≤ e)
    (lo : a ≤ t) (hi : t ≤ a*(1+e)^n) :
    ∃ i : ℕ, i ≤ n ∧ a*(1+e)^i ≤ t ∧ t ≤ (1+e)*(a*(1+e)^i) := by
  induction n with
  | zero =>
    simp only [pow_zero,mul_one] at hi
    exact ⟨0,le_rfl,by simpa using lo,by simp; nlinarith⟩
  | succ n ih =>
    rcases le_total t (a*(1+e)^n) with g|g
    · obtain ⟨i,u,v,w⟩ := ih g
      exact ⟨i,by omega,v,w⟩
    rw [pow_succ] at hi
    exact ⟨n,by omega,g,by linarith⟩

theorem gridApprox (L Q A e t : ℝ) (N : ℕ) (F : ℝ → ℝ)
    (lp : 0 < L) (qp : 0 < Q) (ep : 0 < e)
    (low : L ≤ A) (zero : 0 ≤ F 0) 
    (bound : t ≤ e*L/(2*Q)*(1+e)^N) (small : A ≤ F 0 + 2*t*Q)
    (conc : ∀ s, 0 ≤ s → s ≤ t → t*F s ≥ s*A+(t-s)*F 0) :
    ∃ s, (s=0 ∨ ∃ i : ℕ, i ≤ N ∧ s=e*L/(2*Q)*(1+e)^i) ∧ (1-e)*A ≤ F s := by
  have pq : 0 < 2*Q := by linarith
  rcases le_total t (e*L/(2*Q)) with h|h
  · have g := (le_div_iff₀ pq).mp h
    exact ⟨0,Or.inl rfl, nearZero e L A _ ep.le low (by linarith)⟩
  have G := div_pos (mul_pos ep lp) pq
  obtain ⟨i,hi,lt,gt⟩ := bracket _ _ _ N G ep.le h bound
  let s := e*L/(2*Q)*(1+e)^i
  have tp := G.trans_le h
  have sp : 0 ≤ s := mul_nonneg G.le (pow_nonneg (by linarith) _)
  refine ⟨s,Or.inr ⟨i,hi,rfl⟩,?_⟩
  refine geometric e (s/t) (F 0) A _ ep.le ((div_le_one tp).mpr lt) ?_ zero (lp.le.trans low) ?_
  · rw [← mul_div_assoc,le_div_iff₀ tp,one_mul]
    exact gt
  · apply le_of_mul_le_mul_right _ tp
    have H := div_mul_cancel₀ s tp.ne'
    linarith only [conc s sp lt,congrArg (fun x => x*A) H,congrArg (fun x => x*F 0) H]

theorem tickApprox {ι : Type} [DecidableEq ι] (s : Finset ι) (x d w : ι → ℝ)
    (j : ι → ℕ) (N : ℕ) (e : ℝ) (ep : 0 ≤ e) (np : 0 < (N:ℝ))
    (size : (s.card:ℝ) ≤ e*N) (budget : ∑ i ∈ s, x i = 1)
    (data : ∀ i ∈ s, 0 ≤ w i ∧ 0 ≤ d i ∧
       (j i:ℝ) ≤ (1+e)*N*x i ∧ (1+e)*N*x i ≤ (j i:ℝ)+1) :
    ∃ k : ι → ℕ, (∑ i ∈ s, k i) = N ∧
      (∑ i ∈ s, w i*((k i:ℝ)/N+d i)^2) ≤ (1+e)^2 * ∑ i ∈ s, w i*(x i+d i)^2 := by
  obtain ⟨k,eq,hk⟩ := trim s j N (ticks s x j N e size budget (fun i hi => (data i hi).2.2.2))
  refine ⟨k,eq,?_⟩
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨wp,dp,bd,_⟩ := data i hi
  have lim : (k i:ℝ)/N ≤ (1+e)*x i := by
    rw [div_le_iff₀ np]
    linarith only [bd,show (k i:ℝ) ≤ j i by exact_mod_cast hk i hi]
  linarith only [mul_le_mul_of_nonneg_left
    (inflate _ _ _ _ ep dp (div_nonneg (Nat.cast_nonneg _) np.le) lim) wp]

-- Scalar containment in coordinates where the incoming ellipsoid is a
-- unit ball and the retained half has first coordinate t <= 0.
theorem idealShape (n t h : ℝ) (dim : 2 ≤ n) (side : t ≤ 0)
    (ball : t^2+h ≤ 1) (orth : 0 ≤ h) :
    ((n+1)*t+1)^2+(n^2-1)*h ≤ n^2 := by
  have k : 0 ≤ n^2-1 := by nlinarith
  have b : -1 ≤ t := by nlinarith
  have v := mul_nonpos_of_nonpos_of_nonneg side (show 0 ≤ t+1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left ball k,
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n+1 by linarith) v]

theorem volumeSlack (n d : ℝ) (dim : 2 ≤ n) (delta : 64*n^2*d=1) :
    -(1/(2*(n+1))) + 3*n*d ≤ -(1/(4*n)) := by
  have u : 0 < n := by linarith
  have v : 0 < n+1 := by linarith
  field_simp
  linarith only [dim,delta,congrArg (fun t => t*n) delta]

namespace Model
variable {X D P Y : Type} (m : Model X D P Y)

def valid (x : X) (R : ℝ) := ∀ d, m.online x d ≤ R*m.offline d
def accepts (x : X) (R : ℝ) := ∀ d p y, m.dual x d p ≤ R*m.ticksCost d y

structure Conditions (e U : ℝ) : Prop where
  ep : 0 < e
  es : e ≤ 1/10
  up : 1 ≤ U
  pos : ∀ d, 0 < m.offline d
  base : ∀ x d, m.offline d ≤ m.online x d
  bound : ∀ x d, m.online x d ≤ U*m.offline d
  weak : ∀ x d p, m.dual x d p ≤ m.online x d
  feasible : ∀ d y, m.offline d ≤ m.ticksCost d y
  prices : ∀ x d, ∃ p, (1-e)*m.online x d ≤ m.dual x d p
  rounded : ∀ d, ∃ y, m.ticksCost d y ≤ (1+e)^2*m.offline d
  convex : ∀ x z d, m.online (m.mix x z) d ≤
    (1-e/U)*m.online x d + e/U*m.online z d

variable {m} {e U : ℝ}

theorem passes (h : m.Conditions e U) (x : X) (R : ℝ) (hr : 0 ≤ R)
    (v : m.valid x R) : m.accepts x R := by
  intro d p y
  exact (h.weak x d p).trans ((v d).trans (mul_le_mul_of_nonneg_left (h.feasible d y) hr))

theorem estimate (h : m.Conditions e U) (x : X) (R : ℝ) (hr : 0 ≤ R)
    (pass : m.accepts x R) (d : D) :
    (1-e)*m.online x d ≤ R*(1+e)^2*m.offline d := by
  obtain ⟨p,hp⟩ := h.prices x d
  obtain ⟨y,hy⟩ := h.rounded d
  linarith only [hp,pass d p y,mul_le_mul_of_nonneg_left hy hr]

theorem thick (h : m.Conditions e U) (x : X) (R r : ℝ)
    (v : m.valid x r) (rr : (1+e)*r ≤ R) (rp : 0 ≤ R) :
    ∀ z, m.accepts (m.mix x z) R := by
  intro z
  apply passes h _ _ rp
  intro d
  have a : 0 < U := by linarith [h.up]
  have b : 0 ≤ e/U := div_nonneg h.ep.le a.le
  have c := mul_le_mul_of_nonneg_left (h.bound z d) b
  rw [← mul_assoc,div_mul_cancel₀ _ a.ne'] at c
  linarith only [h.convex x z d,c,mul_nonneg b ((h.pos d).le.trans (h.base x d)),
    v d,mul_le_mul_of_nonneg_left (h.base x d) h.ep.le,
    mul_le_mul_of_nonneg_left (v d) h.ep.le,mul_le_mul_of_nonneg_right rr (h.pos d).le]

-- Geometry interface. The rank is the number of remaining volume units.
-- A retained point must survive every central cut. A terminal shape is too
-- small to contain even one contracted copy of the feasible simplex.
inductive Exhausted (m : Model X D P Y) (R : ℝ) : (X → Prop) → Prop
  | small {S} (miss : ∀ x, ∃ z, ¬ S (m.mix x z)) : Exhausted m R S
  | cut {S T} (keep : ∀ x, S x → m.accepts x R → T x)
    (tail : Exhausted m R T) : Exhausted m R S

theorem excludes {R : ℝ} {S : X → Prop} (h : Exhausted m R S)
    (x : X) (all : ∀ z, S (m.mix x z)) :
    ¬ ∀ z, m.accepts (m.mix x z) R := by
  intro valid
  induction h with
  | small miss =>
    obtain ⟨z,hz⟩ := miss x
    exact hz (all z)
  | cut keep _ ih => exact ih (fun z => keep _ (all z) (valid z))

def Sound (m : Model X D P Y) (trial : ℝ → Option X) : Prop :=
  ∀ R, 1 ≤ R → match trial R with
    | some x => m.accepts x R
    | none => Exhausted m R (fun _ => True)

def search (trial : ℝ → Option X) (e : ℝ) : ℕ → ℝ → Option (X × ℝ)
  | 0,R => (trial R).map (fun x => (x,R))
  | j+1,R => match trial R with
    | some x => some (x,R)
    | none => search trial e j ((1+e)*R)

theorem run (h : m.Conditions e U) (trial : ℝ → Option X) (safe : m.Sound trial)
    (w : X) (j : ℕ) (R : ℝ) (rp : 1 ≤ R) (finish : (1+e)*U ≤ (1+e)^j*R)
    (start : ∀ z r, m.valid z r → R ≤ (1+e)^2*r) :
    ∃ x t, search trial e j R = some (x,t) ∧ m.accepts x t ∧
      1 ≤ t ∧ ∀ z r, m.valid z r → t ≤ (1+e)^2*r := by
  induction j generalizing R with
  | zero =>
    simp only [pow_zero,one_mul] at finish
    have H := safe R rp
    cases t : trial R with
    | none =>
      rw [t] at H
      exact False.elim (excludes H w (fun _ => trivial)
        (thick h w R U (h.bound w) finish (by linarith)))
    | some x =>
      rw [t] at H
      exact ⟨x,R,by simp [search,t],H,rp,start⟩
  | succ j ih =>
    have H := safe R rp
    cases t : trial R with
    | none =>
      rw [t] at H
      have ep := h.ep
      have next : ∀ z r, m.valid z r → (1+e)*R ≤ (1+e)^2*r := by
        intro z r v
        have a : R < (1+e)*r := lt_of_not_ge (fun bad =>
          excludes H z (fun _ => trivial) (thick h z R r v bad (by linarith)))
        linarith only [mul_le_mul_of_nonneg_left a.le (show 0 ≤ 1+e by linarith)]
      rw [pow_succ,mul_assoc] at finish
      simpa only [search,t] using ih ((1+e)*R) (by nlinarith) finish next
    | some x =>
      rw [t] at H
      exact ⟨x,R,by simp [search,t],H,rp,start⟩

-- J = ceil(1/e), 2^B >= U. The grid requires only J*B increments.
theorem blocks (e : ℝ) (ep : 0 < e) (J B : ℕ) (big : 1 ≤ (J:ℝ)*e) :
    (2:ℝ)^B ≤ (1+e)^(J*B) := by
  have grow (n : ℕ) : 1+(n:ℝ)*e ≤ (1+e)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+e by linarith),
        mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sq_nonneg e)]
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [grow J]) B

theorem theorem5 (h : m.Conditions e U) (trial : ℝ → Option X) (safe : m.Sound trial)
    (w : X) (d0 : D) (J B : ℕ) (big : 1 ≤ (J:ℝ)*e) (ub : U ≤ 2^B) :
    ∃ x t, search trial e (J*B) ((1+e)^2) = some (x,t) ∧
    (∀ d, (1-e)*m.online x d ≤ t*(1+e)^2*m.offline d) ∧
    (∀ z r, m.valid z r → t ≤ (1+e)^2*r ∧ m.valid x ((1+10*e)*r)) := by
  have ep := h.ep
  have A : 1 ≤ 1+e := by linarith
  have C : 1+e ≤ (1+e)^2 := by nlinarith
  have H := ub.trans (blocks e ep J B big)
  have f : (1+e)*U ≤ (1+e)^(J*B)*(1+e)^2 := by
    rw [mul_comm (1+e) U]
    exact mul_le_mul H C (by linarith) (by linarith [h.up])
  have lower (z : X) (r : ℝ) (v : m.valid z r) : 1 ≤ r := by
    apply le_of_mul_le_mul_right _ (h.pos d0)
    rw [one_mul]
    exact (h.base z d0).trans (v d0)
  obtain ⟨x,t,eq,p,tp,E⟩ := run h trial safe w (J*B) _ (A.trans C) f
    (fun z r v => by nlinarith [mul_le_mul_of_nonneg_left (lower z r v) (sq_nonneg (1+e))])
  have G := estimate h x t (by linarith) p
  refine ⟨x,t,eq,G,?_⟩
  intro z r v
  refine ⟨E z r v,?_⟩
  intro d
  apply le_of_mul_le_mul_left _ (show 0 < 1-e by linarith [h.es])
  have pos := h.pos d
  have mul := mul_le_mul_of_nonneg_right (E z r v) (sq_nonneg (1+e))
  have L := mul_le_mul_of_nonneg_right (loss e ep.le h.es) (show 0 ≤ r by linarith [lower z r v])
  linarith only [G d,mul_le_mul_of_nonneg_right mul pos.le,mul_le_mul_of_nonneg_right L pos.le]

-- Derive the two discretization assumptions from continuous dual data
-- and comparator schedules. The budget coordinate for early flow is
-- included among the slots. The weights include the Q^2 normalization.
structure Grids (m : Model X D P Y) (e U : ℝ) (ι : Type) [Fintype ι] where
  ep : 0 < e
  es : e ≤ 1/10
  up : 1 ≤ U
  pos : ∀ d, 0 < m.offline d
  base : ∀ x d, m.offline d ≤ m.online x d
  bound : ∀ x d, m.online x d ≤ U*m.offline d
  weak : ∀ x d p, m.dual x d p ≤ m.online x d
  feasible : ∀ d y, m.offline d ≤ m.ticksCost d y
  convex : ∀ x z d, m.online (m.mix x z) d ≤
    (1-e/U)*m.online x d + e/U*m.online z d
  L : ℝ
  Q : ℝ
  pSteps : ℕ
  F : X → D → ℝ → ℝ
  opt : X → D → ℝ
  lp : 0 < L
  qp : 0 < Q
  lower : ∀ x d, L ≤ m.online x d
  zero : ∀ x d, 0 ≤ F x d 0
  cap : ∀ x d, opt x d ≤ e*L/(2*Q)*(1+e)^pSteps
  lipschitz : ∀ x d, m.online x d ≤ F x d 0 + 2*opt x d*Q
  conc : ∀ x d s, 0 ≤ s → s ≤ opt x d →
    opt x d*F x d s ≥ s*m.online x d+(opt x d-s)*F x d 0
  priceIndex : ∀ s, (s=0 ∨ ∃ i : ℕ, i ≤ pSteps ∧ s=e*L/(2*Q)*(1+e)^i) →
    ∃ p, ∀ x d, m.dual x d p = F x d s
  N : ℕ
  np : 0 < (N:ℝ)
  size : ((univ : Finset ι).card:ℝ) ≤ e*N
  schedule : D → ι → ℝ
  shift : D → ι → ℝ
  weight : ι → ℝ
  floors : D → ι → ℕ
  budget : ∀ d, ∑ i, schedule d i = 1
  data : ∀ d i, 0 ≤ weight i ∧ 0 ≤ shift d i ∧
       (floors d i:ℝ) ≤ (1+e)*N*schedule d i ∧
       (1+e)*N*schedule d i ≤ (floors d i:ℝ)+1
  exactCost : ∀ d, m.offline d = ∑ i, weight i*(schedule d i+shift d i)^2
  tickIndex : ∀ k : ι → ℕ, (∑ i, k i) = N →
    ∃ y, ∀ d, m.ticksCost d y = ∑ i, weight i*((k i:ℝ)/N+shift d i)^2

theorem discretize {ι : Type} [Fintype ι] [DecidableEq ι] (g : m.Grids e U ι) :
    m.Conditions e U := by
  refine ⟨g.ep,g.es,g.up,g.pos,g.base,g.bound,g.weak,g.feasible,?_,?_,g.convex⟩
  · intro x d
    obtain ⟨s,S,G⟩ := gridApprox g.L g.Q _ e (g.opt x d) g.pSteps (g.F x d)
      g.lp g.qp g.ep (g.lower x d) (g.zero x d) (g.cap x d) (g.lipschitz x d) (g.conc x d)
    obtain ⟨p,hp⟩ := g.priceIndex s S
    exact ⟨p,by rw [hp]; exact G⟩
  · intro d
    obtain ⟨k,B,H⟩ := tickApprox univ (g.schedule d) (g.shift d) g.weight (g.floors d)
      g.N e g.ep.le g.np g.size (g.budget d) (fun i _ => g.data d i)
    obtain ⟨y,hy⟩ := g.tickIndex k B
    exact ⟨y,by rw [hy,g.exactCost]; exact H⟩

-- A genuine finite traversal is enough. If its shape log-volume
-- decreases by at least delta per step and every contracted copy needs
-- at least the threshold, the final shape cannot contain any such copy.
theorem exhaustionByVolume (R delta minimum : ℝ)
    (sets : ℕ → X → Prop) (logVol : ℕ → ℝ) (N : ℕ)
    (init : ∀ x, sets 0 x)
    (retained : ∀ i, i < N → ∀ x, sets i x → m.accepts x R → sets (i+1) x)
    (shrink : ∀ i, i < N → logVol (i+1) ≤ logVol i-delta)
    (room : ∀ x, (∀ z, sets N (m.mix x z)) → minimum ≤ logVol N)
    (limit : logVol 0 - N*delta < minimum) :
    Exhausted m R (fun _ => True) := by
  classical
  have fall (i : ℕ) (u : i ≤ N) : logVol i ≤ logVol 0-i*delta := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega),shrink i (by omega)]
  have tail : Exhausted m R (sets N) := by
    apply Exhausted.small
    intro x
    by_contra h
    have q := room x (fun z => Classical.byContradiction (fun g => h ⟨z,g⟩))
    linarith only [q,limit,fall N le_rfl]
  have back (j : ℕ) (u : j ≤ N) : Exhausted m R (sets (N-j)) := by
    induction j with
    | zero => simpa using tail
    | succ j ih =>
      apply Exhausted.cut (retained (N-(j+1)) (by omega))
      rw [show N-(j+1)+1=N-j by omega]
      exact ih (by omega)
  exact Exhausted.cut (fun x _ _ => init x) (by simpa using back N le_rfl)

-- Fixed-plan ratio estimate as a separate instantiation of the search.
theorem fixedPlan (h : m.Conditions e U) (x : X) (R : ℝ)
    (test : m.accepts x R) (rp : 1 ≤ R)
    (prev : R ≤ 1+e ∨ ¬ m.accepts x (R/(1+e))) :
    (∀ d, (1-e)*m.online x d ≤ R*(1+e)^2*m.offline d) ∧
    (∀ r, 1 ≤ r → m.valid x r → R ≤ (1+e)*r) := by
  refine ⟨estimate h x R (by linarith) test,?_⟩
  intro r rr valid
  have p := h.ep
  rcases prev with a|a
  · nlinarith
  by_contra bad
  have P : 0 < 1+e := by linarith
  have q : r ≤ R/(1+e) := (le_div_iff₀ P).mpr (by linarith)
  apply a
  exact passes h x _ (by linarith) (fun d =>
    (valid d).trans (mul_le_mul_of_nonneg_right q (h.pos d).le))

theorem policyFromGrids {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : m.Grids e U ι) (trial : ℝ → Option X) (safe : m.Sound trial)
    (w : X) (d0 : D) (J B : ℕ) (big : 1 ≤ (J:ℝ)*e) (ub : U ≤ 2^B) :
    ∃ x t, search trial e (J*B) ((1+e)^2) = some (x,t) ∧
    (∀ d, (1-e)*m.online x d ≤ t*(1+e)^2*m.offline d) ∧
    (∀ z r, m.valid z r → t ≤ (1+e)^2*r ∧ m.valid x ((1+10*e)*r)) :=
  theorem5 (discretize g) trial safe w d0 J B big ub

end Model
end Scheme
#print axioms Scheme.ticks
#print axioms Scheme.inflate
#print axioms Scheme.geometric
#print axioms Scheme.nearZero
#print axioms Scheme.cut
#print axioms Scheme.sandwich
#print axioms Scheme.loss
#print axioms Scheme.trim
#print axioms Scheme.saddle
#print axioms Scheme.normalAtClip
#print axioms Scheme.bracket
#print axioms Scheme.gridApprox
#print axioms Scheme.tickApprox
#print axioms Scheme.idealShape
#print axioms Scheme.volumeSlack
#print axioms Scheme.Model.passes
#print axioms Scheme.Model.estimate
#print axioms Scheme.Model.thick
#print axioms Scheme.Model.excludes
#print axioms Scheme.Model.run
#print axioms Scheme.Model.blocks
#print axioms Scheme.Model.theorem5
#print axioms Scheme.Model.discretize
#print axioms Scheme.Model.exhaustionByVolume
#print axioms Scheme.Model.fixedPlan
#print axioms Scheme.Model.policyFromGrids
namespace Scheme
noncomputable section
def maxPrefix (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0
  | n+1 => max (maxPrefix g n) (g (n+1))

theorem prefixMax (g : ℕ → ℝ) (n : ℕ) :
    (∀ j, j ≤ n → g j ≤ maxPrefix g n) ∧
    ∃ j, j ≤ n ∧ g j = maxPrefix g n := by
  induction n with
  | zero =>
    constructor
    · intro j h
      rw [show j=0 by omega,maxPrefix]
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    rw [maxPrefix]
    constructor
    · intro j h
      rcases Nat.eq_or_lt_of_le h with eq|lt
      · rw [eq]; exact le_max_right _ _
      exact (ih.1 j (by omega)).trans (le_max_left _ _)
    rcases le_total (g (n+1)) (maxPrefix g n) with a|a
    · obtain ⟨j,l,e⟩ := ih.2
      exact ⟨j,by omega,by rw [max_eq_left a,e]⟩
    exact ⟨n+1,le_rfl,(max_eq_right a).symm⟩

structure Row where
  allowed : ℝ → Prop
  value : ℕ → ℝ → ℝ
  arg : ℕ → ℝ
  ok : ∀ j, allowed (arg j)
  best : ∀ j d, allowed d → value j d ≤ value j (arg j)

def DP (early : ℕ → ℝ) : List Row → ℕ → ℝ
  | [], n => early n
  | r :: rs, n => maxPrefix (fun j => r.value j (r.arg j)+DP early rs (n-j)) n

inductive Path (early : ℕ → ℝ) : List Row → ℕ → ℝ → Prop
  | nil (n) : Path early [] n (early n)
  | cons {r : Row} {rs n j d x} (b : j ≤ n) (a : r.allowed d)
      (next : Path early rs (n-j) x) : Path early (r :: rs) n (r.value j d+x)

theorem dpExact (early : ℕ → ℝ) (rs : List Row) (n : ℕ) :
    Path early rs n (DP early rs n) ∧
    ∀ x, Path early rs n x → x ≤ DP early rs n := by
  induction rs generalizing n with
  | nil =>
    constructor
    · exact Path.nil n
    intro x h
    cases h
    exact le_rfl
  | cons r rs ih =>
    rw [DP]
    obtain ⟨le,⟨j,b,e⟩⟩ := prefixMax (fun i => r.value i (r.arg i)+DP early rs (n-i)) n
    constructor
    · rw [← e]
      exact Path.cons b (r.ok j) (ih (n-j)).1
    intro x h
    cases h with
    | @cons _ _ _ i d y bi a tail =>
      exact (add_le_add (r.best i d a) ((ih _).2 y tail)).trans (le i bi)

def response (w k l v d : ℝ) := max 0 ((l+k*v-w*d)/(w+k))
theorem responseKKT (w k l v d : ℝ) (hw : 0 < w) (hk : 0 ≤ k) :
    let r := response w k l v d
    0 ≤ r ∧ 0 ≤ w*(r+d)+k*(r-v)-l ∧ (w*(r+d)+k*(r-v)-l)*r=0 := by
  have p : 0 < w+k := by linarith
  let y := (l+k*v-w*d)/(w+k)
  have e : y*(w+k)=l+k*v-w*d := div_mul_cancel₀ _ p.ne'
  refine ⟨le_max_left _ _,?_⟩
  unfold response
  rcases le_total y 0 with b|b
  · rw [max_eq_left b]
    constructor
    · linarith only [e,mul_nonpos_of_nonpos_of_nonneg b p.le]
    ring
  rw [max_eq_right b]
  rw [show w*(y+d)+k*(y-v)-l=0 by linarith only [e]]
  simp

def demand (M w k l v x R : ℝ) :=
  min M (max 0 ((l+k*v-R*(w+k)*x)/(w+(R-1)*(w+k))))

theorem demandOpt (M w k l v x R D : ℝ) (hw : 0 < w) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hx : 0 ≤ x) (hR : 1 ≤ R)
    (hD : 0 ≤ D) (hm : D ≤ M) :
    let d := demand M w k l v x R
    term w k l D v (response w k l v D) x R ≤
      term w k l d v (response w k l v d) x R := by
  let d := demand M w k l v x R
  let r := (l+k*v-w*d)/(w+k)
  obtain ⟨rp,_,_,eq,norm⟩ := normalAtClip M w k l v x R D hw hk hl hv hx hR hD hm
  have pos : 0 ≤ r := rp
  have e : response w k l v d = r := max_eq_right pos
  obtain ⟨_,feas,comp⟩ := responseKKT w k l v D hw hk
  have h := cut w k l D v (response w k l v D) v r hw.le hk pos feas comp
  have eq' : w*(r+d)+k*(r-v)-l=0 := eq
  have s := (saddle w k l v x R d r D r hw hk hR pos (le_of_eq eq'.symm)
    (by rw [eq',zero_mul]) norm).1
  change _ ≤ term w k l d v (response w k l v d) x R
  rw [e]
  unfold term at s ⊢
  linarith only [s,h]

def physicalRow (M w k l v step R : ℝ) (hm : 0 ≤ M) (hw : 0 < w) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hs : 0 ≤ step) (hr : 1 ≤ R) : Row where
  allowed d := 0 ≤ d ∧ d ≤ M
  value j d := term w k l d v (response w k l v d) (j*step) R
  arg j := demand M w k l v (j*step) R
  ok _ := ⟨le_min hm (le_max_left _ _),min_le_left _ _⟩
  best j d h := demandOpt M w k l v _ R d hw hk hl hv
    (mul_nonneg (Nat.cast_nonneg j) hs) hr h.1 h.2
end
end Scheme
#print axioms Scheme.prefixMax
#print axioms Scheme.dpExact
#print axioms Scheme.responseKKT
#print axioms Scheme.demandOpt
#print axioms Scheme.physicalRow
