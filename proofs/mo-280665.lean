import OMAStatements.S_mo_280665
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# A uniform gap for the two coprime transvection coefficients

MathOverflow 280665, https://mathoverflow.net/questions/280665
Credit: @bdilouya

Compare the first degrees at which a torus coordinate crosses a decreasing
threshold on positive-degree monomials in p and q. Three disjoint copies
control each half of the comparison. The shifts use one and two factors,
respectively. Only a fixed number of shears is needed. The starting point
is related to Kassabov's first-nonzero-degree argument in arXiv:math/0502237,
Lemma 2.7. Here the shrinking thresholds remove the need for unit shears.

The spectral argument uses Gelfand duality and Riesz representation for a
vector state. The last step uses opposite fixed spaces, block elements and
a signed swap, following the moves of Mimura's alternative proof for
elementary groups (RIMS Kokyuroku 2062, article 10). The estimates below
are quantitative within the given representation. Elementary generation
is proved by reducing integral columns by the Euclidean algorithm.
-/

/- Escape -/
/- Arithmetic for the first threshold crossing on the dual circle. -/
noncomputable section
namespace CoprimeShears
open Filter Topology
abbrev T := AddCircle (1 : ℝ)

lemma norm_zsmul_exact (a : ℤ) (x : T) (h : |(a : ℝ)| * ‖x‖ ≤ 1/2) :
    ‖a • x‖ = |(a : ℝ)| * ‖x‖ := by
  obtain ⟨u⟩ := x
  change |(a : ℝ)| * ‖(u : T)‖ ≤ 1/2 at h
  change ‖a • (u : T)‖ = |(a : ℝ)| * ‖(u : T)‖
  let v : ℝ := u - round u
  have hv : (v : T) = (u : T) := by
    have hz : ((round u : ℝ) : T) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round u, by simp [zsmul_eq_mul]⟩
    simp [v, hz]
  have he : ‖(u : T)‖ = |v| := by simp [v, AddCircle.norm_eq]
  rw [he] at h ⊢
  rw [← hv, ← AddCircle.coe_zsmul, zsmul_eq_mul, ← abs_mul]
  exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa [abs_mul] using h)

def tau (n : ℕ) : ℝ := (1/2 : ℝ)^n / 512

lemma tau_pos (n : ℕ) : 0 < tau n := by unfold tau; positivity

lemma tau_le (n : ℕ) : tau n ≤ 1/512 := by
  exact div_le_div_of_nonneg_right
    (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

lemma tau_succ (n : ℕ) : tau n = 2*tau (n+1) := by
  unfold tau
  rw [pow_succ]
  ring

lemma tau_lim : Tendsto tau atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).div_const 512
  unfold tau
  simpa using h

def Word (p q : ℤ) : ℕ → ℤ → Prop
  | 0, w => w = 1
  | n+1, w => ∃ u r : ℤ, (u = p ∨ u = q) ∧ Word p q n r ∧ w = u*r

lemma word_pow {p q r : ℤ} (hr : r = p ∨ r = q) (n : ℕ) :
    Word p q n (r^n) := by
  induction n with
  | zero => simp [Word]
  | succ n ih => exact ⟨r,r^n,hr,ih,pow_succ' r n⟩

def Cross (p q : ℤ) (x : T) (n : ℕ) : Prop :=
  0 < n ∧ ∃ w, Word p q n w ∧ tau n < ‖w • x‖

lemma killed_by_power (r : ℤ) (x : T)
    (h : ∀ n : ℕ, 0 < n → ‖(r^n) • x‖ ≤ tau n) :
    ∃ n : ℕ, (r^n) • x = 0 := by
  by_cases hr : r = 0
  · exact ⟨1, by simp [hr]⟩
  have h1 : 1 ≤ |(r : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hr)
  have hlim : Tendsto (fun n ↦ |(r : ℝ)| * tau n) atTop (𝓝 0) := by
    simpa using tau_lim.const_mul |(r : ℝ)|
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 1/2)))
  have step (n : ℕ) (hn : N+1 ≤ n) :
      ‖(r^n) • x‖ ≤ ‖(r^(n+1)) • x‖ := by
    have hsmall : |(r : ℝ)| * ‖(r^n) • x‖ ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (h n (by omega)) (abs_nonneg _)).trans
        (hN n (by omega)).le
    rw [pow_succ', mul_smul, norm_zsmul_exact _ _ hsmall]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  refine ⟨N+1, norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
  by_contra! hpos
  obtain ⟨n,hn,hlt⟩ := ((eventually_ge_atTop (N+1)).and
    (tau_lim.eventually (gt_mem_nhds hpos))).exists
  have hmono : ‖(r^(N+1)) • x‖ ≤ ‖(r^n) • x‖ := by
    clear hlt
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (step k hk)
  exact hlt.not_ge (hmono.trans (h n (by omega)))

theorem escape {p q : ℤ} (hcop : IsCoprime p q) {x : T} (hx : x ≠ 0) :
    ∃ n, Cross p q x n := by
  by_contra hn
  have hsm (r : ℤ) (hr : r = p ∨ r = q) (n : ℕ) (h : 0 < n) :
      ‖(r^n) • x‖ ≤ tau n := by
    by_contra! hlt
    exact hn ⟨n,h,_,word_pow hr n,hlt⟩
  obtain ⟨i,hi⟩ := killed_by_power p x (hsm p (Or.inl rfl))
  obtain ⟨j,hj⟩ := killed_by_power q x (hsm q (Or.inr rfl))
  obtain ⟨a,b,h⟩ := hcop.pow (m := i) (n := j)
  apply hx
  calc
    x = (1 : ℤ) • x := by simp
    _ = (a*p^i + b*q^j) • x := by rw [h]
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, hi, hj]; simp

end CoprimeShears
end

/- Separation -/
/- The separation witnesses are chosen from a fixed family of sixteen pairs.
   Constants and signs work without lower bounds on either generator. -/

noncomputable section
namespace CoprimeShears

def Prior (p q : ℤ) (n : ℕ) (y : T) : Prop :=
  ∀ k, 0 < k → k < n → ∀ r, Word p q k r → ‖r • y‖ ≤ tau k

def First (p q : ℤ) (n : ℕ) (x : T) : Prop :=
  Cross p q x n ∧ Prior p q n x

theorem first_unique {p q : ℤ} {x : T} {n m : ℕ} (hn : First p q n x)
    (hm : First p q m x) : n = m := by
  obtain ⟨⟨hnp,u,hu,hux⟩,hn⟩ := hn
  obtain ⟨⟨hmp,v,hv,hvx⟩,hm⟩ := hm
  exact le_antisymm (le_of_not_gt fun h ↦ hvx.not_ge (hn m hmp h v hv))
    (le_of_not_gt fun h ↦ hux.not_ge (hm n hnp h u hu))

theorem exists_first {p q : ℤ} (hc : IsCoprime p q) {x : T} (hx : x ≠ 0) :
    ∃ n, First p q n x := by
  classical
  have hex := escape hc hx
  refine ⟨Nat.find hex,Nat.find_spec hex, ?_⟩
  intro k hk hkn r hr
  exact le_of_not_gt fun h ↦ Nat.find_min hex hkn ⟨hk,r,hr,h⟩

def Far (p q : ℤ) (n : ℕ) (x : T) : Prop :=
  ∃ k, 0 < k ∧ k < n ∧ ∃ r, Word p q k r ∧ 2 * tau k < ‖r • x‖

lemma Far.ne_sub {p q : ℤ} {n : ℕ} {z y y' : T} (hf : Far p q n z)
    (hy : Prior p q n y) (hy' : Prior p q n y') : z ≠ y - y' := by
  rintro rfl
  obtain ⟨k,hk,hkn,r,hr,hgt⟩ := hf
  rw [smul_sub] at hgt
  exact hgt.not_ge ((norm_sub_le _ _).trans (by linarith [hy k hk hkn r hr,hy' k hk hkn r hr]))

abbrev Label := Bool × Bool × Bool × Bool
def pick (p q : ℤ) (i : Bool) : ℤ := if i then p else q
def amp (c : ℤ) (i : Bool) : ℤ := if i then c else 1
def shiftA (p q : ℤ) (i : Label) : ℤ := amp 4 i.2.2.1 * pick p q i.1
def shiftB (p q : ℤ) (i : Label) : ℤ :=
  amp 16 i.2.2.2 * (pick p q i.1 * pick p q i.2.1)

lemma pick_exists {p q u : ℤ} (h : u = p ∨ u = q) : ∃ i, pick p q i = u := by
  rcases h with rfl | rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

def Valid (p q : ℤ) (n : ℕ) (i : Label) (x : T) : Prop :=
  Far p q n (shiftA p q i • x) ∧ Far p q n (shiftB p q i • x) ∧
    Far p q n ((shiftB p q i - shiftA p q i) • x)

lemma amplify {n : ℕ} {z : T} (hz : tau n < ‖z‖) (c : ℤ) (hc : c = 4 ∨ c = 16) :
    ∃ i, (c : ℝ) * tau n < ‖amp c i • z‖ := by
  by_cases h : (c : ℝ) * tau n < ‖z‖
  · exact ⟨false, by simpa [amp]⟩
  refine ⟨true, ?_⟩
  change (c : ℝ) * tau n < ‖c • z‖
  have hsmall : |(c : ℝ)| * ‖z‖ ≤ 1/2 := by
    rcases hc with rfl | rfl <;> norm_num at h ⊢ <;> linarith [tau_le n]
  rw [norm_zsmul_exact _ _ hsmall]
  rcases hc with rfl | rfl <;> norm_num <;> linarith

theorem valid_exists {p q : ℤ} {n : ℕ} {x : T} (h : First p q n x) (hn : 3 ≤ n) :
    ∃ i, Valid p q n i x := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  obtain ⟨⟨_,w,hw,hwx⟩,hp⟩ := h
  obtain ⟨u,s,hu,hs,rfl⟩ := hw
  obtain ⟨v,r,hv,hr,rfl⟩ := hs
  obtain ⟨i,hi⟩ := pick_exists hu
  obtain ⟨j,hj⟩ := pick_exists hv
  obtain ⟨a,ha⟩ := amplify hwx 4 (Or.inl rfl)
  obtain ⟨b,hb⟩ := amplify hwx 16 (Or.inr rfl)
  norm_num at ha hb
  have h1 := tau_succ k
  have h2 := tau_succ (k+1)
  have h3 := tau_pos (k+2)
  have hur : Word p q (k+1) (u*r) := ⟨u,r,hu,hr,rfl⟩
  have hvr : Word p q (k+1) (v*r) := ⟨v,r,hv,hr,rfl⟩
  have hsmall : ‖r • ((amp 4 a * u) • x)‖ ≤ 8 * tau (k+2) := by
    rw [← mul_smul, show r*(amp 4 a*u) = amp 4 a*(u*r) by ring, mul_smul]
    have haux := hp (k+1) (by omega) (by omega) _ hur
    apply (norm_zsmul_le _ _).trans
    cases a <;> norm_num [amp, Int.norm_eq_abs] <;> linarith
  have hbig : 16 * tau (k+2) < ‖r • ((amp 16 b * (u*v)) • x)‖ := by
    rw [← mul_smul, show r*(amp 16 b*(u*v)) = amp 16 b*(u*(v*r)) by ring, mul_smul]
    exact hb
  refine ⟨(i,j,a,b), ?_⟩
  simp only [Valid,shiftA,shiftB,hi,hj]
  refine ⟨⟨k+1,by omega,by omega,v*r,hvr,?_⟩,⟨k,by omega,by omega,r,hr,?_⟩,
    ⟨k,by omega,by omega,r,hr,?_⟩⟩
  · rw [← mul_smul, show v*r*(amp 4 a*u) = amp 4 a*(u*(v*r)) by ring, mul_smul]
    linarith
  · linarith
  · rw [sub_smul,smul_sub]
    apply lt_of_lt_of_le _ (norm_sub_norm_le _ _)
    linarith

end CoprimeShears
end

/- Partition -/
/- A partition of the first-crossing region with at most sixteen nonempty pieces. -/
noncomputable section
namespace CoprimeShears
open Set MeasureTheory

def orderLabel := Fintype.equivFin Label

def Selected (p q : ℤ) (n : ℕ) (i : Label) (x : T) : Prop :=
  Valid p q n i x ∧ ∀ j, orderLabel j < orderLabel i → ¬Valid p q n j x

lemma selected_unique {p q : ℤ} {n : ℕ} {x : T} {i j : Label}
    (hi : Selected p q n i x) (hj : Selected p q n j x) : i = j := by
  apply orderLabel.injective
  exact le_antisymm (le_of_not_gt fun h ↦ hi.2 j h hj.1)
    (le_of_not_gt fun h ↦ hj.2 i h hi.1)

lemma selected_exists {p q : ℤ} {n : ℕ} {x : T} (h : First p q n x) (hn : 3 ≤ n) :
    ∃ i, Selected p q n i x := by
  let s := {i | Valid p q n i x}
  have hs : s.Nonempty := valid_exists h hn
  let wf := InvImage.wf orderLabel wellFounded_lt
  exact ⟨wf.min s hs,wf.min_mem s hs, fun _ hlt hj ↦ wf.not_lt_min s hj hlt⟩

def Stratum (p q : ℤ) (n : ℕ) (i : Label) (x : T) : Prop :=
  3 ≤ n ∧ First p q n x ∧ Selected p q n i x

lemma Stratum.ne_zero {p q : ℤ} {n : ℕ} {x : T} {i : Label}
    (h : Stratum p q n i x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨_,w,_,hgt⟩ := h.2.1.1
  simp only [smul_zero,norm_zero] at hgt
  exact (tau_pos n).not_ge hgt.le

variable {X : Type*}

def Bucket (p q : ℤ) (x : X → T) (i : Label) : Set X :=
  {z | ∃ n, Stratum p q n i (x z)}

def Piece (p q : ℤ) (x y : X → T) (i : Label) : Set X :=
  {z | ∃ n, Stratum p q n i (x z) ∧ Prior p q n (y z)}

def Region (p q : ℤ) (x y : X → T) : Set X := ⋃ i, Piece p q x y i

lemma bucket_disjoint (p q : ℤ) (x : X → T) :
    Pairwise (Function.onFun Disjoint (Bucket p q x)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨n,_,hn,hi⟩ ⟨m,_,hm,hj⟩
  obtain rfl := first_unique hn hm
  exact hij (selected_unique hi hj)

lemma region_coverage {p q : ℤ} (hc : IsCoprime p q) {x y : X → T} {z : X}
    (hnz : x z ≠ 0 ∨ y z ≠ 0) (hx : Prior p q 3 (x z)) (hy : Prior p q 3 (y z)) :
    z ∈ Region p q x y ∪ Region p q y x := by
  have covered {a b : X → T} {n : ℕ} (ha : First p q n (a z))
      (ha' : Prior p q 3 (a z)) (hb : Prior p q n (b z)) : z ∈ Region p q a b := by
    obtain ⟨hnp,w,hw,hgt⟩ := ha.1
    have hn : 3 ≤ n := le_of_not_gt fun h ↦ hgt.not_ge (ha' n hnp h w hw)
    obtain ⟨i,hi⟩ := selected_exists ha hn
    exact mem_iUnion.mpr ⟨i,n,⟨hn,ha,hi⟩,hb⟩
  have zeroPrior (n : ℕ) : Prior p q n 0 := by
    intro k _ _ w _
    simpa using (tau_pos k).le
  by_cases hzx : x z = 0
  · obtain ⟨n,hn⟩ := exists_first hc (hnz.resolve_left (not_not.mpr hzx))
    exact Or.inr (covered hn hy (hzx.symm ▸ zeroPrior n))
  obtain ⟨n,hn⟩ := exists_first hc hzx
  by_cases hzy : y z = 0
  · exact Or.inl (covered hn hx (hzy.symm ▸ zeroPrior n))
  obtain ⟨m,hm⟩ := exists_first hc hzy
  rcases le_total n m with h | h
  · exact Or.inl (covered hn hx fun k hk hkn ↦ hm.2 k hk (hkn.trans_le h))
  · exact Or.inr (covered hm hy fun k hk hkm ↦ hn.2 k hk (hkm.trans_le h))

section Borel
variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {x y : X → T} {p q : ℤ} {n : ℕ} {i : Label}

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
lemma predImp {P : Prop} {f : X → Prop} (hf : MeasurableSet {z | f z}) :
    MeasurableSet {z | P → f z} := by
  by_cases hp : P
  · simpa only [hp,true_implies]
  · simp [hp]

lemma measurablePrior (hx : Continuous x) : MeasurableSet {z | Prior p q n (x z)} := by
  unfold Prior
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k ↦ predImp (predImp ?_)
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun w ↦ predImp
    ((isClosed_le (hx.zsmul w).norm continuous_const).measurableSet)

lemma measurableFirst (hx : Continuous x) : MeasurableSet {z | First p q n (x z)} := by
  unfold First Cross
  rw [Set.ofPred_and,Set.ofPred_and,Set.ofPred_exists]
  refine ((MeasurableSet.const _).inter (MeasurableSet.iUnion fun w ↦ ?_)).inter (measurablePrior hx)
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter ((isOpen_lt continuous_const (hx.zsmul w).norm).measurableSet)

lemma measurableFar (hx : Continuous x) : MeasurableSet {z | Far p q n (x z)} := by
  unfold Far
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun k ↦ ?_
  rw [Set.ofPred_and,Set.ofPred_and,Set.ofPred_exists]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun w ↦ (MeasurableSet.const _).inter
      ((isOpen_lt continuous_const (hx.zsmul w).norm).measurableSet)))

lemma measurableValid (hx : Continuous x) : MeasurableSet {z | Valid p q n i (x z)} := by
  unfold Valid
  rw [Set.ofPred_and,Set.ofPred_and]
  exact (measurableFar (hx.zsmul _)).inter
    ((measurableFar (hx.zsmul _)).inter (measurableFar (hx.zsmul _)))

lemma measurableStratum (hx : Continuous x) :
    MeasurableSet {z | Stratum p q n i (x z)} := by
  unfold Stratum Selected
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (MeasurableSet.const _).inter ((measurableFirst hx).inter
    ((measurableValid hx).inter (MeasurableSet.iInter fun j ↦ ?_)))
  exact MeasurableSet.iInter fun _ ↦ (measurableValid (p:=p) (q:=q) (n:=n) (i:=j) hx).compl

lemma measurableBucket (hx : Continuous x) : MeasurableSet (Bucket p q x i) := by
  unfold Bucket
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun _ ↦ measurableStratum hx

lemma measurablePiece (hx : Continuous x) (hy : Continuous y) :
    MeasurableSet (Piece p q x y i) := by
  unfold Piece
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n ↦ ?_
  rw [Set.ofPred_and]
  exact (measurableStratum hx).inter (measurablePrior hy)

end Borel
end CoprimeShears
end

/- Mass -/
/- The measure estimate does not require a spectral projection onto the invariant space.
   It bounds the mass off the trivial character directly. -/
noncomputable section
namespace CoprimeShears
open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X] {p q : ℤ} {x y : X → T}

def ShearBound (μ : Measure X) (x y : X → T) (a : ℤ) (e : ℝ) : Prop :=
  ∃ f : X → X, Measurable f ∧ (∀ z, x (f z) = x z) ∧ (∀ z, y (f z) = y z + a • x z) ∧
    ∀ s : Set X, MeasurableSet s → μ.real s ≤ μ.real (f ⁻¹' s) + e

def Shears (μ : Measure X) (p q : ℤ) (x y : X → T) (e : ℝ) : Prop :=
  ∀ i, ShearBound μ x y (shiftA p q i) e ∧ ShearBound μ x y (shiftB p q i) e

def Active (x y : X → T) : Set X := {z | x z ≠ 0 ∨ y z ≠ 0}

omit [MeasurableSpace X] in
lemma preimage_disjoint {i : Label} {a : ℤ} {f : X → X}
    (h : ∀ n z, Stratum p q n i z → Far p q n (a • z))
    (hx : ∀ z, x (f z) = x z) (hy : ∀ z, y (f z) = y z + a • x z) :
    Disjoint (Piece p q x y i) (f ⁻¹' Piece p q x y i) := by
  apply disjoint_left.mpr
  rintro z ⟨n,hn,hs⟩ ⟨m,hm,ht⟩
  rw [hx] at hm
  obtain rfl := first_unique hn.2.1 hm.2.1
  exact (h n _ hn).ne_sub ht hs (by rw [hy,add_sub_cancel_left])

omit [MeasurableSpace X] in
lemma preimages_disjoint {i : Label} {f g : X → X}
    (hfx : ∀ z, x (f z) = x z) (hfy : ∀ z, y (f z) = y z + shiftA p q i • x z)
    (hgx : ∀ z, x (g z) = x z) (hgy : ∀ z, y (g z) = y z + shiftB p q i • x z) :
    Disjoint (f ⁻¹' Piece p q x y i) (g ⁻¹' Piece p q x y i) := by
  apply disjoint_left.mpr
  rintro z ⟨n,hn,hs⟩ ⟨m,hm,ht⟩
  rw [hfx] at hn
  rw [hgx] at hm
  obtain rfl := first_unique hn.2.1 hm.2.1
  exact hn.2.2.1.2.2.ne_sub ht hs (by rw [hgy,hfy,sub_smul,add_sub_add_left_eq_sub])

variable [TopologicalSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {e : ℝ}

lemma piece_mass (hx : Continuous x) (hy : Continuous y)
    (hs : Shears μ p q x y e) (i : Label) :
    3 * μ.real (Piece p q x y i) ≤ μ.real (Bucket p q x i) + 2 * e := by
  obtain ⟨⟨f,hf,hfx,hfy,hfm⟩,⟨g,hg,hgx,hgy,hgm⟩⟩ := hs i
  let S := Piece p q x y i
  have hm : MeasurableSet S := measurablePiece hx hy
  have hf' := hfm S hm
  have hg' := hgm S hm
  have hf0 : Disjoint S (f ⁻¹' S) :=
    preimage_disjoint (fun _ _ h ↦ h.2.2.1.1) hfx hfy
  have hg0 : Disjoint S (g ⁻¹' S) :=
    preimage_disjoint (fun _ _ h ↦ h.2.2.1.2.1) hgx hgy
  have hfg : Disjoint (f ⁻¹' S) (g ⁻¹' S) := preimages_disjoint hfx hfy hgx hgy
  have hsub : S ∪ (f ⁻¹' S ∪ g ⁻¹' S) ⊆ Bucket p q x i := by
    rintro z (⟨n,hn,_⟩ | ⟨n,hn,_⟩ | ⟨n,hn,_⟩)
    · exact ⟨n,hn⟩
    · exact ⟨n,by rwa [hfx] at hn⟩
    · exact ⟨n,by rwa [hgx] at hn⟩
  have hle := measureReal_mono (μ:=μ) hsub
  rw [measureReal_union (disjoint_union_right.mpr ⟨hf0,hg0⟩)
    ((hf hm).union (hg hm)),measureReal_union hfg (hg hm)] at hle
  change 3 * μ.real S ≤ _
  linarith

lemma region_mass (hx : Continuous x) (hy : Continuous y)
    (hs : Shears μ p q x y e) :
    3 * μ.real (Region p q x y) ≤ μ.real (Active x y) + 32 * e := by
  have hsub : (⋃ i, Bucket p q x i) ⊆ Active x y := by
    intro z hz
    obtain ⟨i,n,hn⟩ := mem_iUnion.mp hz
    exact Or.inl hn.ne_zero
  have hm := measureReal_mono (μ:=μ) hsub
  rw [measureReal_iUnion_fintype (bucket_disjoint p q x) (fun _ ↦ measurableBucket hx)] at hm
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ piece_mass hx hy hs i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const] at hsum
  have hcard : (Finset.univ : Finset Label).card = 16 := by simp [Label]
  rw [hcard,nsmul_eq_mul] at hsum
  norm_num at hsum
  unfold Region
  linarith [measureReal_iUnion_fintype_le (μ:=μ) (Piece p q x y)]

def Low (p q : ℤ) (x : X → T) : Set X := {z | ¬Prior p q 3 (x z)}

theorem mass_off_zero (hc : IsCoprime p q) (hx : Continuous x) (hy : Continuous y)
    (hs : Shears μ p q x y e) (ht : Shears μ p q y x e) :
    μ.real (Active x y) ≤ 64 * e + 3 * (μ.real (Low p q x) + μ.real (Low p q y)) := by
  have hsub : Active x y ⊆ (Region p q x y ∪ Region p q y x) ∪ (Low p q x ∪ Low p q y) := by
    intro z hz
    by_cases h : Prior p q 3 (x z)
    · by_cases h' : Prior p q 3 (y z)
      · exact Or.inl (region_coverage hc hz h h')
      · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h)
  have h1 := region_mass hx hy hs
  have h2 := region_mass hy hx ht
  rw [show Active y x = Active x y by ext; simp [Active,or_comm]] at h2
  have h3 := (measureReal_mono (μ:=μ) hsub).trans (measureReal_union_le _ _)
  linarith [measureReal_union_le (μ:=μ) (Region p q x y) (Region p q y x),
    measureReal_union_le (μ:=μ) (Low p q x) (Low p q y)]

end CoprimeShears
end

/- Algebra -/
noncomputable section
namespace CoprimeShears

abbrev Lattice := ℤ × ℤ
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H
abbrev Iso (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H ≃ₗᵢ[ℂ] H
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure PairAction (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  act : Lattice → Iso H
  act_zero : act 0 = 1
  act_add : ∀ a b, act (a+b) = act a * act b

namespace PairAction
variable (F : PairAction H)

def op (a : Lattice) : Op H := (F.act a).toContinuousLinearEquiv.toContinuousLinearMap

omit [CompleteSpace H] in
@[simp] lemma op_apply (a : Lattice) (v : H) : F.op a v = F.act a v := rfl

omit [CompleteSpace H] in
lemma op_add (a b : Lattice) : F.op (a+b) = F.op a * F.op b := by
  unfold op
  rw [F.act_add]
  rfl

lemma op_star (a : Lattice) : star (F.op a) = F.op (-a) := by
  have h : F.act (-a) = (F.act a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← F.act_add,add_neg_cancel,F.act_zero]
  unfold op
  rw [h]
  exact (F.act a).adjoint_eq_symm

omit [CompleteSpace H] in
lemma op_comm (a b : Lattice) : F.op a * F.op b = F.op b * F.op a := by
  rw [← F.op_add, add_comm, F.op_add]

def alg : StarSubalgebra ℂ (Op H) :=
  (StarAlgebra.adjoin ℂ (Set.range F.op)).topologicalClosure

instance algClosed : IsClosed (F.alg : Set (Op H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

instance algComm : CommCStarAlgebra F.alg where
  mul_comm := by
    have h : IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range F.op)) := by
      apply StarAlgebra.isMulCommutative_adjoin
      · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
        exact F.op_comm a b
      · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
        rw [F.op_star,F.op_comm]
    exact (StarSubalgebra.commRingTopologicalClosure _ (isMulCommutative_iff.mp h)).mul_comm

lemma op_mem (a : Lattice) : F.op a ∈ F.alg :=
  (StarSubalgebra.le_topologicalClosure _) (StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self a))

def elt (a : Lattice) : F.alg := ⟨F.op a,F.op_mem a⟩

lemma elt_add (a b : Lattice) : F.elt (a+b) = F.elt a * F.elt b :=
  Subtype.ext (F.op_add a b)

lemma elt_zero : F.elt 0 = 1 := by
  apply Subtype.ext
  change F.op 0 = 1
  unfold op
  rw [F.act_zero]
  rfl

lemma elt_star (a : Lattice) : star (F.elt a) = F.elt (-a) :=
  Subtype.ext (F.op_star a)

def Normalizes (u : Iso H) : Prop :=
  ∀ a : Lattice, ∃ b, u.symm.conjStarAlgEquiv (F.op a) = F.op b

lemma conj_mem {u : Iso H} (hu : F.Normalizes u) (a : F.alg) :
    u.symm.conjStarAlgEquiv (a : Op H) ∈ F.alg := by
  let r := u.symm.conjStarAlgEquiv
  have hle : F.alg ≤ StarSubalgebra.comap r.toStarAlgHom F.alg := by
    apply StarSubalgebra.topologicalClosure_minimal
    · apply StarAlgebra.adjoin_le
      rintro _ ⟨t,rfl⟩
      change u.symm.conjStarAlgEquiv (F.op t) ∈ F.alg
      obtain ⟨b,hb⟩ := hu t
      rw [hb]
      exact F.op_mem b
    · exact F.algClosed.preimage (StarAlgEquiv.isometry r).continuous
  exact hle a.property

def conj {u : Iso H} (hu : F.Normalizes u) : F.alg →⋆ₐ[ℂ] F.alg :=
  (u.symm.conjStarAlgEquiv.toStarAlgHom.comp F.alg.subtype).codRestrict F.alg (F.conj_mem hu)

lemma conj_elt {u : Iso H} (hu : F.Normalizes u) {a b : Lattice}
    (h : u.symm.conjStarAlgEquiv (F.op a) = F.op b) : F.conj hu (F.elt a) = F.elt b :=
  Subtype.ext h

end PairAction
end CoprimeShears
end

/- State -/
/- Scalar spectral measures of unitary representations of a commutative algebra. -/
noncomputable section
namespace CoprimeShears
open MeasureTheory CompactlySupported
open scoped InnerProductSpace ComplexConjugate

variable {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

def complexify (f : C(X, ℝ)) : C(X, ℂ) := ⟨fun x ↦ f x, Complex.continuous_ofReal.comp f.continuous⟩

def absSq (f : C(X, ℂ)) : C(X, ℝ) := ⟨fun x ↦ ‖f x‖^2,f.continuous.norm.pow 2⟩

lemma complexify_absSq (f : C(X, ℂ)) : complexify (absSq f) = star f * f := by
  ext x : 1
  change ((‖f x‖^2 : ℝ) : ℂ) = conj (f x) * f x
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

variable (ρ : C(X, ℂ) →⋆ₐ[ℂ] Op H) (v : H)

def expectation : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (⟪v,ρ (complexify f) v⟫_ℂ).re
  map_add' f g := by
    have h : complexify (f+g) = complexify f + complexify g := by
      ext x : 1
      exact Complex.ofReal_add _ _
    rw [h,map_add,add_apply,inner_add_right,Complex.add_re]
  map_smul' r f := by
    have h : complexify (r • f) = (r : ℂ) • complexify f := by
      ext x : 1
      exact Complex.ofReal_mul _ _
    rw [h,map_smul,smul_apply,inner_smul_right]
    simp

lemma expectation_sq (f : C(X, ℂ)) :
    expectation ρ v (absSq f) = ‖ρ f v‖^2 := by
  change (⟪v,ρ (complexify (absSq f)) v⟫_ℂ).re = _
  rw [complexify_absSq,map_mul,map_star]
  change (⟪v,(ContinuousLinearMap.adjoint (ρ f)) (ρ f v)⟫_ℂ).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (ρ f v)

lemma expectation_pos (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ expectation ρ v f := by
  let g : C(X, ℂ) := complexify ⟨fun x ↦ Real.sqrt (f x),f.continuous.sqrt⟩
  have h : f = absSq g := by
    ext x
    change f x = ‖((Real.sqrt (f x)) : ℂ)‖ ^ 2
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact (Real.sq_sqrt (show 0 ≤ f x from hf x)).symm
  rw [h,expectation_sq]
  exact sq_nonneg _

def state : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
  { toFun := fun f ↦ expectation ρ v f.toContinuousMap
    map_add' := fun f g ↦ (expectation ρ v).map_add f.toContinuousMap g.toContinuousMap
    map_smul' := fun r f ↦ (expectation ρ v).map_smul r f.toContinuousMap }
  (fun f hf ↦ expectation_pos ρ v f.toContinuousMap hf)

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def spectralMeasure : Measure X := RealRMK.rieszMeasure (state ρ v)

instance spectral_finite : IsFiniteMeasure (spectralMeasure ρ v) := by
  unfold spectralMeasure
  infer_instance

instance spectral_regular : (spectralMeasure ρ v).Regular := by
  unfold spectralMeasure
  infer_instance

lemma integral_state (f : C(X, ℝ)) : ∫ x, f x ∂spectralMeasure ρ v = expectation ρ v f :=
  RealRMK.integral_rieszMeasure (state ρ v) ⟨f,HasCompactSupport.of_compactSpace f⟩

lemma integral_absSq (f : C(X, ℂ)) :
    ∫ x, ‖f x‖^2 ∂spectralMeasure ρ v = ‖ρ f v‖^2 :=
  (integral_state ρ v (absSq f)).trans (expectation_sq ρ v f)

end CoprimeShears
end

/- Covariance -/
noncomputable section
namespace CoprimeShears
open MeasureTheory Set

variable {X H : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

omit [T2Space X] [CompactSpace X] [BorelSpace X] in
lemma compact_approx_real {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular]
    {s : Set X} (hs : MeasurableSet s) {ε : ℝ} (he : 0 < ε) :
    ∃ K, K ⊆ s ∧ IsCompact K ∧ μ.real s < μ.real K + ε := by
  obtain ⟨K,hks,hk,hlt⟩ := hs.exists_isCompact_lt_add (measure_ne_top μ s)
    (ENNReal.ofReal_ne_zero_iff.mpr he)
  have h := (ENNReal.toReal_lt_toReal (measure_ne_top μ s) (by finiteness)).mpr hlt
  rw [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal he.le] at h
  exact ⟨K,hks,hk,h⟩

lemma compare_real {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular]
    {T : C(X,X)} {e : ℝ}
    (h : ∀ f : C(X, ℂ), (∀ z, ‖f z‖ ≤ 1) →
      (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ (∫ x, ‖f (T x)‖ ^ 2 ∂μ) + e)
    (s : Set X) (hs : MeasurableSet s) : μ.real s ≤ μ.real (T ⁻¹' s) + e := by
  by_contra! hlt
  let ε := (μ.real s - (μ.real (T ⁻¹' s) + e)) / 3
  have he : 0 < ε := by unfold ε; linarith
  have ht := T.continuous.measurable hs
  obtain ⟨K,hks,hk,hkm⟩ := compact_approx_real (μ:=μ) hs he
  obtain ⟨L,hls,hl,hlm⟩ := compact_approx_real (μ:=μ) ht.compl he
  have hsub : K ⊆ (T '' L)ᶜ := by
    rintro _ hz ⟨a,ha,rfl⟩
    exact hls ha (hks hz)
  obtain ⟨g,hg,_,hsupp,hg01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hk
      (hl.image T.continuous).isClosed.isOpen_compl hsub
  let f := complexify g
  have hf (x : X) : ‖f x‖ = g x := by
    change ‖(g x : ℂ)‖ = g x
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg01 x).1]
  have h1 : μ.real K ≤ ∫ x, ‖f x‖^2 ∂μ := by
    rw [← integral_indicator_one hk.measurableSet]
    refine integral_mono ((integrable_const _).indicator hk.measurableSet)
      ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ?_
    intro z
    by_cases hz : z ∈ K
    · simp [hz,hf,hg hz]
    · simp [hz]
  have h2 : (∫ x, ‖f (T x)‖^2 ∂μ) ≤ μ.real Lᶜ := by
    rw [← integral_indicator_one hl.measurableSet.compl]
    refine integral_mono (((f.continuous.comp T.continuous).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((integrable_const _).indicator hl.measurableSet.compl) ?_
    intro z
    by_cases hz : z ∈ L
    · have hn : T z ∉ tsupport g := fun ht' ↦ hsupp ht' ⟨z,hz,rfl⟩
      simp [hz,hf,image_eq_zero_of_notMem_tsupport hn]
    · simp only [mem_compl_iff,hz,not_false_eq_true,indicator_of_mem,Pi.one_apply,hf]
      nlinarith [(hg01 (T z)).1,(hg01 (T z)).2]
  have h3 := h f fun z ↦ (hf z).trans_le (hg01 z).2
  have h4 := measureReal_add_measureReal_compl (μ:=μ) ht
  have h5 := measureReal_add_measureReal_compl (μ:=μ) hl.measurableSet
  unfold ε at hkm hlm
  linarith

lemma covariance (ρ : C(X, ℂ) →⋆ₐ[ℂ] Op H) (v : H) (hv : ‖v‖ = 1)
    (u : Iso H) (T : C(X,X))
    (h : ∀ f : C(X, ℂ), ρ (f.comp T) = u.symm.conjStarAlgEquiv (ρ f))
    (s : Set X) (hs : MeasurableSet s) :
    (spectralMeasure ρ v).real s ≤ (spectralMeasure ρ v).real (T ⁻¹' s) + 2 * ‖v - u v‖ := by
  apply compare_real _ s hs
  intro f hf
  change (∫ x, ‖f x‖^2 ∂spectralMeasure ρ v) ≤
    (∫ x, ‖(f.comp T) x‖^2 ∂spectralMeasure ρ v) + _
  rw [integral_absSq,integral_absSq,h,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm,LinearIsometryEquiv.norm_map]
  have hf1 : ‖ρ f‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le ρ f).trans
    ((ContinuousMap.norm_le _ zero_le_one).mpr hf)
  have hnorm (w : H) : ‖ρ f w‖ ≤ ‖w‖ :=
    ((ρ f).le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hf1)
  have hd := hnorm (v - u v)
  rw [map_sub] at hd
  have hl := (norm_sub_norm_le _ _).trans hd
  have hsum : ‖ρ f v‖ + ‖ρ f (u v)‖ ≤ 2 := by
    have ht := hnorm (u v)
    rw [LinearIsometryEquiv.norm_map] at ht
    linarith [hnorm v]
  nlinarith [mul_le_mul_of_nonneg_right hl (add_nonneg (norm_nonneg (ρ f v))
    (norm_nonneg (ρ f (u v)))),mul_le_mul_of_nonneg_left hsum (norm_nonneg (v-u v))]

end CoprimeShears
end

/- Characters -/
noncomputable section
namespace CoprimeShears.PairAction
open WeakDual MeasureTheory
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PairAction H)

abbrev Space := ↥(characterSpace ℂ F.alg)
instance spaceMeasurable : MeasurableSpace F.Space := borel _
instance spaceBorel : BorelSpace F.Space := ⟨rfl⟩

def ev (a : Lattice) := gelfandStarTransform F.alg (F.elt a)
def rep : C(F.Space, ℂ) →⋆ₐ[ℂ] Op H :=
  F.alg.subtype.comp (gelfandStarTransform F.alg).symm.toStarAlgHom

lemma rep_ev (a : Lattice) : F.rep (F.ev a) = F.op a := by
  change ((gelfandStarTransform F.alg).symm (gelfandStarTransform F.alg (F.elt a)) : F.alg).val = _
  rw [StarAlgEquiv.symm_apply_apply]
  rfl

lemma ev_add (a b : Lattice) (z : F.Space) : F.ev (a+b) z = F.ev a z * F.ev b z := by
  unfold ev
  rw [F.elt_add,map_mul]
  rfl

lemma ev_norm (a : Lattice) (z : F.Space) : ‖F.ev a z‖ = 1 := by
  have h : F.ev a * star (F.ev a) = 1 := by
    unfold ev
    rw [← map_star,← map_mul,F.elt_star,← F.elt_add,add_neg_cancel,F.elt_zero,map_one]
  have ht : F.ev a z * conj (F.ev a z) = 1 := DFunLike.congr_fun h z
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_eq_one] at ht
  nlinarith [norm_nonneg (F.ev a z)]

def phase (a : Lattice) (z : F.Space) : T :=
  (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm
    ⟨F.ev a z,mem_sphere_zero_iff_norm.mpr (F.ev_norm a z)⟩

lemma continuous_phase (a : Lattice) : Continuous (F.phase a) :=
  (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm.continuous.comp
    ((F.ev a).continuous.subtype_mk _)

lemma exp_phase (a : Lattice) (z : F.Space) :
    ((F.phase a z).toCircle : ℂ) = F.ev a z := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact congrArg (fun u : Circle ↦ (u : ℂ))
    ((AddCircle.homeomorphCircle (T:=1) one_ne_zero).apply_symm_apply
      ⟨F.ev a z,mem_sphere_zero_iff_norm.mpr (F.ev_norm a z)⟩)

lemma phase_add (a b : Lattice) (z : F.Space) :
    F.phase (a+b) z = F.phase a z + F.phase b z := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Circle.ext
  rw [AddCircle.toCircle_add,Circle.coe_mul,F.exp_phase,F.exp_phase,F.exp_phase,F.ev_add]

def phaseHom (z : F.Space) : Lattice →+ T :=
  AddMonoidHom.mk' (fun a ↦ F.phase a z) (fun a b ↦ F.phase_add a b z)

lemma phase_zsmul (a : Lattice) (n : ℤ) (z : F.Space) :
    F.phase (n • a) z = n • F.phase a z := map_zsmul (F.phaseHom z) n a

def measure (v : H) : Measure F.Space := spectralMeasure F.rep v

instance measureFinite (v : H) : IsFiniteMeasure (F.measure v) := by
  unfold measure
  infer_instance

lemma displacement (v : H) (a : Lattice) :
    (∫ z, ‖((F.phase a z).toCircle : ℂ) - 1‖^2 ∂F.measure v) = ‖v - F.act a v‖^2 := by
  simp_rw [F.exp_phase]
  change (∫ z, ‖(F.ev a - 1) z‖^2 ∂spectralMeasure F.rep v) = _
  rw [integral_absSq,map_sub,F.rep_ev,map_one]
  change ‖F.act a v - v‖^2 = _
  rw [norm_sub_rev]

def dual {u : Iso H} (hu : F.Normalizes u) : C(F.Space,F.Space) :=
  CharacterSpace.compContinuousMap (F.conj hu)

lemma phase_dual {u : Iso H} (hu : F.Normalizes u) {a b : Lattice}
    (h : u.symm.conjStarAlgEquiv (F.op a) = F.op b) (z : F.Space) :
    F.phase a (F.dual hu z) = F.phase b z := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Circle.ext
  rw [F.exp_phase,F.exp_phase]
  change gelfandStarTransform F.alg (F.conj hu (F.elt a)) z = _
  rw [F.conj_elt hu h]
  rfl

lemma rep_dual {u : Iso H} (hu : F.Normalizes u) (f : C(F.Space,ℂ)) :
    F.rep (f.comp (F.dual hu)) = u.symm.conjStarAlgEquiv (F.rep f) := by
  obtain ⟨a,rfl⟩ := (gelfandStarTransform F.alg).surjective f
  have h : (gelfandStarTransform F.alg a).comp (F.dual hu) =
      gelfandStarTransform F.alg (F.conj hu a) := by
    ext z : 1
    rfl
  change F.rep ((gelfandStarTransform F.alg a).comp (F.dual hu)) = _
  rw [h]
  change ((gelfandStarTransform F.alg).symm (gelfandStarTransform F.alg (F.conj hu a)) : F.alg).val =
    u.symm.conjStarAlgEquiv ((gelfandStarTransform F.alg).symm
      (gelfandStarTransform F.alg a) : F.alg).val
  rw [StarAlgEquiv.symm_apply_apply,StarAlgEquiv.symm_apply_apply]
  rfl

theorem shear_bound (v : H) (hv : ‖v‖ = 1) {a b : Lattice} {r : ℤ}
    {u : Iso H} (hu : F.Normalizes u)
    (ha : u.symm.conjStarAlgEquiv (F.op a) = F.op a)
    (hb : u.symm.conjStarAlgEquiv (F.op b) = F.op (b + r • a))
    {e : ℝ} (he : 2 * ‖v - u v‖ ≤ e) :
    ShearBound (F.measure v) (F.phase a) (F.phase b) r e := by
  refine ⟨F.dual hu,(F.dual hu).continuous.measurable,F.phase_dual hu ha,?_,?_⟩
  · intro z
    rw [F.phase_dual hu hb,F.phase_add,F.phase_zsmul]
  · intro s hs
    exact (covariance F.rep v hv u (F.dual hu) (F.rep_dual hu) s hs).trans
      (add_le_add le_rfl he)

end CoprimeShears.PairAction
end

/- Relative -/
noncomputable section
namespace CoprimeShears
open Set MeasureTheory

def chord (x : T) := ‖(x.toCircle : ℂ) - 1‖^2

lemma chord_continuous : Continuous chord :=
  ((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub continuous_const).norm.pow 2

lemma chord_pos {x : T} (hx : x ≠ 0) : 0 < chord x := by
  have h : (x.toCircle : ℂ) ≠ 1 := by
    intro h1
    apply hx
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    exact Circle.ext h1
  exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _

lemma threshold : ∃ c : ℝ, 0 < c ∧ ∀ x : T, tau 2 ≤ ‖x‖ → c ≤ chord x := by
  let s := {x : T | tau 2 ≤ ‖x‖}
  by_cases hs : s.Nonempty
  · have hk : IsCompact s := (isClosed_le continuous_const continuous_norm).isCompact
    obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hs chord_continuous.continuousOn
    refine ⟨chord x,chord_pos ?_,fun _ hy ↦ hmin hy⟩
    rintro rfl
    exact (tau_pos 2).not_ge (by simpa [s] using hx)
  · exact ⟨1,one_pos,fun x hx ↦ (hs ⟨x,hx⟩).elim⟩

def tests (p q : ℤ) : Finset ℤ := {p,q,p*p,p*q,q*p,q*q}

lemma tests_card (p q : ℤ) : (tests p q).card ≤ 6 := by
  unfold tests
  repeat' apply (Finset.card_insert_le _ _).trans (Nat.succ_le_succ _)
  simp

lemma low_test {p q : ℤ} {x : T} (h : ¬Prior p q 3 x) :
    ∃ w ∈ tests p q, tau 2 ≤ ‖w • x‖ := by
  unfold Prior at h
  push Not at h
  obtain ⟨k,hk,hk',w,hw,hgt⟩ := h
  refine ⟨w,?_,?_⟩
  · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · obtain ⟨u,r,hu,hr,rfl⟩ := hw
      change r = 1 at hr
      rcases hu with rfl | rfl <;> simp [tests,hr]
    · obtain ⟨u,s,hu,hs,rfl⟩ := hw
      obtain ⟨v,r,hv,hr,rfl⟩ := hs
      change r = 1 at hr
      rcases hu with rfl | rfl <;> rcases hv with hv | hv <;> simp [tests,hv,hr]
  · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · linarith [tau_succ 1,tau_pos 2]
    · exact hgt.le

namespace PairAction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PairAction H) (v : H)

lemma chord_integrable (a : Lattice) :
    Integrable (fun z ↦ chord (F.phase a z)) (F.measure v) :=
  (chord_continuous.comp (F.continuous_phase a)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma low_mass {p q : ℤ} {a : Lattice} {c d : ℝ}
    (hc : 0 < c) (hc' : ∀ x : T, tau 2 ≤ ‖x‖ → c ≤ chord x)
    (h : ∀ w ∈ tests p q, ‖v - F.act (w • a) v‖ ≤ 4*d) :
    (F.measure v).real (Low p q (F.phase a)) ≤ 6 * ((4*d)^2 / c) := by
  let μ := F.measure v
  let E (w : ℤ) := {z | c ≤ chord (F.phase (w • a) z)}
  have hm (w : ℤ) (hw : w ∈ tests p q) : μ.real (E w) ≤ (4*d)^2 / c := by
    have hi := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
      fun z ↦ show 0 ≤ chord (F.phase (w • a) z) from sq_nonneg _)
      (F.chord_integrable v (w • a)) c
    apply (le_div_iff₀' hc).mpr
    exact hi.trans ((F.displacement v _).le.trans
      (pow_le_pow_left₀ (norm_nonneg _) (h w hw) 2))
  have hsub : Low p q (F.phase a) ⊆ ⋃ w ∈ tests p q, E w := by
    intro z hz
    obtain ⟨w,hw,hle⟩ := low_test hz
    apply mem_biUnion hw
    change c ≤ chord (F.phase (w • a) z)
    rw [F.phase_zsmul]
    exact hc' _ hle
  refine (measureReal_mono hsub (measure_ne_top (F.measure v) _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ hm).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tests_card p q) (by positivity)

def basisX : Lattice := (1,0)
def basisY : Lattice := (0,1)

lemma lattice_expand (a : Lattice) : a = a.1 • basisX + a.2 • basisY := by
  ext <;> simp [basisX,basisY]

lemma all_displacements (a : Lattice) :
    ‖v - F.act a v‖^2 ≤ (F.measure v).real (Active (F.phase basisX) (F.phase basisY)) * 4 := by
  let s := Active (F.phase basisX) (F.phase basisY)
  have hs : MeasurableSet s :=
    ((isOpen_ne_fun (F.continuous_phase basisX) continuous_const).union
      (isOpen_ne_fun (F.continuous_phase basisY) continuous_const)).measurableSet
  rw [← F.displacement]
  have h (z : F.Space) : chord (F.phase a z) ≤ s.indicator (fun _ ↦ (4:ℝ)) z := by
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz]
      have hle := norm_sub_le ((F.phase a z).toCircle : ℂ) 1
      rw [Circle.norm_coe,norm_one] at hle
      unfold chord
      nlinarith [norm_nonneg ((↑(F.phase a z).toCircle : ℂ) - 1)]
    · rw [indicator_of_notMem hz]
      change ¬(F.phase basisX z ≠ 0 ∨ F.phase basisY z ≠ 0) at hz
      push Not at hz
      rw [lattice_expand a,F.phase_add,F.phase_zsmul,F.phase_zsmul,hz.1,hz.2]
      simp [chord]
  exact (integral_mono (F.chord_integrable v _) ((integrable_const _).indicator hs) h).trans
    (by rw [integral_indicator_const _ hs,smul_eq_mul])

def Controlled (p q : ℤ) (d : ℝ) : Prop :=
  (∀ w ∈ tests p q, ‖v - F.act (w • basisX) v‖ ≤ 4*d) ∧
  (∀ w ∈ tests p q, ‖v - F.act (w • basisY) v‖ ≤ 4*d) ∧
  Shears (F.measure v) p q (F.phase basisX) (F.phase basisY) (128*d) ∧
  Shears (F.measure v) p q (F.phase basisY) (F.phase basisX) (128*d)

end PairAction
open PairAction
universe u

theorem uniform_relative {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (F : PairAction H) (v : H) {p q : ℤ}, IsCoprime p q → F.Controlled v p q d →
          ∀ a, ‖v - F.act a v‖ ≤ ε := by
  obtain ⟨c,hc,hc'⟩ := threshold
  let C := 4 * (8192 + 576/c)
  have hC : 0 < C := by unfold C; positivity
  let d := min 1 (ε^2 / C)
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d * C ≤ ε^2 := (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨d,hd,?_⟩
  intro H _ _ _ F v p q hp h a
  obtain ⟨hx,hy,hs,ht⟩ := h
  have hmass := mass_off_zero hp (F.continuous_phase basisX) (F.continuous_phase basisY) hs ht
  have h1 := F.low_mass v hc hc' hx
  have h2 := F.low_mass v hc hc' hy
  have h3 := F.all_displacements v a
  have hsq : (4*d)^2 / c ≤ (16*d)/c :=
    div_le_div_of_nonneg_right (by nlinarith) hc.le
  apply le_of_sq_le_sq _ hε.le
  apply le_trans _ hd2
  unfold C
  rw [div_eq_mul_inv] at hsq
  rw [div_eq_mul_inv] at h1 h2
  simp only [div_eq_mul_inv] at hsq ⊢
  linarith

end CoprimeShears
end

/- Matrices -/
noncomputable section
namespace CoprimeShears

abbrev I3 := Fin 3
abbrev G := Matrix.SpecialLinearGroup I3 ℤ
abbrev E {i j : I3} (h : i ≠ j) (t : ℤ) : G := Matrix.SpecialLinearGroup.transvection h t

abbrev E01 : ℤ → G := E (show (0 : I3) ≠ 1 by decide)
abbrev E10 : ℤ → G := E (show (1 : I3) ≠ 0 by decide)
abbrev E02 : ℤ → G := E (show (0 : I3) ≠ 2 by decide)
abbrev E12 : ℤ → G := E (show (1 : I3) ≠ 2 by decide)
abbrev E20 : ℤ → G := E (show (2 : I3) ≠ 0 by decide)
abbrev E21 : ℤ → G := E (show (2 : I3) ≠ 1 by decide)

abbrev U (a : Lattice) := E02 a.1 * E12 a.2
abbrev V (a : Lattice) := E20 a.1 * E21 a.2
abbrev W := E02 1 * E20 (-1) * E02 1

lemma row_add {i j : I3} (h : i ≠ j) (t : ℤ) (A : G) (k l : I3) :
    (E h t * A).val k l = A.val k l + if k = i then t * A.val j l else 0 := by
  by_cases hk : k = i
  · subst k
    rw [if_pos rfl]
    exact Matrix.transvection_mul_apply_same i j l t A.val
  · rw [if_neg hk,add_zero]
    exact Matrix.transvection_mul_apply_of_ne i j k l hk t A.val

lemma elementary_add {i j : I3} (h : i ≠ j) (s t : ℤ) :
    E h (s+t) = E h s * E h t := Matrix.SpecialLinearGroup.transvection_add h s t

lemma elementary_neg {i j : I3} (h : i ≠ j) (s : ℤ) :
    (E h s)⁻¹ = E h (-s) := Matrix.SpecialLinearGroup.transvection_inv h s

lemma elementary_zero {i j : I3} (h : i ≠ j) : E h 0 = 1 :=
  Matrix.SpecialLinearGroup.transvection_coeff_zero h

lemma mat_ext {A B : G} (h : ∀ k l : I3, (A*1).val k l = (B*1).val k l) : A = B := by
  simpa using Matrix.SpecialLinearGroup.ext _ _ h

lemma U_add (a b : Lattice) : U (a+b) = U a * U b := by
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [U,E02,E12,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff] <;> ring

lemma V_add (a b : Lattice) : V (a+b) = V a * V b := by
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [V,E20,E21,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

lemma U_B (a : Lattice) (t : ℤ) : U a * E01 t = E01 t * U (a.1-t*a.2,a.2) := by
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [U,E01,E02,E12,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

lemma U_C (a : Lattice) (t : ℤ) : U a * E10 t = E10 t * U (a.1,a.2-t*a.1) := by
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [U,E10,E02,E12,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

lemma V_B (a : Lattice) (t : ℤ) : V a * E01 t = E01 t * V (a.1,a.2+t*a.1) := by
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [V,E01,E20,E21,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

lemma V_C (a : Lattice) (t : ℤ) : V a * E10 t = E10 t * V (a.1+t*a.2,a.2) := by
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [V,E10,E20,E21,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

lemma U_W (a : Lattice) : U a * W = W * (E20 (-a.1) * E10 (-a.2)) := by
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [U,W,E10,E02,E12,E20,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff] <;> ring

lemma V_W (a : Lattice) : V a * W = W * (E02 (-a.1) * E01 (-a.2)) := by
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [V,W,E01,E02,E20,E21,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff] <;> ring

lemma W_B (t : ℤ) : W * E01 t = E21 (-t) * W := by
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [W,E01,E02,E20,E21,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff] <;> ring

lemma W_C (t : ℤ) : W * E10 t = E12 (-t) * W := by
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [W,E10,E02,E12,E20,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
lemma comm01 (s t : ℤ) : E01 (s*t) =
    E02 s * E21 t * (E02 s)⁻¹ * (E21 t)⁻¹ := by
  rw [elementary_neg,elementary_neg]
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [E01,E02,E21,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

lemma comm10 (s t : ℤ) : E10 (s*t) =
    E12 s * E20 t * (E12 s)⁻¹ * (E20 t)⁻¹ := by
  rw [elementary_neg,elementary_neg]
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [E10,E12,E20,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

lemma comm02 (s t : ℤ) : E02 (s*t) =
    E01 s * E12 t * (E01 s)⁻¹ * (E12 t)⁻¹ := by
  rw [elementary_neg,elementary_neg]
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [E02,E01,E12,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

lemma comm12 (s t : ℤ) : E12 (s*t) =
    E10 s * E02 t * (E10 s)⁻¹ * (E02 t)⁻¹ := by
  rw [elementary_neg,elementary_neg]
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [E12,E10,E02,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

lemma comm20 (s t : ℤ) : E20 (s*t) =
    E21 s * E10 t * (E21 s)⁻¹ * (E10 t)⁻¹ := by
  rw [elementary_neg,elementary_neg]
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [E20,E21,E10,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

lemma comm21 (s t : ℤ) : E21 (s*t) =
    E20 s * E01 t * (E20 s)⁻¹ * (E01 t)⁻¹ := by
  rw [elementary_neg,elementary_neg]
  apply mat_ext
  intro k l
  fin_cases k <;> simp only [E21,E20,E01,mul_assoc,row_add]
    <;> norm_num [Fin.ext_iff]
  ring

end CoprimeShears
end

/- Movement -/
noncomputable section
namespace CoprimeShears
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
   (π : G →* Iso H) (v : H)

def mv (g : G) := ‖v - π g v‖

lemma move_prod (g h : G) : mv π v (g*h) ≤ mv π v g + mv π v h := by
  unfold mv
  rw [map_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub v (π g v) (π g (π h v))).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]

lemma move_inv (g : G) : mv π v g⁻¹ = mv π v g := by
  unfold mv
  rw [← LinearIsometryEquiv.norm_map (π g) (v - _),map_sub]
  change ‖π g v - (π g * π g⁻¹) v‖ = _
  rw [← map_mul,mul_inv_cancel,map_one]
  exact norm_sub_rev _ _

lemma move_comm (g h : G) :
    mv π v (g*h*g⁻¹*h⁻¹) ≤ 2*mv π v g + 2*mv π v h := by
  linarith [move_prod π v (g*h*g⁻¹) h⁻¹,move_prod π v (g*h) g⁻¹,move_prod π v g h,
    move_inv π v g,move_inv π v h]

lemma move_neg {i j : I3} (h : i ≠ j) (s : ℤ) :
    mv π v (E h (-s)) = mv π v (E h s) := by
  rw [← elementary_neg,move_inv]

lemma move_four {i j : I3} (h : i ≠ j) (s : ℤ) :
    mv π v (E h (4*s)) ≤ 4*mv π v (E h s) := by
  rw [show 4*s = (s+s)+(s+s) by ring,elementary_add]
  have h1 := move_prod π v (E h (s+s)) (E h (s+s))
  have h2 : mv π v (E h (s+s)) ≤ mv π v (E h s) + mv π v (E h s) := by
    rw [elementary_add]
    exact move_prod _ _ _ _
  linarith

def Small (p q : ℤ) (d : ℝ) : Prop :=
  ∀ {i j : I3} (h : i ≠ j) {s : ℤ}, s = p ∨ s = q → mv π v (E h s) ≤ d

variable {π v} {p q : ℤ} {d : ℝ}

lemma Small.prod (h : Small π v p q d) {i j : I3} (hij : i ≠ j)
    {s t : ℤ} (hs : s = p ∨ s = q) (ht : t = p ∨ t = q) :
    mv π v (E hij (s*t)) ≤ 4*d := by
  have aux {a b c e : I3} (hab : a ≠ b) (hce : c ≠ e) :
      mv π v (E hab s * E hce t * (E hab s)⁻¹ * (E hce t)⁻¹) ≤ 4*d := by
    linarith [move_comm π v (E hab s) (E hce t),h hab hs,h hce ht]
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
  · change mv π v (E01 (s*t)) ≤ _
    rw [comm01]
    exact aux _ _
  · change mv π v (E02 (s*t)) ≤ _
    rw [comm02]
    exact aux _ _
  · change mv π v (E10 (s*t)) ≤ _
    rw [comm10]
    exact aux _ _
  · change mv π v (E12 (s*t)) ≤ _
    rw [comm12]
    exact aux _ _
  · change mv π v (E20 (s*t)) ≤ _
    rw [comm20]
    exact aux _ _
  · change mv π v (E21 (s*t)) ≤ _
    rw [comm21]
    exact aux _ _

lemma Small.tests (h : Small π v p q d) (hd : 0 < d) {i j : I3} (hij : i ≠ j)
    {s : ℤ} (hs : s ∈ tests p q) : mv π v (E hij s) ≤ 4*d := by
  simp only [CoprimeShears.tests,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · linarith [h hij (Or.inl rfl)]
  · linarith [h hij (Or.inr rfl)]
  · exact h.prod hij (Or.inl rfl) (Or.inl rfl)
  · exact h.prod hij (Or.inl rfl) (Or.inr rfl)
  · exact h.prod hij (Or.inr rfl) (Or.inl rfl)
  · exact h.prod hij (Or.inr rfl) (Or.inr rfl)

lemma pick_mem (p q : ℤ) (i : Bool) : pick p q i = p ∨ pick p q i = q := by
  cases i <;> simp [pick]

lemma Small.shifts (h : Small π v p q d) (hd : 0 < d) {i j : I3} (hij : i ≠ j)
    (l : Label) {r : ℤ} (hr : r = shiftA p q l ∨ r = shiftB p q l) :
    mv π v (E hij r) ≤ 64*d := by
  rcases hr with rfl | rfl
  · unfold shiftA
    have h1 := h hij (pick_mem p q l.1)
    cases l.2.2.1 <;> simp only [amp,if_true,Bool.false_eq_true,if_false,one_mul]
      <;> linarith [move_four π v hij (pick p q l.1)]
  · unfold shiftB
    let s := pick p q l.1 * pick p q l.2.1
    have h1 : mv π v (E hij s) ≤ 4*d :=
      h.prod hij (pick_mem p q l.1) (pick_mem p q l.2.1)
    change mv π v (E hij (amp 16 l.2.2.2 * s)) ≤ 64*d
    cases l.2.2.2
    · simp [amp]; linarith
    · change mv π v (E hij (16*s)) ≤ _
      rw [show 16*s = 4*(4*s) by ring]
      linarith [move_four π v hij s,move_four π v hij (4*s)]

end CoprimeShears
end

/- Opposite -/
noncomputable section
namespace CoprimeShears
open PairAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : G →* Iso H)

lemma U_zero : U 0 = 1 := by
  simp [U,E02,E12]

lemma V_zero : V 0 = 1 := by
  simp [V,E20,E21]

lemma U_x (r : ℤ) : U (r • basisX) = E02 r := by
  simp [U,basisX,E12]

lemma U_y (r : ℤ) : U (r • basisY) = E12 r := by
  simp [U,basisY,E02]

lemma V_x (r : ℤ) : V (r • basisX) = E20 r := by
  simp [V,basisX,E21]

lemma V_y (r : ℤ) : V (r • basisY) = E21 r := by
  simp [V,basisY,E20]

def column : PairAction H where
  act a := π (U a)
  act_zero := by rw [U_zero,map_one]
  act_add a b := by rw [U_add,map_mul]

def row : PairAction H where
  act a := π (V a)
  act_zero := by rw [V_zero,map_one]
  act_add a b := by rw [V_add,map_mul]

variable [CompleteSpace H] {π} {v : H} {p q : ℤ} {d : ℝ}

lemma relative_shear (hv : ‖v‖ = 1) {R : Lattice → G} {F : PairAction H}
    (hF : ∀ a, F.act a = π (R a)) {g : G} {S : Lattice → Lattice}
    (hg : ∀ a, R a * g = g * R (S a)) {a b : Lattice} {r : ℤ}
    (ha : S a = a) (hb : S b = b + r • a) (hm : mv π v g ≤ 64*d) :
    ShearBound (F.measure v) (F.phase a) (F.phase b) r (128*d) := by
  have hconj (t : Lattice) : (π g).symm.conjStarAlgEquiv (F.op t) = F.op (S t) := by
    ext w
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_symm,
      F.op_apply,F.op_apply,hF,hF]
    apply (π g).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change (π (R t) * π g) w = (π g * π (R (S t))) w
    rw [← map_mul,← map_mul,hg]
  have hn : F.Normalizes (π g) := fun t ↦ ⟨S t,hconj t⟩
  apply F.shear_bound v hv hn
  · rw [hconj,ha]
  · rw [hconj,hb]
  · unfold mv at hm
    linarith

lemma column_controlled (hv : ‖v‖ = 1) (hd : 0 < d) (h : Small π v p q d) :
    (column π).Controlled v p q d := by
  have eq (a : Lattice) : (column π).act a = π (U a) := rfl
  constructor
  · intro w hw
    rw [eq,U_x]
    exact h.tests hd _ hw
  constructor
  · intro w hw
    rw [eq,U_y]
    exact h.tests hd _ hw
  constructor
  · intro i
    have aux (r : ℤ) (hr : r = shiftA p q i ∨ r = shiftB p q i) :
        ShearBound ((column π).measure v) ((column π).phase basisX)
          ((column π).phase basisY) r (128*d) := by
      apply relative_shear hv eq (S:=fun a ↦ (a.1-(-r)*a.2,a.2)) (fun a ↦ U_B a (-r))
      · simp [basisX]
      · simp [basisX,basisY]
      · rw [move_neg]
        exact h.shifts hd _ i hr
    exact ⟨aux _ (Or.inl rfl),aux _ (Or.inr rfl)⟩
  · intro i
    have aux (r : ℤ) (hr : r = shiftA p q i ∨ r = shiftB p q i) :
        ShearBound ((column π).measure v) ((column π).phase basisY)
          ((column π).phase basisX) r (128*d) := by
      apply relative_shear hv eq (S:=fun a ↦ (a.1,a.2-(-r)*a.1)) (fun a ↦ U_C a (-r))
      · simp [basisY]
      · simp [basisX,basisY]
      · rw [move_neg]
        exact h.shifts hd _ i hr
    exact ⟨aux _ (Or.inl rfl),aux _ (Or.inr rfl)⟩

lemma row_controlled (hv : ‖v‖ = 1) (hd : 0 < d) (h : Small π v p q d) :
    (row π).Controlled v p q d := by
  have eq (a : Lattice) : (row π).act a = π (V a) := rfl
  constructor
  · intro w hw
    rw [eq,V_x]
    exact h.tests hd _ hw
  constructor
  · intro w hw
    rw [eq,V_y]
    exact h.tests hd _ hw
  constructor
  · intro i
    have aux (r : ℤ) (hr : r = shiftA p q i ∨ r = shiftB p q i) :
        ShearBound ((row π).measure v) ((row π).phase basisX)
          ((row π).phase basisY) r (128*d) := by
      apply relative_shear hv eq (S:=fun a ↦ (a.1+r*a.2,a.2)) (fun a ↦ V_C a r)
      · simp [basisX]
      · simp [basisX,basisY]
      · exact h.shifts hd _ i hr
    exact ⟨aux _ (Or.inl rfl),aux _ (Or.inr rfl)⟩
  · intro i
    have aux (r : ℤ) (hr : r = shiftA p q i ∨ r = shiftB p q i) :
        ShearBound ((row π).measure v) ((row π).phase basisY)
          ((row π).phase basisX) r (128*d) := by
      apply relative_shear hv eq (S:=fun a ↦ (a.1,a.2+r*a.1)) (fun a ↦ V_B a r)
      · simp [basisY]
      · simp [basisX,basisY]
      · exact h.shifts hd _ i hr
    exact ⟨aux _ (Or.inl rfl),aux _ (Or.inr rfl)⟩

end CoprimeShears
end

/- Generation -/
/- Euclidean elimination in three rows. A signed swap also normalizes the
   surviving pivot, so only an upper unitriangular matrix remains. -/
namespace CoprimeShears

def Stable {i j : I3} (h : i ≠ j) (P : G → Prop) : Prop :=
  ∀ t A, P (E h t * A) → P A

lemma clear_entry {i j : I3} (h : i ≠ j) (c : I3) (P : G → Prop)
    (hs : Stable h P) (ht : Stable h.symm P)
    (hb : ∀ A : G, A.val j c = 0 → 0 ≤ A.val i c → P A) (A : G) : P A := by
  let W' (B : G) := E h 1 * (E h.symm (-1) * (E h 1 * B))
  have sw (B : G) (hw : P (W' B)) : P B := hs 1 B (ht (-1) _ (hs 1 _ hw))
  have hw1 (B : G) : (W' B).val i c = B.val j c := by
    simp only [W',row_add,if_true,if_neg h,if_neg h.symm]
    ring
  have hw2 (B : G) : (W' B).val j c = -B.val i c := by
    simp only [W',row_add,if_true,if_neg h.symm]
    ring
  suffices ∀ n : ℕ, ∀ B : G, (B.val j c).natAbs = n → P B from this _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B heq
    by_cases hz : B.val j c = 0
    · by_cases hp : 0 ≤ B.val i c
      · exact hb B hz hp
      · apply sw
        apply sw
        apply hb
        · rw [hw2,hw1,hz,neg_zero]
        · rw [hw1,hw2]
          omega
    · let t := -(B.val i c / B.val j c)
      apply hs t
      apply sw
      apply ih _ _ _ rfl
      have hnew : (W' (E h t * B)).val j c = -(B.val i c % B.val j c) := by
        rw [hw2,row_add,if_pos rfl,Int.emod_def]
        unfold t
        ring
      rw [hnew,Int.natAbs_neg,← heq]
      have hlt := Int.emod_lt_abs (B.val i c) hz
      have hge := Int.emod_nonneg (B.val i c) hz
      exact_mod_cast (show (((B.val i c % B.val j c).natAbs : ℕ) : ℤ) <
        ((B.val j c).natAbs : ℤ) by rw [Int.natAbs_of_nonneg hge,Int.natCast_natAbs]; exact hlt)

theorem elementary_generate (S : Subgroup G)
    (he : ∀ {i j : I3} (h : i ≠ j) (t : ℤ), E h t ∈ S) (A : G) : A ∈ S := by
  have st {i j : I3} (h : i ≠ j) : Stable h (· ∈ S) :=
    fun t _ ↦ (S.mul_mem_cancel_left (he h t)).mp
  let P (B : G) := B.val 2 0 = 0 → B ∈ S
  let Q (B : G) := B.val 1 0 = 0 → 0 ≤ B.val 0 0 → P B
  have p01 : Stable (show (0 : I3) ≠ 1 by decide) P := by
    intro t B hb hz
    apply st (show (0 : I3) ≠ 1 by decide) t B
    apply hb
    rw [row_add,if_neg (by decide),add_zero]; exact hz
  have p10 : Stable (show (1 : I3) ≠ 0 by decide) P := by
    intro t B hb hz
    apply st (show (1 : I3) ≠ 0 by decide) t B
    apply hb
    rw [row_add,if_neg (by decide),add_zero]; exact hz
  have q12 : Stable (show (1 : I3) ≠ 2 by decide) Q := by
    intro t B hb h1 h0 h2
    apply st (show (1 : I3) ≠ 2 by decide) t B
    apply hb <;> norm_num [row_add,h1,h2,h0,Fin.ext_iff]
  have q21 : Stable (show (2 : I3) ≠ 1 by decide) Q := by
    intro t B hb h1 h0 h2
    apply st (show (2 : I3) ≠ 1 by decide) t B
    apply hb <;> norm_num [row_add,h1,h2,h0,Fin.ext_iff]
  apply clear_entry (show (0 : I3) ≠ 2 by decide) 0 (· ∈ S) (st _) (st _) _ A
  intro B h2 _
  suffices P B from this h2
  apply clear_entry (show (0 : I3) ≠ 1 by decide) 0 P p01 p10 _ B
  intro C h1 h0
  suffices Q C from this h1 h0
  apply clear_entry (show (1 : I3) ≠ 2 by decide) 1 Q q12 q21 _ C
  intro D h21 h11 h10 h00 h20
  have hd : D.val 0 0 * D.val 1 1 * D.val 2 2 = 1 := by
    have hh := D.det_coe
    simp only [Matrix.det_fin_three,h21,h20,h10,mul_zero,zero_mul,add_zero,sub_zero] at hh
    exact hh
  have hu : D.val 0 0 * (D.val 1 1 * D.val 2 2) = 1 := by rw [← mul_assoc,hd]
  have hd0 : D.val 0 0 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h <;> omega
  rw [hd0,one_mul] at hd
  have hd1 : D.val 1 1 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with h | h <;> omega
  rw [hd1,one_mul] at hd
  have heq : D = E12 (D.val 1 2) * E02 (D.val 0 2) * E01 (D.val 0 1) := by
    apply mat_ext
    intro k l
    have two : (⟨2,by decide⟩ : I3) = 2 := rfl
    fin_cases k <;> fin_cases l <;>
      simp only [E12,E02,E01,mul_assoc,row_add] <;>
      simp [two,hd0,hd1,hd,h10,h20,h21,Fin.ext_iff]
  rw [heq]
  exact S.mul_mem (S.mul_mem (he _ _) (he _ _)) (he _ _)

end CoprimeShears

/- Hilbert -/
noncomputable section
namespace CoprimeShears
open Set Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def mid (x y : H) := (2 : ℂ)⁻¹ • (x+y)

lemma mid_distance (x y : H) : ‖mid x y - x‖ = ‖x-y‖ / 2 := by
  have h : mid x y - x = (2 : ℂ)⁻¹ • (y-x) := by
    unfold mid
    rw [show y-x = x+y-(2:ℂ) • x by rw [two_smul]; abel,smul_sub,inv_smul_smul₀ (by norm_num)]
  rw [h,norm_smul,norm_sub_rev]
  norm_num
  ring

lemma mid_sub (x y z w : H) : mid x y - mid z w = mid (x-z) (y-w) := by
  unfold mid
  rw [← smul_sub]
  congr 1
  abel

lemma mid_norm (x y : H) : ‖mid x y‖ = ‖x+y‖ / 2 := by
  rw [mid,norm_smul]
  norm_num
  ring

lemma mid_map (u : Iso H) (x y : H) : u (mid x y) = mid (u x) (u y) := by
  rw [mid,map_smul,map_add,mid]

namespace PairAction

def Fixed (F : PairAction H) (x : H) := ∀ a, F.act a x = x

lemma fixed_sub {F : PairAction H} {x y : H} (hx : F.Fixed x) (hy : F.Fixed y) :
    F.Fixed (x-y) := by
  intro a
  rw [map_sub,hx a,hy a]

lemma fixed_mid {F : PairAction H} {x y : H} (hx : F.Fixed x) (hy : F.Fixed y) :
    F.Fixed (mid x y) := by
  intro a
  rw [mid_map,hx a,hy a]

lemma fixed_closed (F : PairAction H) : IsClosed {x | F.Fixed x} := by
  unfold Fixed
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun a ↦ isClosed_eq (F.act a).continuous continuous_id

lemma fixed_near [CompleteSpace H] (F : PairAction H) (v : H) {r : ℝ}
    (h : ∀ a, ‖v - F.act a v‖ ≤ r) : ∃ x, F.Fixed x ∧ ‖x-v‖ ≤ r := by
  let := InnerProductSpace.rclikeToReal ℂ H
  let K := ⋂ a, Metric.closedBall (F.act a v) r
  have hk : IsClosed K := isClosed_iInter fun _ ↦ Metric.isClosed_closedBall
  have hv : v ∈ K := mem_iInter.mpr fun a ↦ Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h a)
  have hcv : Convex ℝ K := convex_iInter fun _ ↦ convex_closedBall _ _
  obtain ⟨x,hx,hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨v,hv⟩ hk.isComplete hcv 0
  refine ⟨x,?_,?_⟩
  · intro a
    have ha : F.act a x ∈ K := by
      apply mem_iInter.mpr
      intro b
      have hb := Metric.mem_closedBall.mp (mem_iInter.mp hx (b-a))
      rw [← (F.act a).isometry.dist_eq x (F.act (b-a) v)] at hb
      change dist (F.act a x) ((F.act a * F.act (b-a)) v) ≤ r at hb
      rw [← F.act_add,show a+(b-a)=b by abel] at hb
      exact Metric.mem_closedBall.mpr hb
    have hm := hcv.midpoint_mem hx ha
    have hb : ‖(0:H) - x‖ ≤ ‖0 - midpoint ℝ x (F.act a x)‖ := by
      rw [hmin]
      exact ciInf_le (f:=fun z : K ↦ ‖(0:H) - z.val‖) ⟨0,by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩
        ⟨_,hm⟩
    rw [zero_sub,norm_neg,zero_sub,norm_neg,midpoint_eq_smul_add,norm_smul] at hb
    norm_num at hb
    have hpar := parallelogram_law_with_norm ℂ x (F.act a x)
    rw [LinearIsometryEquiv.norm_map] at hpar
    have hle : 2 * ‖x‖ ≤ ‖x + F.act a x‖ := by linarith
    have hz : ‖x - F.act a x‖ ^ 2 = 0 := by
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖x‖) hle 2]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm
  · have hb := Metric.mem_closedBall.mp (mem_iInter.mp hx 0)
    rw [F.act_zero,dist_eq_norm] at hb
    exact hb

end PairAction
end CoprimeShears
end

/- Descent -/
noncomputable section
namespace CoprimeShears
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def κ : ℝ := 1 / 100000000000000

lemma κ_pos : 0 < κ := by norm_num [κ]
lemma κ_small : κ < 1/100 := by norm_num [κ]

def NoImprove (F L : PairAction H) (x y : H) : Prop :=
  ∀ a b, F.Fixed a → L.Fixed b → ‖x-a‖ ≤ 10*‖x-y‖ → ‖y-b‖ ≤ 10*‖x-y‖ →
    (1-κ)*‖x-y‖ < ‖a-b‖

lemma descent [CompleteSpace H] (F L : PairAction H) (x₀ y₀ : H)
    (hx₀ : F.Fixed x₀) (hy₀ : L.Fixed y₀) (hn : 1/2 < ‖x₀‖)
    (hd : ‖x₀-y₀‖ ≤ κ/100)
    (hzero : ∀ x, F.Fixed x → L.Fixed x → x = 0) :
    ∃ x y, F.Fixed x ∧ L.Fixed y ∧ NoImprove F L x y := by
  classical
  by_contra h
  let S := {p : H × H | F.Fixed p.1 ∧ L.Fixed p.2}
  let z₀ : S := ⟨(x₀,y₀),hx₀,hy₀⟩
  let δ (z : S) := ‖z.val.1 - z.val.2‖
  let r := 1-κ
  have hr : r < 1 := sub_lt_self 1 κ_pos
  have hp : 0 ≤ r := by unfold r; linarith [κ_small]
  have step (z : S) : ∃ z' : S, dist z.val z'.val ≤ 10*δ z ∧ δ z' ≤ r*δ z := by
    have hn' : ¬NoImprove F L z.val.1 z.val.2 :=
      fun h' ↦ h ⟨_,_,z.property.1,z.property.2,h'⟩
    unfold NoImprove at hn'
    push Not at hn'
    obtain ⟨a,b,ha,hb,ha',hb',hle⟩ := hn'
    refine ⟨⟨(a,b),ha,hb⟩,?_,hle⟩
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_le ha' hb'
  choose T hT hδ using step
  let f (n : ℕ) := T^[n] z₀
  let g (n : ℕ) := (f n).val
  have recu (n : ℕ) : f (n+1) = T (f n) := Function.iterate_succ_apply' _ _ _
  have decay (n : ℕ) : δ (f n) ≤ δ z₀ * r^n := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [recu,pow_succ,← mul_assoc,mul_comm _ r]
      exact (hδ _).trans (mul_le_mul_of_nonneg_left ih hp)
  have diststep (n : ℕ) : dist (g n) (g (n+1)) ≤ (10*δ z₀)*r^n := by
    unfold g
    rw [recu,mul_assoc]
    exact (hT _).trans (mul_le_mul_of_nonneg_left (decay _) (by norm_num))
  obtain ⟨p,hp'⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r _ hr diststep)
  have hx := F.fixed_closed.mem_of_tendsto hp'.fst_nhds
    (Eventually.of_forall fun n ↦ (f n).property.1)
  have hy := L.fixed_closed.mem_of_tendsto hp'.snd_nhds
    (Eventually.of_forall fun n ↦ (f n).property.2)
  have heq : p.1 = p.2 := by
    have hlim : Tendsto (fun n ↦ δ (f n)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ ↦ norm_nonneg _) decay
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp hr).const_mul (δ z₀)
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (tendsto_nhds_unique (hp'.fst_nhds.sub hp'.snd_nhds).norm hlim))
  have hz := hzero p.1 hx (heq.symm ▸ hy)
  have hdist := dist_le_of_le_geometric_of_tendsto₀ r _ hr diststep hp'
  rw [Prod.dist_eq,hz,dist_zero_right] at hdist
  have hl : ‖x₀‖ ≤ 10*‖x₀-y₀‖ / (1-r) := le_trans (le_max_left _ _) hdist
  rw [show 1-r = κ by unfold r; ring,le_div_iff₀ κ_pos] at hl
  nlinarith [κ_pos]

end CoprimeShears
end

/- Block -/
noncomputable section
namespace CoprimeShears
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : G →* Iso H} {x y : H} {g : G}

def Block (g : G) : Prop := ∃ t, g = E01 t ∨ g = E10 t

lemma col02 (hx : (column π).Fixed x) (t : ℤ) : π (E02 t) x = x := by
  rw [← U_x]
  exact hx _

lemma col12 (hx : (column π).Fixed x) (t : ℤ) : π (E12 t) x = x := by
  rw [← U_y]
  exact hx _

lemma row20 (hy : (row π).Fixed y) (t : ℤ) : π (E20 t) y = y := by
  rw [← V_x]
  exact hy _

lemma row21 (hy : (row π).Fixed y) (t : ℤ) : π (E21 t) y = y := by
  rw [← V_y]
  exact hy _

lemma act_prod (π : G →* Iso H) (g h : G) (v : H) : π (g*h) v = π g (π h v) := by
  rw [map_mul]
  rfl

lemma Block.fixes (hg : Block g) (hx : (column π).Fixed x) (hy : (row π).Fixed y) :
    (column π).Fixed (π g x) ∧ (row π).Fixed (π g y) := by
  have hx' (a : Lattice) : π (U a) x = x := hx a
  have hy' (a : Lattice) : π (V a) y = y := hy a
  constructor
  · intro a
    change π (U a) (π g x) = _
    rw [← act_prod]
    obtain ⟨t,rfl|rfl⟩ := hg
    · rw [U_B,act_prod,hx']
    · rw [U_C,act_prod,hx']
  · intro a
    change π (V a) (π g y) = _
    rw [← act_prod]
    obtain ⟨t,rfl|rfl⟩ := hg
    · rw [V_B,act_prod,hy']
    · rw [V_C,act_prod,hy']

lemma mv_zero (hg : π g x = x) : mv π x g = 0 := by
  simp [mv,hg]

lemma mv_near (hg : π g y = y) (x : H) : mv π x g ≤ 2*‖x-y‖ := by
  have h : ‖y - π g x‖ = ‖x-y‖ := by
    rw [norm_sub_rev,← LinearIsometryEquiv.norm_map (π g) (x-y),map_sub,hg]
  unfold mv
  linarith [norm_sub_le_norm_sub_add_norm_sub x y (π g x)]

lemma Block.moves (hg : Block g) (hx : (column π).Fixed x) (hy : (row π).Fixed y) :
    mv π x g ≤ 4*‖x-y‖ ∧ mv π y g ≤ 4*‖x-y‖ := by
  have aux {a b : G} (ha : π a x = x) (hb : π b y = y) :
      mv π x (a*b*a⁻¹*b⁻¹) ≤ 4*‖x-y‖ ∧ mv π y (a*b*a⁻¹*b⁻¹) ≤ 4*‖x-y‖ := by
    constructor
    · linarith [move_comm π x a b,mv_zero ha,mv_near hb x]
    · linarith [move_comm π y a b,mv_zero hb,mv_near ha y,norm_sub_rev x y]
  obtain ⟨t,rfl|rfl⟩ := hg
  · simpa only [← comm01,mul_one] using aux (col02 hx t) (row21 hy 1)
  · simpa only [← comm10,mul_one] using aux (col12 hx t) (row20 hy 1)

lemma NoImprove.positive (hn : NoImprove (column π) (row π) x y)
    (hx : (column π).Fixed x) (hy : (row π).Fixed y) : 0 < ‖x-y‖ := by
  have h := hn x y hx hy (by simp) (by simp)
  by_contra! hz
  have he := le_antisymm hz (norm_nonneg _)
  rw [he,mul_zero] at h
  exact lt_irrefl _ h

lemma NoImprove.delta (hn : NoImprove (column π) (row π) x y)
    (hx : (column π).Fixed x) (hy : (row π).Fixed y) (hg : Block g) :
    mv π (x-y) g ≤ ‖x-y‖ / 1000000 := by
  obtain ⟨hfx,hfy⟩ := hg.fixes hx hy
  obtain ⟨hmx,hmy⟩ := hg.moves hx hy
  unfold mv at hmx hmy ⊢
  have hp := hn.positive hx hy
  have h := hn _ _ (PairAction.fixed_mid hx hfx) (PairAction.fixed_mid hy hfy)
    (by rw [norm_sub_rev,mid_distance]; linarith) (by rw [norm_sub_rev,mid_distance]; linarith)
  rw [mid_sub,← map_sub,mid_norm] at h
  have hpar := parallelogram_law_with_norm ℂ (x-y) (π g (x-y))
  rw [LinearIsometryEquiv.norm_map] at hpar
  have hsq := pow_le_pow_left₀ (show 0 ≤ (1-κ)*‖x-y‖ by
    exact mul_nonneg (by linarith [κ_small]) hp.le) h.le 2
  apply le_of_sq_le_sq _ (by positivity)
  unfold κ at hsq
  linarith [sq_nonneg ‖x-y‖]

def cyclic (π : G →* Iso H) {i j : I3} (h : i ≠ j) : PairAction H where
  act a := π (E h a.1)
  act_zero := by simp
  act_add a b := by rw [Prod.fst_add,elementary_add,map_mul]

lemma move_from_difference [CompleteSpace H] {i j : I3} (h : i ≠ j) (t : ℤ) {r : ℝ}
    (hm : ∀ s, mv π (x-π (E h t) x) (E h s) ≤ r) : mv π x (E h t) ≤ r := by
  let z := x - π (E h t) x
  obtain ⟨a,ha,hd⟩ := (cyclic π h).fixed_near z (r:=r) (fun b ↦ hm b.1)
  have hfix : π (E h t) a = a := ha (t,0)
  have hort : ⟪z,a⟫_ℂ = 0 := by
    have hinner := (π (E h t)).inner_map_map x a
    rw [hfix] at hinner
    unfold z
    rw [inner_sub_left,hinner,sub_self]
  have hsq := norm_sub_sq (𝕜:=ℂ) z a
  rw [hort] at hsq
  simp only [map_zero,mul_zero,sub_zero] at hsq
  rw [norm_sub_rev] at hd
  exact (le_of_sq_le_sq (by nlinarith [sq_nonneg ‖a‖] : ‖z‖^2 ≤ ‖z-a‖^2) (norm_nonneg _)).trans hd

lemma NoImprove.moves [CompleteSpace H] (hn : NoImprove (column π) (row π) x y)
    (hx : (column π).Fixed x) (hy : (row π).Fixed y) (hg : Block g) :
    mv π x g ≤ ‖x-y‖/100000 ∧ mv π y g ≤ ‖x-y‖/100000 := by
  obtain ⟨hfx,hfy⟩ := hg.fixes hx hy
  have hz := PairAction.fixed_sub hx hfx
  have hz' := PairAction.fixed_sub hy hfy
  have he : ‖(x-π g x) - (y-π g y)‖ ≤ ‖x-y‖/1000000 := by
    have h := hn.delta hx hy hg
    unfold mv at h
    rw [map_sub,show (x-y)-(π g x-π g y) = (x-π g x)-(y-π g y) by abel] at h
    exact h
  have hall (a : G) (ha : Block a) :
      mv π (x-π g x) a ≤ ‖x-y‖/100000 ∧ mv π (y-π g y) a ≤ ‖x-y‖/100000 := by
    obtain ⟨h1,h2⟩ := ha.moves hz hz'
    constructor <;> linarith [norm_nonneg (x-y)]
  obtain ⟨t,rfl|rfl⟩ := hg
  · exact ⟨move_from_difference _ t (fun s ↦ (hall (E01 s) ⟨s,Or.inl rfl⟩).1),
      move_from_difference _ t (fun s ↦ (hall (E01 s) ⟨s,Or.inl rfl⟩).2)⟩
  · exact ⟨move_from_difference _ t (fun s ↦ (hall (E10 s) ⟨s,Or.inr rfl⟩).1),
      move_from_difference _ t (fun s ↦ (hall (E10 s) ⟨s,Or.inr rfl⟩).2)⟩

end CoprimeShears
end

/- Swap -/
noncomputable section
namespace CoprimeShears

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : G →* Iso H} {x y : H}

lemma swap_moves (hx : (column π).Fixed x) (hy : (row π).Fixed y) :
    mv π x W ≤ 4*‖x-y‖ ∧ mv π y W ≤ 4*‖x-y‖ := by
  have aux (z : H) : mv π z W ≤ 2*mv π z (E02 1) + mv π z (E20 (-1)) := by
    unfold W
    linarith [move_prod π z (E02 1 * E20 (-1)) (E02 1),move_prod π z (E02 1) (E20 (-1))]
  constructor
  · linarith [aux x,mv_zero (col02 hx 1),mv_near (row20 hy (-1)) x,norm_nonneg (x-y)]
  · linarith [aux y,mv_zero (row20 hy (-1)),mv_near (col02 hx 1) y,norm_sub_rev x y]

lemma move_conj (π : G →* Iso H) (v : H) {g a b : G} (h : a*g = g*b) :
    mv π (π g v) a = mv π v b := by
  unfold mv
  rw [← act_prod,h,act_prod,← map_sub,LinearIsometryEquiv.norm_map]

lemma NoImprove.swap_near [CompleteSpace H] (hn : NoImprove (column π) (row π) x y)
    (hx : (column π).Fixed x) (hy : (row π).Fixed y) :
    ∃ x' y', (column π).Fixed x' ∧ (row π).Fixed y' ∧
      ‖x' - π W y‖ ≤ ‖x-y‖ / 100000 ∧ ‖y' - π W x‖ ≤ ‖x-y‖ / 100000 := by
  have hu (a : Lattice) : mv π (π W y) (U a) ≤ ‖x-y‖ / 100000 := by
    rw [move_conj π y (U_W a)]
    have h := (hn.moves hx hy (show Block (E10 (-a.2)) from ⟨_,Or.inr rfl⟩)).2
    linarith [move_prod π y (E20 (-a.1)) (E10 (-a.2)),mv_zero (row20 hy (-a.1))]
  have hv (a : Lattice) : mv π (π W x) (V a) ≤ ‖x-y‖ / 100000 := by
    rw [move_conj π x (V_W a)]
    have h := (hn.moves hx hy (show Block (E01 (-a.2)) from ⟨_,Or.inl rfl⟩)).1
    linarith [move_prod π x (E02 (-a.1)) (E01 (-a.2)),mv_zero (col02 hx (-a.1))]
  obtain ⟨x',hx',h1⟩ := (column π).fixed_near _ hu
  obtain ⟨y',hy',h2⟩ := (row π).fixed_near _ hv
  exact ⟨x',y',hx',hy',h1,h2⟩

lemma NoImprove.flip [CompleteSpace H] (hn : NoImprove (column π) (row π) x y)
    (hx : (column π).Fixed x) (hy : (row π).Fixed y) :
    ‖(x-y) + π W (x-y)‖ ≤ ‖x-y‖ / 50 := by
  obtain ⟨a,b,ha,hb,ha',hb'⟩ := hn.swap_near hx hy
  obtain ⟨haW,hbW⟩ := swap_moves hx hy
  unfold mv at haW hbW
  have hp := hn.positive hx hy
  have hxa : ‖x - mid x a‖ ≤ 10*‖x-y‖ := by
    rw [norm_sub_rev,mid_distance]
    linarith [norm_sub_le_norm_sub_add_norm_sub x y a,
      norm_sub_le_norm_sub_add_norm_sub y (π W y) a,norm_sub_rev a (π W y)]
  have hyb : ‖y - mid y b‖ ≤ 10*‖x-y‖ := by
    rw [norm_sub_rev,mid_distance]
    linarith [norm_sub_le_norm_sub_add_norm_sub y x b,norm_sub_rev x y,
      norm_sub_le_norm_sub_add_norm_sub x (π W x) b,norm_sub_rev b (π W x)]
  have h := hn _ _ (PairAction.fixed_mid hx ha) (PairAction.fixed_mid hy hb) hxa hyb
  rw [mid_sub,mid_norm] at h
  have he : ‖x-y+(a-b)‖ ≤ ‖x-y-π W (x-y)‖ + (‖a-π W y‖ + ‖b-π W x‖) := by
    rw [map_sub,show x-y+(a-b) = x-y-(π W x-π W y) + ((a-π W y)-(b-π W x)) by abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
  have hlow : (2 - 1/10000)*‖x-y‖ ≤ ‖x-y-π W (x-y)‖ := by
    unfold κ at h
    linarith
  have hpar := parallelogram_law_with_norm ℂ (x-y) (π W (x-y))
  rw [LinearIsometryEquiv.norm_map] at hpar
  apply le_of_sq_le_sq _ (by positivity)
  linarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) hp.le) hlow 2,sq_nonneg ‖x-y‖]

lemma NoImprove.transfer [CompleteSpace H] (hn : NoImprove (column π) (row π) x y)
    (hx : (column π).Fixed x) (hy : (row π).Fixed y)
    {a b : G} (hab : W*b = a*W) (hb : Block b) :
    mv π (x-y) a ≤ ‖x-y‖ / 15 := by
  let z := x-y
  have h1 : mv π (π W z) a ≤ ‖z‖/1000000 := by
    rw [move_conj π z hab.symm]
    exact hn.delta hx hy hb
  have h2 : ‖z + π W z‖ ≤ ‖z‖ / 50 := hn.flip hx hy
  have h3 : ‖z - π a z‖ ≤ ‖z+π W z‖ + ‖π W z - π a (π W z)‖ + ‖π a (z+π W z)‖ := by
    rw [show z - π a z = (z+π W z)-(π W z-π a (π W z))-π a (z+π W z) by rw [map_add]; abel]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [LinearIsometryEquiv.norm_map] at h3
  change ‖z - π a z‖ ≤ ‖z‖/15
  unfold mv at h1
  linarith [norm_nonneg z]

theorem NoImprove.impossible [CompleteSpace H] (hn : NoImprove (column π) (row π) x y)
    (hx : (column π).Fixed x) (hy : (row π).Fixed y) : False := by
  let z := x-y
  have hb : mv π z (E01 1) ≤ ‖z‖/1000000 := hn.delta hx hy ⟨1,Or.inl rfl⟩
  have hc : mv π z (E10 1) ≤ ‖z‖/1000000 := hn.delta hx hy ⟨1,Or.inr rfl⟩
  have h12 : mv π z (E12 1) ≤ ‖z‖/15 := by
    simpa only [neg_neg] using hn.transfer hx hy (W_C (-1)) ⟨_,Or.inr rfl⟩
  have h21 : mv π z (E21 (-1)) ≤ ‖z‖/15 := hn.transfer hx hy (W_B 1) ⟨_,Or.inl rfl⟩
  have hp : 0 < ‖z‖ := hn.positive hx hy
  have h02 : mv π z (E02 1) ≤ ‖z‖/6 := by
    have h := move_comm π z (E01 1) (E12 1)
    rw [← comm02,one_mul] at h
    linarith
  have h20 : mv π z (E20 (-1)) ≤ ‖z‖/6 := by
    have h := move_comm π z (E21 (-1)) (E10 1)
    rw [← comm20,mul_one] at h
    linarith
  have hw : mv π z W ≤ ‖z‖/2 := by
    unfold W
    linarith [move_prod π z (E02 1 * E20 (-1)) (E02 1),move_prod π z (E02 1) (E20 (-1))]
  have hw' : ‖z + π W z‖ ≤ ‖z‖/50 := hn.flip hx hy
  have hle := norm_add_le (z-π W z) (z+π W z)
  rw [show z-π W z + (z+π W z) = (2:ℂ) • z by rw [two_smul]; abel,norm_smul] at hle
  rw [show ‖(2:ℂ)‖ = 2 by norm_num] at hle
  unfold mv at hw
  linarith

end CoprimeShears
end

/- Finish -/
noncomputable section
namespace CoprimeShears

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : G →* Iso H} {x : H}

theorem fixed_all (hx : (column π).Fixed x) (hy : (row π).Fixed x) (g : G) :
    π g x = x := by
  let S : Subgroup G :=
    { carrier := {a | π a x = x}
      mul_mem' := by
        intro a b ha hb
        change π a x = x at ha
        change π b x = x at hb
        change π (a*b) x = x
        rw [act_prod,hb,ha]
      one_mem' := by
        change π 1 x = x
        rw [map_one]; rfl
      inv_mem' := by
        intro a ha
        change π a x = x at ha
        change π a⁻¹ x = x
        apply (π a).injective
        rw [← act_prod,mul_inv_cancel,map_one,ha]
        rfl }
  have hB {a : G} (h : Block a) : π a x = x := by
    have hle := (h.moves hx hy).1
    simp only [mv,sub_self,norm_zero,mul_zero] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
  change g ∈ S
  apply elementary_generate S _ g
  intro i j hij t
  change π (E hij t) x = x
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
  · exact hB (show Block (E01 t) from ⟨t,Or.inl rfl⟩)
  · exact col02 hx t
  · exact hB (show Block (E10 t) from ⟨t,Or.inr rfl⟩)
  · exact col12 hx t
  · exact row20 hy t
  · exact row21 hy t

end CoprimeShears
open CoprimeShears

theorem OMA.solution : type_of% @OMA.S_mo_280665.main := by
  have hr : 0 < κ/1000 := div_pos κ_pos (by norm_num)
  obtain ⟨d,hd,hrel⟩ := uniform_relative hr
  refine ⟨d,hd,?_⟩
  intro p q hc H _ _ _ π hzero v hv
  by_contra h
  have hsmall : Small π v p q d := by
    intro i j hij s hs
    apply le_of_not_gt
    intro hgt
    apply h
    refine ⟨E hij s,⟨i,j,hij,?_⟩,hgt.le⟩
    rcases hs with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨x,hx,hxv⟩ := (column π).fixed_near v
    (hrel _ _ hc (column_controlled hv hd hsmall))
  obtain ⟨y,hy,hyv⟩ := (row π).fixed_near v
    (hrel _ _ hc (row_controlled hv hd hsmall))
  have hn : 1/2 < ‖x‖ := by
    linarith [norm_sub_norm_le v x,norm_sub_rev x v,κ_small]
  have hxy : ‖x-y‖ ≤ κ/100 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub x v y,norm_sub_rev y v,κ_pos]
  obtain ⟨a,b,ha,hb,hn'⟩ := descent _ _ x y hx hy hn hxy
    (fun z hz hz' ↦ hzero z (fixed_all hz hz'))
  exact hn'.impossible ha hb
end
