import OMAStatements.S_mo_401135

-- Problem: the (non-existent) group of conformal transformations
-- Upstream: formal-conjectures statements/mo-401135.lean:0 (declaration OMA.S_mo_401135.main)
-- Credit: @bdilouya

/- We prove triviality for every positive parameter.
   Normalize the middle disc to the unit disc. For the translation step observed by
   Henriques, use an exponential chart. Center the remaining embeddings by disc
   automorphisms. Split a centered embedding using a holomorphic square root,
   and linearize strict contractions after rescaling the germ at the origin. -/

noncomputable section
namespace DiscProof
open Set Metric Filter Topology
abbrev U (r : ℝ) := Metric.ball (0 : ℂ) r
def Good (q s : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (U 1) ∧ InjOn f (U 1) ∧ MapsTo f (U 1) (U s) ∧ U q ⊆ f '' U 1
def Center (q : ℝ) (f : ℂ → ℂ) : Prop := Good q 1 f ∧ f 0 = 0
structure Rules {G : Type} [Group G] (q s : ℝ) (L : (ℂ → ℂ) → G) : Prop where
  mul : ∀ {f g h : ℂ → ℂ}, Good q s f → Good q s g → Good q s h →
    MapsTo h (U q) (U 1) → (∀ z ∈ U q, f z = g (h z)) → L f = L g * L h
  one : L id = 1
lemma memU {r : ℝ} {z : ℂ} : z ∈ U r ↔ ‖z‖ < r := by simp [U]
lemma good_mono {q s : ℝ} {f : ℂ → ℂ} (hs : 1 < s) (hf : Good q 1 f) : Good q s f :=
  ⟨hf.1,hf.2.1,fun _ hx => memU.mpr (lt_trans (memU.mp (hf.2.2.1 hx)) hs),hf.2.2.2⟩

lemma invDiff {f : ℂ → ℂ} {V : Set ℂ} (ho : IsOpen V) (hf : DifferentiableOn ℂ f V)
    (hi : InjOn f V) : DifferentiableOn ℂ (Function.invFunOn f V) (f '' V) := by
  let g := Function.invFunOn f V
  have hgf : ∀ x ∈ V, g (f x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hmap : ∀ x ∈ V, 𝓝 (f x) ≤ map f (𝓝 x) := by
    intro x hx
    refine ((hf.analyticOnNhd ho x hx).eventually_constant_or_nhds_le_map_nhds).resolve_left ?_
    intro he
    obtain ⟨z, hn, hv, hz⟩ := (eventually_mem_nhdsWithin.and
      (((ho.eventually_mem hx).and he).filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ)))).exists
    exact hn (hi hv hx hz)
  have cont : ∀ x ∈ V, ContinuousAt g (f x) := by
    intro x hx
    rw [ContinuousAt, hgf x hx]
    have H : Tendsto (g ∘ f) (𝓝 x) (𝓝 x) := tendsto_id.congr'
      ((ho.eventually_mem hx).mono fun z hz => (hgf z hz).symm)
    refine Tendsto.mono_left ?_ (hmap x hx)
    rwa [Tendsto, Filter.map_map]
  have df : ∀ x ∈ V, deriv f x ≠ 0 → DifferentiableAt ℂ g (f x) := by
    intro x hx hd
    have hcomp : f ∘ g =ᶠ[𝓝 (f x)] id := by
      apply Filter.Eventually.filter_mono (hmap x hx)
      exact (ho.eventually_mem hx).mono fun z hz => congrArg f (hgf z hz)
    have hdg : HasDerivAt f (deriv f x) (g (f x)) := by
      rw [hgf x hx]
      exact (hf.differentiableAt (ho.mem_nhds hx)).hasDerivAt
    exact (HasDerivAt.of_comp_left (cont x hx) hdg (hasDerivAt_id _) hd hcomp).differentiableAt
  rintro _ ⟨x,hx,rfl⟩
  have d := (hf.analyticOnNhd ho x hx).deriv.eventually_eq_zero_or_eventually_ne_zero
  rcases d with d|d
  · obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (d.and (ho.eventually_mem hx))
    obtain ⟨z,hn,hz⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_mem_set.mpr (ball_mem_nhds x hr)).filter_mono
        (nhdsWithin_le_nhds (s := {x}ᶜ)))).exists
    have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected
      (hf.mono (fun w hw => (hsub hw).2)) (fun w hw => (hsub hw).1) hz (mem_ball_self hr)
    exact (hn (hi (hsub hz).2 hx he)).elim
  · apply DifferentiableAt.differentiableWithinAt
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ (cont x hx)).differentiableAt
    rw [eventually_nhdsWithin_iff]
    apply Filter.Eventually.filter_mono (hmap x hx)
    rw [eventually_nhdsWithin_iff] at d
    exact (d.and (ho.eventually_mem hx)).mono fun z hz hn =>
      df z hz.2 (hz.1 fun h => hn (congrArg f (show z = x from h)))

def mob (b z : ℂ) : ℂ := (z + b) / (1 + star b * z)
lemma moblt {b z : ℂ} (hb : b ∈ U 1) (hz : z ∈ U 1) :
    ‖z+b‖ < ‖1 + star b * z‖ := by
  have h1 : 0 < 1 - ‖b‖^2 := by nlinarith [memU.mp hb,norm_nonneg b]
  have h2 : 0 < 1 - ‖z‖^2 := by nlinarith [memU.mp hz,norm_nonneg z]
  have he : ‖1 + star b * z‖^2 - ‖z + b‖^2 = (1 - ‖b‖^2) * (1 - ‖z‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  nlinarith [mul_pos h1 h2, norm_nonneg (1 + star b * z)]
lemma mobDen {b z : ℂ} (hb : b ∈ U 1) (hz : z ∈ U 1) : 1 + star b * z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (moblt hb hz))
lemma mobDiff {b : ℂ} (hb : b ∈ U 1) : DifferentiableOn ℂ (mob b) (U 1) := by
  exact (differentiableOn_id.add_const b).div
    (show DifferentiableOn ℂ (fun z => 1 + star b * z) (U 1) by fun_prop)
      (fun _ hz => mobDen hb hz)
lemma mobMaps {b : ℂ} (hb : b ∈ U 1) : MapsTo (mob b) (U 1) (U 1) := by
  intro z hz
  rw [memU,mob,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (mobDen hb hz))).mpr (moblt hb hz)
lemma negU {z : ℂ} {r : ℝ} (h : z ∈ U r) : -z ∈ U r := by simpa [memU] using h
lemma mobInv {b z : ℂ} (hb : b ∈ U 1) (hz : z ∈ U 1) : mob (-b) (mob b z) = z := by
  rw [mob,div_eq_iff (mobDen (negU hb) (mobMaps hb hz)), star_neg, mob]
  have h : (z + b) / (1 + star b * z) * (1 + star b * z) = z+b :=
    div_mul_cancel₀ _ (mobDen hb hz)
  linear_combination h
lemma mobGood {b : ℂ} (hb : b ∈ U 1) {q : ℝ} (hq : q < 1) : Good q 1 (mob b) := by
  refine ⟨mobDiff hb, ?_, mobMaps hb, ?_⟩
  · intro z hz w hw he
    rw [← mobInv hb hz,he,mobInv hb hw]
  · intro z hz
    have hz' : z ∈ U 1 := memU.mpr ((memU.mp hz).trans hq)
    exact ⟨_,mobMaps (negU hb) hz', by simpa using mobInv (negU hb) hz'⟩

lemma mobHalf {a : ℂ} (ha : a ∈ U 1) : ∃ b ∈ U 1, mob b (mob b 0) = a := by
  let t := Real.sqrt (1 - ‖a‖ ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hq : t^2 = 1 - ‖a‖^2 := Real.sq_sqrt (by nlinarith [memU.mp ha,norm_nonneg a])
  let b : ℂ := a / ↑(1+t)
  have ho : 0 < 1+t := by linarith
  have hb : b ∈ U 1 := by
    rw [memU,show b = a / ↑(1+t) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ho,div_lt_one ho]
    exact (memU.mp ha).trans_le (by linarith)
  refine ⟨b,hb,?_⟩
  have hq' : (t:ℂ)^2 = 1 - star a * a := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    exact_mod_cast hq
  have hn : (1:ℂ) + ↑t ≠ 0 := by exact_mod_cast ho.ne'
  rw [show mob b 0 = b by simp [mob],mob,div_eq_iff (mobDen hb hb)]
  simp only [b,Complex.ofReal_add, Complex.ofReal_one, star_div₀,star_add,star_one,
    Complex.star_def,Complex.conj_ofReal]
  field_simp
  rw [Complex.star_def] at hq'
  linear_combination -a * hq'

lemma moveGood {f : ℂ → ℂ} {q s : ℝ} (hf : Good q s f) {b : ℂ}
    (hb : b ∈ U 1) : Good q s (f ∘ mob b) := by
  refine ⟨hf.1.comp (mobDiff hb) (mobMaps hb),hf.2.1.comp (mobGood hb (q := 0) zero_lt_one).2.1
    (mobMaps hb), hf.2.2.1.comp (mobMaps hb),?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hf.2.2.2 hy
  exact ⟨_,mobMaps (negU hb) hx,by simp [Function.comp_apply,show mob b (mob (-b) x) = x by
    simpa using mobInv (negU hb) hx]⟩

lemma centerReduce {G : Type} [Group G] {q s : ℝ} {L : (ℂ → ℂ) → G}
    (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (rules : Rules q s L)
    (scal : ∀ c : ℂ, q ≤ ‖c‖ → ‖c‖ ≤ s → L (fun z => c*z) = 1)
    (kill : ∀ f, Good q s f → f 0 = 0 → L f = 1)
    (f : ℂ → ℂ) (hf : Good q s f) : L f = 1 := by
  obtain ⟨a,ha,ha0⟩ := hf.2.2.2 (mem_ball_self hq)
  obtain ⟨b,hb,he⟩ := mobHalf ha
  have incl : U q ⊆ U 1 := ball_subset_ball hq1.le
  have mm : ∀ {c : ℂ}, c ∈ U 1 → MapsTo (mob c) (U q) (U 1) :=
    fun hc => (mobMaps hc).mono_left incl
  have mg : ∀ {c : ℂ}, c ∈ U 1 → Good q s (mob c) :=
    fun hc => good_mono hs (mobGood hc hq1)
  have hg : Good q s id := good_mono hs ⟨differentiableOn_id,injOn_id _, mapsTo_id _,
    by simpa using incl⟩
  let n : ℂ → ℂ := fun z => -z
  have nh : Good q s n := good_mono hs ⟨by unfold n; fun_prop, neg_injective.injOn,
    fun _ hz => negU hz,fun z hz => ⟨-z,negU (incl hz),neg_neg z⟩⟩
  have hn : L n = 1 := by simpa [n] using scal (-1) (by simpa using hq1.le) (by simpa using hs.le)
  have aux := moveGood nh hb
  have h1 := rules.mul aux nh (mg hb) (mm hb) (fun _ _ => rfl)
  have h2 := rules.mul aux (mg (negU hb)) nh (fun _ hz => negU (incl hz)) (by
    intro z _
    simp [n,mob]
    ring)
  rw [hn,one_mul] at h1
  rw [hn,mul_one] at h2
  have h3 := rules.mul hg (mg (negU hb)) (mg hb) (mm hb) (fun _ hz => (mobInv hb (incl hz)).symm)
  rw [rules.one,← h2,h1] at h3
  let f' := f ∘ mob b
  have hf' : Good q s f' := moveGood hf hb
  have hh := kill (f' ∘ mob b) (moveGood hf' hb) (by simpa [f',he] using ha0)
  rw [rules.mul (moveGood hf' hb) hf' (mg hb) (mm hb) (fun _ _ => rfl),
    rules.mul hf' hf (mg hb) (mm hb) (fun _ _ => rfl),mul_assoc,← h3,mul_one] at hh
  exact hh

/-- Shrink the disk to bound the first and second divided differences. -/
private lemma germ_bounds {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (U 1)) (hz : f 0 = 0)
    (hc : 0 < ‖deriv f 0‖) (hc1 : ‖deriv f 0‖ < 1) :
    ∃ b C r : ℝ, 0 < b ∧ b < 1 ∧ b ^ 2 < ‖deriv f 0‖ ∧ 0 < C ∧ 0 < r ∧
      U r ⊆ U 1 ∧ ∀ z ∈ U r, ‖f z‖ ≤ b * ‖z‖ ∧ ‖f z - deriv f 0 * z‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨b,hb,hbs⟩ := exists_between (show ‖deriv f 0‖ < Real.sqrt ‖deriv f 0‖ by
    have h := Real.sq_sqrt hc.le
    nlinarith [Real.sqrt_nonneg ‖deriv f 0‖, mul_pos hc (sub_pos.mpr hc1)])
  have hb0 := hc.trans hb
  have hb2 : b ^ 2 < ‖deriv f 0‖ := by
    nlinarith [Real.sq_sqrt hc.le]
  have hb1 : b < 1 := by nlinarith
  have hu : U 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 zero_lt_one
  let D := dslope f 0
  let E := dslope D 0
  have hd : DifferentiableOn ℂ D (U 1) := (Complex.differentiableOn_dslope hu).mpr hf
  have he : ContinuousAt E 0 := continuousAt_dslope_same.mpr (hd.differentiableAt hu)
  let C := ‖E 0‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), ‖D z‖ < b :=
    (hd.differentiableAt hu).continuousAt.norm.eventually (gt_mem_nhds (by simpa [D] using hb))
  have h₂ : ∀ᶠ z in 𝓝 (0 : ℂ), ‖E z‖ < C :=
    he.norm.eventually (gt_mem_nhds (by simp [C]))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_mem_set.mpr hu).and (h₁.and h₂))
  refine ⟨b,C,r,hb0,hb1,hb2,hC,hr,fun z hz' => (h z hz').1,?_⟩
  intro z hz'
  have hd1 : f z = z * D z := by
    simpa [hz, D, smul_eq_mul] using (sub_smul_dslope f 0 z).symm
  have hd2 : D z - deriv f 0 = z * E z := by
    simpa [E, D, smul_eq_mul] using (sub_smul_dslope D 0 z).symm
  constructor
  · rw [hd1,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (h z hz').2.1.le (norm_nonneg z)
  · rw [hd1, mul_comm (deriv f 0), ← mul_sub, hd2, norm_mul, norm_mul,
      ← mul_assoc, ← sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (h z hz').2.2.le (sq_nonneg _)

/-- Koenigs' local linearization at an attracting fixed point with nonzero multiplier.
The correction to the identity is the series of successive differences of normalized
iterates. Its derivative vanishes term by term at the origin. -/
lemma koenigs {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (U 1)) (hz : f 0 = 0)
    (hc : 0 < ‖deriv f 0‖) (hc1 : ‖deriv f 0‖ < 1) :
    ∃ K : ℂ → ℂ, K 0 = 0 ∧ HasDerivAt K 1 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ K z ∧ K (f z) = deriv f 0 * K z) := by
  obtain ⟨b,C,r,hb,hb1,hb2,hC,hr,hr1,hbnd⟩ := germ_bounds hf hz hc hc1
  let c := deriv f 0
  have hc0 : c ≠ 0 := norm_pos_iff.mp hc
  have hc' : 0 < ‖c‖ := hc
  have hmaps : MapsTo f (U r) (U r) := by
    intro z hz'
    refine memU.mpr ((hbnd z hz').1.trans_lt ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) hb1.le).trans_lt (memU.mp hz')
  have hiter (n : ℕ) (z : ℂ) (h : z ∈ U r) : ‖f^[n] z‖ ≤ b ^ n * r := by
    induction n with
    | zero => simpa using (memU.mp h).le
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (hbnd _ (hmaps.iterate n h)).1.trans (mul_le_mul_of_nonneg_left ih hb.le)
  let g : ℕ → ℂ → ℂ := fun n z => (f^[n+1] z - c * f^[n] z) / c ^ (n+1)
  let u : ℕ → ℝ := fun n => (C * r ^ 2 / ‖c‖) * (b ^ 2 / ‖c‖) ^ n
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ b ^ 2 / ‖c‖)
      ((div_lt_one hc').mpr hb2)).mul_left _
  have bound (n : ℕ) (z : ℂ) (h : z ∈ U r) : ‖g n z‖ ≤ u n := by
    unfold g u
    rw [norm_div, norm_pow, Function.iterate_succ_apply']
    calc
      _ ≤ (C * ‖f^[n] z‖ ^ 2) / ‖c‖ ^ (n+1) :=
        div_le_div_of_nonneg_right (hbnd _ (hmaps.iterate n h)).2 (by positivity)
      _ ≤ (C * (b ^ n * r) ^ 2) / ‖c‖ ^ (n+1) := by
        gcongr
        exact hiter n z h
      _ = _ := by rw [div_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, pow_succ]; ring
  have hd (n : ℕ) : DifferentiableOn ℂ (g n) (U r) :=
    (((hf.mono hr1).iterate hmaps (n+1)).sub
      (((hf.mono hr1).iterate hmaps n).const_mul c)).div_const _
  have hr0 : (0 : ℂ) ∈ U r := mem_ball_self hr
  have hfd : HasDerivAt f c 0 :=
    (hf.differentiableAt (ball_mem_nhds 0 zero_lt_one)).hasDerivAt
  have hd0 (n : ℕ) : deriv (g n) 0 = 0 := by
    have h := (((hfd.iterate 0 hz (n+1)).sub
      ((hfd.iterate 0 hz n).const_mul c)).div_const (c^(n+1))).deriv
    simpa only [g, Pi.sub_apply, pow_succ', sub_self, zero_div] using! h
  let H := fun z => ∑' n, g n z
  have hhol : DifferentiableOn ℂ H (U r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu hd isOpen_ball bound
  have hsum : HasSum (fun _ : ℕ => (0 : ℂ)) (deriv H 0) := by
    simpa only [hd0] using
      Complex.hasSum_deriv_of_summable_norm hu hd isOpen_ball bound hr0
  have hzero : deriv H 0 = 0 := hsum.unique hasSum_zero
  refine ⟨fun z => z + H z, ?_, ?_, ?_⟩
  · simp [H, g, Function.iterate_fixed hz, hz]
  · have h := (hhol.differentiableAt (ball_mem_nhds 0 hr)).hasDerivAt
    simpa only [hzero,add_zero] using! (hasDerivAt_id' (0 : ℂ)).add h
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z h
    refine ⟨differentiableAt_id.add (hhol.differentiableAt (isOpen_ball.mem_nhds h)),?_⟩
    have hg : Summable (fun n => g n z) := Summable.of_norm_bounded hu fun n => bound n z h
    have shift (n : ℕ) : g n (f z) = c * g (n+1) z := by
      unfold g
      rw [Function.iterate_succ_apply f (n+1) z, Function.iterate_succ_apply f n z,
        pow_succ' c (n+1)]
      field_simp
    change f z + (∑' n, g n (f z)) = c * (z + ∑' n, g n z)
    rw [hg.tsum_eq_zero_add, tsum_congr shift, tsum_mul_left]
    have hstart : c * g 0 z = f z - c * z := by
      simp [g]
      field_simp
    linear_combination -hstart

private lemma linearizer_bound {K : ℂ → ℂ} (h : HasDerivAt K 1 0) (h0 : K 0 = 0)
    {b : ℝ} (hb : 1 < b) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ‖K z‖ ≤ b * ‖z‖ := by
  have h' : ∀ᶠ z in 𝓝 (0 : ℂ), ‖dslope K 0 z‖ < b :=
    (continuousAt_dslope_same.mpr h.differentiableAt).norm.eventually
      (gt_mem_nhds (by simpa [h.deriv] using hb))
  filter_upwards [h'] with z hz
  have he : K z = z * dslope K 0 z := by
    simpa [h0,smul_eq_mul] using (sub_smul_dslope K 0 z).symm
  rw [he,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg z)

/-- Rescale the linearizing germ and its local inverse so that both sides
of the conjugacy relation define admissible generators. -/
lemma localCharts {f : ℂ → ℂ} {q s : ℝ} (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s)
    (hf : DifferentiableOn ℂ f (U 1)) (hz : f 0 = 0)
    (hc : q < ‖deriv f 0‖) (hc1 : ‖deriv f 0‖ < 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ k : ℂ → ℂ, Good q s k ∧ MapsTo k (U q) (U 1) ∧
      Good q s (fun z => deriv f 0 * k z) ∧
      ∀ z ∈ U 1, k (f (r*z) / r) = deriv f 0 * k z := by
  let c := deriv f 0
  have hc0 : 0 < ‖c‖ := hq.trans hc
  have hcne : c ≠ 0 := norm_pos_iff.mp hc0
  obtain ⟨K,hK0,hK,h⟩ := koenigs hf hz hc0 hc1
  have hst : HasStrictDerivAt K 1 0 := by
    have hd : DifferentiableOn ℂ K {z | DifferentiableAt ℂ K z} :=
      fun z hz' => DifferentiableAt.differentiableWithinAt hz'
    have hu : {z | DifferentiableAt ℂ K z} ∈ 𝓝 (0 : ℂ) := h.mono fun _ hz' => hz'.1
    simpa only [hK.deriv] using (hd.analyticAt hu).hasStrictDerivAt
  let J := hst.localInverse K 1 0 one_ne_zero
  have hL : ∀ᶠ z in 𝓝 (0 : ℂ), J (K z) = z := hst.eventually_left_inverse one_ne_zero
  have hR : ∀ᶠ z in 𝓝 (0 : ℂ), K (J z) = z := by
    simpa only [hK0] using hst.eventually_right_inverse one_ne_zero
  have hJ0 : J 0 = 0 := by simpa only [hK0] using hL.self_of_nhds
  have hJ : HasDerivAt J 1 0 := by
    simpa only [hK0,inv_one] using (hst.to_localInverse one_ne_zero).hasDerivAt
  obtain ⟨b,hb,hbs⟩ := exists_between (lt_min hs ((lt_div_iff₀ hq).mpr (by simpa using hc)))
  have hbs' : b < s := (lt_min_iff.mp hbs).1
  have hbq : b * q < ‖c‖ := (lt_div_iff₀ hq).mp (lt_min_iff.mp hbs).2
  have hb0 := zero_lt_one.trans hb
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (h.and (hL.and (hR.and ((linearizer_bound hK hK0 hb).and (linearizer_bound hJ hJ0 hb)))))
  filter_upwards [eventually_mem_nhdsWithin,
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds] with r hr hrd
  have hr0 : 0 < r := hr
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hsz {z : ℂ} (hz' : z ∈ U 1) : (r:ℂ) * z ∈ U δ := by
    rw [memU,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
    exact (mul_le_of_le_one_right hr0.le (memU.mp hz').le).trans_lt hrd
  let k := fun z : ℂ => K (r*z) / r
  have hkhol : DifferentiableOn ℂ k (U 1) := by
    intro z hz'
    have hd := (hball _ (hsz hz')).1.1
    exact ((hd.comp z (show DifferentiableAt ℂ (fun t : ℂ => (r:ℂ)*t) z by fun_prop)).div_const
      (r:ℂ)).differentiableWithinAt
  have hki : InjOn k (U 1) := by
    intro x hx y hy hxy
    have hh := congrArg J ((div_left_inj' hr').mp hxy)
    rw [(hball _ (hsz hx)).2.1,(hball _ (hsz hy)).2.1] at hh
    exact mul_left_cancel₀ hr' hh
  have scale {A : ℂ → ℂ} {z : ℂ} (ha : ‖A (r*z)‖ ≤ b * ‖(r:ℂ)*z‖) :
      ‖A (r*z) / r‖ ≤ b * ‖z‖ := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hr')]
    rw [norm_mul] at ha
    exact ha.trans_eq (by ring)
  have hkn {z : ℂ} (hz' : z ∈ U 1) : ‖k z‖ ≤ b * ‖z‖ :=
    scale (hball _ (hsz hz')).2.2.2.1
  have hku : MapsTo k (U 1) (U s) := by
    intro z hz'
    exact memU.mpr ((hkn hz').trans_lt
      ((mul_le_of_le_one_right hb0.le (memU.mp hz').le).trans_lt hbs'))
  have hcover {w : ℂ} (hw : b * ‖w‖ < 1) : w ∈ k '' U 1 := by
    have hw' : w ∈ U 1 := memU.mpr
      ((le_mul_of_one_le_left (norm_nonneg w) hb.le).trans_lt hw)
    refine ⟨J (r*w) / r, memU.mpr ((scale (hball _ (hsz hw')).2.2.2.2).trans_lt hw), ?_⟩
    unfold k
    rw [mul_div_cancel₀ _ hr', (hball _ (hsz hw')).2.2.1, mul_div_cancel_left₀ _ hr']
  have hqbound {z : ℂ} (hz' : z ∈ U q) : b * ‖z‖ < ‖c‖ :=
    (mul_le_mul_of_nonneg_left (memU.mp hz').le hb0.le).trans_lt hbq
  refine ⟨k,⟨hkhol,hki,hku,fun _ hw => hcover ((hqbound hw).trans hc1)⟩,?_,
    ⟨hkhol.const_mul c,?_,?_,?_⟩,?_⟩
  · intro z hz'
    exact memU.mpr ((hkn (ball_subset_ball hq1.le hz')).trans_lt ((hqbound hz').trans hc1))
  · intro x hx y hy hxy
    exact hki hx hy (mul_left_cancel₀ hcne hxy)
  · intro z hz'
    rw [memU,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1.le).trans_lt (memU.mp (hku hz'))
  · intro w hw
    have hw' : b * ‖w / c‖ < 1 := by
      rw [norm_div,← mul_div_assoc,div_lt_iff₀ hc0,one_mul]
      exact hqbound hw
    obtain ⟨z,hz',he⟩ := hcover hw'
    exact ⟨z,hz',by change c * k z = w; rw [he,mul_div_cancel₀ _ hcne]⟩
  · intro z hz'
    unfold k
    rw [mul_div_cancel₀ _ hr', (hball _ (hsz hz')).1.2, mul_div_assoc]

/-- A derivative at zero controls a rescaled chart uniformly on the ball of radius two. -/
private lemma chart_scale {f : ℂ → ℂ} (hf : HasDerivAt f 1 0) {k : ℝ} (hk : 1 < k) :
    ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), ∀ z : ℂ, ‖z‖ < 2 →
      ‖(f (a*z) - f 0) / a‖ ≤ k * ‖z‖ := by
  have hd : ∀ᶠ w in 𝓝 (0 : ℂ), ‖dslope f 0 w‖ < k :=
    (continuousAt_dslope_same.mpr hf.differentiableAt).norm.eventually
      (gt_mem_nhds (by simpa [hf.deriv] using hk))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hd
  filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hr)] with a ha
  intro z hz
  by_cases ha0 : a = 0
  · subst a
    simp
    exact mul_nonneg (by linarith) (norm_nonneg _)
  have haz : a * z ∈ U r := by
    rw [memU, norm_mul]
    nlinarith [memU.mp ha, mul_le_mul_of_nonneg_left hz.le (norm_nonneg a)]
  have heq : (f (a*z) - f 0) / a = dslope f 0 (a*z) * z := by
    rw [← sub_smul_dslope f 0 (a*z), sub_zero, smul_eq_mul]
    field_simp
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ haz).le (norm_nonneg _)

lemma expChart {q s : ℝ} (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) :
    ∀ᶠ a : ℂ in 𝓝[≠] (0 : ℂ), ∃ E : ℂ → ℂ, Good q s E ∧ MapsTo E (U q) (U 1) ∧
      ∀ᶠ t : ℂ in 𝓝 0, Good q s (fun z => E (z+t)) ∧
        ∀ z : ℂ, E (z+t) = Complex.exp (a*t)*E z + (Complex.exp (a*t)-1)/a := by
  obtain ⟨k,hk,hk'⟩ := exists_between (lt_min hs ((lt_div_iff₀ hq).mpr (by simpa using hq1)))
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hks : k < s := (lt_min_iff.mp hk').1
  have hkq : k*q < 1 := (lt_div_iff₀ hq).mp (lt_min_iff.mp hk').2
  have hexp : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
  have hlog : HasDerivAt (fun w : ℂ => Complex.log (1+w)) 1 0 := by
    have h : HasDerivAt Complex.log 1 ((1:ℂ) + 0) := by
      simpa using Complex.hasDerivAt_log Complex.one_mem_slitPlane
    simpa [Function.comp_def] using! h.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add 1)
  have hm : 0 < min (1 : ℝ) Real.pi / 2 := half_pos (lt_min zero_lt_one Real.pi_pos)
  filter_upwards [eventually_mem_nhdsWithin,
    (chart_scale hexp hk).filter_mono nhdsWithin_le_nhds,
    (chart_scale hlog hk).filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hm)] with a ha0 he hl ha
  have ha' : a ≠ 0 := ha0
  have hsmall {z : ℂ} (hz : ‖z‖ < 2) : ‖a*z‖ < min 1 Real.pi := by
    rw [norm_mul]
    nlinarith [memU.mp ha, mul_le_mul_of_nonneg_left hz.le (norm_nonneg a)]
  let E := fun z : ℂ => (Complex.exp (a*z) - 1) / a
  let J := fun z : ℂ => Complex.log (1+a*z) / a
  have hE {z : ℂ} (hz : ‖z‖ < 2) : ‖E z‖ ≤ k * ‖z‖ := by
    simpa [E] using he z hz
  have hJ {z : ℂ} (hz : ‖z‖ < 2) : ‖J z‖ ≤ k * ‖z‖ := by
    simpa [J] using hl z hz
  have hJE {z : ℂ} (hz : ‖z‖ < 2) : J (E z) = z := by
    have him := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt ((lt_min_iff.mp (hsmall hz)).2))
    have harg : 1 + a * E z = Complex.exp (a*z) := by unfold E; field_simp; ring
    unfold J
    rw [harg, Complex.log_exp him.1 him.2.le]
    field_simp
  have hEJ {z : ℂ} (hz : ‖z‖ < 2) : E (J z) = z := by
    have hne : 1 + a*z ≠ 0 := by
      intro h
      have hn := (lt_min_iff.mp (hsmall hz)).1
      have h' : a*z = -1 := by linear_combination h
      simp [h'] at hn
    have harg : a * J z = Complex.log (1+a*z) := by unfold J; field_simp
    unfold E
    rw [harg, Complex.exp_log hne]
    field_simp
    ring
  have hgood {t : ℂ} (ht : ‖t‖ < 1) (htu : k * (1 + ‖t‖) < s)
      (htl : k * q + ‖t‖ < 1) : Good q s (fun z => E (z+t)) := by
    have hb {z : ℂ} (hz : z ∈ U 1) : ‖z+t‖ < 2 :=
      (norm_add_le z t).trans_lt (by linarith [memU.mp hz])
    refine ⟨?_,?_,?_,?_⟩
    · unfold E
      fun_prop
    · intro x hx y hy hxy
      have h := congrArg J hxy
      change J (E (x+t)) = J (E (y+t)) at h
      rw [hJE (hb hx), hJE (hb hy)] at h
      exact add_right_cancel h
    · intro z hz
      refine memU.mpr ((hE (hb hz)).trans_lt (?_ : k * ‖z+t‖ < s))
      exact (mul_le_mul_of_nonneg_left ((norm_add_le z t).trans
        (add_le_add_left (memU.mp hz).le _)) hk0.le).trans_lt htu
    · intro z hz
      have hz' : ‖z‖ < 2 := by linarith [memU.mp hz]
      refine ⟨J z - t,memU.mpr ?_,?_⟩
      · exact (norm_sub_le _ _).trans_lt ((add_le_add_left ((hJ hz').trans
          (mul_le_mul_of_nonneg_left (memU.mp hz).le hk0.le)) _).trans_lt htl)
      · simpa only [sub_add_cancel] using hEJ hz'
  refine ⟨E,?_,?_,?_⟩
  · simpa using hgood (t:=0) (by simp) (by simpa using hks) (by simpa using hkq)
  · intro z hz
    have hz' : ‖z‖ < 2 := by linarith [memU.mp hz]
    exact memU.mpr (((hE hz').trans (mul_le_mul_of_nonneg_left (memU.mp hz).le hk0.le)).trans_lt hkq)
  · have ht : ∀ᶠ t : ℂ in 𝓝 0, k * (1 + ‖t‖) < s :=
      (show ContinuousAt (fun t : ℂ => k * (1 + ‖t‖)) 0 by fun_prop).eventually
        (gt_mem_nhds (by simpa using hks))
    have hl' : ∀ᶠ t : ℂ in 𝓝 0, k * q + ‖t‖ < 1 :=
      (show ContinuousAt (fun t : ℂ => k * q + ‖t‖) 0 by fun_prop).eventually
        (gt_mem_nhds (by simpa using hkq))
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one, ht, hl'] with t ht₁ ht₂ ht₃
    refine ⟨hgood (memU.mp ht₁) ht₂ ht₃,?_⟩
    intro z
    unfold E
    rw [mul_add, Complex.exp_add]
    ring

namespace Aff
variable {G : Type} [Group G] {q s : ℝ} {L : (ℂ → ℂ) → G}

def T (b z : ℂ) : ℂ := z + b
def R (c z : ℂ) : ℂ := c * z
def Tiny (q s : ℝ) (b : ℂ) := q + ‖b‖ ≤ 1 ∧ 1 + ‖b‖ ≤ s

lemma affine_good (hq : 0 < q) {c b : ℂ} (lo : q + ‖b‖ ≤ ‖c‖) (hi : ‖c‖ + ‖b‖ ≤ s) :
    Good q s (fun z => c * z + b) := by
  have cp : 0 < ‖c‖ := by linarith [norm_nonneg b]
  have cn := norm_pos_iff.mp cp
  refine ⟨(show Differentiable ℂ (fun z : ℂ => c * z + b) by fun_prop).differentiableOn,
    fun _ _ _ _ he => mul_left_cancel₀ cn (add_right_cancel he), ?_, ?_⟩
  · intro x hx
    apply memU.mpr
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_mul]
    exact lt_of_lt_of_le (add_lt_add_left (mul_lt_of_lt_one_right cp (memU.mp hx)) _) hi
  · intro x hx
    refine ⟨(x - b) / c, memU.mpr ?_, ?_⟩
    · rw [norm_div, div_lt_one cp]
      exact lt_of_le_of_lt (norm_sub_le _ _) (lt_of_lt_of_le
        (add_lt_add_left (memU.mp hx) _) lo)
    · simp [mul_div_cancel₀ _ cn]

lemma tgood (hq : 0 < q) {b : ℂ} (h : Tiny q s b) : Good q s (T b) := by
  change Good q s (fun z => z + b)
  simpa only [one_mul] using
    (affine_good (c := 1) (b := b) hq (by simpa using h.1) (by simpa using h.2))

lemma tmap {b : ℂ} (h : Tiny q s b) : MapsTo (T b) (U q) (U 1) := by
  intro x hx
  exact memU.mpr (lt_of_le_of_lt (norm_add_le x b)
    (lt_of_lt_of_le (add_lt_add_left (memU.mp hx) _) h.1))

lemma rgood (hq : 0 < q) {c : ℂ} (lo : q ≤ ‖c‖) (hi : ‖c‖ ≤ s) : Good q s (R c) := by
  change Good q s (fun z => c * z)
  simpa only [add_zero] using
    (affine_good (c := c) (b := 0) hq (by simpa using lo) (by simpa using hi))

lemma rmap (hqs : q*s < 1) {c : ℂ} (hi : ‖c‖ ≤ s) : MapsTo (R c) (U q) (U 1) := by
  intro x hx
  have hh := memU.mp hx
  rw [memU,R,norm_mul,mul_comm]
  exact lt_of_le_of_lt (mul_le_mul hh.le hi (norm_nonneg c) ((norm_nonneg x).trans hh.le)) hqs

lemma tadd (hq : 0 < q) (rules : Rules q s L) {z w : ℂ}
    (hz : Tiny q s z) (hw : Tiny q s w) (h : Tiny q s (z+w)) :
    L (T (z+w)) = L (T z) * L (T w) :=
  rules.mul (tgood hq h) (tgood hq hz) (tgood hq hw) (tmap hw) (by
    intros; simp only [T]; ring)

lemma tpow (hq : 0 < q) (rules : Rules q s L) {z : ℂ} (hz : Tiny q s z)
    {n : ℕ} (hn : 0 < n) : L (T (z / n)) ^ n = L (T z) := by
  have h (k : ℕ) (hk : k ≤ n) : Tiny q s (k * (z / n)) := by
    have kn : (k : ℝ) ≤ n := by exact_mod_cast hk
    have np : 0 < (n : ℝ) := by exact_mod_cast hn
    have le : ‖(k:ℂ) * (z / n)‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_natCast, norm_div, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_right kn (div_nonneg (norm_nonneg z) np.le)).trans_eq
        (mul_div_cancel₀ _ np.ne')
    exact ⟨(add_le_add_right le _).trans hz.1, (add_le_add_right le _).trans hz.2⟩
  have ho : Tiny q s (z / n) := by simpa using h 1 hn
  suffices ∀ k ≤ n, L (T (z / n)) ^ k = L (T (k * (z / n))) by
    simpa only [mul_div_cancel₀ z (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne')] using this n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    have e : T 0 = id := by ext z; simp [T]
    simp [e,rules.one]
  | succ k ih =>
    intro hk
    rw [pow_succ, ih (by omega), Nat.cast_succ, add_mul, one_mul]
    exact (tadd hq rules (h k (by omega)) ho (by simpa [add_mul] using h (k+1) hk)).symm

lemma rpow (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (hqs : q*s < 1)
    (rules : Rules q s L) {c : ℂ} {n : ℕ} (hn : 0 < n)
    (lo : q ≤ ‖c ^ n‖) (hi : ‖c ^ n‖ ≤ s) : L (R c) ^ n = L (R (c ^ n)) := by
  rw [norm_pow] at lo hi
  have h (k : ℕ) (hk : k ≤ n) : q ≤ ‖c ^ k‖ ∧ ‖c ^ k‖ ≤ s := by
    rw [norm_pow]
    rcases le_total ‖c‖ 1 with h|h
    · exact ⟨lo.trans (pow_le_pow_of_le_one (norm_nonneg c) h hk),
        (pow_le_one₀ (norm_nonneg c) h).trans hs.le⟩
    · exact ⟨hq1.le.trans (one_le_pow₀ h), (pow_le_pow_right₀ h hk).trans hi⟩
  have good (k : ℕ) (hk : k ≤ n) := rgood hq (h k hk).1 (h k hk).2
  have cgood := good 1 hn
  have cm := rmap hqs (h 1 hn).2
  rw [pow_one] at cgood cm
  suffices ∀ k ≤ n, L (R c) ^ k = L (R (c ^ k)) from this n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    have e : R 1 = id := by ext z; simp [R]
    simp [e,rules.one]
  | succ k ih =>
    intro hk
    rw [pow_succ, ih (by omega)]
    exact (rules.mul (good _ hk) (good k (by omega)) cgood cm
      (by intros; simp only [R, pow_succ, mul_assoc])).symm

lemma div_nat_lim (z : ℂ) : Tendsto (fun n : ℕ => z / n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := z)).mul
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ))

lemma tiny_lim (hq1 : q < 1) (hs : 1 < s) : ∀ᶠ z : ℂ in 𝓝 0, Tiny q s z := by
  have a : Tendsto (fun z : ℂ => q + ‖z‖) (𝓝 0) (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add (show Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0) from tendsto_id).norm
  have b : Tendsto (fun z : ℂ => 1 + ‖z‖) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (show Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0) from tendsto_id).norm
  filter_upwards [a.eventually_lt_const hq1, b.eventually_lt_const hs] with z h k
  exact ⟨h.le,k.le⟩

lemma tcomm (hq : 0 < q) (rules : Rules q s L) {z w : ℂ}
    (hz : Tiny q s z) (hw : Tiny q s w) (h : Tiny q s (z+w)) :
    Commute (L (T z)) (L (T w)) := by
  rw [commute_iff_eq, ← tadd hq rules hz hw h, add_comm]
  exact tadd hq rules hw hz (by rwa [add_comm])

lemma rotate (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (hqs : q*s < 1)
    (rules : Rules q s L) {u d : ℂ} (hu : ‖u‖ = 1) (hd : Tiny q s d)
    (hud : Tiny q s (u*d)) :
    SemiconjBy (L (R u)) (L (T d)) (L (T (u*d))) := by
  have hg := rgood hq (hq1.le.trans_eq hu.symm) (hu.le.trans hs.le)
  have ha := affine_good (s := s) hq (c := u) (b := u*d) (by rw [hu]; exact hud.1)
    (by rw [hu]; exact hud.2)
  exact (rules.mul ha hg (tgood hq hd) (tmap hd)
    (by intros; simp [T,R,mul_add])).symm.trans
    (rules.mul ha (tgood hq hud) hg (rmap hqs (hu.le.trans hs.le)) (by intros; rfl))

/-- Conjugate the affine action by a subdivided displacement.
This uses actual relators only for small displacements. -/
lemma affine_order (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (hqs : q*s < 1)
    (rules : Rules q s L) {u b : ℂ} {n : ℕ} (hn : 0 < n) (hu : ‖u‖ = 1)
    (hun : u ^ n = 1) (hb : Tiny q s b) (e : ℂ) (he : e + b = u * e) :
    (L (T b) * L (R u)) ^ n = 1 := by
  have ltiny := tiny_lim hq1 hs
  obtain ⟨m, hm, hd, huv, hv⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (((div_nat_lim e).eventually ltiny).and
      (((div_nat_lim (u*e)).eventually ltiny).and ((div_nat_lim b).eventually ltiny)))).exists
  let d : ℂ := e / m
  let v : ℂ := b / m
  have dvd : d + v = u*d := by dsimp [d,v]; rw [← add_div,he,mul_div_assoc]
  rw [mul_div_assoc] at huv
  have comm := tcomm hq rules hd hv (show Tiny q s (d+v) by rwa [dvd])
  have hsum : L (T (u*d)) = L (T d) * L (T v) :=
    dvd ▸ tadd hq rules hd hv (show Tiny q s (d+v) by rwa [dvd])
  have sc : SemiconjBy (L (T d) ^ m) (L (T b) * L (R u)) (L (R u)) := by
    change L (T d) ^ m * (L (T b) * L (R u)) = L (R u) * L (T d) ^ m
    rw [← mul_assoc, ((rotate hq hq1 hs hqs rules hu hd huv).pow_right m).eq, hsum,
      comm.mul_pow, tpow hq rules hb hm]
  have pow : L (R u) ^ n = 1 := by
    rw [rpow hq hq1 hs hqs rules hn (by rw [hun, norm_one]; exact hq1.le)
      (by rw [hun, norm_one]; exact hs.le), hun]
    have e1 : R 1 = id := by ext z; simp [R]
    rw [e1,rules.one]
  apply mul_left_cancel (a := L (T d) ^ m)
  rw [(sc.pow_right n).eq,pow,one_mul,mul_one]

def Chart (q s : ℝ) (a : ℂ) :=
  ∃ E : ℂ → ℂ, Good q s E ∧ MapsTo E (U q) (U 1) ∧
    ∀ᶠ t : ℂ in 𝓝 0, Good q s (fun z => E (z+t)) ∧
      ∀ z : ℂ, E (z+t) = Complex.exp (a*t)*E z + (Complex.exp (a*t)-1)/a

/-- Local exponential conjugacy written entirely in the presented group. -/
lemma chart_local (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (hqs : q*s < 1)
    (rules : Rules q s L) {a : ℂ} (h : Chart q s a) :
    ∃ E : ℂ → ℂ, ∀ᶠ t : ℂ in 𝓝 0, Tiny q s ((Complex.exp (a*t)-1)/a) ∧
      SemiconjBy (L E) (L (T t)) (L (T ((Complex.exp (a*t)-1)/a)) * L (R (Complex.exp (a*t)))) := by
  obtain ⟨E,hE,hm,hc⟩ := h
  refine ⟨E,?_⟩
  let u := fun t => Complex.exp (a*t)
  let b := fun t => (u t - 1) / a
  have tu : Tendsto u (𝓝 0) (𝓝 1) := by
    have ct : Continuous u := by dsimp [u]; fun_prop
    simpa [u] using ct.tendsto 0
  have tb : Tendsto b (𝓝 0) (𝓝 0) := by
    simpa [b] using (tu.sub_const 1).div_const a
  have hlo : ∀ᶠ t in 𝓝 (0:ℂ), q + ‖b t‖ < ‖u t‖ :=
    (tendsto_const_nhds.add tb.norm).eventually_lt tu.norm (by simpa using hq1)
  have hhi : ∀ᶠ t in 𝓝 (0:ℂ), ‖u t‖ + ‖b t‖ < s :=
    (tu.norm.add tb.norm).eventually_lt_const (by simpa using hs)
  filter_upwards [hc,tiny_lim hq1 hs,tb.eventually (tiny_lim hq1 hs),hlo,hhi] with t ct ht hbt htl hth
  have hu : q ≤ ‖u t‖ := by linarith [norm_nonneg (b t)]
  have hu' : ‖u t‖ ≤ s := by linarith [norm_nonneg (b t)]
  have hA := affine_good hq htl.le hth.le
  have eq : L (fun z => u t * z + b t) = L (T (b t)) * L (R (u t)) :=
    rules.mul hA (tgood hq hbt) (rgood hq hu hu') (rmap hqs hu') (by intros; rfl)
  refine ⟨hbt, ?_⟩
  exact (rules.mul ct.1 hE (tgood hq ht) (tmap ht) (by intros; rfl)).symm.trans
    ((rules.mul ct.1 hA hE hm (fun z _ => ct.2 z)).trans (congrArg (· * L E) eq))

/-- A period is witnessed using sufficiently fine subdivisions. Neither the original
translation nor any large intermediate translation has to be a disk generator. -/
def Period (L : (ℂ → ℂ) → G) (x : ℂ) := ∀ᶠ n : ℕ in atTop, L (T (x/n))^n = 1
def tau : ℂ := 2 * (Real.pi : ℂ) * Complex.I

lemma chart_period (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (hqs : q*s < 1)
    (rules : Rules q s L) {a : ℂ} (ha : a ≠ 0) (h : Chart q s a) : Period L (tau/a) := by
  obtain ⟨E, hE⟩ := chart_local hq hq1 hs hqs rules h
  filter_upwards [(div_nat_lim (tau/a)).eventually hE, eventually_gt_atTop (0:ℕ)] with n hl hn
  have nc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let u := Complex.exp (a * (tau / a / n))
  have ee : a * (tau / a / n) = tau / n := by field_simp
  have hu : ‖u‖ = 1 := by
    rw [show u = Complex.exp (tau/n) by rw [← ee], Complex.norm_exp,
      ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    simp [tau]
  have hun : u ^ n = 1 := by
    unfold u
    rw [ee,← Complex.exp_nat_mul,mul_div_cancel₀ _ nc]
    exact Complex.exp_two_pi_mul_I
  have hh := affine_order hq hq1 hs hqs rules hn hu hun hl.1 (1/a)
    (by dsimp [u]; field_simp; ring)
  apply mul_left_cancel (a := L E)
  rw [(hl.2.pow_right n).eq,hh,one_mul,mul_one]

/-- Consecutive large multiples of a displacement are periods, so their difference
vanishes by the additive law within one small disk. -/
lemma tkill (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (hqs : q*s < 1)
    (rules : Rules q s L) (chart : ∀ᶠ a : ℂ in 𝓝[≠] 0, Chart q s a)
    (z : ℂ) (hz : Tiny q s z) : L (T z) = 1 := by
  by_cases z0 : z = 0
  · have ee : T 0 = id := by ext x; simp [T]
    rw [z0,ee,rules.one]
  have tp : tau ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have ev : ∀ᶠ m : ℕ in atTop, (tau / z / m : ℂ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact div_ne_zero (div_ne_zero tp z0) (by exact_mod_cast hm.ne')
  have tl : Tendsto (fun m : ℕ => tau / z / m) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨div_nat_lim _,ev⟩
  have along : ∀ᶠ m : ℕ in atTop, Period L ((m:ℂ) * z) := by
    filter_upwards [ev,tl.eventually chart,eventually_gt_atTop (0:ℕ)] with m em cm hm
    have mn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [show (m:ℂ)*z = tau / (tau / z / m) by field_simp]
    exact chart_period hq hq1 hs hqs rules em cm
  obtain ⟨n,hn⟩ := eventually_atTop.1 along
  let y := (n:ℂ)*z
  have hy : Period L y := hn n le_rfl
  have hw : Period L (y+z) := by
    simpa [y,Nat.cast_succ,add_mul] using hn (n+1) (by omega)
  have tiny := tiny_lim hq1 hs
  unfold Period at hy hw
  obtain ⟨m, m0, py, pw, tm, tz, tw⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hy.and (hw.and (((div_nat_lim y).eventually tiny).and
      (((div_nat_lim z).eventually tiny).and ((div_nat_lim (y+z)).eventually tiny)))))).exists
  rw [add_div] at pw tw
  rw [tadd hq rules tm tz tw,(tcomm hq rules tm tz tw).mul_pow,py,one_mul,
    tpow hq rules hz m0] at pw
  exact pw

end Aff

/-- Exponential conjugation kills every small translation, then every allowed scalar
by subdividing its complex logarithm. No topology on the target group is used. -/
lemma killScalar {G : Type} [Group G] {q s : ℝ} {L : (ℂ → ℂ) → G}
    (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (hqs : q*s < 1) (rules : Rules q s L)
    (chart : ∀ᶠ a : ℂ in 𝓝[≠] (0 : ℂ), ∃ E : ℂ → ℂ, Good q s E ∧
      MapsTo E (U q) (U 1) ∧ ∀ᶠ t : ℂ in 𝓝 0, Good q s (fun z => E (z+t)) ∧
        ∀ z : ℂ, E (z+t) = Complex.exp (a*t)*E z + (Complex.exp (a*t)-1)/a)
    (c : ℂ) (hc : q ≤ ‖c‖) (hc' : ‖c‖ ≤ s) : L (fun z => c * z) = 1 := by
  have nz : ∀ᶠ a : ℂ in 𝓝[≠] 0, a ≠ 0 := self_mem_nhdsWithin
  obtain ⟨a, ha, h⟩ := (nz.and chart).exists
  obtain ⟨E, he⟩ := Aff.chart_local hq hq1 hs hqs rules h
  have kill := Aff.tkill hq hq1 hs hqs rules chart
  have near : ∀ᶠ t : ℂ in 𝓝 0, L (Aff.R (Complex.exp (a*t))) = 1 := by
    filter_upwards [he, Aff.tiny_lim hq1 hs] with t ht htiny
    have sc := ht.2.eq
    rw [kill t htiny,kill _ ht.1,one_mul,mul_one] at sc
    apply mul_right_cancel (b := L E)
    rw [one_mul, ← sc]
  obtain ⟨n, hn, hpow⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((Aff.div_nat_lim (Complex.log c / a)).eventually near)).exists
  have nc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have cn := norm_pos_iff.mp (hq.trans_le hc)
  let u := Complex.exp (a * (Complex.log c / a / n))
  have heq : u ^ n = c := by
    unfold u
    rw [← Complex.exp_nat_mul,
      show (n:ℂ) * (a * (Complex.log c / a / n)) = Complex.log c by field_simp,
      Complex.exp_log cn]
  have rs := Aff.rpow hq hq1 hs hqs rules (c := u) hn (by rwa [heq]) (by rwa [heq])
  change L (Aff.R u) = 1 at hpow
  rw [heq,hpow,one_pow] at rs
  exact rs.symm

/-- Build the square root factor of the intermediate map. -/
private lemma splitRoot {q s : ℝ} (hq : 0 < q)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (U 1)) (hz : f 0 = 0)
    (bounds : ∀ z ∈ U 1, q * ‖z‖ ≤ ‖f z‖ ∧ ‖f z‖ ≤ s * ‖z‖) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (U 1) ∧
      ∀ z ∈ U 1, 1 ≤ ‖g z‖ ∧ q * ‖z * g z‖ ^ 2 = ‖z‖ * ‖f z‖ := by
  have h0 : (0 : ℂ) ∈ U 1 := mem_ball_self one_pos
  have hn : U 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0
  let d := dslope f 0
  have dd : DifferentiableOn ℂ d (U 1) := (Complex.differentiableOn_dslope hn).mpr hd
  have he : ∀ z : ℂ, ‖z‖ * ‖d z‖ = ‖f z‖ := by
    intro z
    have h : z * d z = f z := by simpa [d, hz] using sub_smul_dslope f 0 z
    rw [← norm_mul, h]
  have hlo : ∀ z ∈ U 1, q ≤ ‖d z‖ := by
    have ha : ∀ z ∈ U 1, z ≠ 0 → q ≤ ‖d z‖ := by
      intro z hzne h
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
      rw [he, mul_comm]
      exact (bounds z hzne).1
    intro z hzne
    by_cases h : z = 0
    · subst z
      apply ge_of_tendsto ((dd.continuousOn.continuousAt hn).continuousWithinAt
        (s := ({0} : Set ℂ)ᶜ)).norm
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin]
        with w hw hw' using ha w hw hw'
    · exact ha z hzne h
  have hsc : IsSimplyConnected (U 1) := by
    let : ContractibleSpace (U 1) := (convex_ball _ _).contractibleSpace ⟨0,h0⟩
    exact inferInstanceAs (SimplyConnectedSpace (U 1))
  let a := fun z => d z / (q : ℂ)
  have da : DifferentiableOn ℂ a (U 1) := dd.div_const _
  have ha : ∀ z ∈ U 1, a z ≠ 0 := by
    intro z h
    exact div_ne_zero (norm_pos_iff.mp (hq.trans_le (hlo z h))) (by exact_mod_cast hq.ne')
  obtain ⟨g,hc,hg⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball da.continuousOn
    (by rintro ⟨z,h,hz'⟩; exact ha z h hz') two_ne_zero
  refine ⟨g, ?_, ?_⟩
  · intro z h
    have hg' : g z ≠ 0 := fun hh => ha z h (by rw [← hg z, hh]; simp)
    have hg'' := HasDerivAt.of_comp_left (hc.continuousAt (isOpen_ball.mem_nhds h))
      (hasDerivAt_pow 2 (g z)) (da.differentiableAt (isOpen_ball.mem_nhds h)).hasDerivAt
      (by simp [hg']) (Eventually.of_forall hg)
    exact hg''.differentiableAt.differentiableWithinAt
  · intro z h
    have hn' : q * ‖g z‖ ^ 2 = ‖d z‖ := by
      rw [← norm_pow, hg, show a z = d z / (q : ℂ) from rfl, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
      exact mul_div_cancel₀ _ hq.ne'
    constructor
    · have hq' := hlo z h
      rw [← hn'] at hq'
      have hx : (1 : ℝ) ≤ ‖g z‖ ^ 2 := le_of_mul_le_mul_left (by simpa using hq') hq
      nlinarith [norm_nonneg (g z)]
    · rw [norm_mul, mul_pow, ← he, ← hn']
      ring

/-- A holomorphic map expanding radii and fixing zero covers the unit disc. -/
private lemma splitOnto {P : ℂ → ℂ} (hd : DifferentiableOn ℂ P (U 1))
    (h0 : P 0 = 0) (hlo : ∀ z ∈ U 1, ‖z‖ ≤ ‖P z‖) : U 1 ⊆ P '' U 1 := by
  have hzero : (0 : ℂ) ∈ U 1 := mem_ball_self one_pos
  have hopen : IsOpen (P '' U 1) := by
    rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
        (convex_ball _ _).isPreconnected with ⟨c,hc⟩|h
    · have h1 : (2 : ℂ)⁻¹ ∈ U 1 := by norm_num [memU]
      have hh := hlo _ h1
      rw [hc _ h1, ← hc _ hzero, h0, norm_zero] at hh
      exact False.elim ((norm_pos_iff.mpr (by norm_num : (2 : ℂ)⁻¹ ≠ 0)).not_ge hh)
    · exact h _ Subset.rfl isOpen_ball
  intro w hw
  obtain ⟨r,hwr,hr⟩ := exists_between (memU.mp hw)
  let K := closedBall (0 : ℂ) r
  have hk : K ⊆ U 1 := closedBall_subset_ball hr
  have hclosed : IsClosed (P '' K) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hd.continuousOn.mono hk)).isClosed
  by_contra hh
  have hcover : U r ⊆ P '' U 1 ∪ (P '' K)ᶜ := by
    intro x _
    by_cases h : x ∈ P '' K
    · exact Or.inl (image_mono hk h)
    · exact Or.inr h
  have hpc : IsPreconnected (U r) := (convex_ball _ _).isPreconnected
  obtain ⟨x, hx, ⟨z, hz, rfl⟩, hx'⟩ :=
    hpc _ _ hopen hclosed.isOpen_compl hcover
      ⟨0,mem_ball_self ((norm_nonneg _).trans_lt hwr),0,hzero,h0⟩
      ⟨w,memU.mpr hwr,fun hw' => hh (image_mono hk hw')⟩
  exact hx' ⟨z, mem_closedBall_zero_iff.mpr ((hlo z hz).trans (memU.mp hx).le),rfl⟩


/-- A holomorphic map with image in a compact subdisc has at most one fixed point.
Move one of the fixed points to zero and use Schwarz there. -/
private lemma splitFixed
    (M : ℂ → ℂ → ℂ)
    (md : ∀ {b : ℂ}, b ∈ U 1 → DifferentiableOn ℂ (M b) (U 1))
    (mm : ∀ {b : ℂ}, b ∈ U 1 → MapsTo (M b) (U 1) (U 1))
    (mi : ∀ {b z : ℂ}, b ∈ U 1 → z ∈ U 1 → M (-b) (M b z) = z)
    (mz : ∀ b : ℂ, M b 0 = b)
    {g : ℂ → ℂ} (dg : DifferentiableOn ℂ g (U 1))
    {r : ℝ} (hr : r < 1) (br : ∀ z ∈ U 1, ‖g z‖ ≤ r)
    {a b : ℂ} (ha : a ∈ U 1) (hb : b ∈ U 1) (gwa : g a = a) (gwb : g b = b) :
    a = b := by
  have h0 : (0 : ℂ) ∈ U 1 := mem_ball_self one_pos
  have hna : -a ∈ U 1 := by simpa [memU] using ha
  have ha' := mi ha h0
  rw [mz] at ha'
  have hm : MapsTo g (U 1) (closedBall 0 r) := fun z hz =>
    mem_closedBall_zero_iff.mpr (br z hz)
  have hk : closedBall (0 : ℂ) r ⊆ U 1 := closedBall_subset_ball hr
  obtain ⟨w,hw,hw'⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨g 0,hm h0⟩ ((md hna).continuousOn.norm.mono hk)
  let F := M (-a) ∘ g ∘ M a
  have hd : DifferentiableOn ℂ F (U 1) :=
    (md hna).comp (dg.comp (md ha) (mm ha)) (fun z h => hk (hm (mm ha h)))
  have hz : F 0 = 0 := by simp [F,mz,gwa,ha']
  have hmF : MapsTo F (U 1) (closedBall (F 0) ‖M (-a) w‖) := by
    rw [hz]
    exact fun z h => mem_closedBall_zero_iff.mpr (hw' (hm (mm ha h)))
  have hb' := mm hna hb
  have hi : M a (M (-a) b) = b := by simpa using mi hna hb
  have hf : F (M (-a) b) = M (-a) b := by simp [F,hi,gwb]
  have hl := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmF hb'
  rw [hf, hz, dist_zero_right, div_one] at hl
  have hb0 : M (-a) b = 0 := by
    by_contra h
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr h)
      (memU.mp (mm hna (hk hw)))).not_ge hl
  rw [hb0, mz] at hi
  exact hi

private lemma splitInj
    (M : ℂ → ℂ → ℂ)
    (md : ∀ {b : ℂ}, b ∈ U 1 → DifferentiableOn ℂ (M b) (U 1))
    (mm : ∀ {b : ℂ}, b ∈ U 1 → MapsTo (M b) (U 1) (U 1))
    (mi : ∀ {b z : ℂ}, b ∈ U 1 → z ∈ U 1 → M (-b) (M b z) = z)
    (mz : ∀ b : ℂ, M b 0 = b)
    {g : ℂ → ℂ} (dg : DifferentiableOn ℂ g (U 1)) (hb : ∀ z ∈ U 1, 1 ≤ ‖g z‖) :
    InjOn (fun z => z * g z) (U 1 ∩ (fun z => z * g z) ⁻¹' U 1) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,_⟩ (he : x * g x = y * g y)
  have hn : ∀ z ∈ U 1, g z ≠ 0 :=
    fun z hz => norm_pos_iff.mp (zero_lt_one.trans_le (hb z hz))
  let w := x * g x
  have hw : ‖w‖ < 1 := memU.mp hx'
  have dd : DifferentiableOn ℂ (fun z => w / g z) (U 1) :=
    (differentiableOn_const w).div dg hn
  have hlo : ∀ z ∈ U 1, ‖w / g z‖ ≤ ‖w‖ := by
    intro z hz
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (hb z hz)
  apply splitFixed M md mm mi mz dd hw hlo hx hy
  · exact mul_div_cancel_right₀ x (hn x hx)
  · change x * g x / g y = y
    rw [he,mul_div_cancel_right₀ _ (hn y hy)]


/-- Split a centered generator into two centered self-maps using the inverse
of P(z) = z sqrt(f(z)/(q z)). -/
lemma splitMap {q s : ℝ} (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (hqs : q*s < 1)
    {f : ℂ → ℂ} (hf : Good q s f) (hz : f 0 = 0)
    (bounds : ∀ z ∈ U 1, q * ‖z‖ ≤ ‖f z‖ ∧ ‖f z‖ ≤ s * ‖z‖)
    (M : ℂ → ℂ → ℂ)
    (md : ∀ {b : ℂ}, b ∈ U 1 → DifferentiableOn ℂ (M b) (U 1))
    (mm : ∀ {b : ℂ}, b ∈ U 1 → MapsTo (M b) (U 1) (U 1))
    (mi : ∀ {b z : ℂ}, b ∈ U 1 → z ∈ U 1 → M (-b) (M b z) = z)
    (mz : ∀ b : ℂ, M b 0 = b)
    (invD : ∀ {a : ℂ → ℂ} {V : Set ℂ}, IsOpen V → DifferentiableOn ℂ a V →
      InjOn a V → DifferentiableOn ℂ (Function.invFunOn a V) (a '' V)) :
    ∃ h : ℂ → ℂ, Center q h ∧ Center q (f ∘ h) := by
  obtain ⟨g, dg, bg⟩ := splitRoot hq hf.1 hz bounds
  let P := fun z => z * g z
  let V := U 1 ∩ P ⁻¹' U 1
  have dP : DifferentiableOn ℂ P (U 1) := differentiableOn_id.mul dg
  have ho : IsOpen V := dP.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hs0 : 0 < s := zero_lt_one.trans hs
  have P0 : P 0 = 0 := zero_mul _
  have h0 : (0 : ℂ) ∈ U 1 := mem_ball_self one_pos
  have hV0 : (0 : ℂ) ∈ V := ⟨h0,show P 0 ∈ U 1 by rwa [P0]⟩
  have hl : ∀ z ∈ U 1, ‖z‖ ≤ ‖P z‖ := by
    intro z h
    change ‖z‖ ≤ ‖z * g z‖
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg z) (bg z h).1
  have hin : InjOn P V := splitInj M md mm mi mz dg (fun z h => (bg z h).1)
  have hsur : U 1 ⊆ P '' V := by
    intro w hw
    obtain ⟨z, h, rfl⟩ := splitOnto dP P0 hl hw
    exact ⟨z,⟨h,hw⟩,rfl⟩
  let h := Function.invFunOn P V
  have dh : DifferentiableOn ℂ h (U 1) :=
    (invD ho (dP.mono inter_subset_left) hin).mono hsur
  have hi : InjOn h (U 1) := (Function.invFunOn_injOn_image P V).mono hsur
  have hm : MapsTo h (U 1) V := fun _ hw => Function.invFunOn_mem (hsur hw)
  have hm' : MapsTo h (U 1) (U 1) := fun _ hw => (hm hw).1
  have he : ∀ z ∈ V, h (P z) = z := fun _ hv => hin.leftInvOn_invFunOn hv
  have hzero : h 0 = 0 := by simpa only [P0] using he 0 hV0
  have hpz : ∀ z ∈ U 1, P z ∈ U 1 ↔ ‖z‖ * ‖f z‖ < q := by
    intro z hz'
    rw [memU, ← (bg z hz').2]
    change ‖P z‖ < 1 ↔ q * ‖P z‖ ^ 2 < q
    rw [mul_lt_iff_lt_one_right hq]
    constructor
    · intro ha
      nlinarith [norm_nonneg (P z)]
    · intro ha
      nlinarith [sq_nonneg (‖P z‖ - 1)]
  have hqV : U q ⊆ V := by
    intro z hqz
    have hqz' := memU.mp hqz
    have h1 : z ∈ U 1 := memU.mpr (hqz'.trans hq1)
    refine ⟨h1, (hpz z h1).mpr ?_⟩
    have h2 : ‖f z‖ < 1 := calc
      ‖f z‖ ≤ s * ‖z‖ := (bounds z h1).2
      _ < s * q := mul_lt_mul_of_pos_left hqz' hs0
      _ < 1 := by rwa [mul_comm]
    exact (mul_le_of_le_one_right (norm_nonneg z) h2.le).trans_lt hqz'
  refine ⟨h, ⟨⟨dh,hi,hm',?_⟩,hzero⟩,
    ⟨⟨hf.1.comp dh hm',hf.2.1.comp hi hm',?_,?_⟩, by simp [hzero,hz]⟩⟩
  · intro z hqz
    exact ⟨P z,(hqV hqz).2,he z (hqV hqz)⟩
  · intro w hw
    let z := h w
    have hv : z ∈ V := hm hw
    have ha := (hpz z hv.1).mp hv.2
    have hb : ‖f z‖^2 < 1 := calc
      ‖f z‖^2 = ‖f z‖ * ‖f z‖ := sq _
      _ ≤ s * ‖z‖ * ‖f z‖ :=
        mul_le_mul_of_nonneg_right (bounds z hv.1).2 (norm_nonneg _)
      _ = s * (‖z‖ * ‖f z‖) := mul_assoc _ _ _
      _ < s * q := mul_lt_mul_of_pos_left ha hs0
      _ < 1 := by rwa [mul_comm]
    change f z ∈ U 1
    rw [memU]
    nlinarith [sq_nonneg (‖f z‖ - 1)]
  · intro y hy
    obtain ⟨z,hz',rfl⟩ := hf.2.2.2 hy
    have hv : z ∈ V := ⟨hz', (hpz z hz').mpr
      ((mul_le_of_le_one_left (norm_nonneg _) (memU.mp hz').le).trans_lt (memU.mp hy))⟩
    exact ⟨P z,hv.2,congrArg f (he z hv)⟩

def shrink (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := f (r*z) / r

private lemma shrinkCenter {q : ℝ} (hq : 0 < q) {f : ℂ → ℂ} (hf : Center q f)
    (bounds : ∀ z ∈ U 1, q * ‖z‖ ≤ ‖f z‖ ∧ ‖f z‖ ≤ (1:ℝ) * ‖z‖)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : Center q (shrink r f) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have nr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hmap : MapsTo (fun z : ℂ => r*z) (U 1) (U 1) := by
    intro z hz
    change (r : ℂ) * z ∈ U 1
    rw [memU,norm_mul,nr]
    exact (mul_lt_of_lt_one_right hr (memU.mp hz)).trans_le hr1
  have hd : DifferentiableOn ℂ (fun z : ℂ => r*z) (U 1) := by fun_prop
  refine ⟨⟨(hf.1.1.comp hd hmap).div_const _, ?_, ?_, ?_⟩, by simp [shrink, hf.2]⟩
  · intro x hx y hy he
    exact mul_left_cancel₀ hr' (hf.1.2.1 (hmap hx) (hmap hy)
      ((div_left_inj' hr').mp he))
  · intro x hx
    rw [memU,shrink,norm_div,nr,div_lt_one hr]
    have hb := (bounds _ (hmap hx)).2
    rw [one_mul,norm_mul,nr] at hb
    exact hb.trans_lt (mul_lt_of_lt_one_right hr (memU.mp hx))
  · intro y hy
    have hry : ‖(r : ℂ) * y‖ < q * r := by
      rw [norm_mul,nr,mul_comm q]
      exact mul_lt_mul_of_pos_left (memU.mp hy) hr
    obtain ⟨x,hx,he⟩ := hf.1.2.2.2
      (memU.mpr (hry.trans_le (mul_le_of_le_one_right hq.le hr1)))
    refine ⟨x / (r : ℂ), ?_, ?_⟩
    · rw [memU,norm_div,nr,div_lt_one hr]
      apply lt_of_mul_lt_mul_left _ hq.le
      exact (bounds x hx).1.trans_lt (by rwa [he])
    · rw [shrink,mul_div_cancel₀ _ hr',he,mul_div_cancel_left₀ _ hr']

private lemma expandGood {q s : ℝ} {g : ℂ → ℂ} (hg : Good q 1 g) {c : ℂ}
    (hc : 1 ≤ ‖c‖) (hcs : ‖c‖ ≤ s) : Good q s (fun z => c * g z) := by
  have hc' := zero_lt_one.trans_le hc
  have hc0 := norm_pos_iff.mp hc'
  refine ⟨(differentiableOn_const c).mul hg.1,
    fun _ hx _ hy he => hg.2.1 hx hy (mul_left_cancel₀ hc0 he), ?_, ?_⟩
  · intro x hx
    rw [memU,norm_mul]
    exact (mul_lt_of_lt_one_right hc' (memU.mp (hg.2.2.1 hx))).trans_le hcs
  · intro y hy
    have h : y / c ∈ U q := by
      rw [memU,norm_div]
      exact (div_le_self (norm_nonneg _) hc).trans_lt (memU.mp hy)
    obtain ⟨x,hx,he⟩ := hg.2.2.2 h
    exact ⟨x,hx,by change c * g x = y; rw [he,mul_div_cancel₀ _ hc0]⟩

/-- Enlarge the output of the larger scale, rather than restricting the image
at the smaller scale. The common composite still covers the inner disc. -/
lemma rescale {G : Type} [Group G] {q s : ℝ} {L : (ℂ → ℂ) → G}
    (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (hqs : q*s < 1)
    (rules : Rules q s L)
    (scal : ∀ c : ℂ, q ≤ ‖c‖ → ‖c‖ ≤ s → L (fun z => c*z) = 1)
    {f : ℂ → ℂ} (hf : Center q f)
    (bounds : ∀ z ∈ U 1, q * ‖z‖ ≤ ‖f z‖ ∧ ‖f z‖ ≤ (1:ℝ) * ‖z‖)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    Center q (shrink r f) ∧ L (shrink r f) = L f := by
  have hc := @shrinkCenter q hq f hf bounds
  have step : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 → y ≤ s * x →
      L (shrink x f) = L (shrink y f) := by
    intro x y hx hxy hy1 hy
    have hy0 := hx.trans_le hxy
    have gx := (hc hx (hxy.trans hy1)).1
    have gy := (hc hy0 hy1).1
    let c := (y : ℂ) / x
    have cn : ‖c‖ = y / x := by
      simp only [c,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos hy0]
    have cl : 1 ≤ ‖c‖ := by rw [cn]; exact (one_le_div hx).mpr hxy
    have cu : ‖c‖ ≤ s := by rw [cn]; exact (div_le_iff₀ hx).mpr hy
    have gi : Good q 1 id :=
      ⟨differentiableOn_id,injOn_id _,mapsTo_id _,by simpa using
        (ball_subset_ball hq1.le : U q ⊆ U 1)⟩
    have gc : Good q s (fun z => c*z) := expandGood gi cl cu
    have cm : MapsTo (fun z => c*z) (U q) (U 1) := by
      intro z hz
      rw [memU,norm_mul,mul_comm]
      exact lt_of_le_of_lt (mul_le_mul (memU.mp hz).le cu (norm_nonneg _) hq.le) hqs
    have gc' := expandGood gy cl cu
    have hm : MapsTo (shrink y f) (U q) (U 1) :=
      fun _ hz => gy.2.2.1 (ball_subset_ball hq1.le hz)
    have he : ∀ z ∈ U q, c * shrink y f z = shrink x f (c * z) := by
      intro z _
      have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
      simp only [shrink,c,← mul_assoc, mul_div_cancel₀ _ hxc]
      field_simp
    have ha := rules.mul gc' (good_mono hs gx) gc cm he
    have hb := rules.mul gc' gc (good_mono hs gy) hm (fun _ _ => rfl)
    have heq := ha.symm.trans hb
    rwa [scal c (hq1.le.trans cl) cu,mul_one,one_mul] at heq
  refine ⟨hc hr hr1, ?_⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ hs)
  induction n generalizing r with
  | zero =>
      rw [pow_zero] at hn
      exact False.elim (hn.not_ge hr1)
  | succ n ih =>
      by_cases h : 1 ≤ s*r
      · have hh := step r 1 hr hr1 le_rfl h
        rwa [show shrink 1 f = f by funext z; simp [shrink]] at hh
      · have hs0 := zero_lt_one.trans hs
        rw [pow_succ,← div_eq_mul_inv,div_lt_iff₀ hs0,mul_comm r s] at hn
        exact (step r (s*r) hr (le_mul_of_one_le_left hr.le hs.le)
          (le_of_not_ge h) le_rfl).trans (ih _ (mul_pos hs0 hr) (le_of_not_ge h) hn)

private lemma invCenterData {q s : ℝ} {f : ℂ → ℂ} (hf : Good q s f) (hz : f 0 = 0) :
    let g := Function.invFunOn f (U 1)
    DifferentiableOn ℂ g (U q) ∧ g 0 = 0 ∧
      MapsTo g (U q) (closedBall (g 0) 1) ∧ ∀ z ∈ U 1, g (f z) = z := by
  let g := Function.invFunOn f (U 1)
  have hi : ∀ z ∈ U 1, g (f z) = z := fun z h => hf.2.1.leftInvOn_invFunOn h
  have h0 : g 0 = 0 := by simpa only [hz] using hi 0 (mem_ball_self one_pos)
  refine ⟨(invDiff isOpen_ball hf.1 hf.2.1).mono hf.2.2.2, h0, ?_, hi⟩
  change MapsTo g (U q) (closedBall (g 0) 1)
  rw [h0]
  exact fun _ hx => ball_subset_closedBall (Function.invFunOn_mem (hf.2.2.2 hx))

/-- Schwarz applied in both directions gives a two-sided radial estimate. -/
lemma sandwich {q s : ℝ} (hq : 0 < q) {f : ℂ → ℂ} (hf : Good q s f) (hz : f 0 = 0) :
    ∀ z ∈ U 1, q * ‖z‖ ≤ ‖f z‖ ∧ ‖f z‖ ≤ s * ‖z‖ := by
  obtain ⟨dg, hg, mg, hi⟩ := invCenterData hf hz
  have mf : MapsTo f (U 1) (closedBall (f 0) s) := by
    rw [hz]
    exact fun _ hx => ball_subset_closedBall (hf.2.2.1 hx)
  intro z h
  constructor
  · by_cases hqz : ‖f z‖ < q
    · have hb := Complex.dist_le_div_mul_dist_of_mapsTo_ball dg mg (memU.mpr hqz)
      rw [hi z h,hg,dist_zero_right,dist_zero_right,one_div,inv_mul_eq_div] at hb
      rw [mul_comm]
      exact (le_div_iff₀ hq).mp hb
    · exact (mul_le_of_le_one_right hq.le (memU.mp h).le).trans (le_of_not_gt hqz)
  · simpa [hz] using Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.1 mf h

/-- At either endpoint of the multiplier range the centered map is linear
on the inner disc, which is the full domain needed for the relator. -/
lemma selfCases {q : ℝ} (hq : 0 < q) {f : ℂ → ℂ} (hf : Center q f) :
    (q < ‖deriv f 0‖ ∧ ‖deriv f 0‖ < 1) ∨
    (q ≤ ‖deriv f 0‖ ∧ ‖deriv f 0‖ ≤ 1 ∧ ∀ z ∈ U q, f z = deriv f 0 * z) := by
  let g := Function.invFunOn f (U 1)
  obtain ⟨dg, hg, mg, hi⟩ := invCenterData hf.1 hf.2
  have mf : MapsTo f (U 1) (closedBall (f 0) 1) := by
    rw [hf.2]
    exact fun _ hx => ball_subset_closedBall (hf.1.2.2.1 hx)
  have df := hf.1.1
  have hd : HasDerivAt f (deriv f 0) 0 :=
    (df.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hdg : HasDerivAt g (deriv g 0) 0 :=
    (dg.differentiableAt (ball_mem_nhds _ hq)).hasDerivAt
  have he : id =ᶠ[𝓝 (0 : ℂ)] g ∘ f := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using (hi z hz).symm
  have hprod : deriv g 0 * deriv f 0 = 1 :=
    ((hdg.comp_of_eq 0 hd hf.2.symm).congr_of_eventuallyEq he).unique (hasDerivAt_id _)
  have hn : ‖deriv g 0‖ * ‖deriv f 0‖ = 1 := by rw [← norm_mul,hprod,norm_one]
  have hu := Complex.norm_deriv_le_one_of_mapsTo_ball df mf one_pos
  have hui : ‖deriv g 0‖ ≤ 1 / q := Complex.norm_deriv_le_div_of_mapsTo_ball dg mg hq
  have hl : q ≤ ‖deriv f 0‖ := calc
    q = (‖deriv g 0‖ * ‖deriv f 0‖) * q := by rw [hn,one_mul]
    _ ≤ (1 / q * ‖deriv f 0‖) * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hui (norm_nonneg _)) hq.le
    _ = ‖deriv f 0‖ := by
      rw [div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ hq.ne']
  have hsub : U q ⊆ U 1 := ball_subset_ball (hl.trans hu)
  rcases hl.eq_or_lt with hlow|hlow
  · right
    refine ⟨hl,hu,?_⟩
    have hgi : ‖dslope g 0 0‖ = 1 / q := by
      rw [dslope_same,eq_div_iff hq.ne',hlow]
      exact hn
    have lin := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div dg mg
      (mem_ball_self hq) hgi
    intro z hz
    have hz' := hsub hz
    have hqz : f z ∈ U q := memU.mpr ((Complex.norm_le_norm_of_mapsTo_ball df
      (by rwa [hf.2] at mf) hf.2 (memU.mp hz')).trans_lt (memU.mp hz))
    have hg' : z = deriv g 0 * f z := by
      simpa only [hi z hz', hg, zero_add, sub_zero, dslope_same, smul_eq_mul, mul_comm] using lin hqz
    calc
      f z = (deriv g 0 * deriv f 0) * f z := by rw [hprod,one_mul]
      _ = deriv f 0 * (deriv g 0 * f z) := by ring
      _ = deriv f 0 * z := by rw [← hg']
  · rcases hu.eq_or_lt with hhigh|hhigh
    · right
      refine ⟨hl,hu,?_⟩
      have heq : ‖dslope f 0 0‖ = 1 / (1 : ℝ) := by simpa only [dslope_same, div_one] using hhigh
      have lin := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div df mf
        (mem_ball_self one_pos) heq
      intro z hz
      simpa only [hf.2, zero_add, sub_zero, dslope_same, smul_eq_mul, mul_comm] using lin (hsub hz)
    · exact Or.inl ⟨hlow,hhigh⟩

/-- The abstract disk relations suffice. No topology is assumed on the group. -/
theorem normalized {G : Type} [Group G] {q s : ℝ} {L : (ℂ → ℂ) → G}
    (hq : 0 < q) (hq1 : q < 1) (hs : 1 < s) (hqs : q*s < 1)
    (rules : Rules q s L) (f : ℂ → ℂ) (hf : Good q s f) : L f = 1 := by
  have scal := killScalar hq hq1 hs hqs rules (expChart hq hq1 hs)
  have sub : U q ⊆ U 1 := ball_subset_ball hq1.le
  have kill : ∀ g, Center q g → L g = 1 := by
    intro g hg
    rcases selfCases hq hg with ⟨hlo,hhi⟩ | ⟨hlo,hhi,he⟩
    · have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
      have hrlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
        (gt_mem_nhds zero_lt_one : Set.Iio (1:ℝ) ∈ 𝓝 (0:ℝ)) |> mem_nhdsWithin_of_mem_nhds
      obtain ⟨r,hr,hr1,k,hk,hm,hck,he⟩ :=
        (hrpos.and (hrlt.and (localCharts hq hq1 hs hg.1.1 hg.2 hlo hhi))).exists
      obtain ⟨hh,eh⟩ := rescale hq hq1 hs hqs rules scal hg (sandwich hq hg.1 hg.2) r hr hr1.le
      have A := rules.mul hck hk (good_mono hs hh.1)
        (fun _ hx => hh.1.2.2.1 (sub hx)) (fun _ hx => (he _ (sub hx)).symm)
      have B := rules.mul hck (Aff.rgood hq hlo.le (hhi.trans hs).le) hk hm (fun _ _ => rfl)
      change L _ = L (fun z => deriv g 0 * z) * L k at B
      rw [scal _ hlo.le (hhi.trans hs).le,one_mul] at B
      rw [B,eh] at A
      exact mul_left_cancel ((mul_one (L k)).trans A).symm
    · have hi : Good q s id := good_mono hs ⟨differentiableOn_id,injOn_id _,mapsTo_id _,
        by simpa using sub⟩
      have hh := rules.mul (good_mono hs hg.1) (Aff.rgood hq hlo (hhi.trans hs.le)) hi
        (fun _ hz => sub hz) he
      change L g = L (fun z => deriv g 0 * z) * L id at hh
      rw [hh, scal _ hlo (hhi.trans hs.le), rules.one, one_mul]
  refine centerReduce hq hq1 hs rules scal ?_ f hf
  intro g hg hz
  obtain ⟨h,hh,hgh⟩ := splitMap hq hq1 hs hqs hg hz (sandwich hq hg hz)
    mob (@mobDiff) (@mobMaps) (@mobInv) (by intro b; simp [mob]) (@invDiff)
  have e := rules.mul (good_mono hs hgh.1) hg (good_mono hs hh.1)
    (fun _ hx => hh.1.2.2.1 (sub hx)) (fun _ _ => rfl)
  rw [kill _ hgh,kill _ hh,mul_one] at e
  exact e.symm

namespace Rescale
open OMA.S_mo_401135
variable {ε : ℝ}

def radius (ε : ℝ) (i : ℕ) := 1 + i * ε
def lower (ε : ℝ) := radius ε 1 / radius ε 2
def upper (ε : ℝ) := radius ε 3 / radius ε 2
def shrink (ε : ℝ) (z : ℂ) := z / (radius ε 2 : ℂ)
def stretch (ε : ℝ) (z : ℂ) := (radius ε 2 : ℂ) * z

lemma pos (he : 0 < ε) : 0 < radius ε 2 := by unfold radius; positivity

lemma nonzero (he : 0 < ε) : (radius ε 2 : ℂ) ≠ 0 := by exact_mod_cast (pos he).ne'

lemma stretch_shrink (he : 0 < ε) (z : ℂ) : stretch ε (shrink ε z) = z :=
  mul_div_cancel₀ _ (nonzero he)

lemma shrink_stretch (he : 0 < ε) (z : ℂ) : shrink ε (stretch ε z) = z :=
  mul_div_cancel_left₀ _ (nonzero he)

lemma shrink_mem (he : 0 < ε) {i : ℕ} {z : ℂ} :
    shrink ε z ∈ U (radius ε i / radius ε 2) ↔ z ∈ disc ε i := by
  rw [memU, shrink, norm_div, Complex.norm_real, Real.norm_of_nonneg (pos he).le,
    div_lt_div_iff_of_pos_right (pos he)]
  exact memU.symm

lemma stretch_mem (he : 0 < ε) {i : ℕ} {z : ℂ} :
    stretch ε z ∈ disc ε i ↔ z ∈ U (radius ε i / radius ε 2) := by
  rw [← shrink_mem he, shrink_stretch he]

lemma shrink_mem₂ (he : 0 < ε) {z : ℂ} : shrink ε z ∈ U 1 ↔ z ∈ disc ε 2 := by
  simpa only [div_self (pos he).ne'] using shrink_mem he (z := z) (i := 2)

lemma stretch_mem₂ (he : 0 < ε) {z : ℂ} : stretch ε z ∈ disc ε 2 ↔ z ∈ U 1 := by
  rw [← shrink_mem₂ he, shrink_stretch he]

lemma bounds (he : 0 < ε) : 0 < lower ε ∧ lower ε < 1 ∧ 1 < upper ε ∧ lower ε * upper ε < 1 := by
  unfold lower upper
  have h := pos he
  rw [div_lt_one h, one_lt_div h, div_mul_div_comm, div_lt_one (mul_pos h h)]
  unfold radius
  norm_num
  constructor
  · positivity
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- Extend by zero off the original middle disk, as required by the presentation. -/
def expand (ε : ℝ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (disc ε 2).indicator (fun z => stretch ε (f (shrink ε z)))

lemma expand_at {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ disc ε 2) :
    expand ε f z = stretch ε (f (shrink ε z)) := Set.indicator_of_mem hz _

lemma expand_good (he : 0 < ε) {f : ℂ → ℂ} (hf : Good (lower ε) (upper ε) f) :
    IsGenerator ε (expand ε f) := by
  have ds : Differentiable ℂ (shrink ε) := by unfold shrink; fun_prop
  have dt : Differentiable ℂ (stretch ε) := by unfold stretch; fun_prop
  have sm : MapsTo (shrink ε) (disc ε 2) (U 1) := fun _ hz => (shrink_mem₂ he).mpr hz
  have it : Function.Injective (stretch ε) := (show Function.LeftInverse (shrink ε)
    (stretch ε) from shrink_stretch he).injective
  have is : Function.Injective (shrink ε) := (show Function.LeftInverse (stretch ε)
    (shrink ε) from stretch_shrink he).injective
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (dt.comp_differentiableOn (hf.1.comp ds.differentiableOn sm)).congr
      (fun _ hx => expand_at hx)
  · intro x hx y hy eq
    rw [expand_at hx, expand_at hy] at eq
    exact is (hf.2.1 (sm hx) (sm hy) (it eq))
  · intro x hx
    rw [expand_at hx]
    exact (stretch_mem he).mpr (hf.2.2.1 (sm hx))
  · intro x hx
    obtain ⟨y,hy,ey⟩ := hf.2.2.2 ((shrink_mem he).mpr hx)
    have ty := (stretch_mem₂ he).mpr hy
    exact ⟨_,ty,by rw [expand_at ty,shrink_stretch he,ey,stretch_shrink he]⟩
  · intro x hx
    exact Set.indicator_of_notMem hx _

def contract (ε : ℝ) (g : ℂ → ℂ) (z : ℂ) := shrink ε (g (stretch ε z))

lemma contract_good (he : 0 < ε) (g : Generator ε) :
    Good (lower ε) (upper ε) (contract ε g.val) := by
  have ds : Differentiable ℂ (shrink ε) := by unfold shrink; fun_prop
  have dt : Differentiable ℂ (stretch ε) := by unfold stretch; fun_prop
  have tm : MapsTo (stretch ε) (U 1) (disc ε 2) := fun _ hz => (stretch_mem₂ he).mpr hz
  have it : Function.Injective (stretch ε) := (show Function.LeftInverse (shrink ε)
    (stretch ε) from shrink_stretch he).injective
  have is : Function.Injective (shrink ε) := (show Function.LeftInverse (stretch ε)
    (shrink ε) from stretch_shrink he).injective
  refine ⟨ds.comp_differentiableOn (g.property.1.comp dt.differentiableOn tm),?_,?_,?_⟩
  · intro x hx y hy eq
    exact it (g.property.2.1 (tm hx) (tm hy) (is eq))
  · intro x hx
    exact (shrink_mem he).mpr (g.property.2.2.1 (tm hx))
  · intro x hx
    obtain ⟨y,hy,ey⟩ := g.property.2.2.2.1 ((stretch_mem he (i := 1)).mpr hx)
    exact ⟨_, (shrink_mem₂ he).mpr hy,
      by rw [contract, stretch_shrink he, ey, shrink_stretch he]⟩

lemma expand_contract (he : 0 < ε) (g : Generator ε) :
    expand ε (contract ε g.val) = g.val := by
  funext z
  by_cases hz : z ∈ disc ε 2
  · rw [expand_at hz, contract, stretch_shrink he, stretch_shrink he]
  · exact ((expand_good he (contract_good he g)).2.2.2.2 hz).trans
      (g.property.2.2.2.2 hz).symm

open Classical in
def value (he : 0 < ε) (f : ℂ → ℂ) : HenriquesGroup ε :=
  if hf : Good (lower ε) (upper ε) f then
    PresentedGroup.of (rels := relators ε) ⟨expand ε f, expand_good he hf⟩
  else 1

lemma value_of (he : 0 < ε) {f : ℂ → ℂ} (hf : Good (lower ε) (upper ε) f) :
    value he f = PresentedGroup.of (rels := relators ε) ⟨expand ε f, expand_good he hf⟩ := by
  unfold value
  rw [dif_pos hf]

lemma value_mul (he : 0 < ε) {f g h : ℂ → ℂ} (hf : Good (lower ε) (upper ε) f)
    (hg : Good (lower ε) (upper ε) g) (hh : Good (lower ε) (upper ε) h)
    (hm : MapsTo h (U (lower ε)) (U 1)) (heq : ∀ z ∈ U (lower ε), f z = g (h z)) :
    value he f = value he g * value he h := by
  rw [value_of he hf, value_of he hg, value_of he hh]
  have sub : disc ε 1 ⊆ disc ε 2 := by
    apply Metric.ball_subset_ball
    norm_num
    linarith
  have hm' : MapsTo (expand ε h) (disc ε 1) (disc ε 2) := by
    intro z hz
    rw [expand_at (sub hz)]
    exact (stretch_mem₂ he).mpr (hm ((shrink_mem he).mpr hz))
  have heq' : EqOn (expand ε f) (expand ε g ∘ expand ε h) (disc ε 1) := by
    intro z hz
    rw [Function.comp_apply,expand_at (hm' hz),expand_at (sub hz),expand_at (sub hz),
      shrink_stretch he,heq _ ((shrink_mem he).mpr hz)]
  unfold PresentedGroup.of
  rw [← map_mul]
  exact PresentedGroup.mk_eq_mk_of_inv_mul_mem (rels := relators ε)
    ⟨⟨_,expand_good he hf⟩,⟨_,expand_good he hg⟩,⟨_,expand_good he hh⟩,hm',heq',rfl⟩

lemma value_rules (he : 0 < ε) : Rules (lower ε) (upper ε) (value he) := by
  refine ⟨value_mul he,?_⟩
  obtain ⟨_,hq,hs,_⟩ := bounds he
  have hm : MapsTo (id : ℂ → ℂ) (U (lower ε)) (U 1) := fun _ hx =>
    memU.mpr ((memU.mp hx).trans hq)
  have hi : Good (lower ε) (upper ε) id :=
    ⟨differentiable_id.differentiableOn,injOn_id _,fun _ hx => memU.mpr ((memU.mp hx).trans hs),
      fun z hz => ⟨z, hm hz,rfl⟩⟩
  have heq := value_mul he hi hi hi hm (by intros; rfl)
  exact mul_left_cancel (a := value he id) (heq.symm.trans (mul_one _).symm)

lemma value_contract (he : 0 < ε) (g : Generator ε) :
    value he (contract ε g.val) = PresentedGroup.of (rels := relators ε) g := by
  rw [value_of he (contract_good he g)]
  exact congrArg (PresentedGroup.of (rels := relators ε)) (Subtype.ext (expand_contract he g))

end Rescale

open OMA.S_mo_401135 in
lemma presentTrivial
    (solve : ∀ {G : Type} [Group G] {q s : ℝ} {L : (ℂ → ℂ) → G},
      0 < q → q < 1 → 1 < s → q*s < 1 → Rules q s L → ∀ f, Good q s f → L f = 1)
    (ε : ℝ) (hε : 0 < ε) (x : HenriquesGroup ε) : x = 1 := by
  obtain ⟨hq,hq1,hs,hqs⟩ := Rescale.bounds hε
  have gen (g : Generator ε) : PresentedGroup.of (rels := relators ε) g = 1 := by
    rw [← Rescale.value_contract hε g]
    exact solve hq hq1 hs hqs (Rescale.value_rules hε) _ (Rescale.contract_good hε g)
  have e : MonoidHom.id (HenriquesGroup ε) = (1 : HenriquesGroup ε →* HenriquesGroup ε) :=
    PresentedGroup.ext gen
  exact DFunLike.congr_fun e x

theorem allPositive (ε : ℝ) (hε : 0 < ε) (x : OMA.S_mo_401135.HenriquesGroup ε) : x = 1 :=
  presentTrivial (@normalized) ε hε x
end DiscProof
end

theorem OMA.solution : type_of% @OMA.S_mo_401135.main := by
  exact ⟨1, one_pos, fun ε hε _ => DiscProof.allPositive ε hε⟩
