/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.AbelianAndCluster.PolymerLogTelescoping

/-!
# Abstract Kotecký–Preiss Infinite-Volume Free-Energy Density Engine on `ℤ⁴`

Establishes the existence, volume-shape independence, and explicit convergence rate of the
infinite-volume polymer free-energy density
$$\lim_{\min_\mu L_\mu \to \infty} \frac{1}{\prod_\mu L_\mu} \log Z_{\mathrm{poly}}(\Lambda_L)$$
for any translation-invariant 4D plaquette polymer system `PlaqPolymerSystem4D` on `ℤ⁴` with real
activities satisfying `KoteckyPreissDecayCond` with weights `a(γ) = |γ|` and `b(γ) = 2|γ|`:

1. **Exponential Bulk Stabilization:** Translating any interior site `v` (at distance `≥ d` from
   all 8 boundary faces of `[0, L]`) to the origin `0 ∈ ℤ⁴` and applying
   `polymerRatio_diff_le_metric` gives
   `|localFreeEnergy Λ v - freeEnergyDensity| ≤ 6 M₀ exp (2 M₀) exp (-d)` and
   `|freeEnergyDensity| ≤ M₀` (`tendsto_centeredIncrement`,
   `abs_localFreeEnergy_sub_freeEnergyDensity_le`).
2. **Boundary-Collar Counting & Arbitrary Growing-Box Limit:** Bounding the boundary-collar
   fraction `|boundarySites L d| / |boxSites L| ≤ ∑ ρ, 2 d / (L ρ + 1)` yields the quantitative
   finite-volume error bound `abs_log_polymerZR_div_boxSites_sub_le` and the shape-independent
   infinite-volume limit `tendsto_log_polymerZR_div_volume` for every sequence of 4D boxes `L_k`
   with `∀ ρ, L_k ρ → ∞`.
-/

namespace EverythingIsALie.LatticeGauge.LatticeFreeEnergy
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.Z2D4 EverythingIsALie.LatticeGauge.Z2D4Thermo
open EverythingIsALie.LatticeGauge.Z2D4Bulk EverythingIsALie.LatticeGauge.PolymerCluster Filter Topology
open scoped BigOperators

/-! ### 1. Translation-Invariant 4D Plaquette Polymer Systems & Bulk Convergence -/

/-- An abstract translation-invariant 4D plaquette polymer system on `ℤ⁴` with real activities. -/
structure PlaqPolymerSystem4D where
  P : Type
  decEq : DecidableEq P
  plaqs : P → Finset PlaqZ4
  plaqs_inj : Function.Injective plaqs
  nonempty : ∀ γ : P, (plaqs γ).Nonempty
  connected : ∀ γ : P, IsLinkConnectedZ4 (plaqs γ)
  shift : SiteZ4 → P → P
  plaqs_shift : ∀ (w : SiteZ4) (γ : P), plaqs (shift w γ) = (plaqs γ).map (shiftPlaqZ4 w)
  polymersIn : Finset PlaqZ4 → Finset P
  mem_polymersIn_iff : ∀ {U : Finset PlaqZ4} {γ : P}, γ ∈ polymersIn U ↔ plaqs γ ⊆ U
  zR : P → ℝ
  zR_shift : ∀ (w : SiteZ4) (γ : P), zR (shift w γ) = zR γ

attribute [instance] PlaqPolymerSystem4D.decEq

namespace PlaqPolymerSystem4D
variable (S : PlaqPolymerSystem4D)

def incompat (γ₁ γ₂ : S.P) : Prop := ∃ p ∈ S.plaqs γ₁, ∃ q ∈ S.plaqs γ₂, sharesLinkZ4 p q
instance instDecidableRelIncompat : DecidableRel S.incompat := fun _ _ => by unfold incompat; infer_instance
lemma incompat_refl (γ : S.P) : S.incompat γ γ := let ⟨p, hp⟩ := S.nonempty γ; ⟨p, hp, p, hp, sharesLinkZ4_refl p⟩
lemma incompat_symm (γ₁ γ₂ : S.P) (h : S.incompat γ₁ γ₂) : S.incompat γ₂ γ₁ := let ⟨p, hp, q, hq, hs⟩ := h; ⟨q, hq, p, hp, sharesLinkZ4_symm hs⟩
def a (γ : S.P) : ℝ := ((S.plaqs γ).card : ℝ)
def b (γ : S.P) : ℝ := 2 * ((S.plaqs γ).card : ℝ)
def zC (γ : S.P) : ℂ := (S.zR γ : ℂ)

def anchor (γ : S.P) : SiteZ4 := ((S.plaqs γ).sup' (S.nonempty γ) (fun p => toSiteLex p.2)).val
lemma exists_plaq_base_eq_anchor (γ : S.P) : ∃ p ∈ S.plaqs γ, p.2 = S.anchor γ := by
  obtain ⟨p, hp, hEq⟩ := Finset.exists_mem_eq_sup' (S.nonempty γ) (fun p : PlaqZ4 => toSiteLex p.2)
  exact ⟨p, hp, by rw [anchor, hEq]; rfl⟩
lemma anchor_shift (w : SiteZ4) (γ : S.P) : S.anchor (S.shift w γ) = shiftSiteZ4 w (S.anchor γ) := by
  apply toSiteLex_injective
  have h1 : ∀ p ∈ S.plaqs (S.shift w γ), toSiteLex p.2 ≤ toSiteLex (shiftSiteZ4 w (S.anchor γ)) := fun p hp => by
    rw [S.plaqs_shift, Finset.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    rw [shiftPlaqZ4_apply, toSiteLex_shiftSiteZ4_le_iff]; exact Finset.le_sup' (fun r : PlaqZ4 => toSiteLex r.2) hq
  obtain ⟨p₀, hp₀, hp₀Eq⟩ := S.exists_plaq_base_eq_anchor γ
  have h2 : toSiteLex (shiftSiteZ4 w (S.anchor γ)) ≤ toSiteLex (S.anchor (S.shift w γ)) := by
    have hMem : shiftPlaqZ4 w p₀ ∈ S.plaqs (S.shift w γ) := by rw [S.plaqs_shift]; exact Finset.mem_map.mpr ⟨p₀, hp₀, rfl⟩
    simpa only [anchor, toSiteLex, shiftPlaqZ4_apply, hp₀Eq] using Finset.le_sup' (fun r : PlaqZ4 => toSiteLex r.2) hMem
  exact le_antisymm (by simpa only [anchor, toSiteLex] using Finset.sup'_le (S.nonempty _) _ h1) h2

def shiftEmb (w : SiteZ4) : S.P ↪ S.P :=
  ⟨S.shift w, fun _ _ h => S.plaqs_inj (Finset.map_injective (shiftPlaqZ4 w) (by rw [← S.plaqs_shift, ← S.plaqs_shift, h]))⟩
@[simp] lemma shiftEmb_apply (w : SiteZ4) (γ : S.P) : S.shiftEmb w γ = S.shift w γ := rfl

lemma incompat_shift_iff (w : SiteZ4) (γ₁ γ₂ : S.P) : S.incompat (S.shift w γ₁) (S.shift w γ₂) ↔ S.incompat γ₁ γ₂ := by
  simp only [incompat, S.plaqs_shift, Finset.mem_map]; constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, e, hep, heq⟩
    rw [shiftPlaqZ4_edges, Finset.mem_map] at hep heq; rcases hep with ⟨e₁, he₁, rfl⟩; rcases heq with ⟨e₂, he₂, hEq⟩
    exact ⟨p, hp, q, hq, e₁, he₁, (shiftLinkZ4 w).injective hEq ▸ he₂⟩
  · rintro ⟨p, hp, q, hq, e, hep, heq⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, shiftLinkZ4 w e, by rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e, hep, rfl⟩,
      by rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e, heq, rfl⟩⟩

def boxPolymers (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset S.P := S.polymersIn (shiftedBoxPlaqs lo L)
lemma boxPolymers_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h : BoxLe lo₁ L₁ lo₂ L₂) : S.boxPolymers lo₁ L₁ ⊆ S.boxPolymers lo₂ L₂ :=
  fun _ hγ => S.mem_polymersIn_iff.mpr ((S.mem_polymersIn_iff.mp hγ).trans (shiftedBoxPlaqs_mono h))

lemma map_shift_boxPolymers (w lo : SiteZ4) (L : Fin 4 → ℕ) :
    (S.boxPolymers lo L).map (S.shiftEmb w) = S.boxPolymers (shiftSiteZ4 w lo) L := by
  ext γ; simp only [Finset.mem_map, boxPolymers, S.mem_polymersIn_iff, shiftEmb_apply]; constructor
  · rintro ⟨γ₀, hγ₀, rfl⟩; rw [S.plaqs_shift]; intro q hq; rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
    rw [mem_shiftedBoxPlaqs_iff]; intro ρ; have := (mem_shiftedBoxPlaqs_iff.mp (hγ₀ hp)) ρ
    simp only [plaqLoZ4, plaqHiZ4, shiftPlaqZ4_apply, shiftSiteZ4] at this ⊢; omega
  · intro hγ; let lo' : SiteZ4 := fun ρ => -w ρ
    refine ⟨S.shift lo' γ, by rw [S.plaqs_shift]; intro q hq; rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩; rw [mem_shiftedBoxPlaqs_iff]; intro ρ; have := (mem_shiftedBoxPlaqs_iff.mp (hγ hp)) ρ; simp only [plaqLoZ4, plaqHiZ4, shiftPlaqZ4_apply, shiftSiteZ4, lo'] at this ⊢; omega, S.plaqs_inj ?_⟩
    rw [S.plaqs_shift, S.plaqs_shift, Finset.map_map]; ext p
    have hId : ∀ q : PlaqZ4, (q.1, shiftSiteZ4 w (shiftSiteZ4 lo' q.2)) = q := fun q => Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, lo'])
    simp [hId]

def distToBoxBdry (lo : SiteZ4) (L : Fin 4 → ℕ) (γ : S.P) : ℕ := (S.plaqs γ).inf' (S.nonempty γ) (plaqDistToBoxBdry lo L)

private lemma plaqDistToBoxBdry_le_of_reach (lo : SiteZ4) (L : Fin 4 → ℕ) :
    ∀ (n : ℕ) (U : Finset PlaqZ4) {p q : PlaqZ4}, U.card = n → p ∈ U →
      Relation.ReflTransGen (adjInZ4 U) p q → plaqDistToBoxBdry lo L p ≤ plaqDistToBoxBdry lo L q + (n - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U p q hCard hp hPath; by_cases hqp : q = p; (subst hqp; omega)
    have hLift : ∀ {b}, Relation.ReflTransGen (adjInZ4 U) p b → b ≠ p →
        ∃ r ∈ U.erase p, sharesLinkZ4 p r ∧ Relation.ReflTransGen (adjInZ4 (U.erase p)) r b := by
      intro b hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
      | @tail a c _ hac ihP =>
        intro hcp; by_cases hap : a = p
        · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
        · rcases ihP hap with ⟨r, hr, hpr, hra⟩; exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
    rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
    have hn2 : 2 ≤ n := by have := Finset.card_pos.mpr ⟨r, hr⟩; have := Finset.card_erase_lt_of_mem hp; omega
    have := ih (n - 1) (by omega) (U.erase p) (by rw [Finset.card_erase_of_mem hp, hCard]) hr hrq
    have := plaqDistToBoxBdry_le_add_one_of_sharesLink lo L hpr; omega

lemma distToBoxBdry_eq_zero_of_not_mem {lo : SiteZ4} {L : Fin 4 → ℕ} {γ : S.P} (hγ : γ ∉ S.boxPolymers lo L) :
    S.distToBoxBdry lo L γ = 0 := by
  rw [boxPolymers, S.mem_polymersIn_iff, Finset.not_subset] at hγ; rcases hγ with ⟨p, hpγ, hpNot⟩
  exact Nat.eq_zero_of_le_zero ((Finset.inf'_le (plaqDistToBoxBdry lo L) hpγ).trans_eq (plaqDistToBoxBdry_eq_zero_of_not_mem hpNot))

lemma distToBoxBdry_tri (lo : SiteZ4) (L : Fin 4 → ℕ) {γ γ' : S.P} (hInc : S.incompat γ γ') :
    S.distToBoxBdry lo L γ ≤ S.distToBoxBdry lo L γ' + (S.plaqs γ').card := by
  rcases hInc with ⟨p, hp, p', hp', hSh⟩
  rcases Finset.exists_mem_eq_inf' (S.nonempty γ') (plaqDistToBoxBdry lo L) with ⟨q', hq', hEq⟩
  have h1 : S.distToBoxBdry lo L γ ≤ plaqDistToBoxBdry lo L p := Finset.inf'_le _ hp
  have h2 := plaqDistToBoxBdry_le_add_one_of_sharesLink lo L hSh
  have h3 := plaqDistToBoxBdry_le_of_reach lo L (S.plaqs γ').card (S.plaqs γ') rfl hp' (S.connected γ' p' hp' q' hq')
  have h4 : 1 ≤ (S.plaqs γ').card := Finset.card_pos.mpr (S.nonempty γ')
  change S.distToBoxBdry lo L γ' = _ at hEq; omega

lemma origin_dist_add_card_ge (d : ℕ) {γ : S.P} (hAnc : S.anchor γ = 0) :
    d ≤ S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ + (S.plaqs γ).card := by
  obtain ⟨p₀, hp₀, hp₀Eq⟩ := S.exists_plaq_base_eq_anchor γ; rw [hAnc] at hp₀Eq
  rcases Finset.exists_mem_eq_inf' (S.nonempty γ) (plaqDistToBoxBdry (centeredBox d).lo (centeredBox d).L) with ⟨q, hq, hEq⟩
  have hpDist : d ≤ plaqDistToBoxBdry (centeredBox d).lo (centeredBox d).L p₀ := by
    rw [plaqDistToBoxBdry, Finset.le_inf'_iff]; intro ρ _; have h0 : p₀.2 ρ = 0 := congrFun hp₀Eq ρ
    simp only [plaqLoZ4, plaqHiZ4, centeredBox, h0]; split_ifs <;> omega
  have := plaqDistToBoxBdry_le_of_reach (centeredBox d).lo (centeredBox d).L (S.plaqs γ).card (S.plaqs γ) rfl hp₀ (S.connected γ p₀ hp₀ q hq)
  change S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ = _ at hEq; omega

noncomputable def centeredIncrement (d : ℕ) : ℝ :=
  localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers (centeredBox d).lo (centeredBox d).L) 0
noncomputable def freeEnergyDensity : ℝ := limUnder atTop S.centeredIncrement

lemma localFreeEnergy_translate (w lo : SiteZ4) (L : Fin 4 → ℕ) (v : SiteZ4) :
    localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers (shiftSiteZ4 w lo) L) (shiftSiteZ4 w v) =
      localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers lo L) v := by
  unfold localFreeEnergy
  have hLe : lexLe S.anchor (S.boxPolymers (shiftSiteZ4 w lo) L) (shiftSiteZ4 w v) =
      (lexLe S.anchor (S.boxPolymers lo L) v).map (S.shiftEmb w) := by
    rw [← S.map_shift_boxPolymers w lo L]; ext γ; simp only [lexLe, Finset.mem_filter, Finset.mem_map, shiftEmb_apply]; constructor
    · rintro ⟨⟨γ₀, hγ₀, rfl⟩, hle⟩; exact ⟨γ₀, ⟨hγ₀, (toSiteLex_shiftSiteZ4_le_iff w _ _).mp (S.anchor_shift w γ₀ ▸ hle)⟩, rfl⟩
    · rintro ⟨γ₀, ⟨hγ₀, hle⟩, rfl⟩; exact ⟨⟨γ₀, hγ₀, rfl⟩, S.anchor_shift w γ₀ ▸ (toSiteLex_shiftSiteZ4_le_iff w _ _).mpr hle⟩
  have hSdiff : lexLe S.anchor (S.boxPolymers (shiftSiteZ4 w lo) L) (shiftSiteZ4 w v) \
        lexEq S.anchor (S.boxPolymers (shiftSiteZ4 w lo) L) (shiftSiteZ4 w v) =
      (lexLe S.anchor (S.boxPolymers lo L) v \ lexEq S.anchor (S.boxPolymers lo L) v).map (S.shiftEmb w) := by
    rw [hLe, ← S.map_shift_boxPolymers w lo L]
    ext γ; simp only [Finset.mem_sdiff, Finset.mem_map, lexLe, lexEq, Finset.mem_filter, shiftEmb_apply]; constructor
    · rintro ⟨⟨γ₀, ⟨hγ₀, hle⟩, rfl⟩, hNot⟩
      exact ⟨γ₀, ⟨⟨hγ₀, hle⟩, fun hEq => hNot ⟨⟨γ₀, hγ₀, rfl⟩, by rw [S.anchor_shift, hEq.2]⟩⟩, rfl⟩
    · rintro ⟨γ₀, ⟨⟨hγ₀, hle⟩, hNot⟩, rfl⟩
      refine ⟨⟨γ₀, ⟨hγ₀, hle⟩, rfl⟩, fun h => hNot ⟨hγ₀, funext fun ρ => ?_⟩⟩
      have := congrFun (S.anchor_shift w γ₀ ▸ h.2) ρ; simp [shiftSiteZ4] at this; omega
  rw [hSdiff, hLe, polymerZR_map_eq (S.shiftEmb w) S.zR S.zR _ (S.incompat_shift_iff w) (S.zR_shift w),
    polymerZR_map_eq (S.shiftEmb w) S.zR S.zR _ (S.incompat_shift_iff w) (S.zR_shift w)]

theorem abs_localFreeEnergy_le {M₀ : ℝ}
    (hKP : ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat S.zC S.a S.b (S.polymersIn U))
    (hOrigin : ∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ M₀)
    (lo : SiteZ4) (L : Fin 4 → ℕ) (v : SiteZ4) :
    |localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers lo L) v| ≤ M₀ := by
  let w : SiteZ4 := fun ρ => -v ρ; have hv0 : shiftSiteZ4 w v = 0 := funext fun ρ => by simp [shiftSiteZ4, w]
  rw [← S.localFreeEnergy_translate w lo L v, hv0]; unfold localFreeEnergy; rw [abs_neg]
  set Λ := S.boxPolymers (shiftSiteZ4 w lo) L
  have hDec := (hKP (shiftedBoxPlaqs (shiftSiteZ4 w lo) L)).mono (A := lexLe S.anchor Λ 0) (Finset.filter_subset _ _)
  have hSub : lexEq S.anchor Λ 0 ⊆ lexLe S.anchor Λ 0 := fun γ hγ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, by rw [(Finset.mem_filter.mp hγ).2]⟩
  calc _ ≤ ∑ γ ∈ lexEq S.anchor Λ 0, |S.zR γ| * Real.exp (S.a γ) := abs_log_polymerZR_sdiff_ratio_le S.incompat_refl S.incompat_symm hDec.toKoteckyPreissCond hSub
    _ ≤ ∑ γ ∈ lexEq S.anchor Λ 0, |S.zR γ| * Real.exp (S.a γ + S.b γ) := Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold b; linarith [Nat.cast_nonneg (α := ℝ) (S.plaqs γ).card])) (abs_nonneg _)
    _ ≤ M₀ := hOrigin _

/-- Exponential stabilization of `localFreeEnergy` at the origin for any box containing `[-d, d]⁴`. -/
theorem abs_localFreeEnergy_sub_centeredIncrement_le {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hKP : ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat S.zC S.a S.b (S.polymersIn U))
    (hOrigin : ∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ M₀)
    {d : ℕ} {lo : SiteZ4} {L : Fin 4 → ℕ} (hSub : BoxLe (centeredBox d).lo (centeredBox d).L lo L) :
    |localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers lo L) 0 - S.centeredIncrement d| ≤
      3 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ)) := by
  set Bbox := S.boxPolymers lo L; set Abox := S.boxPolymers (centeredBox d).lo (centeredBox d).L
  set B := lexLe S.anchor Bbox 0; set A := lexLe S.anchor Abox 0
  set TB := lexEq S.anchor Bbox 0; set TA := lexEq S.anchor Abox 0; set E := TB \ A
  have hABbox : Abox ⊆ Bbox := S.boxPolymers_mono hSub
  have hAB : A ⊆ B := fun γ hγ => Finset.mem_filter.mpr ⟨hABbox (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩
  have hTAsubA : TA ⊆ A := fun γ hγ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, by rw [(Finset.mem_filter.mp hγ).2]⟩
  have hTBsubB : TB ⊆ B := fun γ hγ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, by rw [(Finset.mem_filter.mp hγ).2]⟩
  have hTATB : TA ⊆ TB := fun γ hγ => Finset.mem_filter.mpr ⟨hABbox (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩
  have hUnionT : TA ∪ E = TB := by
    ext γ; simp only [Finset.mem_union, E, Finset.mem_sdiff, TA, TB, A, lexEq, lexLe, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun ⟨hA, h0⟩ => ⟨hABbox hA, h0⟩) (fun h => h.1), fun ⟨hB, h0⟩ => by by_cases hA : γ ∈ Abox; exact Or.inl ⟨hA, h0⟩; exact Or.inr ⟨⟨hB, h0⟩, fun h => hA h.1⟩⟩
  have hDisjT : Disjoint TA E := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h2).2 (hTAsubA h1)
  have hEsub : E ⊆ B \ TA := fun γ hγ => Finset.mem_sdiff.mpr ⟨hTBsubB (Finset.mem_sdiff.mp hγ).1, fun hTA => (Finset.mem_sdiff.mp hγ).2 (hTAsubA hTA)⟩
  have hDecB : KoteckyPreissDecayCond S.incompat S.zC S.a S.b B := (hKP (shiftedBoxPlaqs lo L)).mono (A := B) (Finset.filter_subset _ _)
  have hKPB := hDecB.toKoteckyPreissCond
  have hSumTB : ∑ γ ∈ TB, |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ M₀ := hOrigin _
  have hSumTBx : ∑ γ ∈ TB, |S.zR γ| * Real.exp (S.a γ) ≤ M₀ :=
    (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold b; linarith [Nat.cast_nonneg (α := ℝ) (S.plaqs γ).card])) (abs_nonneg _)).trans hSumTB
  have hSumTAx : ∑ γ ∈ TA, |S.zR γ| * Real.exp (S.a γ) ≤ M₀ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)).trans hSumTBx
  have hNotAbox : ∀ γ ∈ B \ A, γ ∉ Abox := fun γ hγ hAbox => (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨hAbox, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2⟩)
  have hPiece1 : ‖polymerZ S.incompat S.zC (B \ TB) / polymerZ S.incompat S.zC B - polymerZ S.incompat S.zC (B \ TA) / polymerZ S.incompat S.zC B‖ ≤
      M₀ * Real.exp M₀ * Real.exp (-(d : ℝ)) := by
    have hEq : B \ TB = (B \ TA) \ E := by
      rw [← hUnionT]; ext γ; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
    have hneBTA := polymerZ_ne_zero S.incompat_refl S.incompat_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset)
    set zBTB := polymerZ S.incompat S.zC (B \ TB); set zBTA := polymerZ S.incompat S.zC (B \ TA); set zB := polymerZ S.incompat S.zC B
    rw [show zBTB / zB - zBTA / zB = (zBTA / zB) * (zBTB / zBTA - 1) by field_simp [hneBTA], norm_mul,
      show zBTB = polymerZ S.incompat S.zC ((B \ TA) \ E) by simp only [zBTB, hEq]]
    have hR1 := polymerZ_sdiff_ratio_le S.incompat_refl S.incompat_symm hKPB (hTAsubA.trans hAB)
    have hR2 := (polymerZ_sdiff_ratio_sub_one_le S.incompat_refl S.incompat_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset) hEsub).trans (exp_sub_one_le_mul_exp_real _)
    have hNorm : ∀ U : Finset S.P, ∑ γ ∈ U, ‖S.zC γ‖ * Real.exp (S.a γ) = ∑ γ ∈ U, |S.zR γ| * Real.exp (S.a γ) :=
      fun U => Finset.sum_congr rfl fun γ _ => by simp only [zC, Complex.norm_real, Real.norm_eq_abs]
    rw [hNorm] at hR1 hR2
    have hSumE : ∑ γ ∈ E, |S.zR γ| * Real.exp (S.a γ) ≤ M₀ * Real.exp (-(d : ℝ)) := by
      calc _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ E, |S.zR γ| * Real.exp (S.a γ + S.b γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hZero := S.distToBoxBdry_eq_zero_of_not_mem (hNotAbox γ (Finset.mem_sdiff.mpr ⟨hTBsubB (Finset.mem_sdiff.mp hγ).1, (Finset.mem_sdiff.mp hγ).2⟩))
            have hCardGe : d ≤ (S.plaqs γ).card := by have := S.origin_dist_add_card_ge d (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2; omega
            have hExpLe : Real.exp (S.a γ) ≤ Real.exp (-(d : ℝ)) * Real.exp (S.a γ + S.b γ) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; unfold b; have : (d : ℝ) ≤ ((S.plaqs γ).card : ℝ) := by exact_mod_cast hCardGe
              linarith
            exact (mul_le_mul_of_nonneg_left hExpLe (abs_nonneg _)).trans_eq (by ring)
        _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ TB, |S.zR γ| * Real.exp (S.a γ + S.b γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ M₀ * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    have hExpTB : Real.exp (∑ γ ∈ TA, |S.zR γ| * Real.exp (S.a γ)) * Real.exp (∑ γ ∈ E, |S.zR γ| * Real.exp (S.a γ)) ≤ Real.exp M₀ := by
      rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]; exact Real.exp_le_exp.mpr hSumTBx
    have hProd := mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
    calc _ ≤ (∑ γ ∈ E, |S.zR γ| * Real.exp (S.a γ)) * (Real.exp (∑ γ ∈ TA, |S.zR γ| * Real.exp (S.a γ)) * Real.exp (∑ γ ∈ E, |S.zR γ| * Real.exp (S.a γ))) := by linarith [hProd]
      _ ≤ (M₀ * Real.exp (-(d : ℝ))) * Real.exp M₀ := mul_le_mul hSumE hExpTB (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (mul_nonneg hM₀ (Real.exp_nonneg _))
      _ = M₀ * Real.exp M₀ * Real.exp (-(d : ℝ)) := by ring
  have hPiece2 : ‖polymerZ S.incompat S.zC (B \ TA) / polymerZ S.incompat S.zC B - polymerZ S.incompat S.zC (A \ TA) / polymerZ S.incompat S.zC A‖ ≤
      2 * M₀ * Real.exp M₀ * Real.exp (-(d : ℝ)) := by
    have hM := polymerRatio_diff_le_metric S.incompat_refl S.incompat_symm (size := fun γ => (S.plaqs γ).card)
      (dist := S.distToBoxBdry (centeredBox d).lo (centeredBox d).L) (δ := 1) (by norm_num) hAB hTAsubA hDecB
      (fun γ _ => Finset.card_pos.mpr (S.nonempty γ)) (fun γ _ => by unfold a b; linarith)
      (fun γ hγ => S.distToBoxBdry_eq_zero_of_not_mem (hNotAbox γ hγ)) (fun _ _ _ _ hInc => S.distToBoxBdry_tri _ _ hInc)
    have hSumW : ∑ γ ∈ TA, ‖S.zC γ‖ * Real.exp (S.a γ) * (1 + S.a γ) * Real.exp (-(1 : ℝ) * (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ)) ≤ M₀ * Real.exp (-(d : ℝ)) := by
      calc _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ TA, |S.zR γ| * Real.exp (S.a γ + S.b γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hD := S.origin_dist_add_card_ge d (Finset.mem_filter.mp hγ).2
            have h1 : (1 + S.a γ) * Real.exp (-(1 : ℝ) * (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ)) ≤ Real.exp (-(d : ℝ)) * Real.exp (S.b γ) := by
              have hle : S.a γ + -(1 : ℝ) * (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ) ≤ -(d : ℝ) + S.b γ := by
                unfold a b; have : (d : ℝ) ≤ (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ) + ((S.plaqs γ).card : ℝ) := by exact_mod_cast hD
                linarith
              exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (S.a γ)] : 1 + S.a γ ≤ Real.exp (S.a γ)) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
            calc _ = |S.zR γ| * Real.exp (S.a γ) * ((1 + S.a γ) * Real.exp (-(1 : ℝ) * (S.distToBoxBdry (centeredBox d).lo (centeredBox d).L γ : ℝ))) := by simp only [zC, Complex.norm_real, Real.norm_eq_abs]; ring
              _ ≤ |S.zR γ| * Real.exp (S.a γ) * (Real.exp (-(d : ℝ)) * Real.exp (S.b γ)) := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
              _ = Real.exp (-(d : ℝ)) * (|S.zR γ| * Real.exp (S.a γ + S.b γ)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ TB, |S.zR γ| * Real.exp (S.a γ + S.b γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ M₀ * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    have hExpTA : Real.exp (∑ γ ∈ TA, ‖S.zC γ‖ * Real.exp (S.a γ)) ≤ Real.exp M₀ :=
      Real.exp_le_exp.mpr (by simpa only [zC, Complex.norm_real, Real.norm_eq_abs] using hSumTAx)
    calc _ ≤ 2 * (M₀ * Real.exp (-(d : ℝ))) * Real.exp M₀ := hM.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) hExpTA (Real.exp_nonneg _) (by positivity))
      _ = 2 * M₀ * Real.exp M₀ * Real.exp (-(d : ℝ)) := by ring
  set rB : ℝ := polymerZR S.incompat S.zR (B \ TB) / polymerZR S.incompat S.zR B
  set rA : ℝ := polymerZR S.incompat S.zR (A \ TA) / polymerZR S.incompat S.zR A
  have hDiffR : |rB - rA| ≤ 3 * M₀ * Real.exp M₀ * Real.exp (-(d : ℝ)) := by
    have hZ : ∀ U : Finset S.P, ((polymerZR S.incompat S.zR U : ℝ) : ℂ) = polymerZ S.incompat S.zC U := fun U => polymerZR_ofReal S.zR U
    have hC : |rB - rA| = ‖polymerZ S.incompat S.zC (B \ TB) / polymerZ S.incompat S.zC B - polymerZ S.incompat S.zC (A \ TA) / polymerZ S.incompat S.zC A‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, hZ, hZ, hZ, hZ]
    rw [hC]; set x := polymerZ S.incompat S.zC (B \ TB) / polymerZ S.incompat S.zC B
    set y := polymerZ S.incompat S.zC (B \ TA) / polymerZ S.incompat S.zC B; set w := polymerZ S.incompat S.zC (A \ TA) / polymerZ S.incompat S.zC A
    have hTri : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by rw [show x - w = (x - y) + (y - w) by ring]; exact norm_add_le _ _
    linarith
  have hrB_lo : Real.exp (-M₀) ≤ rB := (Real.exp_le_exp.mpr (neg_le_neg hSumTBx)).trans (polymerZR_sdiff_ratio_bounds S.incompat_refl S.incompat_symm hKPB hTBsubB).1
  have hrA_lo : Real.exp (-M₀) ≤ rA := (Real.exp_le_exp.mpr (neg_le_neg hSumTAx)).trans (polymerZR_sdiff_ratio_bounds S.incompat_refl S.incompat_symm (hKPB.mono hAB) hTAsubA).1
  have hGoalEq : |localFreeEnergy S.incompat S.zR S.anchor Bbox 0 - S.centeredIncrement d| = |Real.log rB - Real.log rA| := by
    unfold centeredIncrement localFreeEnergy; rw [← abs_neg]; congr 1; ring
  rw [hGoalEq]
  calc |Real.log rB - Real.log rA| ≤ |rB - rA| / Real.exp (-M₀) := abs_log_sub_log_le (Real.exp_pos (-M₀)) hrB_lo hrA_lo
    _ = |rB - rA| * Real.exp M₀ := by rw [Real.exp_neg, div_inv_eq_mul]
    _ ≤ (3 * M₀ * Real.exp M₀ * Real.exp (-(d : ℝ))) * Real.exp M₀ := mul_le_mul_of_nonneg_right hDiffR (Real.exp_nonneg _)
    _ = 3 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ)) := by rw [show (2 : ℝ) * M₀ = M₀ + M₀ by ring, Real.exp_add]; ring

/-- Cauchy convergence and explicit error/magnitude bounds for `S.centeredIncrement → S.freeEnergyDensity`. -/
theorem tendsto_centeredIncrement {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hKP : ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat S.zC S.a S.b (S.polymersIn U))
    (hOrigin : ∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ M₀) :
    Tendsto S.centeredIncrement atTop (nhds S.freeEnergyDensity) ∧ |S.freeEnergyDensity| ≤ M₀ ∧
      ∀ d : ℕ, |S.centeredIncrement d - S.freeEnergyDensity| ≤ 3 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ)) := by
  have hDiff : ∀ {d m : ℕ}, d ≤ m → |S.centeredIncrement m - S.centeredIncrement d| ≤ 3 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ)) :=
    fun hdm => S.abs_localFreeEnergy_sub_centeredIncrement_le hM₀ hKP hOrigin (fun _ => by simp [centeredBox]; omega)
  have hExp0 : Tendsto (fun d : ℕ => 3 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun d : ℕ => Real.exp (-(d : ℝ))) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le) (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr
        fun d => by rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
    simpa only [mul_zero] using h1.const_mul (3 * M₀ * Real.exp (2 * M₀))
  have hCauchy : CauchySeq S.centeredIncrement := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := ((tendsto_order.mp hExp0).2 ε hε).exists
    refine ⟨N, fun m hm n hn => ?_⟩; rw [Real.dist_eq]
    rcases le_total n m with hnm | hmn
    · exact lt_of_le_of_lt ((hDiff hnm).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(n : ℤ) ≤ -(N : ℤ) by omega))) (by positivity))) hN
    · rw [abs_sub_comm]; exact lt_of_le_of_lt ((hDiff hmn).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(m : ℤ) ≤ -(N : ℤ) by omega))) (by positivity))) hN
  obtain ⟨Linf, hLim⟩ := cauchySeq_tendsto_of_complete hCauchy; rw [show S.freeEnergyDensity = Linf from hLim.limUnder_eq]
  refine ⟨hLim, le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hLim) (Filter.Eventually.of_forall fun n => S.abs_localFreeEnergy_le hKP hOrigin _ _ 0), fun d => ?_⟩
  rw [abs_sub_comm]; exact le_of_tendsto ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hLim) (Filter.eventually_atTop.mpr ⟨d, fun m hm => hDiff hm⟩)

theorem abs_localFreeEnergy_sub_freeEnergyDensity_le {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hKP : ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat S.zC S.a S.b (S.polymersIn U))
    (hOrigin : ∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ M₀)
    (L : Fin 4 → ℕ) (d : ℕ) (v : SiteZ4) (hv : ∀ ρ : Fin 4, (d : ℤ) ≤ v ρ ∧ v ρ + (d : ℤ) ≤ (L ρ : ℤ)) :
    |localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers 0 L) v - S.freeEnergyDensity| ≤
      6 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ)) := by
  let w : SiteZ4 := fun ρ => -v ρ; have hv0 : shiftSiteZ4 w v = 0 := funext fun ρ => by simp [shiftSiteZ4, w]
  have hBox : BoxLe (centeredBox d).lo (centeredBox d).L (shiftSiteZ4 w 0) L := fun ρ => by have := hv ρ; simp [centeredBox, shiftSiteZ4, w]; omega
  rw [← S.localFreeEnergy_translate w 0 L v, hv0]
  have h1 := S.abs_localFreeEnergy_sub_centeredIncrement_le hM₀ hKP hOrigin hBox
  have h2 := (S.tendsto_centeredIncrement hM₀ hKP hOrigin).2.2 d
  calc _ = |(localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers (shiftSiteZ4 w 0) L) 0 - S.centeredIncrement d) + (S.centeredIncrement d - S.freeEnergyDensity)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-! ### 2. Boundary Counting & Arbitrary Growing-Box Free-Energy Density Limit -/

def boxSites (L : Fin 4 → ℕ) : Finset SiteZ4 := (Finset.univ : Finset (Site4D L)).image embedSite4D
lemma embedSite4D_injective (L : Fin 4 → ℕ) : Function.Injective (embedSite4D (L := L)) :=
  fun _ _ h => funext fun ρ => Fin.ext (Int.ofNat.inj (congrFun h ρ))
lemma card_boxSites (L : Fin 4 → ℕ) : (boxSites L).card = ∏ ρ : Fin 4, (L ρ + 1) := by
  rw [boxSites, Finset.card_image_of_injective _ (embedSite4D_injective L), Finset.card_univ, Fintype.card_pi]; simp
lemma mem_boxSites_iff {L : Fin 4 → ℕ} {v : SiteZ4} : v ∈ boxSites L ↔ ∀ ρ : Fin 4, 0 ≤ v ρ ∧ v ρ ≤ (L ρ : ℤ) := by
  simp only [boxSites, Finset.mem_image, Finset.mem_univ, true_and]; constructor
  · rintro ⟨u, rfl⟩ ρ; refine ⟨Int.natCast_nonneg _, ?_⟩; simp only [embedSite4D]; have := (u ρ).2; omega
  · intro h; refine ⟨fun ρ => ⟨(v ρ).toNat, by have := h ρ; omega⟩, funext fun ρ => by have := (h ρ).1; simp [embedSite4D, Int.toNat_of_nonneg this]⟩

def interiorSites (L : Fin 4 → ℕ) (d : ℕ) : Finset SiteZ4 :=
  (boxSites L).filter (fun v => ∀ ρ : Fin 4, (d : ℤ) ≤ v ρ ∧ v ρ + (d : ℤ) ≤ (L ρ : ℤ))
def boundarySites (L : Fin 4 → ℕ) (d : ℕ) : Finset SiteZ4 := boxSites L \ interiorSites L d

lemma card_boundarySites_div_le (L : Fin 4 → ℕ) (d : ℕ) :
    ((boundarySites L d).card : ℝ) / ((boxSites L).card : ℝ) ≤ ∑ ρ : Fin 4, (2 * (d : ℝ)) / ((L ρ + 1 : ℕ) : ℝ) := by
  classical
  let bad (ρ : Fin 4) : Finset SiteZ4 := (boxSites L).filter (fun v => v ρ < (d : ℤ) ∨ (L ρ : ℤ) < v ρ + (d : ℤ))
  have hSub : boundarySites L d ⊆ (Finset.univ : Finset (Fin 4)).biUnion bad := fun v hv => by
    rcases Finset.mem_sdiff.mp hv with ⟨hvB, hvNot⟩; rw [interiorSites, Finset.mem_filter] at hvNot; push Not at hvNot
    obtain ⟨ρ, hρ⟩ := hvNot hvB
    exact Finset.mem_biUnion.mpr ⟨ρ, Finset.mem_univ ρ, Finset.mem_filter.mpr ⟨hvB, if h1 : (d : ℤ) ≤ v ρ then Or.inr (hρ h1) else Or.inl (lt_of_not_ge h1)⟩⟩
  have hCardBad : ∀ ρ : Fin 4, (bad ρ).card ≤ 2 * d * ∏ σ ∈ Finset.univ.erase ρ, (L σ + 1) := fun ρ => by
    let Sbad : Finset (Fin (L ρ + 1)) := Finset.univ.filter (fun x => x.1 < d ∨ L ρ < x.1 + d)
    have hSbad : Sbad.card ≤ 2 * d := by
      have hU : Sbad ⊆ Finset.univ.filter (fun x : Fin (L ρ + 1) => x.1 < d) ∪ Finset.univ.filter (fun x : Fin (L ρ + 1) => L ρ < x.1 + d) := fun x hx =>
        (Finset.mem_filter.mp hx).2.elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have h1 : (Finset.univ.filter (fun x : Fin (L ρ + 1) => x.1 < d)).card ≤ d := by
        simpa using Finset.card_le_card_of_injOn (fun x : Fin (L ρ + 1) => x.1) (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h => Fin.ext h)
      have h2 : (Finset.univ.filter (fun x : Fin (L ρ + 1) => L ρ < x.1 + d)).card ≤ d := by
        simpa using Finset.card_le_card_of_injOn (t := Finset.range d) (fun x : Fin (L ρ + 1) => L ρ - x.1)
          (fun x hx => by dsimp only; rw [Finset.mem_coe, Finset.mem_range]; have := x.2; have := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2; omega)
          (fun x _ y _ h => Fin.ext (by dsimp only at h; have := x.2; have := y.2; omega))
      exact (Finset.card_le_card hU).trans ((Finset.card_union_le _ _).trans (by omega))
    let f : Site4D L → Fin (L ρ + 1) × (∀ σ : {σ : Fin 4 // σ ≠ ρ}, Fin (L σ.1 + 1)) := fun u => (u ρ, fun σ => u σ.1)
    have hfInj : Function.Injective f := fun _ _ h => funext fun σ => if hσ : σ = ρ then hσ ▸ congrArg Prod.fst h else congrFun (congrArg Prod.snd h) ⟨σ, hσ⟩
    let preBad : Finset (Site4D L) := Finset.univ.filter (fun u => embedSite4D u ∈ bad ρ)
    have hPreCard : (bad ρ).card = preBad.card := by
      have hEq : preBad.image embedSite4D = bad ρ := by
        ext v; simp only [preBad, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u, hu, hEq⟩ => hEq ▸ hu, fun hv => by rcases Finset.mem_image.mp (Finset.mem_filter.mp hv).1 with ⟨u, _, rfl⟩; exact ⟨u, hv, rfl⟩⟩
      rw [← hEq, Finset.card_image_of_injective _ (embedSite4D_injective L)]
    have hSubProd : preBad.image f ⊆ Sbad ×ˢ (Finset.univ : Finset (∀ σ : {σ : Fin 4 // σ ≠ ρ}, Fin (L σ.1 + 1))) := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2; dsimp only [f]; simp only [embedSite4D] at hb
      rcases hb with h | h <;> [left; right] <;> omega
    have hProdCard : (Finset.univ : Finset (∀ σ : {σ : Fin 4 // σ ≠ ρ}, Fin (L σ.1 + 1))).card = ∏ σ ∈ Finset.univ.erase ρ, (L σ + 1) := by
      rw [Finset.card_univ, Fintype.card_pi]
      exact Finset.prod_bij (fun (σ : {σ : Fin 4 // σ ≠ ρ}) _ => σ.1) (fun σ _ => Finset.mem_erase.mpr ⟨σ.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun σ hσ => ⟨⟨σ, (Finset.mem_erase.mp hσ).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => by simp)
    calc (bad ρ).card = (preBad.image f).card := by rw [hPreCard, Finset.card_image_of_injective _ hfInj]
      _ ≤ (Sbad ×ˢ _).card := Finset.card_le_card hSubProd
      _ = Sbad.card * ∏ σ ∈ Finset.univ.erase ρ, (L σ + 1) := by rw [Finset.card_product, hProdCard]
      _ ≤ 2 * d * ∏ σ ∈ Finset.univ.erase ρ, (L σ + 1) := Nat.mul_le_mul_right _ hSbad
  have hBoxPos : (0 : ℝ) < ((boxSites L).card : ℝ) := by rw [card_boxSites]; positivity
  have hCardLe : ((boundarySites L d).card : ℝ) ≤ ∑ ρ : Fin 4, (2 * (d : ℝ)) * (∏ σ ∈ Finset.univ.erase ρ, ((L σ + 1 : ℕ) : ℝ)) := by
    exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ρ _ => hCardBad ρ))
  rw [div_le_iff₀ hBoxPos, Finset.sum_mul]; refine hCardLe.trans_eq (Finset.sum_congr rfl fun ρ _ => ?_)
  rw [card_boxSites, Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ (fun σ => ((L σ + 1 : ℕ) : ℝ)) (Finset.mem_univ ρ)]
  have hPosρ : ((L ρ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hPosρ]

/-- Quantitative finite-volume free-energy density error bound on any box `[0, L]`. -/
theorem abs_log_polymerZR_div_boxSites_sub_le {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hKP : ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat S.zC S.a S.b (S.polymersIn U))
    (hOrigin : ∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ M₀)
    (L : Fin 4 → ℕ) (d : ℕ) :
    |Real.log (polymerZR S.incompat S.zR (S.boxPolymers 0 L)) / ((boxSites L).card : ℝ) - S.freeEnergyDensity| ≤
      6 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ)) + 2 * M₀ * ∑ ρ : Fin 4, (2 * (d : ℝ)) / ((L ρ + 1 : ℕ) : ℝ) := by
  have hAnc : ∀ γ ∈ S.boxPolymers 0 L, S.anchor γ ∈ boxSites L := fun γ hγ => by
    obtain ⟨p, hp, hpEq⟩ := S.exists_plaq_base_eq_anchor γ; rw [← hpEq, mem_boxSites_iff]; intro ρ
    have hB := (mem_shiftedBoxPlaqs_iff.mp (S.mem_polymersIn_iff.mp hγ hp)) ρ
    simp only [plaqLoZ4, plaqHiZ4, Pi.zero_apply, zero_add] at hB; split_ifs at hB <;> omega
  have hTele := log_polymerZR_eq_sum_localFreeEnergy S.incompat_refl S.incompat_symm S.anchor (boxSites L) (S.boxPolymers 0 L)
    (hKP (shiftedBoxPlaqs 0 L)).toKoteckyPreissCond hAnc
  have hBoxPos : (0 : ℝ) < ((boxSites L).card : ℝ) := by rw [card_boxSites]; positivity
  rw [show Real.log (polymerZR S.incompat S.zR (S.boxPolymers 0 L)) / ((boxSites L).card : ℝ) - S.freeEnergyDensity =
      (∑ v ∈ boxSites L, (localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers 0 L) v - S.freeEnergyDensity)) / ((boxSites L).card : ℝ) by
    rw [hTele, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hBoxPos.ne'],
    abs_div, abs_of_pos hBoxPos, div_le_iff₀ hBoxPos]
  have hUnion : interiorSites L d ∪ boundarySites L d = boxSites L := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hIntBound : ∑ v ∈ interiorSites L d, |localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers 0 L) v - S.freeEnergyDensity| ≤
      ((interiorSites L d).card : ℝ) * (6 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ))) :=
    (Finset.sum_le_sum fun v hv => S.abs_localFreeEnergy_sub_freeEnergyDensity_le hM₀ hKP hOrigin L d v (Finset.mem_filter.mp hv).2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; rfl)
  have hBdryBound : ∑ v ∈ boundarySites L d, |localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers 0 L) v - S.freeEnergyDensity| ≤
      ((boundarySites L d).card : ℝ) * (2 * M₀) := by
    have hF := (S.tendsto_centeredIncrement hM₀ hKP hOrigin).2.1
    refine (Finset.sum_le_sum fun v _ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    exact (abs_sub _ _).trans (by linarith [S.abs_localFreeEnergy_le hKP hOrigin 0 L v])
  have hIntCard : ((interiorSites L d).card : ℝ) ≤ ((boxSites L).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hBdryFrac := (div_le_iff₀ hBoxPos).mp (card_boundarySites_div_le L d)
  calc |∑ v ∈ boxSites L, (localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers 0 L) v - S.freeEnergyDensity)|
      ≤ ∑ v ∈ boxSites L, |localFreeEnergy S.incompat S.zR S.anchor (S.boxPolymers 0 L) v - S.freeEnergyDensity| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ v ∈ interiorSites L d, _) + (∑ v ∈ boundarySites L d, _) := by rw [← hUnion, Finset.sum_union disjoint_sdiff_self_right]
    _ ≤ ((interiorSites L d).card : ℝ) * (6 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ))) + ((boundarySites L d).card : ℝ) * (2 * M₀) := add_le_add hIntBound hBdryBound
    _ ≤ ((boxSites L).card : ℝ) * (6 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ))) +
        ((∑ ρ : Fin 4, (2 * (d : ℝ)) / ((L ρ + 1 : ℕ) : ℝ)) * ((boxSites L).card : ℝ)) * (2 * M₀) :=
        add_le_add (mul_le_mul_of_nonneg_right hIntCard (by positivity)) (mul_le_mul_of_nonneg_right hBdryFrac (by positivity))
    _ = _ := by ring

/-- **Abstract Infinite-Volume Polymer Free-Energy Density Theorem:** For ANY sequence of 4D boxes
`LSeq : ℕ → (Fin 4 → ℕ)` with all 4 side lengths tending to `∞`,
`log (polymerZR (boxPolymers 0 (LSeq k))) / (∏ ρ, LSeq k ρ) → S.freeEnergyDensity`. -/
theorem tendsto_log_polymerZR_div_volume {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hKP : ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat S.zC S.a S.b (S.polymersIn U))
    (hOrigin : ∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ M₀)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (polymerZR S.incompat S.zR (S.boxPolymers 0 (LSeq k))) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (nhds S.freeEnergyDensity) := by
  have hSites : Tendsto (fun k => Real.log (polymerZR S.incompat S.zR (S.boxPolymers 0 (LSeq k))) / ((boxSites (LSeq k)).card : ℝ))
      atTop (nhds S.freeEnergyDensity) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hExp0 : Tendsto (fun d : ℕ => 6 * M₀ * Real.exp (2 * M₀) * Real.exp (-(d : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun d : ℕ => Real.exp (-(d : ℝ))) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le) (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr
          fun d => by rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
      simpa only [mul_zero] using h1.const_mul (6 * M₀ * Real.exp (2 * M₀))
    obtain ⟨d, hd⟩ := ((tendsto_order.mp hExp0).2 (ε / 2) (half_pos hε)).exists
    have hBdry0 : Tendsto (fun k => 2 * M₀ * ∑ ρ : Fin 4, (2 * (d : ℝ)) / ((LSeq k ρ + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hTerm : ∀ ρ : Fin 4, Tendsto (fun k => (2 * (d : ℝ)) / ((LSeq k ρ + 1 : ℕ) : ℝ)) atTop (nhds 0) := fun ρ =>
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (hGrow ρ)))
      simpa only [Finset.sum_const_zero, mul_zero] using (tendsto_finsetSum _ fun ρ _ => hTerm ρ).const_mul (2 * M₀)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hBdry0).2 (ε / 2) (half_pos hε))
    exact ⟨K, fun k hk => by rw [Real.dist_eq]; exact lt_of_le_of_lt (S.abs_log_polymerZR_div_boxSites_sub_le hM₀ hKP hOrigin (LSeq k) d) ((add_lt_add hd (hK k hk)).trans_eq (add_halves ε))⟩
  have hRatio : Tendsto (fun k => ((boxSites (LSeq k)).card : ℝ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds 1) := by
    have hCoord : ∀ ρ : Fin 4, Tendsto (fun k => ((LSeq k ρ + 1 : ℕ) : ℝ) / (LSeq k ρ : ℝ)) atTop (nhds 1) := fun ρ => by
      have h1 : Tendsto (fun k => (1 : ℝ) + (1 : ℝ) / (LSeq k ρ : ℝ)) atTop (nhds 1) := by
        simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow ρ)))
      refine h1.congr' ?_
      filter_upwards [(tendsto_atTop.mp (hGrow ρ)) 1] with k hk
      have hpos : (LSeq k ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hpos]
    simpa only [Finset.prod_const_one, card_boxSites, Nat.cast_prod, Finset.prod_div_distrib] using tendsto_finsetProd _ fun ρ _ => hCoord ρ
  have hMul := hSites.mul hRatio; rw [mul_one] at hMul
  refine hMul.congr' (Filter.Eventually.of_forall fun k => by
    dsimp only; have hBoxNe : ((boxSites (LSeq k)).card : ℝ) ≠ 0 := by rw [card_boxSites]; positivity
    field_simp [hBoxNe])

end PlaqPolymerSystem4D

/-- The 6 elementary plaquettes anchored at the origin `0 ∈ ℤ⁴`. -/
def originPlaqsZ4 : Finset PlaqZ4 := Finset.univ.image fun d : DirPair4 => (d, (0 : SiteZ4))
lemma card_originPlaqsZ4 : originPlaqsZ4.card = 6 := by
  rw [originPlaqsZ4, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_univ]; decide
lemma exp_three_le_64' : Real.exp 3 ≤ 64 := by
  have h1 := exp_one_le_four; rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]

/-- Common leading-order 3-cube asymptotic constant `336 * (2^20 * e^3)^6`. -/
noncomputable def cubeAsympConst : ℝ := 336 * ((2 : ℝ) ^ 20 * Real.exp 3) ^ 6
lemma cubeAsympConst_nonneg : 0 ≤ cubeAsympConst := by unfold cubeAsympConst; positivity

namespace PlaqPolymerSystem4D
variable (S : PlaqPolymerSystem4D)

/-- **Unified 3-Cube Klarner–Peierls Decay Engine:** For ANY `PlaqPolymerSystem4D` whose
nonvanishing polymers have `|γ| ≥ 6` and `|zR γ| ≤ t ^ |γ|` with `0 ≤ t`, `2^28 * t < 1`, both
uniform `KoteckyPreissDecayCond` and the origin-anchor sum bound `≤ cubeAsympConst * t^6` hold
simultaneously on every finite `U ⊆ PlaqZ4`. -/
theorem kpDecay_and_origin_sum_of_cube_bound {t : ℝ} (ht0 : 0 ≤ t) (htSmall : (2 : ℝ) ^ 28 * t < 1)
    (hGeSix : ∀ γ : S.P, S.zR γ ≠ 0 → 6 ≤ (S.plaqs γ).card)
    (hAct : ∀ γ : S.P, |S.zR γ| ≤ t ^ (S.plaqs γ).card) :
    (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat S.zC S.a S.b (S.polymersIn U)) ∧
    (∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ cubeAsympConst * t ^ 6) := by
  classical
  set q : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * t
  have hq0 : 0 ≤ q := by positivity
  have hqQuarter : q < 1 / 4 := by
    have h1 : q ≤ (2 : ℝ) ^ 20 * 64 * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exp_three_le_64' (by positivity)) ht0
    linarith
  have hPlaq : ∀ (U : Finset PlaqZ4) (p₀ : PlaqZ4),
      ∑ γ ∈ (S.polymersIn U).filter (fun γ => ∃ r ∈ S.plaqs γ, sharesLinkZ4 p₀ r),
        |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ 56 * q ^ 6 := fun U p₀ => by
    set T := (S.polymersIn U).filter (fun γ => ∃ r ∈ S.plaqs γ, sharesLinkZ4 p₀ r)
    set T6 := T.filter (fun γ => 6 ≤ (S.plaqs γ).card)
    have hDrop : ∑ γ ∈ T, |S.zR γ| * Real.exp (S.a γ + S.b γ) = ∑ γ ∈ T6, |S.zR γ| * Real.exp (S.a γ + S.b γ) := by
      rw [← Finset.sum_filter_add_sum_filter_not T (fun γ => 6 ≤ (S.plaqs γ).card)]
      have h0 : ∑ γ ∈ T.filter (fun γ => ¬ 6 ≤ (S.plaqs γ).card), |S.zR γ| * Real.exp (S.a γ + S.b γ) = 0 :=
        Finset.sum_eq_zero fun γ hγ => by
          have hz : S.zR γ = 0 := by_contra fun hne => (Finset.mem_filter.mp hγ).2 (hGeSix γ hne)
          simp [hz]
      rw [h0, add_zero]
    have hCard : ∀ m : ℕ, (T.filter (fun γ => (S.plaqs γ).card = m)).card ≤ 42 * (2 ^ 20) ^ m := fun m => by
      let R := insert p₀ (plaqNeighborsZ4 p₀)
      have hRcard : R.card ≤ 21 := (Finset.card_insert_le p₀ _).trans (by have := card_plaqNeighborsZ4_le_twenty p₀; omega)
      have hMaps : ∀ γ ∈ T.filter (fun γ => (S.plaqs γ).card = m), S.plaqs γ ∈ R.biUnion (fun p => frontierClustersZ4 U {p} m) := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hT, hC⟩; rcases Finset.mem_filter.mp hT with ⟨hIn, r, hrγ, hSh⟩
        exact Finset.mem_biUnion.mpr ⟨r, if hrp : r = p₀ then hrp ▸ Finset.mem_insert_self _ _ else Finset.mem_insert_of_mem (mem_plaqNeighborsZ4_iff.mpr ⟨hrp, hSh⟩),
          mem_frontierClustersZ4_iff.mpr ⟨S.mem_polymersIn_iff.mp hIn, hC, fun x hx => ⟨r, hrγ, Finset.mem_singleton_self r, S.connected γ r hrγ x hx⟩⟩⟩
      calc (T.filter (fun γ => (S.plaqs γ).card = m)).card ≤ (R.biUnion (fun p => frontierClustersZ4 U {p} m)).card :=
            Finset.card_le_card_of_injOn S.plaqs hMaps (fun _ _ _ _ h => S.plaqs_inj h)
        _ ≤ ∑ p ∈ R, (frontierClustersZ4 U {p} m).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ R, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun p _ => by simpa using card_frontierClustersZ4_le U m {p}
        _ ≤ 21 * (2 * (2 ^ 20) ^ m) := by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hRcard
        _ = 42 * (2 ^ 20) ^ m := by ring
    have hTerm : ∀ γ : S.P, |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ (Real.exp 3 * t) ^ (S.plaqs γ).card := fun γ => by
      unfold a b; rw [show ((S.plaqs γ).card : ℝ) + 2 * ((S.plaqs γ).card : ℝ) = ((S.plaqs γ).card : ℝ) * 3 by ring,
        Real.exp_nat_mul, mul_comm (Real.exp 3), mul_pow]
      exact mul_le_mul_of_nonneg_right (hAct γ) (pow_nonneg (Real.exp_nonneg 3) _)
    rw [hDrop]
    calc _ ≤ ∑ γ ∈ T6, (Real.exp 3 * t) ^ (S.plaqs γ).card := Finset.sum_le_sum fun γ _ => hTerm γ
      _ = ∑ m ∈ Finset.Icc 6 U.card, ((T6.filter (fun γ => (S.plaqs γ).card = m)).card : ℝ) * (Real.exp 3 * t) ^ m := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : S.P => (S.plaqs γ).card) (t := Finset.Icc 6 U.card)]
            · exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2], Finset.sum_const, nsmul_eq_mul]
            · intro γ hγ; exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hγ).2, Finset.card_le_card (S.mem_polymersIn_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)⟩
      _ ≤ ∑ m ∈ Finset.Icc 6 U.card, 42 * q ^ m := Finset.sum_le_sum fun m _ => by
            have hC : ((T6.filter (fun γ => (S.plaqs γ).card = m)).card : ℝ) ≤ 42 * ((2 : ℝ) ^ 20) ^ m := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hCard m)
            exact (mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)).trans_eq (by rw [mul_assoc, ← mul_pow]; simp only [q, mul_assoc])
      _ = 42 * ∑ m ∈ Finset.Icc 6 U.card, q ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 42 * (q ^ 6 / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq0 (by linarith) 6 U.card) (by norm_num)
      _ ≤ 56 * q ^ 6 := by rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 - q)]; nlinarith [pow_nonneg hq0 6]
  have h56 : 56 * q ^ 6 ≤ 1 := by have : q ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ hq0 hqQuarter.le 6; linarith
  refine ⟨fun U => ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => by unfold b; positivity, fun γ _ => ?_⟩, fun U => ?_⟩
  · have hSub : closedNbhd S.incompat (S.polymersIn U) γ ⊆ (S.plaqs γ).biUnion (fun p₀ => (S.polymersIn U).filter (fun γ' => ∃ r ∈ S.plaqs γ', sharesLinkZ4 p₀ r)) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hIn, p₀, hp₀, r, hr, hSh⟩; exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_filter.mpr ⟨hIn, r, hr, hSh⟩⟩
    calc _ ≤ ∑ γ' ∈ (S.plaqs γ).biUnion _, ‖S.zC γ'‖ * Real.exp (S.a γ' + S.b γ') := Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ p₀ ∈ S.plaqs γ, ∑ γ' ∈ (S.polymersIn U).filter (fun γ' => ∃ r ∈ S.plaqs γ', sharesLinkZ4 p₀ r), |S.zR γ'| * Real.exp (S.a γ' + S.b γ') := by
            simp_rw [zC, Complex.norm_real, Real.norm_eq_abs]; exact sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ _p₀ ∈ S.plaqs γ, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => (hPlaq U p₀).trans h56
      _ = S.a γ := by simp [a]
  · have hSub : lexEq S.anchor (S.polymersIn U) 0 ⊆ originPlaqsZ4.biUnion (fun p₀ => (S.polymersIn U).filter (fun γ => ∃ r ∈ S.plaqs γ, sharesLinkZ4 p₀ r)) := fun γ hγ => by
      rcases Finset.mem_filter.mp hγ with ⟨hIn, hAnc⟩; obtain ⟨p, hp, hp0⟩ := S.exists_plaq_base_eq_anchor γ; rw [hAnc] at hp0
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp0.symm⟩, Finset.mem_filter.mpr ⟨hIn, p, hp, sharesLinkZ4_refl p⟩⟩
    calc _ ≤ ∑ γ ∈ originPlaqsZ4.biUnion _, |S.zR γ| * Real.exp (S.a γ + S.b γ) := Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ p₀ ∈ originPlaqsZ4, ∑ γ ∈ (S.polymersIn U).filter (fun γ => ∃ r ∈ S.plaqs γ, sharesLinkZ4 p₀ r), |S.zR γ| * Real.exp (S.a γ + S.b γ) :=
            sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ _p₀ ∈ originPlaqsZ4, (56 * q ^ 6) := Finset.sum_le_sum fun p₀ _ => hPlaq U p₀
      _ = cubeAsympConst * t ^ 6 := by rw [Finset.sum_const, card_originPlaqsZ4, nsmul_eq_mul]; unfold cubeAsympConst; simp only [q, mul_pow]; ring

/-- Unified per-site and per-plaquette free-energy density limit from `Z(L) = Z₁^|Plaq4D L| * Z_poly(L)`. -/
theorem tendsto_factorized_freeEnergy {Z₁ : ℝ} (hZ₁ : 0 < Z₁) {Z : (Fin 4 → ℕ) → ℝ}
    (hFact : ∀ L, Z L = Z₁ ^ Fintype.card (Z2D4.Plaq4D L) * polymerZR S.incompat S.zR (S.boxPolymers 0 L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hKP : ∀ U : Finset PlaqZ4, KoteckyPreissDecayCond S.incompat S.zC S.a S.b (S.polymersIn U))
    (hOrigin : ∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq S.anchor (S.polymersIn U) 0, |S.zR γ| * Real.exp (S.a γ + S.b γ) ≤ M₀)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (Z (LSeq k)) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds (6 * Real.log Z₁ + S.freeEnergyDensity)) ∧
    Tendsto (fun k => Real.log (Z (LSeq k)) / (Fintype.card (Z2D4.Plaq4D (LSeq k)) : ℝ)) atTop (nhds ((6 * Real.log Z₁ + S.freeEnergyDensity) / 6)) := by
  have hPoly := S.tendsto_log_polymerZR_div_volume hM₀ hKP hOrigin LSeq hGrow
  have hPlaqRatio := tendsto_card_plaq4D_div_volume LSeq hGrow
  have hSite : Tendsto (fun k => Real.log (Z (LSeq k)) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds (6 * Real.log Z₁ + S.freeEnergyDensity)) := by
    refine ((hPlaqRatio.mul_const (Real.log Z₁)).add hPoly).congr fun k => ?_
    have hPpos : 0 < polymerZR S.incompat S.zR (S.boxPolymers 0 (LSeq k)) :=
      (polymerZR_pos_and_erase_bounds S.incompat_refl S.incompat_symm (hKP (shiftedBoxPlaqs 0 (LSeq k))).toKoteckyPreissCond _ Finset.Subset.rfl).1
    rw [hFact, Real.log_mul (pow_pos hZ₁ _).ne' hPpos.ne', Real.log_pow, add_div, mul_div_right_comm]
  refine ⟨hSite, (hSite.div hPlaqRatio (by norm_num : (6 : ℝ) ≠ 0)).congr' ?_⟩
  have hVolPos : ∀ᶠ k in atTop, (∏ ρ : Fin 4, (LSeq k ρ : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_all.mpr fun ρ => (tendsto_atTop.mp (hGrow ρ)) 1] with k hk
    exact Finset.prod_ne_zero_iff.mpr fun ρ _ => Nat.cast_ne_zero.mpr (by have := hk ρ; omega)
  filter_upwards [hVolPos] with k hk; change (Real.log (Z (LSeq k)) / _) / (_ / _) = _; exact div_div_div_cancel_right₀ hk _ _

end PlaqPolymerSystem4D
end EverythingIsALie.LatticeGauge.LatticeFreeEnergy
