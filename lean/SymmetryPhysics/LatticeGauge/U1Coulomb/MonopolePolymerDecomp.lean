/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopoleLocalPoincare
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopoleGaussianSplit
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopoleLogHessian

/-!
# Connected-Component Monopole Decomposition & Polymer Factorization on `Λ_N`

Decomposes every closed integer 3-cochain `ρ ∈ ker(d₃)` on the free-boundary 4D box
`Λ_N = [0, N - 1]^4` (`N ≥ 2`, `H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0`) into pairwise `incompat3`-compatible
connected monopole polymers `γ : Polymer3 N` and proves:

1. `k3DecompEquiv`: exact bijection between `K3 N := {ρ : BCochain ℤ (isoL N) 3 // bd ℤ (isoL N) 3 ρ = 0}`
   and `Σ Γ : {Γ : Finset (Polymer3 N) // IsCompatible incompat3 Γ}, (γ : Γ.1) → Supp3 γ.1`.
2. `monopoleGasF_eq_polymerZR`: exact identity
   `monopoleGasF (isoL N) α ψ = polymerZR incompat3 (polyAct α ψ) Finset.univ`
   using `ρ ↦ -ρ` symmetry on each single polymer fiber `Supp3 γ` to eliminate `i sin` terms.
3. `localSpanningSurface_neg`: exact oddness `localSpanningSurface hN γ (-ρ) = -(localSpanningSurface hN γ ρ)`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

/-! ### 1. Polymer Fiber `Supp3 γ` & Exact Connected-Component Bijection `k3DecompEquiv` -/

section ConnectedDecomp

/-- Closed integer 3-cochains on `Λ_N`. -/
abbrev K3 (N : ℕ) := { ρ : BCochain ℤ (isoL N) 3 // bd ℤ (isoL N) 3 ρ = 0 }

/-- Fiber of closed integer 3-cochains whose exact support equals `γ.1`. -/
abbrev Supp3 {N : ℕ} (γ : Polymer3 N) :=
  { ρ : BCochain ℤ (isoL N) 3 // bd ℤ (isoL N) 3 ρ = 0 ∧ ∀ c : BoxCell (isoL N) 3, ρ c ≠ 0 ↔ c ∈ γ.1 }

/-- Sign-flip involution `ρ ↦ -ρ` on a polymer fiber `Supp3 γ`. -/
def negSupp3 {N : ℕ} (γ : Polymer3 N) : Supp3 γ ≃ Supp3 γ where
  toFun ρ := ⟨-ρ.1, by rw [map_neg, ρ.2.1, neg_zero], fun c => by simp [ρ.2.2 c]⟩
  invFun ρ := ⟨-ρ.1, by rw [map_neg, ρ.2.1, neg_zero], fun c => by simp [ρ.2.2 c]⟩
  left_inv ρ := Subtype.ext (neg_neg _)
  right_inv ρ := Subtype.ext (neg_neg _)

private lemma adjRel_symm {N : ℕ} {S : Finset (BoxCell (isoL N) 3)} {a b : BoxCell (isoL N) 3}
    (h : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ box3Adj x y) a b) :
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ box3Adj x y) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, box3Adj_symm hstep.2.2⟩ ih

/-- Connected component of `c ∈ S` inside `S` under `box3Adj`. -/
def comp3Of {N : ℕ} (S : Finset (BoxCell (isoL N) 3)) (c : BoxCell (isoL N) 3) :
    Finset (BoxCell (isoL N) 3) :=
  by classical exact S.filter fun d => Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ box3Adj x y) c d

lemma mem_comp3Of_self {N : ℕ} {S : Finset (BoxCell (isoL N) 3)} {c : BoxCell (isoL N) 3} (hc : c ∈ S) :
    c ∈ comp3Of S c := by
  classical exact Finset.mem_filter.mpr ⟨hc, .refl⟩

lemma isConnected3_comp3Of {N : ℕ} {S : Finset (BoxCell (isoL N) 3)} {c : BoxCell (isoL N) 3}
    (hc : c ∈ S) : IsConnected3 (comp3Of S c) := by
  classical
  refine ⟨⟨c, mem_comp3Of_self hc⟩, fun u hu v hv => ?_⟩
  have hu' := (Finset.mem_filter.mp hu).2
  have hv' := (Finset.mem_filter.mp hv).2
  have hLift : ∀ {a b}, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ box3Adj x y) a b →
      a ∈ comp3Of S c → Relation.ReflTransGen (fun x y => x ∈ comp3Of S c ∧ y ∈ comp3Of S c ∧ box3Adj x y) a b := fun {a b} hp ha => by
    induction hp with
    | refl => exact .refl
    | tail h1 hstep ih =>
      have ha1 := Finset.mem_filter.mp ha
      have hMid : _ ∈ comp3Of S c := Finset.mem_filter.mpr ⟨hstep.1, Relation.ReflTransGen.trans ha1.2 h1⟩
      have hEnd : _ ∈ comp3Of S c := Finset.mem_filter.mpr ⟨hstep.2.1,
        Relation.ReflTransGen.tail (Relation.ReflTransGen.trans ha1.2 h1) hstep⟩
      exact Relation.ReflTransGen.tail ih ⟨hMid, hEnd, hstep.2.2⟩
  exact hLift (Relation.ReflTransGen.trans (adjRel_symm hu') hv') hu

lemma comp3Of_eq_of_mem {N : ℕ} {S : Finset (BoxCell (isoL N) 3)} {c d : BoxCell (isoL N) 3}
    (hd : d ∈ comp3Of S c) : comp3Of S d = comp3Of S c := by
  classical
  have hd' := (Finset.mem_filter.mp hd).2
  ext x; simp only [comp3Of, Finset.mem_filter]
  exact ⟨fun ⟨hx, hdx⟩ => ⟨hx, Relation.ReflTransGen.trans hd' hdx⟩,
         fun ⟨hx, hcx⟩ => ⟨hx, Relation.ReflTransGen.trans (adjRel_symm hd') hcx⟩⟩

/-- Support finset of a 3-cochain `ρ`. -/
def supp3Of {N : ℕ} (ρ : BCochain ℤ (isoL N) 3) : Finset (BoxCell (isoL N) 3) :=
  Finset.univ.filter fun c => ρ c ≠ 0

/-- Connected-component polymer decomposition of a closed 3-cochain `ρ : K3 N`. -/
def polyDecomp {N : ℕ} (ρ : K3 N) : { Γ : Finset (Polymer3 N) // IsCompatible incompat3 Γ } := by
  classical
  let S := supp3Of ρ.1
  let Γ : Finset (Polymer3 N) := S.attach.image fun c => ⟨comp3Of S c.1, isConnected3_comp3Of c.2⟩
  refine ⟨Γ, fun γ₁ h₁ γ₂ h₂ hne hInc => ?_⟩
  obtain ⟨⟨r₁, hr₁⟩, _, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨⟨r₂, hr₂⟩, _, rfl⟩ := Finset.mem_image.mp h₂
  obtain ⟨c₁, hc₁, c₂, hc₂, hadj⟩ := hInc
  have h1 := Finset.mem_filter.mp hc₁
  have h2 := Finset.mem_filter.mp hc₂
  have hPath : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ box3Adj x y) r₁ r₂ :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h1.2 ⟨h1.1, h2.1, hadj⟩) (adjRel_symm h2.2)
  have hEq : comp3Of S r₁ = comp3Of S r₂ := (comp3Of_eq_of_mem (Finset.mem_filter.mpr ⟨hr₂, hPath⟩)).symm
  exact hne (Subtype.ext hEq)

/-- Restriction of `ρ : K3 N` to one of its connected components `γ ∈ (polyDecomp ρ).1`. -/
def restrictComp {N : ℕ} (ρ : K3 N) {γ : Polymer3 N} (hγ : γ ∈ (polyDecomp ρ).1) : Supp3 γ := by
  classical
  refine ⟨fun c => if c ∈ γ.1 then ρ.1 c else 0, ?_, ?_⟩
  · ext q
    simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Int.cast_id]
    obtain ⟨⟨r, hr⟩, _, hγEq⟩ := Finset.mem_image.mp hγ
    by_cases hHit : ∃ c ∈ box4Faces q, c ∈ γ.1
    · obtain ⟨c₀, hc₀F, hc₀γ⟩ := hHit
      have hSame : ∀ c ∈ box4Faces q, (if c ∈ γ.1 then ρ.1 c else 0) = ρ.1 c := fun c hcF => by
        by_cases hcγ : c ∈ γ.1
        · rw [if_pos hcγ]
        · rw [if_neg hcγ]; symm; by_contra hne
          have hcS : c ∈ supp3Of ρ.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩
          have hadj : box3Adj c₀ c := ⟨q, Finset.mem_inter.mpr ⟨mem_cell3Inc4_iff.mpr hc₀F, mem_cell3Inc4_iff.mpr hcF⟩⟩
          rw [← hγEq] at hc₀γ
          have hPath := Relation.ReflTransGen.tail (Finset.mem_filter.mp hc₀γ).2 ⟨(Finset.mem_filter.mp hc₀γ).1, hcS, hadj⟩
          exact hcγ (hγEq ▸ Finset.mem_filter.mpr ⟨hcS, hPath⟩)
      have hEqBd : (∑ μ : Fin 4, if h : μ ∈ q.1.1.1 then
            orientSign μ q.1.1.1 * ((if boxFacePlus q μ h ∈ γ.1 then ρ.1 (boxFacePlus q μ h) else 0) -
              (if boxFaceMinus q μ h ∈ γ.1 then ρ.1 (boxFaceMinus q μ h) else 0)) else 0) =
          bd ℤ (isoL N) 3 ρ.1 q := by
        simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_id]
        refine Finset.sum_congr rfl fun μ _ => ?_
        by_cases hμ : μ ∈ q.1.1.1
        · rw [dif_pos hμ, dif_pos hμ]
          have hP : boxFacePlus q μ hμ ∈ box4Faces q := Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ μ, Finset.mem_insert_self _ _⟩
          have hM : boxFaceMinus q μ hμ ∈ box4Faces q :=
            Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ μ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          rw [hSame _ hP, hSame _ hM]
        · rw [dif_neg hμ, dif_neg hμ]
      rw [hEqBd, ρ.2, Pi.zero_apply]
    · push Not at hHit
      refine Finset.sum_eq_zero fun μ _ => ?_
      by_cases hμ : μ ∈ q.1.1.1
      · rw [dif_pos hμ]
        have hP : boxFacePlus q μ hμ ∈ box4Faces q := Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ μ, Finset.mem_insert_self _ _⟩
        have hM : boxFaceMinus q μ hμ ∈ box4Faces q :=
          Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ μ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        rw [if_neg (hHit _ hP), if_neg (hHit _ hM), sub_self, mul_zero]
      · rw [dif_neg hμ]
  · intro c
    obtain ⟨⟨r, hr⟩, _, hγEq⟩ := Finset.mem_image.mp hγ
    by_cases hc : c ∈ γ.1
    · dsimp only; rw [if_pos hc]; refine ⟨fun _ => hc, fun _ => ?_⟩
      rw [← hγEq] at hc
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
    · simp [hc]

private lemma sigma_ext_supp3 {N : ℕ}
    {Γ₁ Γ₂ : { Γ : Finset (Polymer3 N) // IsCompatible incompat3 Γ }}
    {f₁ : (γ : Γ₁.1) → Supp3 γ.1} {f₂ : (γ : Γ₂.1) → Supp3 γ.1}
    (hΓ : Γ₁ = Γ₂)
    (hf : ∀ (γ : Polymer3 N) (h₁ : γ ∈ Γ₁.1) (h₂ : γ ∈ Γ₂.1), (f₁ ⟨γ, h₁⟩).1 = (f₂ ⟨γ, h₂⟩).1) :
    (⟨Γ₁, f₁⟩ : Σ Γ : { Γ : Finset (Polymer3 N) // IsCompatible incompat3 Γ }, (γ : Γ.1) → Supp3 γ.1) =
      ⟨Γ₂, f₂⟩ := by
  subst hΓ; congr 1; funext ⟨γ, hγ⟩; exact Subtype.ext (hf γ hγ hγ)

/-- Exact bijection between closed 3-cochains `K3 N` and compatible families of connected
monopole polymers `(Γ, (ρ_γ)_{γ ∈ Γ})`. -/
def k3DecompEquiv {N : ℕ} (hN : 2 ≤ N) :
    K3 N ≃ Σ Γ : { Γ : Finset (Polymer3 N) // IsCompatible incompat3 Γ }, ((γ : Γ.1) → Supp3 γ.1) := by
  refine
    { toFun := fun ρ => ⟨polyDecomp ρ, fun γ => restrictComp ρ γ.2⟩
      invFun := fun ⟨Γ, f⟩ => ⟨fun c => ∑ γ ∈ Γ.1.attach, (f γ).1 c, by
        have hSum : (fun c => ∑ γ ∈ Γ.1.attach, (f γ).1 c) = ∑ γ ∈ Γ.1.attach, (f γ).1 := by
          ext c; simp
        rw [hSum, map_sum]; exact Finset.sum_eq_zero fun γ _ => (f γ).2.1⟩
      left_inv := fun ρ => Subtype.ext (funext fun c => ?_)
      right_inv := fun ⟨Γ, f⟩ => ?_ }
  · dsimp only
    by_cases h0 : ρ.1 c = 0
    · rw [h0]; refine Finset.sum_eq_zero fun γ _ => ?_
      dsimp only [restrictComp]; split_ifs <;> simp [h0]
    · have hcS : c ∈ supp3Of ρ.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ c, h0⟩
      let γ₀ : Polymer3 N := ⟨comp3Of (supp3Of ρ.1) c, isConnected3_comp3Of hcS⟩
      have hγ₀ : γ₀ ∈ (polyDecomp ρ).1 :=
        Finset.mem_image.mpr ⟨⟨c, hcS⟩, Finset.mem_attach _ _, rfl⟩
      rw [Finset.sum_eq_single ⟨γ₀, hγ₀⟩]
      · dsimp only [restrictComp]; rw [if_pos (mem_comp3Of_self hcS)]
      · intro γ _ hne
        dsimp only [restrictComp]; split_ifs with hcγ
        · exfalso; apply hne; apply Subtype.ext
          have hInc : incompat3 γ.1 γ₀ := ⟨c, hcγ, c, mem_comp3Of_self hcS, box3Adj_refl hN c⟩
          by_contra hne'; exact (polyDecomp ρ).2 γ.1 γ.2 γ₀ hγ₀ hne' hInc
        · rfl
      · intro h; exact absurd (Finset.mem_attach _ _) h
  · -- Prove `right_inv` by showing `supp3Of (∑ γ, f γ) = ⋃_{γ ∈ Γ} γ.1` and `comp3Of` recovers each `γ`.
    let ρ : K3 N := ⟨fun c => ∑ γ ∈ Γ.1.attach, (f γ).1 c, by
      have hSum : (fun c => ∑ γ ∈ Γ.1.attach, (f γ).1 c) = ∑ γ ∈ Γ.1.attach, (f γ).1 := by ext c; simp
      rw [hSum, map_sum]; exact Finset.sum_eq_zero fun γ _ => (f γ).2.1⟩
    have hDisj : ∀ {γ₁ γ₂ : Polymer3 N}, γ₁ ∈ Γ.1 → γ₂ ∈ Γ.1 → γ₁ ≠ γ₂ → ∀ c₁ ∈ γ₁.1, ∀ c₂ ∈ γ₂.1, ¬ box3Adj c₁ c₂ :=
      fun h1 h2 hne c₁ hc₁ c₂ hc₂ hadj => Γ.2 _ h1 _ h2 hne ⟨c₁, hc₁, c₂, hc₂, hadj⟩
    have hEval : ∀ (γ : Γ.1) (c : BoxCell (isoL N) 3), c ∈ γ.1.1 → ρ.1 c = (f γ).1 c := fun γ c hc => by
      change (∑ γ' ∈ Γ.1.attach, (f γ').1 c) = (f γ).1 c
      rw [Finset.sum_eq_single γ (fun γ' _ hne => by
        by_contra hne0
        have hc' := ((f γ').2.2 c).mp hne0
        exact hDisj γ.2 γ'.2 (fun h => hne (Subtype.ext h.symm)) c hc c hc' (box3Adj_refl hN c))
        (fun h => absurd (Finset.mem_attach _ _) h)]
    have hSupp : ∀ c, c ∈ supp3Of ρ.1 ↔ ∃ γ ∈ Γ.1, c ∈ γ.1 := fun c => by
      simp only [supp3Of, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hne; obtain ⟨γ, _, hneγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact ⟨γ.1, γ.2, ((f γ).2.2 c).mp hneγ⟩
      · rintro ⟨γ, hγ, hc⟩; rw [hEval ⟨γ, hγ⟩ c hc]; exact ((f ⟨γ, hγ⟩).2.2 c).mpr hc
    have hComp : ∀ (γ : Polymer3 N) (hγ : γ ∈ Γ.1) (c : BoxCell (isoL N) 3), c ∈ γ.1 →
        comp3Of (supp3Of ρ.1) c = γ.1 := fun γ hγ c hc => by
      ext d; simp only [comp3Of, Finset.mem_filter]
      constructor
      · rintro ⟨_, hPath⟩
        have hStay : ∀ {a b}, Relation.ReflTransGen (fun x y => x ∈ supp3Of ρ.1 ∧ y ∈ supp3Of ρ.1 ∧ box3Adj x y) a b →
            a ∈ γ.1 → b ∈ γ.1 := fun {a b} hp ha => by
          induction hp with
          | refl => exact ha
          | tail _ hstep ih =>
            obtain ⟨γ', hγ', hb'⟩ := (hSupp _).mp hstep.2.1
            by_cases hEq : γ' = γ
            · exact hEq ▸ hb'
            · exact absurd hstep.2.2 (hDisj hγ hγ' (Ne.symm hEq) _ ih _ hb')
        exact hStay hPath hc
      · intro hd
        refine ⟨(hSupp d).mpr ⟨γ, hγ, hd⟩, ?_⟩
        have hLift : ∀ {a b}, Relation.ReflTransGen (fun x y => x ∈ γ.1 ∧ y ∈ γ.1 ∧ box3Adj x y) a b →
            Relation.ReflTransGen (fun x y => x ∈ supp3Of ρ.1 ∧ y ∈ supp3Of ρ.1 ∧ box3Adj x y) a b := fun hp => by
          induction hp with
          | refl => exact .refl
          | tail _ hstep ih =>
            exact .tail ih ⟨(hSupp _).mpr ⟨γ, hγ, hstep.1⟩, (hSupp _).mpr ⟨γ, hγ, hstep.2.1⟩, hstep.2.2⟩
        exact hLift (γ.2.2 c hc d hd)
    have hΓeq : polyDecomp ρ = Γ := Subtype.ext (by
      ext γ; simp only [polyDecomp, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨c, hcS⟩, rfl⟩
        obtain ⟨γ', hγ', hc'⟩ := (hSupp c).mp hcS
        have hEq : (⟨comp3Of (supp3Of ρ.1) c, isConnected3_comp3Of hcS⟩ : Polymer3 N) = γ' :=
          Subtype.ext (hComp γ' hγ' c hc')
        exact hEq ▸ hγ'
      · intro hγ; obtain ⟨c, hc⟩ := γ.2.1
        exact ⟨⟨c, (hSupp c).mpr ⟨γ, hγ, hc⟩⟩, Subtype.ext (hComp γ hγ c hc)⟩)
    refine sigma_ext_supp3 hΓeq fun γ h₁ h₂ => funext fun c => ?_
    change (if c ∈ γ.1 then ρ.1 c else 0) = (f ⟨γ, h₂⟩).1 c
    by_cases hc : c ∈ γ.1
    · rw [if_pos hc, hEval ⟨γ, h₂⟩ c hc]
    · rw [if_neg hc]; symm; by_contra hne; exact hc (((f ⟨γ, h₂⟩).2.2 c).mp hne)

end ConnectedDecomp

/-! ### 2. Polymer Activity, Complex Factorization & Oddness of `localSpanningSurface` -/

section PolymerFactorization

/-- Single-polymer activity `polyAct α ψ γ = ∑'_{ρ ∈ Supp3 γ} e^{-α ‖ρ‖₂²} cos(2π ⟨ρ, ψ⟩)`. -/
def polyAct {N : ℕ} (α : ℝ) (ψ : W3 (isoL N)) (γ : Polymer3 N) : ℝ :=
  ∑' ρ : Supp3 γ, Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) *
    Real.cos (2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp)

lemma summable_supp3_weight {N : ℕ} {α : ℝ} (hα : 0 < α) (γ : Polymer3 N) :
    Summable (fun ρ : Supp3 γ => Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)))) := by
  have h1 := summable_monopoleGasF_weight (isoL N) hα
  let emb : Supp3 γ → K3 N := fun ρ => ⟨ρ.1, ρ.2.1⟩
  have hInj : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (fun x : K3 N => x.1) h)
  refine (h1.comp_injective hInj).congr fun ρ => ?_
  dsimp only [Function.comp_apply, emb]; rw [inner_w3_eq_bDot]; rfl

/-- Complex identity: by `ρ ↦ -ρ` symmetry on `Supp3 γ`, the real polymer activity equals the
complex phase sum `∑'_{ρ ∈ Supp3 γ} e^{-α ‖ρ‖₂²} e^{2π i ⟨ρ, ψ⟩}`. -/
lemma polyAct_eq_complex {N : ℕ} {α : ℝ} (hα : 0 < α) (ψ : W3 (isoL N)) (γ : Polymer3 N) :
    (polyAct α ψ γ : ℂ) =
      ∑' ρ : Supp3 γ, (Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ)) := by
  have hSumP : Summable (fun ρ : Supp3 γ =>
      (Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ))) := by
    refine Summable.of_norm ((summable_supp3_weight hα γ).congr fun ρ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show 2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ) =
        ((2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hSumM : Summable (fun ρ : Supp3 γ =>
      (Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ))) := by
    refine Summable.of_norm ((summable_supp3_weight hα γ).congr fun ρ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ) =
        ((-2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hSym : (∑' ρ : Supp3 γ, (Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ))) =
      ∑' ρ : Supp3 γ, (Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ)) := by
    rw [← (negSupp3 γ).tsum_eq]; refine tsum_congr fun ρ => ?_
    have hNeg1 : bDot ℝ (fun c => (((negSupp3 γ ρ).1 c : ℤ) : ℝ)) (fun c => (((negSupp3 γ ρ).1 c : ℤ) : ℝ)) =
        bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := by
      unfold bDot; refine Finset.sum_congr rfl fun c _ => by simp [negSupp3]
    have hNeg2 : bDot ℝ (fun c => (((negSupp3 γ ρ).1 c : ℤ) : ℝ)) ψ.1.ofLp =
        -bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp := by
      unfold bDot; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ => by simp [negSupp3]
    rw [hNeg1, hNeg2]; push_cast; ring_nf
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  conv_rhs => rw [two_mul]; arg 2; rw [hSym]
  rw [← hSumP.tsum_add hSumM, polyAct, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun ρ => ?_
  have hCos : Complex.exp (2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ)) +
      Complex.exp (-2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ)) =
      2 * (Real.cos (2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ) * Complex.I =
        2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ) := by push_cast; ring
    have h2 : -(2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ) * Complex.I =
        -2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ) := by push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, h1, h2]; ring
  rw [Complex.ofReal_mul]
  linear_combination -(Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) : ℂ) * hCos

private def insertPiEquiv {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {a : ι} {s : Finset ι} (ha : a ∉ s) :
    α a × ((i : ↥s) → α i.1) ≃ ((i : ↥(insert a s)) → α i.1) where
  toFun p i := if h : i.1 = a then h.symm ▸ p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  invFun h := (h ⟨a, Finset.mem_insert_self a s⟩, fun i => h ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  left_inv p := Prod.ext (dif_pos rfl) (funext fun ⟨i, hi⟩ => by
    have hne : i ≠ a := fun h => ha (h ▸ hi); exact dif_neg hne)
  right_inv h := funext fun ⟨i, hi⟩ => by
    by_cases hEq : i = a
    · subst hEq; exact dif_pos rfl
    · exact dif_neg hEq

private lemma prod_tsum_dep_complex {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (s : Finset ι) (f : (i : ι) → α i → ℂ)
    (hf : ∀ i ∈ s, Summable (fun x => ‖f i x‖)) :
    Summable (fun g : (i : s) → α i.1 => ‖∏ i : s, f i.1 (g i)‖) ∧
    (∏ i ∈ s, ∑' x : α i, f i x) = ∑' g : (i : s) → α i.1, ∏ i : s, f i.1 (g i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
    let e0 : Unit ≃ ((i : (∅ : Finset ι)) → α i.1) :=
      { toFun := fun _ i => absurd i.2 (Finset.notMem_empty _)
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun g => funext fun i => absurd i.2 (Finset.notMem_empty _) }
    rw [← e0.tsum_eq, tsum_fintype]; simp
  | @insert a s ha ih =>
    have hfa : Summable (fun x => ‖f a x‖) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hSnorm, hEqS⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    let embS : ↥s ↪ ↥(insert a s) :=
      ⟨fun i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩,
       fun _ _ h => Subtype.ext (congrArg (fun z : ↥(insert a s) => z.1) h)⟩
    have hProdEq : ∀ p : α a × ((i : ↥s) → α i.1),
        (∏ i : ↥(insert a s), f i.1 (insertPiEquiv ha p i)) = f a p.1 * ∏ i : ↥s, f i.1 (p.2 i) := fun ⟨x, g⟩ => by
      have hIns : (Finset.univ : Finset ↥(insert a s)) =
          insert ⟨a, Finset.mem_insert_self a s⟩ ((Finset.univ : Finset ↥s).map embS) := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, embS, Subtype.mk.injEq, true_and, true_iff]
        rcases Finset.mem_insert.mp hi with rfl | hs
        · left; rfl
        · right; exact ⟨⟨i, hs⟩, rfl⟩
      have hNotMem : (⟨a, Finset.mem_insert_self a s⟩ : ↥(insert a s)) ∉
          ((Finset.univ : Finset ↥s).map embS) := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, embS, not_exists]
        intro i hi; have hEq : i.1 = a := congrArg Subtype.val hi; exact ha (hEq ▸ i.2)
      rw [hIns, Finset.prod_insert hNotMem, Finset.prod_map]
      have hA : insertPiEquiv ha (x, g) ⟨a, Finset.mem_insert_self a s⟩ = x := dif_pos rfl
      rw [hA]; congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
      have hI : insertPiEquiv ha (x, g) (embS i) = g i := dif_neg hne
      exact congrArg (f i.1) hI
    have hNormProd : Summable (fun p : α a × ((i : ↥s) → α i.1) => ‖f a p.1 * ∏ i : ↥s, f i.1 (p.2 i)‖) := by
      have h1 := Summable.mul_of_nonneg hfa hSnorm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      exact h1.congr fun p => (norm_mul _ _).symm
    have hSumIns : Summable (fun g : (i : ↥(insert a s)) → α i.1 => ‖∏ i : ↥(insert a s), f i.1 (g i)‖) := by
      have h1 : Summable (fun p : α a × ((i : ↥s) → α i.1) => ‖∏ i : ↥(insert a s), f i.1 (insertPiEquiv ha p i)‖) :=
        hNormProd.congr fun p => by rw [hProdEq p]
      exact (h1.comp_injective (insertPiEquiv ha).symm.injective).congr fun g => by
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
    refine ⟨hSumIns, ?_⟩
    rw [Finset.prod_insert ha, hEqS, ← (insertPiEquiv ha).tsum_eq (fun g => ∏ i : ↥(insert a s), f i.1 (g i))]
    simp_rw [hProdEq]
    exact (Summable.of_norm hfa).tsum_mul_tsum (Summable.of_norm hSnorm) (Summable.of_norm hNormProd)

private lemma sum_finset_eq_tsum_subtype {α : Type*} [DecidableEq α] {P : α → Prop}
    (S : Finset α) (hS : ∀ x, x ∈ S ↔ P x) (F : α → ℂ) :
    (∑ x ∈ S, F x) = ∑' x : { x : α // P x }, F x.1 := by
  let eqC : ↥S ≃ { x : α // P x } :=
    { toFun := fun x => ⟨x.1, (hS x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hS x.1).mpr x.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let sC : Finset { x : α // P x } := S.attach.map ⟨eqC, eqC.injective⟩
  have hAll : ∀ x : { x : α // P x }, x ∈ sC := fun x =>
    Finset.mem_map.mpr ⟨eqC.symm x, Finset.mem_attach _ _, eqC.apply_symm_apply x⟩
  rw [tsum_eq_sum (s := sC) (fun x h => absurd (hAll x) h), Finset.sum_map]
  exact (Finset.sum_attach S F).symm

/-- **Exact Polymer Factorization of `monopoleGasF` on `Λ_N`:**
`monopoleGasF (isoL N) α ψ = polymerZR incompat3 (polyAct α ψ) Finset.univ`. -/
theorem monopoleGasF_eq_polymerZR {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α) (ψ : W3 (isoL N)) :
    monopoleGasF (isoL N) α ψ = polymerZR incompat3 (polyAct α ψ) Finset.univ := by
  have hC : (polymerZR incompat3 (polyAct α ψ) Finset.univ : ℂ) =
      ∑' ρ : K3 N, (Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) ψ : ℂ)) := by
    let f : (γ : Polymer3 N) → Supp3 γ → ℂ := fun _ ρ =>
      (Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ))
    have hNormF : ∀ γ : Polymer3 N, Summable (fun ρ : Supp3 γ => ‖f γ ρ‖) := fun γ =>
      (summable_supp3_weight hα γ).congr fun ρ => by
        dsimp only [f]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show 2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℂ) =
            ((2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hProdEach : ∀ Γ : Finset (Polymer3 N),
        (∏ γ ∈ Γ, ∑' ρ : Supp3 γ, f γ ρ) = ∑' g : (γ : ↥Γ) → Supp3 γ.1, ∏ γ : ↥Γ, f γ.1 (g γ) := fun Γ =>
      (prod_tsum_dep_complex Γ f fun γ _ => hNormF γ).2
    have hActF : ∀ γ : Polymer3 N, (polyAct α ψ γ : ℂ) = ∑' ρ : Supp3 γ, f γ ρ :=
      fun γ => polyAct_eq_complex hα ψ γ
    unfold polymerZR; rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_prod, hActF, hProdEach]
    let C := { Γ : Finset (Polymer3 N) // IsCompatible incompat3 Γ }
    rw [sum_finset_eq_tsum_subtype (P := IsCompatible incompat3) _
      (fun Γ => by simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and])
      (fun (Γ : Finset (Polymer3 N)) => ∑' g : (γ : ↥Γ) → Supp3 γ.1, ∏ γ : ↥Γ, f γ.1 (g γ))]
    have hTerm : ∀ x : Σ Γ : C, ((γ : ↥Γ.1) → Supp3 γ.1),
        (∏ γ : ↥x.1.1, f γ.1 (x.2 γ)) =
          (Real.exp (-α * inner ℝ (intToW3 ((k3DecompEquiv hN).symm x)) (intToW3 ((k3DecompEquiv hN).symm x))) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ((k3DecompEquiv hN).symm x)) ψ : ℂ)) := fun ⟨Γ, g⟩ => by
      let ρ := (k3DecompEquiv hN).symm ⟨Γ, g⟩
      have hDisj : ∀ {γ₁ γ₂ : ↥Γ.1}, γ₁ ≠ γ₂ → ∀ c, ¬ (c ∈ γ₁.1.1 ∧ c ∈ γ₂.1.1) := fun {γ₁ γ₂} hne c ⟨h1, h2⟩ =>
        Γ.2 _ γ₁.2 _ γ₂.2 (fun h => hne (Subtype.ext h)) ⟨c, h1, c, h2, box3Adj_refl hN c⟩
      have hNormSq : inner ℝ (intToW3 ρ) (intToW3 ρ) =
          ∑ γ : ↥Γ.1, bDot ℝ (fun c => ((g γ).1 c : ℝ)) (fun c => ((g γ).1 c : ℝ)) := by
        rw [inner_w3_eq_bDot]; unfold bDot; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        change ((∑ γ ∈ Γ.1.attach, (g γ).1 c : ℤ) : ℝ) * ((∑ γ ∈ Γ.1.attach, (g γ).1 c : ℤ) : ℝ) = _
        rw [Int.cast_sum]
        by_cases hHit : ∃ γ : ↥Γ.1, c ∈ γ.1.1
        · obtain ⟨γ₀, hγ₀⟩ := hHit
          have hS1 : (∑ γ ∈ Γ.1.attach, ((g γ).1 c : ℝ)) = ((g γ₀).1 c : ℝ) :=
            Finset.sum_eq_single γ₀ (fun γ _ hne => by
              have h0 : (g γ).1 c = 0 := by by_contra hne0; exact hDisj hne c ⟨((g γ).2.2 c).mp hne0, hγ₀⟩
              simp [h0]) (fun h => absurd (Finset.mem_attach _ _) h)
          have hS2 : (∑ γ : ↥Γ.1, ((g γ).1 c : ℝ) * ((g γ).1 c : ℝ)) = ((g γ₀).1 c : ℝ) * ((g γ₀).1 c : ℝ) :=
            Finset.sum_eq_single γ₀ (fun γ _ hne => by
              have h0 : (g γ).1 c = 0 := by by_contra hne0; exact hDisj hne c ⟨((g γ).2.2 c).mp hne0, hγ₀⟩
              simp [h0]) (fun h => absurd (Finset.mem_univ _) h)
          rw [hS1, hS2]
        · push Not at hHit
          have hAll0 : ∀ γ : ↥Γ.1, (g γ).1 c = 0 := fun γ => by by_contra hne0; exact hHit γ (((g γ).2.2 c).mp hne0)
          simp [hAll0]
      have hLin : inner ℝ (intToW3 ρ) ψ = ∑ γ : ↥Γ.1, bDot ℝ (fun c => ((g γ).1 c : ℝ)) ψ.1.ofLp := by
        rw [inner_w3_eq_bDot]; unfold bDot; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        change ((∑ γ ∈ Γ.1.attach, (g γ).1 c : ℤ) : ℝ) * ψ.1.ofLp c = _
        rw [Int.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => rfl
      dsimp only [f]; rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← Complex.exp_sum, hNormSq, hLin]
      congr 2; rw [Finset.mul_sum]; push_cast; rw [Finset.mul_sum]
    have hSumAll : Summable (fun x : Σ Γ : C, ((γ : ↥Γ.1) → Supp3 γ.1) => ∏ γ : ↥x.1.1, f γ.1 (x.2 γ)) := by
      have hK3 := summable_monopoleGasF_weight (isoL N) hα
      refine Summable.of_norm ((hK3.comp_injective (k3DecompEquiv hN).symm.injective).congr fun x => ?_)
      dsimp only [Function.comp_apply]; rw [hTerm x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ((k3DecompEquiv hN).symm x)) ψ : ℂ) =
          ((2 * Real.pi * inner ℝ (intToW3 ((k3DecompEquiv hN).symm x)) ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← hSumAll.tsum_sigma' (fun Γ => Summable.of_norm (prod_tsum_dep_complex Γ.1 f fun γ _ => hNormF γ).1)]
    rw [← (k3DecompEquiv hN).symm.tsum_eq]
    exact tsum_congr hTerm
  have hSumK3 : Summable (fun ρ : K3 N =>
      (Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) ψ : ℂ))) := by
    refine Summable.of_norm ((summable_monopoleGasF_weight (isoL N) hα).congr fun ρ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) ψ : ℂ) =
        ((2 * Real.pi * inner ℝ (intToW3 ρ) ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hRe := congrArg Complex.re hC
  rw [Complex.ofReal_re, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hSumK3] at hRe
  rw [hRe, monopoleGasF]
  refine tsum_congr fun ρ => ?_
  change _ = ((Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ)) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) ψ : ℂ))).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) ψ : ℂ) =
      ((2 * Real.pi * inner ℝ (intToW3 ρ) ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Exact oddness `localSpanningSurface hN γ (-ρ) = -(localSpanningSurface hN γ ρ)`. -/
lemma localSpanningSurface_neg {N : ℕ} [NeZero N] (hN : 2 ≤ N) (γ : Polymer3 N)
    (ρ : BCochain ℤ (isoL N) 3) :
    localSpanningSurface hN γ (-ρ) = -(localSpanningSurface hN γ ρ) := by
  have hSD : ∀ μ lo hi tr (σ : BCochain ℤ (isoL N) 3), sweepDown μ lo hi tr (-σ) = -sweepDown μ lo hi tr σ := fun μ lo hi tr σ => by
    ext p; simp only [Pi.neg_apply]; unfold sweepDown
    by_cases hμ : μ ∉ p.1.1.1
    · rw [dif_pos hμ, dif_pos hμ]
      by_cases hAct : if tr then lo < (p.1.2 μ).val else True
      · rw [if_pos hAct, if_pos hAct, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
        refine Finset.sum_congr rfl fun t _ => by by_cases ht : t + 1 < N <;> simp [ht]
      · rw [if_neg hAct, if_neg hAct, neg_zero]
    · rw [dif_neg hμ, dif_neg hμ, neg_zero]
  have hPD : ∀ μ lo hi (σ : BCochain ℤ (isoL N) 3), projDown μ lo hi (-σ) = -projDown μ lo hi σ := fun μ lo hi σ => by
    ext c; simp only [Pi.neg_apply]; unfold projDown
    by_cases hCond : μ ∈ c.1.1.1 ∧ (c.1.2 μ).val = lo
    · rw [if_pos hCond, if_pos hCond, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => by by_cases ht : t + 1 < N <;> simp [ht]
    · rw [if_neg hCond, if_neg hCond, neg_zero]
  have hSU : ∀ μ lo (σ : BCochain ℤ (isoL N) 3), sweepUp μ lo (-σ) = -sweepUp μ lo σ := fun μ lo σ => by
    ext p; simp only [Pi.neg_apply]; unfold sweepUp
    by_cases hμ : μ ∉ p.1.1.1
    · rw [dif_pos hμ, dif_pos hμ]
      by_cases hAct : lo < (p.1.2 μ).val
      · rw [if_pos hAct, if_pos hAct, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
        refine Finset.sum_congr rfl fun t _ => by by_cases ht : t + 1 < N <;> simp [ht]
      · rw [if_neg hAct, if_neg hAct, neg_zero]
    · rw [dif_neg hμ, dif_neg hμ, neg_zero]
  unfold localSpanningSurface
  split_ifs
  · exact map_neg _ _
  · exact hSD _ _ _ _ _
  · exact hSU _ _ _
  · simp only [hSD, hPD]; abel

end PolymerFactorization

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
