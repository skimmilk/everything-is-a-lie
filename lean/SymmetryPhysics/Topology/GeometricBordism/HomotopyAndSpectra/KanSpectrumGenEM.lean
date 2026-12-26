/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumEM
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SpectrumMod2Cohomology

/-!
# Generalized Mod-2 Eilenberg–MacLane Kan Spectra and Spectrum Mod-2 Cohomology

Constructs generalized mod-2 Eilenberg–MacLane Kan spectra `genEMKanSpectrum g` (realizing
`∏_{d, i : Fin (g d)} Σ^d H𝔽₂`), proves their stable homotopy groups are `Fin (g k) → ZMod 2`
in degree `k : ℕ`, vanish in negative degrees, and are 2-torsion in all degrees, and attaches
mod-2 cohomology `GradedAModule`s to every `KanSpectrum` and `KanSpectrumMap`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism
open SimplicialEM SimplicialEMLoop KanLoop KanHomotopy KanLoopPi KanSpectrumHofib KanSpectra
open KanSpectrumEM SpectrumCohomology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.KanSpectrumGenEM

/-! ### 1. Generalized Mod-2 Eilenberg–MacLane Kan Spectrum `genEMKanSpectrum` -/

section GenEMSpectrum

private def castEMSimp {a b : ℕ} (h : a = b) : simplicialEM (ZMod 2) a ⟶ simplicialEM (ZMod 2) b :=
  h ▸ 𝟙 (simplicialEM (ZMod 2) a)

private lemma castEMSimp_base {a b : ℕ} (h : a = b) :
    (castEMSimp h).app (op ⦋0⦌) (simplicialEMBase (ZMod 2) a) = simplicialEMBase (ZMod 2) b := by
  subst h; rfl

private lemma castEMSimp_const {a b : ℕ} (h : a = b) (q : SimplexCategory) :
    (castEMSimp h).app (op q) (KanLoop.constSimplex (simplicialEM (ZMod 2) a) (simplicialEMBase (ZMod 2) a) q) =
      KanLoop.constSimplex (simplicialEM (ZMod 2) b) (simplicialEMBase (ZMod 2) b) q := by
  subst h; rfl

private lemma castEMSimp_pi_bijective {a b : ℕ} (h : a = b) (m : ℕ) :
    Function.Bijective (kanPiMonoidHom (castEMSimp h) (castEMSimp_base h) m).toAdditive := by
  subst h
  have hid : (⇑(kanPiMonoidHom (castEMSimp (Eq.refl a)) (castEMSimp_base (Eq.refl a)) m).toAdditive) = id :=
    funext fun u => congrArg Additive.ofMul (kanPiMap_id (simplicialEMBase (ZMod 2) a) (m + 1) (Additive.toMul u))
  rw [hid]; exact Function.bijective_id

private def relCohCast {k a b : ℕ} (h : a = b) :
    RelSimpCohomology (ZMod 2) Δ[k] ∂Δ[k] a ≃+ RelSimpCohomology (ZMod 2) Δ[k] ∂Δ[k] b := by
  subst h; exact AddEquiv.refl _

private lemma add_comm_one (n d : ℕ) : n + d + 1 = n + 1 + d := by omega

/-- Loop structure map `genEMSpace g n ⟶ Ω_L (genEMSpace g (n + 1))`. -/
def genEMLoopMap (g : ℕ → ℕ) (n : ℕ) :
    genEMSpace g n ⟶ kanLoopSpace (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)) where
  app q := TypeCat.ofHom fun x =>
    ⟨fun d i => (castEMSimp (add_comm_one n d)).app (op (shiftObj q.unop))
        (((emLoopMap (ZMod 2) (n + d)).app q (x d i)).1),
     funext fun d => funext fun i => by
       have hnat := ConcreteCategory.congr_hom ((castEMSimp (add_comm_one n d)).naturality
         (fromZero q.unop).op) (((emLoopMap (ZMod 2) (n + d)).app q (x d i)).1)
       change (simplicialEM (ZMod 2) (n + 1 + d)).map (fromZero q.unop).op
         ((castEMSimp (add_comm_one n d)).app (op (shiftObj q.unop)) (((emLoopMap (ZMod 2) (n + d)).app q (x d i)).1)) =
         simplicialEMBase (ZMod 2) (n + 1 + d)
       exact hnat.symm.trans ((congrArg ((castEMSimp (add_comm_one n d)).app (op ⦋0⦌))
         ((emLoopMap (ZMod 2) (n + d)).app q (x d i)).2.1).trans (castEMSimp_base (add_comm_one n d))),
     funext fun d => funext fun i => by
       have hnat := ConcreteCategory.congr_hom ((castEMSimp (add_comm_one n d)).naturality
         (SimplexCategory.δ 0).op) (((emLoopMap (ZMod 2) (n + d)).app q (x d i)).1)
       change (simplicialEM (ZMod 2) (n + 1 + d)).map (SimplexCategory.δ 0).op
         ((castEMSimp (add_comm_one n d)).app (op (shiftObj q.unop)) (((emLoopMap (ZMod 2) (n + d)).app q (x d i)).1)) = _
       exact hnat.symm.trans ((congrArg ((castEMSimp (add_comm_one n d)).app q)
         ((emLoopMap (ZMod 2) (n + d)).app q (x d i)).2.2).trans (castEMSimp_const (add_comm_one n d) q.unop))⟩
  naturality _ _ φ := by
    ext x; apply Subtype.ext; funext d i
    have hnat1 := congrArg Subtype.val (ConcreteCategory.congr_hom ((emLoopMap (ZMod 2) (n + d)).naturality φ) (x d i))
    have hnat2 := ConcreteCategory.congr_hom ((castEMSimp (add_comm_one n d)).naturality
      (shiftMap φ.unop).op) (((emLoopMap (ZMod 2) (n + d)).app _ (x d i)).1)
    exact (congrArg ((castEMSimp (add_comm_one n d)).app _) hnat1).trans hnat2

lemma genEMLoopMap_base (g : ℕ → ℕ) (n : ℕ) :
    (genEMLoopMap g n).app (op ⦋0⦌) (genEMSpaceBase g n) =
      kanLoopBase (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)) := by
  apply Subtype.ext; funext d i
  have h0 := congrArg Subtype.val (emLoopMap_base (ZMod 2) (n + d))
  change (castEMSimp (add_comm_one n d)).app (op ⦋1⦌)
      (((emLoopMap (ZMod 2) (n + d)).app (op ⦋0⦌) (simplicialEMBase (ZMod 2) (n + d))).1) = _
  rw [h0]; exact castEMSimp_const (add_comm_one n d) ⦋1⦌

/-- Generalized mod-2 Eilenberg–MacLane Kan spectrum `∏_{d, i} Σ^d H𝔽₂`. -/
def genEMKanSpectrum (g : ℕ → ℕ) : KanSpectrum where
  space n := genEMSpace g n
  kan n := genEMSpace_kanComplex g n
  base n := genEMSpaceBase g n
  structMap n := genEMLoopMap g n
  structMap_base n := genEMLoopMap_base g n

/-- The mod-2 Eilenberg–MacLane Kan spectrum `H𝔽₂ = genEMKanSpectrum (δ_{d, 0})`. -/
def hF2KanSpectrum : KanSpectrum := genEMKanSpectrum (fun d => if d = 0 then 1 else 0)

/-- Component decomposition of `π_{m+1}(genEMSpace g n)` into `∀ d, Fin (g d) → π_{m+1}(K(𝔽₂, n + d))`. -/
def kanPiGenEMEquiv (g : ℕ → ℕ) (n m : ℕ) :
    Additive (kanPi (genEMSpace g n) (genEMSpaceBase g n) (m + 1)) ≃+
      (∀ d : ℕ, Fin (g d) → Additive (kanPi (simplicialEM (ZMod 2) (n + d)) (simplicialEMBase (ZMod 2) (n + d)) (m + 1))) where
  toFun x d i := (kanPiMonoidHom (genEMSpaceProj g n d i) rfl m).toAdditive x
  invFun xs := Additive.ofMul (kanPiMk (ptSimplexOfFaces
    ((genEMSpaceHomEquiv Δ[m + 1] g n).symm fun d i => (Classical.choose (Quot.exists_rep (Additive.toMul (xs d i)))).map)
    fun j => by
      ext q σ; funext d i
      have hj := SSet.PtSimplex.δ_map (Classical.choose (Quot.exists_rep (Additive.toMul (xs d i)))) j
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hj q) σ).trans (by
        change (SSet.const (simplicialEMBase (ZMod 2) (n + d))).app q σ = (SSet.const (genEMSpaceBase g n)).app q σ d i
        rw [const_app_eq, const_app_eq]; rfl)))
  left_inv x := by
    obtain ⟨s, hs⟩ := Quot.exists_rep (Additive.toMul x)
    have hx : x = Additive.ofMul (kanPiMk s) := (congrArg Additive.ofMul hs).symm
    rw [hx]; refine congrArg Additive.ofMul (Quot.sound ?_)
    have hcomp : ∀ d (i : Fin (g d)),
        Nonempty (SSet.RelativeMorphism.Homotopy
          (Classical.choose (Quot.exists_rep (kanPiMap (genEMSpaceProj g n d i) rfl (m + 1) (kanPiMk s))))
          (ptSimplexMap (genEMSpaceProj g n d i) rfl s)) := fun d i => by
      have hrep := Classical.choose_spec (Quot.exists_rep (kanPiMap (genEMSpaceProj g n d i) rfl (m + 1) (kanPiMk s)))
      have hcoh := congrArg (simplicialEM_relRepresentability (ZMod 2) Δ[m + 1] ∂Δ[m + 1] (n + d)) hrep
      exact (relSimplicialHomotopic_simplicialEM_iff (ZMod 2) ∂Δ[m + 1] (n + d) _ _).mpr (by
        have h' := QuotientAddGroup.eq.mp hcoh; rwa [neg_add_eq_sub] at h')
    exact ⟨{
      h := (genEMSpaceHomEquiv (Δ[m + 1] ⊗ Δ[1]) g n).symm fun d i => (Nonempty.some (hcomp d i)).h
      h₀ := by ext q σ; funext d i; exact ConcreteCategory.congr_hom (NatTrans.congr_app (Nonempty.some (hcomp d i)).h₀ q) σ
      h₁ := by ext q σ; funext d i; exact ConcreteCategory.congr_hom (NatTrans.congr_app (Nonempty.some (hcomp d i)).h₁ q) σ
      rel := by ext q σ; funext d i; exact ConcreteCategory.congr_hom (NatTrans.congr_app (Nonempty.some (hcomp d i)).rel q) σ }⟩
  right_inv xs := funext fun d => funext fun i => by
    have hrep := Classical.choose_spec (Quot.exists_rep (Additive.toMul (xs d i)))
    change Additive.ofMul (kanPiMap (genEMSpaceProj g n d i) (y₀ := simplicialEMBase (ZMod 2) (n + d)) rfl (m + 1)
      (kanPiMk _)) = xs d i
    exact congrArg Additive.ofMul ((congrArg kanPiMk (SSet.RelativeMorphism.ext rfl)).trans hrep)
  map_add' x y := funext fun d => funext fun i =>
    map_add (kanPiMonoidHom (genEMSpaceProj g n d i) rfl m).toAdditive x y

private lemma genEMStep_proj_comm (g : ℕ → ℕ) (n m d : ℕ) (i : Fin (g d))
    (x : kanPiAddGroup (genEMSpace g n) (genEMSpaceBase g n) m) :
    kanPiGenEMEquiv g (n + 1) (m + 2) (kanSpectrumLevelStep (genEMKanSpectrum g) n m x) d i =
      (kanPiMonoidHom (castEMSimp (add_comm_one n d)) (castEMSimp_base (add_comm_one n d)) (m + 2)).toAdditive
        (kanSpectrumLevelStep (emKanSpectrum (ZMod 2)) (n + d) m (kanPiGenEMEquiv g n (m + 1) x d i)) := by
  let a := Additive.toMul x
  change Additive.ofMul (kanPiMap (genEMSpaceProj g (n + 1) d i) rfl (m + 3)
      (kanLoopPiEquiv (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)) (m + 2)
        (kanPiMap (genEMLoopMap g n) (genEMLoopMap_base g n) (m + 2) a))) =
    Additive.ofMul (kanPiMap (castEMSimp (add_comm_one n d)) (castEMSimp_base (add_comm_one n d)) (m + 3)
      (kanLoopPiEquiv (simplicialEM (ZMod 2) (n + d + 1)) (simplicialEMBase (ZMod 2) (n + d + 1)) (m + 2)
        (kanPiMap (emLoopMap (ZMod 2) (n + d)) (emLoopMap_base (ZMod 2) (n + d)) (m + 2)
          (kanPiMap (genEMSpaceProj g n d i) rfl (m + 2) a))))
  refine Quot.inductionOn a fun s => congrArg Additive.ofMul (congrArg kanPiMk ?_)
  refine SSet.RelativeMorphism.ext (SSet.yonedaEquiv.injective ?_)
  have h1 : SSet.yonedaEquiv (ptSimplexMap (genEMSpaceProj g (n + 1) d i) rfl
      (kanLoopPtSimplexEquiv (genEMSpace g (n + 1)) (genEMSpaceBase g (n + 1)) (m + 2)
        (ptSimplexMap (genEMLoopMap g n) (genEMLoopMap_base g n) s))).map =
      (genEMSpaceProj g (n + 1) d i).app (op ⦋m + 3⦌) (SSet.yonedaEquiv (s.map ≫ genEMLoopMap g n)).1 :=
    (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _))
  have h2 : SSet.yonedaEquiv (ptSimplexMap (castEMSimp (add_comm_one n d)) (castEMSimp_base (add_comm_one n d))
      (kanLoopPtSimplexEquiv (simplicialEM (ZMod 2) (n + d + 1)) (simplicialEMBase (ZMod 2) (n + d + 1)) (m + 2)
        (ptSimplexMap (emLoopMap (ZMod 2) (n + d)) (emLoopMap_base (ZMod 2) (n + d))
          (ptSimplexMap (genEMSpaceProj g n d i) rfl s)))).map =
      (castEMSimp (add_comm_one n d)).app (op ⦋m + 3⦌)
        (SSet.yonedaEquiv ((s.map ≫ genEMSpaceProj g n d i) ≫ emLoopMap (ZMod 2) (n + d))).1 :=
    (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _))
  exact h1.trans ((by rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl : _ = _).trans h2.symm)

private lemma genEMKanSpectrum_step_bijective (g : ℕ → ℕ) (n m : ℕ) :
    Function.Bijective (kanSpectrumLevelStep (genEMKanSpectrum g) n m) := by
  let e1 := kanPiGenEMEquiv g n (m + 1)
  let e2 := kanPiGenEMEquiv g (n + 1) (m + 2)
  let diag : (∀ d, Fin (g d) → kanPiAddGroup (simplicialEM (ZMod 2) (n + d)) (simplicialEMBase (ZMod 2) (n + d)) m) →
      (∀ d, Fin (g d) → kanPiAddGroup (simplicialEM (ZMod 2) (n + 1 + d)) (simplicialEMBase (ZMod 2) (n + 1 + d)) (m + 1)) :=
    fun f d i => (kanPiMonoidHom (castEMSimp (add_comm_one n d))
        (castEMSimp_base (add_comm_one n d)) (m + 2)).toAdditive
      (kanSpectrumLevelStep (emKanSpectrum (ZMod 2)) (n + d) m (f d i))
  have hdiag : Function.Bijective diag := by
    refine ⟨fun f₁ f₂ h => funext fun d => funext fun i =>
        (emKanSpectrum_step_bijective (ZMod 2) (n + d) m).1
          ((castEMSimp_pi_bijective (add_comm_one n d) (m + 2)).1 (congrFun (congrFun h d) i)),
      fun y => ?_⟩
    choose u hu using fun d i =>
      ((castEMSimp_pi_bijective (add_comm_one n d) (m + 2)).comp
        (emKanSpectrum_step_bijective (ZMod 2) (n + d) m)).2 (y d i)
    exact ⟨u, funext fun d => funext fun i => hu d i⟩
  have hfun : (e2 : _ → _) ∘ kanSpectrumLevelStep (genEMKanSpectrum g) n m = diag ∘ e1 :=
    funext fun x => funext fun d => funext fun i => genEMStep_proj_comm g n m d i x
  exact (Function.Bijective.of_comp_iff' e2.bijective _).mp (hfun ▸ hdiag.comp e1.bijective)

/-- For every `k : ℕ`, `π_k^s(genEMKanSpectrum g) ≃+ (Fin (g k) → ZMod 2)`. -/
def genEMKanSpectrum_pi_nonneg (g : ℕ → ℕ) (k : ℕ) :
    kanStableHomotopyGroup (genEMKanSpectrum g) (k : ℤ) ≃+ (Fin (g k) → ZMod 2) := by
  let n0 := kanStableShift (k : ℤ)
  let m0 := kanStableDeg (k : ℤ) - 2
  have hdeg : n0 + k = m0 + 2 := by unfold n0 m0 kanStableDeg kanStableShift; omega
  let eK : kanPiAddGroup (simplicialEM (ZMod 2) (n0 + k)) (simplicialEMBase (ZMod 2) (n0 + k)) m0 ≃+ ZMod 2 :=
    (kanPiSimplicialEMEquiv (ZMod 2) (m0 + 1) (n0 + k)).trans
      ((relCohCast hdeg).trans (relSimpCohomologyTopEquiv (ZMod 2) (m0 + 2)))
  have h0 : kanLevelGroup (genEMKanSpectrum g) (k : ℤ) 0 ≃+
      kanStableHomotopyGroup (genEMKanSpectrum g) (k : ℤ) :=
    kanSeqColimitEquivZero (kanStepHom (genEMKanSpectrum g) (k : ℤ))
      (fun r => genEMKanSpectrum_step_bijective g (n0 + r) (m0 + r))
  let evalK : (∀ d : ℕ, Fin (g d) → kanPiAddGroup (simplicialEM (ZMod 2) (n0 + d))
      (simplicialEMBase (ZMod 2) (n0 + d)) m0) ≃+ (Fin (g k) → ZMod 2) :=
    { toFun := fun f i => eK (f k i)
      invFun := fun v d i => if hd : d = k then hd ▸ eK.symm (v (hd ▸ i)) else 0
      left_inv := fun f => funext fun d => funext fun i => by
        by_cases hd : d = k
        · subst hd; simp [AddEquiv.symm_apply_apply]
        · simp only [dif_neg hd]
          exact (kanPi_simplicialEM_subsingleton (ZMod 2) m0 (n0 + d) (by omega)).elim _ _
      right_inv := fun v => funext fun i => by simp [AddEquiv.apply_symm_apply]
      map_add' := fun _ _ => funext fun i => map_add eK _ _ }
  exact h0.symm.trans ((kanPiGenEMEquiv g n0 (m0 + 1)).trans evalK)

/-- Negative stable homotopy groups of `genEMKanSpectrum g` vanish. -/
theorem genEMKanSpectrum_pi_neg (g : ℕ → ℕ) (k : ℤ) (hk : k < 0) :
    Subsingleton (kanStableHomotopyGroup (genEMKanSpectrum g) k) := by
  have htriv : ∀ r, Subsingleton (kanLevelGroup (genEMKanSpectrum g) k r) := fun r => by
    have : ∀ d, Subsingleton (Fin (g d) → kanPiAddGroup (simplicialEM (ZMod 2) (kanStableShift k + r + d))
        (simplicialEMBase (ZMod 2) (kanStableShift k + r + d)) (kanStableDeg k - 2 + r)) := fun d =>
      letI := kanPi_simplicialEM_subsingleton (ZMod 2) (kanStableDeg k - 2 + r) (kanStableShift k + r + d)
        (by unfold kanStableDeg kanStableShift; omega)
      inferInstance
    exact (kanPiGenEMEquiv g (kanStableShift k + r) (kanStableDeg k - 2 + r + 1)).toEquiv.subsingleton
  exact ⟨fun x y => Quotient.inductionOn₂ x y fun ⟨r₁, a₁⟩ ⟨r₂, a₂⟩ => by
    change KanSeqColimit.of (kanStepHom (genEMKanSpectrum g) k) r₁ a₁ =
      KanSeqColimit.of (kanStepHom (genEMKanSpectrum g) k) r₂ a₂
    rw [(htriv r₁).elim a₁ 0, (htriv r₂).elim a₂ 0, map_zero, map_zero]⟩

/-- Every stable homotopy group of `genEMKanSpectrum g` is 2-torsion (`2 • x = 0`). -/
theorem genEMKanSpectrum_two_smul_eq_zero (g : ℕ → ℕ) (k : ℤ)
    (x : kanStableHomotopyGroup (genEMKanSpectrum g) k) : (2 : ℤ) • x = 0 := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    apply (genEMKanSpectrum_pi_nonneg g k).injective
    rw [map_zsmul, map_zero]; funext i
    change (2 : ℤ) • ((genEMKanSpectrum_pi_nonneg g k x) i) = 0
    rw [two_zsmul]; exact CharTwo.add_self_eq_zero _
  · exact (genEMKanSpectrum_pi_neg g k (lt_of_not_ge hk)).elim _ _

end GenEMSpectrum

/-! ### 2. Mod-2 Cohomology of a Kan Spectrum and Sanity Check -/

section CohomologyAndSanity

/-- Mod-2 cohomology `GradedAModule` of a simplicial Kan spectrum `E`. -/
def kanSpectrumMod2Cohomology (E : KanSpectrum) : GradedAModule :=
  seqLoopMod2Cohomology E.space E.base E.structMap E.structMap_base

/-- Induced `𝒜`-module homomorphism `f^* : H^*(F; 𝔽₂) → H^*(E; 𝔽₂)` of a map of Kan spectra. -/
def kanSpectrumMod2CohomologyMap {E F : KanSpectrum} (f : KanSpectrumMap E F) :
    AHom (kanSpectrumMod2Cohomology F) (kanSpectrumMod2Cohomology E) :=
  seqLoopMod2CohomologyMap f.level f.level_base f.comm

/-- Concrete non-vacuous sanity check: `H𝔽₂` has nontrivial 2-torsion `π_0^s ≃+ 𝔽₂`,
vanishing `π_1^s` and `π_{-1}^s`. -/
theorem kanSpectrumGenEM_sanity :
    Nontrivial (kanStableHomotopyGroup hF2KanSpectrum 0) ∧
    (∀ x : kanStableHomotopyGroup hF2KanSpectrum 0, (2 : ℤ) • x = 0) ∧
    Subsingleton (kanStableHomotopyGroup hF2KanSpectrum 1) ∧
    Subsingleton (kanStableHomotopyGroup hF2KanSpectrum (-1)) := by
  refine ⟨?_, genEMKanSpectrum_two_smul_eq_zero _ 0, ?_, genEMKanSpectrum_pi_neg _ (-1) (by omega)⟩
  · let e := genEMKanSpectrum_pi_nonneg (fun d => if d = 0 then 1 else 0) 0
    exact ⟨e.symm 0, e.symm (fun _ => 1), fun h => zero_ne_one (congrFun (e.symm.injective h) ⟨0, by decide⟩)⟩
  · have e := genEMKanSpectrum_pi_nonneg (fun d => if d = 0 then 1 else 0) 1
    have : Subsingleton (Fin (if (1 : ℕ) = 0 then 1 else 0) → ZMod 2) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    exact e.toEquiv.subsingleton

end CohomologyAndSanity

end SymmetryPhysics.Topology.GeometricBordism.KanSpectrumGenEM
