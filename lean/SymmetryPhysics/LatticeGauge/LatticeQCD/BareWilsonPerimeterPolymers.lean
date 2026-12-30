/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterBareRuns
import SymmetryPhysics.LatticeGauge.LatticeQCD.QCDPolymerBase

/-!
# Bulk `G_refl`-Orbit Polymer Expansion & Exact Reality

Establishes the exact denominator polymer expansion in terms of vertex-connected clusters of
`G_refl`-orbit plaquette and link atoms (`OrbitAtom L`):

1. **Orbit-Atom Polymer Space (`BulkBox`, `bulkIncompatR`, `atomComponents`):**
   Connected components of any `A ⊆ allOrbitAtoms L` under `atomAdj` give an exact bijection
   between `A ⊆ allOrbitAtoms L` and `bulkIncompatR`-compatible subsets `Γ ⊆ BulkBox L`.
2. **Bulk Polymer Weights, Factorization & Reality (`bulkWeightE`, `zBulkC`, `zBulk`,
   `zBulkC_im_eq_zero`):**
   Proves disjoint-polymer Berezin + `SU(N)` Haar factorization via `berezinOn` and `gIntCfg`,
   and exact reality `zBulkC.im = 0` via `conjKGrassAut + gConj + suNConj`.
3. **Denominator Polymer Representation (`qcdPartitionFnCoupled_eq_polymerZ_orbit`):**
   Expresses `qcdPartitionFnCoupled N L β κ Nf / Z_β^{|P|}` as
   `polymerZ bulkIncompatR zBulk (BulkBox L)`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Orbit-Atom Polymer Space & Connected Components -/

section BulkPolymerSpace
variable {L : Fin 4 → ℕ}

/-- All nonempty vertex-connected clusters of `G_refl`-orbit atoms in box `L`. -/
def BulkBox (L : Fin 4 → ℕ) : Finset (Finset (OrbitAtom L)) := by
  classical exact (allOrbitAtoms L).powerset.filter fun γ => γ.Nonempty ∧ IsAtomConnected γ

lemma mem_BulkBox {γ : Finset (OrbitAtom L)} :
    γ ∈ BulkBox L ↔ γ ⊆ allOrbitAtoms L ∧ γ.Nonempty ∧ IsAtomConnected γ := by
  classical simp [BulkBox]

/-- Reflexive site-overlap incompatibility on `G_refl`-orbit polymers. -/
def bulkIncompatR (γ₁ γ₂ : Finset (OrbitAtom L)) : Prop :=
  γ₁ = γ₂ ∨ ¬ Disjoint (polymerSites γ₁) (polymerSites γ₂)

instance instDecidableBulkIncompatR : DecidableRel (@bulkIncompatR L) := fun _ _ => by
  unfold bulkIncompatR; infer_instance

lemma bulkIncompatR_refl (γ : Finset (OrbitAtom L)) : bulkIncompatR γ γ := Or.inl rfl
lemma bulkIncompatR_symm {γ₁ γ₂ : Finset (OrbitAtom L)} (h : bulkIncompatR γ₁ γ₂) : bulkIncompatR γ₂ γ₁ :=
  h.elim (fun e => Or.inl e.symm) (fun h => Or.inr fun hd => h hd.symm)

lemma atomSites_nonempty {a : OrbitAtom L} (ha : a ∈ allOrbitAtoms L) : (atomSites a).Nonempty := by
  rcases Finset.mem_union.mp ha with hP | hL
  · rcases Finset.mem_map.mp hP with ⟨o, ho, rfl⟩; rcases Finset.mem_image.mp ho with ⟨p, _, rfl⟩
    rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    refine ⟨v, Finset.mem_biUnion.mpr ⟨⟨μ, ⟨v, hμ⟩⟩,
      Finset.mem_biUnion.mpr ⟨⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩, mem_plaqOrbit_self _, by simp [plaq4DEdges]⟩, by simp [linkSites4D]⟩⟩
  · rcases Finset.mem_map.mp hL with ⟨o, ho, rfl⟩; rcases Finset.mem_image.mp ho with ⟨e, _, rfl⟩
    exact ⟨e.2.1, Finset.mem_biUnion.mpr ⟨e, mem_linkOrbit_self e, by simp [linkSites4D]⟩⟩

/-- Connected component of `a` inside `A : Finset (OrbitAtom L)` under `atomAdjIn A`. -/
def atomCompOf (A : Finset (OrbitAtom L)) (a : OrbitAtom L) : Finset (OrbitAtom L) := by
  classical exact A.filter fun b => Relation.ReflTransGen (atomAdjIn A) a b

/-- Set of connected components of `A : Finset (OrbitAtom L)`. -/
def atomComponents (A : Finset (OrbitAtom L)) : Finset (Finset (OrbitAtom L)) :=
  A.image (atomCompOf A)

private lemma reflTransGen_atomAdjIn_symm {A : Finset (OrbitAtom L)} {a b : OrbitAtom L}
    (h : Relation.ReflTransGen (atomAdjIn A) a b) : Relation.ReflTransGen (atomAdjIn A) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih => exact Relation.ReflTransGen.head ⟨hxy.2.1, hxy.1, atomAdj_symm hxy.2.2⟩ ih

lemma atomComponents_mem_BulkBox {A : Finset (OrbitAtom L)} (hA : A ⊆ allOrbitAtoms L)
    {γ : Finset (OrbitAtom L)} (hγ : γ ∈ atomComponents A) : γ ∈ BulkBox L := by
  classical
  rcases Finset.mem_image.mp hγ with ⟨a, ha, rfl⟩
  rw [mem_BulkBox]
  refine ⟨(Finset.filter_subset _ _).trans hA, ⟨a, Finset.mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩⟩, fun x hx y hy => ?_⟩
  have hlift : ∀ {u v}, Relation.ReflTransGen (atomAdjIn A) u v →
      Relation.ReflTransGen (atomAdjIn A) a u → Relation.ReflTransGen (atomAdjIn (atomCompOf A a)) u v := fun hp => by
    induction hp with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail p q hpq hstep ih =>
      intro hau; exact (ih hau).tail ⟨Finset.mem_filter.mpr ⟨hstep.1, hau.trans hpq⟩,
        Finset.mem_filter.mpr ⟨hstep.2.1, (hau.trans hpq).tail hstep⟩, hstep.2.2⟩
  exact hlift ((reflTransGen_atomAdjIn_symm (Finset.mem_filter.mp hx).2).trans (Finset.mem_filter.mp hy).2) (Finset.mem_filter.mp hx).2

lemma atomComponents_compatible (A : Finset (OrbitAtom L)) :
    IsCompatible (@bulkIncompatR L) (atomComponents A) := by
  classical
  intro γ₁ h₁ γ₂ h₂ hne hinc
  rcases hinc with rfl | hov; · exact hne rfl
  rcases Finset.mem_image.mp h₁ with ⟨a₁, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨a₂, _, rfl⟩
  rcases Finset.not_disjoint_iff.mp hov with ⟨v, hv₁, hv₂⟩
  rcases Finset.mem_biUnion.mp hv₁ with ⟨b₁, hb₁, hvb₁⟩; rcases Finset.mem_biUnion.mp hv₂ with ⟨b₂, hb₂, hvb₂⟩
  have h12 : Relation.ReflTransGen (atomAdjIn A) a₁ a₂ :=
    ((Finset.mem_filter.mp hb₁).2.tail ⟨(Finset.mem_filter.mp hb₁).1, (Finset.mem_filter.mp hb₂).1,
      Finset.not_disjoint_iff.mpr ⟨v, hvb₁, hvb₂⟩⟩).trans (reflTransGen_atomAdjIn_symm (Finset.mem_filter.mp hb₂).2)
  apply hne; ext x; simp only [atomCompOf, Finset.mem_filter]
  exact ⟨fun ⟨hx, h⟩ => ⟨hx, (reflTransGen_atomAdjIn_symm h12).trans h⟩, fun ⟨hx, h⟩ => ⟨hx, h12.trans h⟩⟩

lemma biUnion_atomComponents (A : Finset (OrbitAtom L)) : (atomComponents A).biUnion id = A := by
  classical
  ext a; simp only [Finset.mem_biUnion, atomComponents, Finset.mem_image, id_eq]
  exact ⟨fun ⟨_, ⟨_, _, rfl⟩, ha⟩ => (Finset.mem_filter.mp ha).1,
    fun ha => ⟨atomCompOf A a, ⟨a, ha, rfl⟩, Finset.mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩⟩⟩

lemma eq_atomComponents_of_compatible {Γ : Finset (Finset (OrbitAtom L))}
    (hSub : Γ ⊆ BulkBox L) (hComp : IsCompatible (@bulkIncompatR L) Γ) :
    atomComponents (Γ.biUnion id) = Γ := by
  classical
  set A := Γ.biUnion id
  have hcomp_eq : ∀ γ ∈ Γ, ∀ a ∈ γ, atomCompOf A a = γ := fun γ hγ a ha => by
    ext b; simp only [atomCompOf, Finset.mem_filter]; constructor
    · rintro ⟨_, hpath⟩
      have hstay : ∀ {u v}, Relation.ReflTransGen (atomAdjIn A) u v → u ∈ γ → v ∈ γ := fun hp => by
        induction hp with
        | refl => exact id
        | @tail p q _ hstep ih =>
          intro hu; have hpγ := ih hu; rcases Finset.mem_biUnion.mp hstep.2.1 with ⟨γ', hγ', hqγ'⟩
          by_cases heq : γ' = γ; · exact heq ▸ hqγ'
          exfalso; apply hComp γ hγ γ' hγ' (Ne.symm heq)
          right; rcases Finset.not_disjoint_iff.mp hstep.2.2 with ⟨v, hvp, hvq⟩
          exact Finset.not_disjoint_iff.mpr ⟨v, Finset.mem_biUnion.mpr ⟨p, hpγ, hvp⟩, Finset.mem_biUnion.mpr ⟨q, hqγ', hvq⟩⟩
      exact hstay hpath ha
    · intro hbγ; refine ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hbγ⟩, ?_⟩
      have hlift : ∀ {u v}, Relation.ReflTransGen (atomAdjIn γ) u v → Relation.ReflTransGen (atomAdjIn A) u v := fun hp => by
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q _ hstep ih =>
          exact ih.tail ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hstep.1⟩, Finset.mem_biUnion.mpr ⟨γ, hγ, hstep.2.1⟩, hstep.2.2⟩
      exact hlift ((mem_BulkBox.mp (hSub hγ)).2.2 a ha b hbγ)
  ext γ; simp only [atomComponents, Finset.mem_image]; constructor
  · rintro ⟨a, haA, rfl⟩; rcases Finset.mem_biUnion.mp haA with ⟨γ', hγ', haγ'⟩; rwa [hcomp_eq γ' hγ' a haγ']
  · intro hγ; obtain ⟨a, ha⟩ := (mem_BulkBox.mp (hSub hγ)).2.1
    exact ⟨a, Finset.mem_biUnion.mpr ⟨γ, hγ, ha⟩, hcomp_eq γ hγ a ha⟩

end BulkPolymerSpace

/-! ### 2. Bulk Polymer Weights, Exact Factorization, Reality & Uniform Bound -/

section BulkPolymerActivity
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

lemma gConj_sub {m : ℕ} (a b : Grassmann m) : gConj (a - b) = gConj a - gConj b :=
  grassmann_ext fun S => by simp [gConj]

/-- Even Grassmann weight of a single `G_refl`-orbit atom `a : OrbitAtom L`. -/
def bulkAtomWeightE (a : OrbitAtom L) (U : Config4D N L) (β κ : ℝ) : EvenGrassmann (2 * nQ L Nf N) :=
  match a with
  | Sum.inl o_p => ((plaqOrbitWeight N β o_p U : ℝ) : ℂ) • (1 : EvenGrassmann (2 * nQ L Nf N))
  | Sum.inr o_l => linkOrbitWeightE (Nf := Nf) o_l U κ

/-- Even Grassmann weight of a bulk orbit-atom cluster `γ : Finset (OrbitAtom L)`. -/
def bulkWeightE (γ : Finset (OrbitAtom L)) (U : Config4D N L) (β κ : ℝ) : EvenGrassmann (2 * nQ L Nf N) :=
  ∏ a ∈ γ, bulkAtomWeightE (Nf := Nf) a U β κ

lemma linkOrbitWeightE_val (o : Finset (Link4D L)) (U : Config4D N L) (κ : ℝ) :
    (linkOrbitWeightE (Nf := Nf) o U κ).1 = gExp (∑ e ∈ o, linkHoppingG (Nf := Nf) e (U e) κ) - 1 := by
  rw [linkOrbitWeightE, EvenGrassmann.val_sub, EvenGrassmann.val_one,
    ← EvenGrassmann.gExpE_sum o _ (fun e _ => linkHoppingG_empty e (U e) κ),
    EvenGrassmann.val_gExpE, EvenGrassmann.val_sum]; rfl

lemma supportedOn_linkOrbitWeightE (o : Finset (Link4D L)) (U : Config4D N L) (κ : ℝ) :
    SupportedOn (o.biUnion linkSites4D) (linkOrbitWeightE (Nf := Nf) o U κ).1 := by
  rw [linkOrbitWeightE_val, sub_eq_add_neg, ← neg_one_smul ℂ (1 : Grassmann _)]
  exact supportedOn_add (supportedOn_gExp (supportedOn_sum o _ fun e he =>
    supportedOn_mono (Finset.subset_biUnion_of_mem linkSites4D he) (supportedOn_linkHoppingG e (U e) κ)))
    (supportedOn_smul _ (supportedOn_one _))

lemma supportedOn_bulkAtomWeightE (a : OrbitAtom L) (U : Config4D N L) (β κ : ℝ) :
    SupportedOn (atomSites a) (bulkAtomWeightE (Nf := Nf) a U β κ).1 := by
  cases a with
  | inl o_p => exact supportedOn_smul _ (supportedOn_one _)
  | inr o_l => exact supportedOn_linkOrbitWeightE o_l U κ

lemma supportedOn_bulkWeightE (γ : Finset (OrbitAtom L)) (U : Config4D N L) (β κ : ℝ) :
    SupportedOn (polymerSites γ) (bulkWeightE (Nf := Nf) γ U β κ).1 := by
  classical
  induction γ using Finset.induction_on with
  | empty => simp [bulkWeightE]; exact supportedOn_one _
  | insert a γ ha ih =>
    rw [bulkWeightE, Finset.prod_insert ha, EvenGrassmann.val_mul]
    exact supportedOn_mul
      (supportedOn_mono (Finset.subset_biUnion_of_mem atomSites (Finset.mem_insert_self a γ)) (supportedOn_bulkAtomWeightE a U β κ))
      (supportedOn_mono (Finset.biUnion_subset_biUnion_of_subset_left atomSites (Finset.subset_insert a γ)) ih)

lemma bulkAtomWeightE_linkDep (a : OrbitAtom L) (β κ : ℝ) {U V : Config4D N L}
    (h : ∀ e ∈ atomLinks a, U e = V e) :
    bulkAtomWeightE (Nf := Nf) a U β κ = bulkAtomWeightE (Nf := Nf) a V β κ := by
  cases a with
  | inl o_p =>
    have hpw : plaqOrbitWeight N β o_p U = plaqOrbitWeight N β o_p V := by
      unfold plaqOrbitWeight; congr 1
      refine Finset.prod_congr rfl fun p hp => ?_; congr 1; congr 1
      have h4 : ∀ e ∈ plaq4DEdges p, U e = V e := fun e he => h e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)
      rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
      rw [SU2D4Coupled.plaq4DEdges_eq_four] at h4
      simp only [plaqHol4D]
      rw [h4 _ (by simp), h4 _ (by simp), h4 _ (by simp), h4 _ (by simp)]
    dsimp only [bulkAtomWeightE]; rw [hpw]
  | inr o_l =>
    change linkOrbitWeightE (Nf := Nf) o_l U κ = linkOrbitWeightE (Nf := Nf) o_l V κ
    unfold linkOrbitWeightE
    exact congrArg (· - 1) (Finset.prod_congr rfl fun e he => by rw [h e he])

lemma bulkWeightE_linkDep (γ : Finset (OrbitAtom L)) (β κ : ℝ) {U V : Config4D N L}
    (h : ∀ e ∈ polymerLinks γ, U e = V e) :
    bulkWeightE (Nf := Nf) γ U β κ = bulkWeightE (Nf := Nf) γ V β κ :=
  Finset.prod_congr rfl fun a ha => bulkAtomWeightE_linkDep a β κ fun e he => h e (Finset.mem_biUnion.mpr ⟨a, ha, he⟩)

lemma continuous_linkHoppingG_cfg (e : Link4D L) (κ : ℝ) (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U : Config4D N L => linkHoppingG (Nf := Nf) e (U e) κ S := by
  refine Continuous.add ?_ ?_
  · unfold fwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_const.mul ((continuous_suN_entry N a b).comp (continuous_apply e))).mul continuous_const
  · unfold bwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_const.mul ((continuous_suN_entry N b a).comp (continuous_apply e)).star).mul continuous_const

lemma continuous_gExp_cfg {F : Config4D N L → Grassmann (2 * nQ L Nf N)}
    (hF : ∀ S, Continuous fun U => F U S) (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U => gExp (F U) S := by
  have hpow : ∀ k T, Continuous fun U => (F U ^ k) T := fun k => by
    induction k with
    | zero => intro _; exact continuous_const
    | succ k ih => intro T; simp only [pow_succ, mul_apply]; exact continuous_finsetSum _ fun A _ =>
        (continuous_const.mul (ih A)).mul (hF _)
  unfold gExp; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (hpow k S)

lemma continuous_mul_cfg {F G : Config4D N L → Grassmann (2 * nQ L Nf N)}
    (hF : ∀ S, Continuous fun U => F U S) (hG : ∀ S, Continuous fun U => G U S)
    (S : Finset (Fin (2 * nQ L Nf N))) : Continuous fun U => (F U * G U) S := by
  simp only [mul_apply]; exact continuous_finsetSum _ fun A _ => (continuous_const.mul (hF A)).mul (hG _)

lemma continuous_const_mul_cfg (c : Grassmann (2 * nQ L Nf N)) {G : Config4D N L → Grassmann (2 * nQ L Nf N)}
    (hG : ∀ S, Continuous fun U => G U S) (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U => (c * G U) S :=
  continuous_mul_cfg (F := fun _ => c) (fun _ => continuous_const) hG S

lemma continuous_berezinInt_const_mul (c : Grassmann (2 * nQ L Nf N)) {G : Config4D N L → Grassmann (2 * nQ L Nf N)}
    (hG : ∀ S, Continuous fun U => G U S) : Continuous fun U => berezinInt (c * G U) := by
  simp_rw [berezinInt_apply]; exact continuous_const_mul_cfg c hG Finset.univ

lemma bulkAtomWeightE_inl_val (o_p : Finset (Plaq4DZ L)) (U : Config4D N L) (β κ : ℝ) :
    (bulkAtomWeightE (Nf := Nf) (Sum.inl o_p) U β κ).1 =
      ((plaqOrbitWeight N β o_p U : ℝ) : ℂ) • (1 : Grassmann (2 * nQ L Nf N)) := rfl

lemma bulkAtomWeightE_inr_val (o_l : Finset (Link4D L)) (U : Config4D N L) (β κ : ℝ) :
    (bulkAtomWeightE (Nf := Nf) (Sum.inr o_l) U β κ).1 = (linkOrbitWeightE (Nf := Nf) o_l U κ).1 := rfl

lemma siteSpinAut_gExp (σ : Equiv.Perm (Site4D L)) (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ)
    (x : Grassmann (2 * nQ L Nf N)) :
    siteSpinAut (Nf := Nf) (N := N) σ τ ph (gExp x) = gExp (siteSpinAut (Nf := Nf) (N := N) σ τ ph x) := by
  unfold siteSpinAut; exact monomialPairAut_gExp _ _ x

lemma conjKGrassAut_gExp (x : Grassmann (2 * nQ L Nf N)) :
    conjKGrassAut (gExp x) = gExp (conjKGrassAut x) := siteSpinAut_gExp _ _ _ x

lemma continuous_plaqOrbitWeight (N : ℕ) (β : ℝ) (o : Finset (Plaq4DZ L)) :
    Continuous fun U : Config4D N L => plaqOrbitWeight N β o U :=
  (continuous_finsetProd o fun p _ => ((continuous_linkWeight N β).comp (continuous_plaqHol4D N p)).div_const _).sub continuous_const

lemma continuous_bulkWeightE (γ : Finset (OrbitAtom L)) (β κ : ℝ) (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U : Config4D N L => (bulkWeightE (Nf := Nf) γ U β κ).1 S := by
  classical
  induction γ using Finset.induction_on generalizing S with
  | empty => exact continuous_const
  | insert a γ ha ih =>
    simp_rw [bulkWeightE, Finset.prod_insert ha, EvenGrassmann.val_mul]
    refine continuous_mul_cfg (fun T => ?_) ih S
    cases a with
    | inl o_p =>
      change Continuous fun U => ((plaqOrbitWeight N β o_p U : ℝ) : ℂ) * (1 : Grassmann _) T
      exact (Complex.continuous_ofReal.comp (continuous_plaqOrbitWeight N β o_p)).mul continuous_const
    | inr o_l =>
      simp_rw [bulkAtomWeightE_inr_val, linkOrbitWeightE_val]
      exact (continuous_gExp_cfg (fun A => by
        simp only [Grassmann.sum_apply]; exact continuous_finsetSum o_l fun e _ => continuous_linkHoppingG_cfg e κ A) T).sub continuous_const

/-- For any `a` supported on sites `V`, `berezinInt (gExp massAll * a) • 1 = berezinOn V (gExp (massOn V) * a)`. -/
lemma berezinInt_massAll_eq_berezinOn (V : Finset (Site4D L)) {a : Grassmann (2 * nQ L Nf N)}
    (ha : SupportedOn V a) :
    berezinInt (gExp (massAll L Nf N) * a) • (1 : Grassmann (2 * nQ L Nf N)) =
      berezinOn V (gExp (massOn (Nf := Nf) (N := N) V) * a) := by
  have hpart : (Finset.univ : Finset (Site4D L)) = (Finset.univ \ V) ∪ V := by ext v; simp
  have hdj : Disjoint (Finset.univ \ V) V := Finset.sdiff_disjoint
  have hme0 : ∀ W : Finset (Site4D L), massOn (Nf := Nf) (N := N) W ∅ = 0 := fun W => by
    unfold massOn massAt; simp [qBar, qPsi, psiBar_mul_psi_empty]
  have hmass : gExp (massAll L Nf N) = gExp (massOn (Nf := Nf) (N := N) (Finset.univ \ V)) * gExp (massOn V) := by
    conv_lhs => rw [massAll, hpart]
    rw [massOn, Finset.sum_union hdj, ← massOn, ← massOn,
      gExp_add (hme0 _) (hme0 _) ((isEven_massOn _).mul_comm _)]
  rw [← berezinOn_univ_eq, hpart, berezinOn_union hdj, hmass, mul_assoc,
    berezinOn_supportedOff_mul_left (supportedOff_of_supportedOn_disjoint (supportedOn_gExp (supportedOn_massOn _)) hdj),
    berezinOn_supportedOn (supportedOn_mul (supportedOn_gExp (supportedOn_massOn V)) ha),
    Algebra.mul_smul_comm, mul_one, berezinOn_smul, berezinOn_gExp_massOn]

/-- Complex bulk orbit-atom polymer activity `zBulkC N Nf β κ γ`. -/
def zBulkC (N Nf : ℕ) (β κ : ℝ) (γ : Finset (OrbitAtom L)) : ℂ :=
  berezinInt (gIntCfg N fun U : Config4D N L => gExp (massAll L Nf N) * (bulkWeightE (Nf := Nf) γ U β κ).1)

lemma gIntCfg_supportedOn (V : Finset (Site4D L)) {F : Config4D N L → Grassmann (2 * nQ L Nf N)}
    (hF : ∀ U, SupportedOn V (F U)) : SupportedOn V (gIntCfg N F) := fun T hT => by
  by_contra hnot; apply hT; change ∫ U, F U T ∂(μConfig4D N L) = 0
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun U => by by_contra hne; exact hnot (hF U T hne))

lemma gIntCfg_const_mul (c : Grassmann (2 * nQ L Nf N)) (F : Config4D N L → Grassmann (2 * nQ L Nf N))
    (hFc : ∀ S, Continuous fun U => F U S) :
    gIntCfg N (fun U => c * F U) = c * gIntCfg N F :=
  grassmann_ext fun T => by
    simp only [gIntCfg, mul_apply]
    have hint : ∀ S ∈ T.powerset, Integrable (fun U : Config4D N L => wedgeSign S (T \ S) * c S * F U (T \ S)) (μConfig4D N L) :=
      fun S _ => (continuous_const.mul (hFc (T \ S))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ hint]
    exact Finset.sum_congr rfl fun S _ => integral_const_mul _ _

lemma zBulkC_eq_berezinOn (γ : Finset (OrbitAtom L)) (β κ : ℝ) :
    zBulkC N Nf β κ γ • (1 : Grassmann (2 * nQ L Nf N)) =
      berezinOn (polymerSites γ) (gIntCfg N fun U => gExp (massOn (Nf := Nf) (N := N) (polymerSites γ)) * (bulkWeightE (Nf := Nf) γ U β κ).1) := by
  rw [zBulkC, gIntCfg_const_mul _ _ (continuous_bulkWeightE γ β κ),
    berezinInt_massAll_eq_berezinOn (polymerSites γ) (gIntCfg_supportedOn _ fun U => supportedOn_bulkWeightE γ U β κ),
    gIntCfg_const_mul _ _ (continuous_bulkWeightE γ β κ)]

/-- Exact disjoint-polymer factorization for `bulkIncompatR`-compatible families `Γ ⊆ BulkBox L`. -/
theorem bulk_compatible_factorize {Γ : Finset (Finset (OrbitAtom L))}
    (hComp : IsCompatible (@bulkIncompatR L) Γ) (β κ : ℝ) :
    berezinInt (gIntCfg N fun U : Config4D N L =>
      gExp (massAll L Nf N) * (∏ γ ∈ Γ, bulkWeightE (Nf := Nf) γ U β κ).1) =
    ∏ γ ∈ Γ, zBulkC N Nf β κ γ := by
  classical
  have hcont_prod : ∀ Δ : Finset (Finset (OrbitAtom L)), ∀ S,
      Continuous fun U : Config4D N L => (∏ γ' ∈ Δ, bulkWeightE (Nf := Nf) γ' U β κ).1 S := fun Δ => by
    induction Δ using Finset.induction_on with
    | empty => intro _; exact continuous_const
    | insert a s ha ihs =>
      intro S; simp_rw [Finset.prod_insert ha, EvenGrassmann.val_mul]
      exact continuous_mul_cfg (continuous_bulkWeightE a β κ) ihs S
  have hsupp_prod : ∀ (Δ : Finset (Finset (OrbitAtom L))) (U : Config4D N L),
      SupportedOn (Δ.biUnion polymerSites) (∏ γ' ∈ Δ, bulkWeightE (Nf := Nf) γ' U β κ).1 := fun Δ U => by
    induction Δ using Finset.induction_on with
    | empty => simp; exact supportedOn_one _
    | insert a s ha ihs =>
      rw [Finset.prod_insert ha, EvenGrassmann.val_mul, Finset.biUnion_insert]
      exact supportedOn_mul (supportedOn_mono Finset.subset_union_left (supportedOn_bulkWeightE a U β κ))
        (supportedOn_mono Finset.subset_union_right ihs)
  have hstep : ∀ (Δ : Finset (Finset (OrbitAtom L))), IsCompatible (@bulkIncompatR L) Δ →
      berezinOn (Δ.biUnion polymerSites) (gIntCfg N fun U =>
        gExp (massOn (Nf := Nf) (N := N) (Δ.biUnion polymerSites)) * (∏ γ ∈ Δ, bulkWeightE (Nf := Nf) γ U β κ).1) =
      (∏ γ ∈ Δ, zBulkC N Nf β κ γ) • (1 : Grassmann (2 * nQ L Nf N)) := fun Δ => by
    induction Δ using Finset.induction_on with
    | empty => intro _; simp [massOn, gExp_zero, gIntCfg_const, berezinOn_empty]
    | insert γ Δ hγΔ ih =>
      intro hC
      have hdjV : Disjoint (polymerSites γ) (Δ.biUnion polymerSites) := by
        rw [Finset.disjoint_biUnion_right]; intro γ' hγ'
        by_contra hnot; exact hC γ (Finset.mem_insert_self _ _) γ' (Finset.mem_insert_of_mem hγ') (fun h => hγΔ (h ▸ hγ')) (Or.inr hnot)
      have hdjE : Disjoint (polymerLinks γ) (Δ.biUnion polymerLinks) := by
        rw [Finset.disjoint_biUnion_right]; intro γ' hγ'
        refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
        have hv1 : e.2.1 ∈ polymerSites γ := by
          rcases Finset.mem_biUnion.mp he1 with ⟨a, ha, hea⟩
          exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨e, hea, by simp [linkSites4D]⟩⟩
        have hv2 : e.2.1 ∈ polymerSites γ' := by
          rcases Finset.mem_biUnion.mp he2 with ⟨a, ha, hea⟩
          exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨e, hea, by simp [linkSites4D]⟩⟩
        exact Finset.disjoint_left.mp hdjV hv1 (Finset.mem_biUnion.mpr ⟨γ', hγ', hv2⟩)
      have hU : (insert γ Δ).biUnion polymerSites = polymerSites γ ∪ Δ.biUnion polymerSites := Finset.biUnion_insert ..
      have hme0 : ∀ V : Finset (Site4D L), massOn (Nf := Nf) (N := N) V ∅ = 0 := fun V => by
        unfold massOn massAt; simp [qBar, qPsi, psiBar_mul_psi_empty]
      have hprod : ∀ U : Config4D N L,
          gExp (massOn (Nf := Nf) (N := N) ((insert γ Δ).biUnion polymerSites)) *
            (∏ γ' ∈ insert γ Δ, bulkWeightE (Nf := Nf) γ' U β κ).1 =
          (gExp (massOn (polymerSites γ)) * (bulkWeightE (Nf := Nf) γ U β κ).1) *
          (gExp (massOn (Δ.biUnion polymerSites)) * (∏ γ' ∈ Δ, bulkWeightE (Nf := Nf) γ' U β κ).1) := fun U => by
        rw [hU, massOn, Finset.sum_union hdjV, ← massOn, ← massOn, gExp_add (hme0 _) (hme0 _) ((isEven_massOn _).mul_comm _),
          Finset.prod_insert hγΔ, EvenGrassmann.val_mul]
        have hcm := (isEven_gExp (isEven_massOn (Nf := Nf) (N := N) (Δ.biUnion polymerSites))).mul_comm (bulkWeightE (Nf := Nf) γ U β κ).1
        rw [mul_assoc, ← mul_assoc (gExp (massOn (Δ.biUnion polymerSites))), hcm]; simp only [mul_assoc]
      have hInt_eq : (gIntCfg N fun U : Config4D N L =>
            gExp (massOn (Nf := Nf) (N := N) ((insert γ Δ).biUnion polymerSites)) * (∏ γ' ∈ insert γ Δ, bulkWeightE (Nf := Nf) γ' U β κ).1) =
          (gIntCfg N fun U => gExp (massOn (polymerSites γ)) * (bulkWeightE (Nf := Nf) γ U β κ).1) *
          (gIntCfg N fun U => gExp (massOn (Δ.biUnion polymerSites)) * (∏ γ' ∈ Δ, bulkWeightE (Nf := Nf) γ' U β κ).1) := by
        rw [show (fun U : Config4D N L => gExp (massOn (Nf := Nf) (N := N) ((insert γ Δ).biUnion polymerSites)) *
            (∏ γ' ∈ insert γ Δ, bulkWeightE (Nf := Nf) γ' U β κ).1) = _ from funext hprod]
        exact gIntCfg_mul_of_disjoint_linkDeps (polymerLinks γ)
          (fun U V h => by rw [bulkWeightE_linkDep γ β κ h])
          (fun U V h => congrArg (fun x : EvenGrassmann (2 * nQ L Nf N) => gExp (massOn (Nf := Nf) (N := N) (Δ.biUnion polymerSites)) * x.1)
            (Finset.prod_congr rfl fun γ' hγ' => bulkWeightE_linkDep γ' β κ fun e he =>
              h e (fun he1 => Finset.disjoint_left.mp hdjE he1 (Finset.mem_biUnion.mpr ⟨γ', hγ', he⟩))))
          (continuous_const_mul_cfg _ (continuous_bulkWeightE γ β κ))
          (continuous_const_mul_cfg _ (hcont_prod Δ))
      rw [hInt_eq, hU, berezinOn_union hdjV]
      have hsupp1 : SupportedOn (polymerSites γ) (gIntCfg N fun U => gExp (massOn (polymerSites γ)) * (bulkWeightE (Nf := Nf) γ U β κ).1) :=
        gIntCfg_supportedOn _ fun U => supportedOn_mul (supportedOn_gExp (supportedOn_massOn _)) (supportedOn_bulkWeightE γ U β κ)
      rw [berezinOn_supportedOff_mul_left (supportedOff_of_supportedOn_disjoint hsupp1 hdjV),
        ih (fun x hx y hy hne => hC x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne),
        Algebra.mul_smul_comm, mul_one, berezinOn_smul, ← zBulkC_eq_berezinOn, smul_smul, Finset.prod_insert hγΔ]
      congr 1; ring
  have h1 : berezinInt (gIntCfg N fun U : Config4D N L => gExp (massAll L Nf N) * (∏ γ ∈ Γ, bulkWeightE (Nf := Nf) γ U β κ).1) •
      (1 : Grassmann (2 * nQ L Nf N)) = (∏ γ ∈ Γ, zBulkC N Nf β κ γ) • 1 := by
    rw [gIntCfg_const_mul _ _ (hcont_prod Γ),
      berezinInt_massAll_eq_berezinOn (Γ.biUnion polymerSites) (gIntCfg_supportedOn _ fun U => hsupp_prod Γ U),
      ← gIntCfg_const_mul _ _ (hcont_prod Γ), hstep Γ hComp]
  simpa [one_apply] using congrArg (fun x : Grassmann (2 * nQ L Nf N) => x ∅) h1

/-- Componentwise complex conjugation `suNConjConfig U e := suNConj (U e)` preserves `μConfig4D N L`. -/
def suNConjConfig (U : Config4D N L) : Config4D N L := fun e => suNConj (U e)

lemma measurePreserving_suNConjConfig :
    MeasurePreserving (suNConjConfig (L := L) (N := N)) (μConfig4D N L) (μConfig4D N L) :=
  MeasureTheory.measurePreserving_pi _ _ fun _ => by
    let μ := Measure.map (@suNConj N) (suNHaarMeasure N)
    have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (continuous_suNConj N).measurable.aemeasurable
    have : Measure.IsMulLeftInvariant μ := ⟨fun V => by
      have hc : (fun g : CompactSU N => V * g) ∘ suNConj = suNConj ∘ (fun g => suNConj V * g) :=
        funext fun g => by simp [suNConj_mul, suNConj_invol]
      simp only [μ, Measure.map_map (continuous_const_mul V).measurable (continuous_suNConj N).measurable, hc]
      rw [← Measure.map_map (continuous_suNConj N).measurable (continuous_const_mul (suNConj V)).measurable,
        (measurePreserving_mul_left (suNHaarMeasure N) (suNConj V)).map_eq]⟩
    have : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ
      isCompact_univ (by simp [Set.univ_nonempty]) (by simp) (by simp)
    exact ⟨(continuous_suNConj N).measurable, suNHaarMeasure_unique N μ⟩

lemma conjK_gConj_bulkAtomWeightE (a : OrbitAtom L) (U : Config4D N L) (β κ : ℝ) :
    conjKGrassAut (gConj (bulkAtomWeightE (Nf := Nf) a U β κ).1) =
      (bulkAtomWeightE (Nf := Nf) a (suNConjConfig U) β κ).1 := by
  cases a with
  | inl o_p =>
    have hplaq_conj : ∀ p : Plaq4DZ L, linkWeight N β (plaqHol4D N (suNConjConfig U) p) = linkWeight N β (plaqHol4D N U p) := fun p => by
      have hhol : plaqHol4D N (suNConjConfig U) p = suNConj (plaqHol4D N U p) := by
        rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; simp only [plaqHol4D, suNConjConfig, suNConj_mul, suNConj_inv]
      rw [hhol]; unfold linkWeight; congr 2; exact suNReTr_suNConj _
    have hpow_eq : plaqOrbitWeight N β o_p (suNConjConfig U) = plaqOrbitWeight N β o_p U :=
      congrArg (· - 1) (Finset.prod_congr rfl fun p _ => congrArg (· / linkPartition N β) (hplaq_conj p))
    rw [bulkAtomWeightE_inl_val, bulkAtomWeightE_inl_val, gConj_smul, gConj_one, map_smul, map_one,
      Complex.star_def, Complex.conj_ofReal, hpow_eq]
  | inr o_l =>
    rw [bulkAtomWeightE_inr_val, bulkAtomWeightE_inr_val, linkOrbitWeightE_val, linkOrbitWeightE_val,
      gConj_sub, gConj_one, map_sub, map_one, gConj_gExp, conjKGrassAut_gExp]
    congr 1; congr 1; rw [gConj_sum, map_sum]
    exact Finset.sum_congr rfl fun e _ => conjKGrassAut_gConj_linkHoppingG e (U e) κ

/-- Exact reality of every bulk orbit-atom polymer activity: `(zBulkC N Nf β κ γ).im = 0`. -/
theorem zBulkC_im_eq_zero (γ : Finset (OrbitAtom L)) (β κ : ℝ) :
    (zBulkC N Nf β κ γ).im = 0 := by
  have hconj_w : ∀ U : Config4D N L,
      conjKGrassAut (gConj (bulkWeightE (Nf := Nf) γ U β κ).1) = (bulkWeightE (Nf := Nf) γ (suNConjConfig U) β κ).1 := fun U => by
    classical
    induction γ using Finset.induction_on with
    | empty => simp [bulkWeightE, gConj_one]
    | insert a s ha ih =>
      rw [bulkWeightE, bulkWeightE, Finset.prod_insert ha, Finset.prod_insert ha, EvenGrassmann.val_mul,
        EvenGrassmann.val_mul, gConj_mul, map_mul, conjK_gConj_bulkAtomWeightE]
      exact congrArg _ ih
  have hstar : star (zBulkC N Nf β κ γ) = zBulkC N Nf β κ γ := by
    rw [zBulkC, berezinInt_gIntCfg, Complex.star_def, ← integral_conj]
    have hpt : ∀ U : Config4D N L, (starRingEnd ℂ) (berezinInt (gExp (massAll L Nf N) * (bulkWeightE (Nf := Nf) γ U β κ).1)) =
        berezinInt (gExp (massAll L Nf N) * (bulkWeightE (Nf := Nf) γ (suNConjConfig U) β κ).1) := fun U => by
      change star (berezinInt _) = _
      rw [← berezinInt_gConj, ← berezinInt_siteSpinAut (Equiv.refl _) spinSwap0123 spinConjKPhase spinConjKPhase_unit]
      change berezinInt (conjKGrassAut (gConj (gExp (massAll L Nf N) * (bulkWeightE (Nf := Nf) γ U β κ).1))) = _
      rw [gConj_mul, map_mul, gConj_gExp, conjKGrassAut_gExp, conjKGrassAut_gConj_massAll, hconj_w U]
    simp_rw [hpt]
    exact mp_integral_comp measurePreserving_suNConjConfig
      (continuous_berezinInt_const_mul (gExp (massAll L Nf N)) (continuous_bulkWeightE γ β κ))
  have him := congrArg Complex.im hstar; simp at him; linarith

/-- Real bulk orbit-atom polymer activity `zBulk N Nf β κ γ := (zBulkC N Nf β κ γ).re`. -/
def zBulk (N Nf : ℕ) (β κ : ℝ) (γ : Finset (OrbitAtom L)) : ℝ := (zBulkC N Nf β κ γ).re

lemma zBulkC_eq_ofReal (γ : Finset (OrbitAtom L)) (β κ : ℝ) :
    zBulkC N Nf β κ γ = (zBulk N Nf β κ γ : ℂ) :=
  Complex.ext rfl (by simp [zBulk, zBulkC_im_eq_zero])

private lemma sum_powerset_allOrbitAtoms_eq_polymerZ (f z : Finset (OrbitAtom L) → ℂ)
    (hfac : ∀ A ⊆ allOrbitAtoms L, f A = ∏ γ ∈ atomComponents A, z γ) :
    ∑ A ∈ (allOrbitAtoms L).powerset, f A = polymerZ (@bulkIncompatR L) z (BulkBox L) := by
  unfold polymerZ
  refine Finset.sum_bij (fun A _ => atomComponents A) ?_ ?_ ?_ ?_
  · intro A hA; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ =>
      atomComponents_mem_BulkBox (Finset.mem_powerset.mp hA) hγ, atomComponents_compatible A⟩
  · intro A₁ _ A₂ _ heq; rw [← biUnion_atomComponents A₁, ← biUnion_atomComponents A₂, heq]
  · intro Γ hΓ; rcases Finset.mem_filter.mp hΓ with ⟨hΓB, hΓC⟩
    exact ⟨Γ.biUnion id, Finset.mem_powerset.mpr (Finset.biUnion_subset.mpr fun γ hγ =>
      (mem_BulkBox.mp (Finset.mem_powerset.mp hΓB hγ)).1),
      eq_atomComponents_of_compatible (Finset.mem_powerset.mp hΓB) hΓC⟩
  · intro A hA; exact hfac A (Finset.mem_powerset.mp hA)

private lemma qcd_integrand_orbit_expand (U : Config4D N L) (β κ : ℝ) :
    ((∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p) : ℝ) : ℂ) * (((wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ) =
      ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L) *
        ∑ A ∈ (allOrbitAtoms L).powerset, berezinInt (gExp (massAll L Nf N) * (bulkWeightE (Nf := Nf) A U β κ).1) := by
  classical
  have hplaq_part : ((∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p) : ℝ) : ℂ) =
      ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L) *
        ∏ o ∈ allPlaqOrbits L, ((1 + plaqOrbitWeight N β o U : ℝ) : ℂ) := by
    have h1 : (∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p)) =
        (linkPartition N β) ^ Fintype.card (Plaq4DZ L) *
          ∏ p : Plaq4DZ L, (linkWeight N β (plaqHol4D N U p) / linkPartition N β) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        mul_div_cancel₀ _ (pow_ne_zero _ (linkPartition_pos N β).ne')]
    rw [h1, Complex.ofReal_mul, Complex.ofReal_pow]; congr 1
    have hbi : (Finset.univ : Finset (Plaq4DZ L)) = (allPlaqOrbits L).biUnion id := by
      ext p; simp only [Finset.mem_univ, Finset.mem_biUnion, allPlaqOrbits, Finset.mem_image, id_eq, true_iff]
      exact ⟨plaqOrbit p, ⟨p, trivial, rfl⟩, mem_plaqOrbit_self p⟩
    have hpd : (allPlaqOrbits L : Set (Finset (Plaq4DZ L))).PairwiseDisjoint id := fun o₁ h₁ o₂ h₂ hne => by
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨_, _, rfl⟩
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ((plaqOrbit_eq_of_mem hp₁).symm.trans (plaqOrbit_eq_of_mem hp₂))
    conv_lhs => rw [hbi, Finset.prod_biUnion hpd]
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun o _ => by simp [plaqOrbitWeight]
  have hlink_part : (∏ e : Link4D L, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) e (U e) κ)) =
      ∏ o ∈ allLinkOrbits L, (1 + linkOrbitWeightE (Nf := Nf) o U κ) := by
    have hbi : (Finset.univ : Finset (Link4D L)) = (allLinkOrbits L).biUnion id := by
      ext e; simp only [Finset.mem_univ, Finset.mem_biUnion, allLinkOrbits, Finset.mem_image, id_eq, true_iff]
      exact ⟨linkOrbit e, ⟨e, trivial, rfl⟩, mem_linkOrbit_self e⟩
    have hpd : (allLinkOrbits L : Set (Finset (Link4D L))).PairwiseDisjoint id := fun o₁ h₁ o₂ h₂ hne => by
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨_, _, rfl⟩
      exact Finset.disjoint_left.mpr fun e he₁ he₂ => hne ((linkOrbit_eq_of_mem he₁).symm.trans (linkOrbit_eq_of_mem he₂))
    conv_lhs => rw [hbi, Finset.prod_biUnion hpd]
    exact Finset.prod_congr rfl fun o _ => by simp [linkOrbitWeightE]
  rw [hplaq_part, wilsonDirac_det_re_pow_eq_berezinInt, hlink_part, mul_assoc]; congr 1
  have hprod_all : (∏ a ∈ allOrbitAtoms L, (1 + bulkAtomWeightE (Nf := Nf) a U β κ)).1 =
      (∏ o ∈ allPlaqOrbits L, ((1 + plaqOrbitWeight N β o U : ℝ) : ℂ)) •
        (∏ o ∈ allLinkOrbits L, (1 + linkOrbitWeightE (Nf := Nf) o U κ)).1 := by
    unfold allOrbitAtoms
    rw [Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h),
      Finset.prod_map, Finset.prod_map, EvenGrassmann.val_mul]
    have hstep : ∀ s : Finset (Finset (Plaq4DZ L)),
        (∏ o ∈ s, ((1 : EvenGrassmann (2 * nQ L Nf N)) + ((plaqOrbitWeight N β o U : ℝ) : ℂ) • 1)).1 =
          (∏ o ∈ s, ((1 + plaqOrbitWeight N β o U : ℝ) : ℂ)) • (1 : Grassmann (2 * nQ L Nf N)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert o s ho ih =>
        rw [Finset.prod_insert ho, Finset.prod_insert ho, EvenGrassmann.val_mul, ih]
        change (1 + ((plaqOrbitWeight N β o U : ℝ) : ℂ) • (1 : Grassmann _)) * _ = _
        rw [add_mul, one_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul, ← add_smul]
        congr 1; push_cast; ring
    change (∏ o ∈ allPlaqOrbits L, ((1 : EvenGrassmann (2 * nQ L Nf N)) + ((plaqOrbitWeight N β o U : ℝ) : ℂ) • 1)).1 *
      (∏ o ∈ allLinkOrbits L, (1 + linkOrbitWeightE (Nf := Nf) o U κ)).1 = _
    rw [hstep, Algebra.smul_mul_assoc, one_mul]
  rw [← smul_eq_mul, ← map_smul berezinInt, ← Algebra.mul_smul_comm, ← hprod_all,
    Finset.prod_one_add, EvenGrassmann.val_sum, Finset.mul_sum, map_sum]; rfl

/-- **Exact Denominator Orbit-Polymer Representation:**
`qcdPartitionFnCoupled N L β κ Nf = Z_β^{|P|} * polymerZ bulkIncompatR zBulk (BulkBox L)`. -/
theorem qcdPartitionFnCoupled_eq_polymerZ_orbit (β κ : ℝ) :
    ((qcdPartitionFnCoupled N L β κ Nf : ℝ) : ℂ) =
      ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L) *
        polymerZ (@bulkIncompatR L) (fun γ => (zBulk N Nf β κ γ : ℂ)) (BulkBox L) := by
  rw [qcdPartitionFnCoupled]
  rw [show ((∫ U, (∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf ∂(μConfig4D N L) : ℝ) : ℂ) =
      ∫ U, (((∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ) ∂(μConfig4D N L) from (integral_ofReal).symm]
  have hpt : (fun U : Config4D N L => (((∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ)) =
      fun U => ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L) *
        ∑ A ∈ (allOrbitAtoms L).powerset, berezinInt (gExp (massAll L Nf N) * (bulkWeightE (Nf := Nf) A U β κ).1) :=
    funext fun U => by rw [Complex.ofReal_mul, qcd_integrand_orbit_expand U β κ]
  rw [hpt, integral_const_mul]; congr 1
  rw [integral_finsetSum _ fun A _ => (continuous_berezinInt_const_mul (gExp (massAll L Nf N))
    (continuous_bulkWeightE A β κ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  refine sum_powerset_allOrbitAtoms_eq_polymerZ _ _ fun A hA => ?_
  have hpd : (atomComponents A : Set (Finset (OrbitAtom L))).PairwiseDisjoint id := fun γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun a ha₁ ha₂ => by
      obtain ⟨v, hv⟩ := atomSites_nonempty (hA (biUnion_atomComponents A ▸ Finset.mem_biUnion.mpr ⟨γ₁, h₁, ha₁⟩))
      exact atomComponents_compatible A γ₁ h₁ γ₂ h₂ hne
        (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, Finset.mem_biUnion.mpr ⟨a, ha₁, hv⟩, Finset.mem_biUnion.mpr ⟨a, ha₂, hv⟩⟩))
  have hprodA : ∀ U : Config4D N L, bulkWeightE (Nf := Nf) A U β κ = ∏ γ ∈ atomComponents A, bulkWeightE (Nf := Nf) γ U β κ := fun U => by
    conv_lhs => rw [← biUnion_atomComponents A]
    unfold bulkWeightE; rw [Finset.prod_biUnion hpd]; rfl
  have heqI : (∫ U, berezinInt (gExp (massAll L Nf N) * (bulkWeightE (Nf := Nf) A U β κ).1) ∂(μConfig4D N L)) =
      berezinInt (gIntCfg N fun U => gExp (massAll L Nf N) * (∏ γ ∈ atomComponents A, bulkWeightE (Nf := Nf) γ U β κ).1) := by
    rw [berezinInt_gIntCfg]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hprodA U])
  rw [heqI, bulk_compatible_factorize (atomComponents_compatible A) β κ]
  exact Finset.prod_congr rfl fun γ _ => zBulkC_eq_ofReal γ β κ

end BulkPolymerActivity

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
