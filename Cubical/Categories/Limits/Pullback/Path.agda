{-
  Pullbacks of functors along paths. A cone remembers its commuting
  path. Object types need neither sethood nor univalence.
-}
module Cubical.Categories.Limits.Pullback.Path where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding
  using (isEmbedding; isEmbedding→hasPropFibers; iso→isEmbedding; isEmbedding-∘)
open import Cubical.Functions.Surjection using (isSurjection)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Functor.Properties
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.BinProduct using (_×F_)
open import Cubical.Categories.Displayed.Instances.Path
  using (PathC; hasPropHomsPathC)
open import Cubical.Categories.Displayed.Instances.Reindex.Base using (reindex)
open import Cubical.Categories.Instances.TotalCategory.Base using (∫C)

private
  variable
    ℓL ℓL' ℓM ℓM' ℓR ℓR' ℓX ℓX' : Level

module PathPullback {L : Category ℓL ℓL'} {M : Category ℓM ℓM'}
                    {R : Category ℓR ℓR'} (F : Functor L M) (G : Functor R M)
                    where
  open Category
  open Functor

  apex = ∫C (reindex (PathC M) (F ×F G))
  Obj = apex .ob

  -- Direct projections make both functor laws compute by refl.
  π₁ : Functor apex L
  π₁ .F-ob x = x .fst .fst
  π₁ .F-hom f = f .fst .fst
  π₁ .F-id = refl
  π₁ .F-seq _ _ = refl

  π₂ : Functor apex R
  π₂ .F-ob x = x .fst .snd
  π₂ .F-hom f = f .fst .snd
  π₂ .F-id = refl
  π₂ .F-seq _ _ = refl

  commutes : F ∘F π₁ ≡ G ∘F π₂
  commutes = Functor≡ snd (λ p → p .snd)

  unique : (x y : Obj) (fg : L [ x .fst .fst , y .fst .fst ]
                          × R [ x .fst .snd , y .fst .snd ]) →
    isProp (PathP (λ i → M [ x .snd i , y .snd i ])
      (F-hom F (fg .fst)) (F-hom G (fg .snd)))
  unique x y (f , g) =
    hasPropHomsPathC M (F-hom F f , F-hom G g) (x .snd) (y .snd)

  module Universal (X : Category ℓX ℓX') where
    Cone = Σ[ U ∈ Functor X L ] Σ[ V ∈ Functor X R ] F ∘F U ≡ G ∘F V

    pair : Cone → Functor X apex
    pair (U , V , p) .F-ob x = (F-ob U x , F-ob V x) , λ i → F-ob (p i) x
    pair (U , V , p) .F-hom f =
      (F-hom U f , F-hom V f) , λ i → F-hom (p i) f
    pair (U , V , p) .F-id =
      Σ≡Prop (unique _ _) (λ i → F-id U i , F-id V i)
    pair (U , V , p) .F-seq f g =
      Σ≡Prop (unique _ _) (λ i → F-seq U f g i , F-seq V f g i)

    cone : Functor X apex → Cone
    cone H = (π₁ ∘F H) , (π₂ ∘F H) ,
      Functor≡ (λ x → F-ob H x .snd) (λ f → F-hom H f .snd)

    η : (H : Functor X apex) → pair (cone H) ≡ H
    η H = Functor≡ (λ _ → refl) (λ _ → refl)

    -- The two projection equations alone would forget the path p.
    -- Fill the square in the functor type, including that third component.
    β : (c : Cone) → cone (pair c) ≡ c
    β c@(U , V , p) i = u i , v i ,
      FunctorSquare (cone (pair c) .snd .snd) p
        (cong (F ∘F_) u) (cong (G ∘F_) v) (λ _ j → F-ob (p j)) i
      where
      u : π₁ ∘F pair c ≡ U
      u = Functor≡ (λ _ → refl) (λ _ → refl)
      v : π₂ ∘F pair c ≡ V
      v = Functor≡ (λ _ → refl) (λ _ → refl)

    universal : Functor X apex ≃ Cone
    universal = isoToEquiv (iso cone pair β η)

  -- Reuse the fiber maps for both chosen and truncated preimages.
  fiber₁ : (x : L .ob) → fiber (G .F-ob) (F .F-ob x) → fiber (π₁ .F-ob) x
  fiber₁ x (y , p) = ((x , y) , sym p) , refl

  fiber₂ : (y : R .ob) → fiber (F .F-ob) (G .F-ob y) → fiber (π₂ .F-ob) y
  fiber₂ y (x , p) = ((x , y) , p) , refl

  surjective₁ : isSurjection (G .F-ob) → isSurjection (π₁ .F-ob)
  surjective₁ sur x = PT.map (fiber₁ x) (sur (F .F-ob x))

  surjective₂ : isSurjection (F .F-ob) → isSurjection (π₂ .F-ob)
  surjective₂ sur y = PT.map (fiber₂ y) (sur (G .F-ob y))

  embedding₁ : isEmbedding (G .F-ob) → isEmbedding (π₁ .F-ob)
  embedding₁ emb = isEmbedding-∘ proj (iso→isEmbedding reorder)
    where
    Fib = λ x → fiber (G .F-ob) (F .F-ob x)
    reorder : Iso Obj (Σ _ Fib)
    reorder = iso (λ { ((x , y) , p) → x , y , sym p })
                  (λ { (x , y , p) → (x , y) , sym p })
                  (λ _ → refl) (λ _ → refl)
    proj : isEmbedding (fst {B = Fib})
    proj _ _ = isEmbeddingFstΣProp
      (λ x → isEmbedding→hasPropFibers emb (F .F-ob x))

  embedding₂ : isEmbedding (F .F-ob) → isEmbedding (π₂ .F-ob)
  embedding₂ emb = isEmbedding-∘ proj (iso→isEmbedding reorder)
    where
    Fib = λ y → fiber (F .F-ob) (G .F-ob y)
    reorder : Iso Obj (Σ _ Fib)
    reorder = iso (λ { ((x , y) , p) → y , x , p })
                  (λ { (y , x , p) → (x , y) , p })
                  (λ _ → refl) (λ _ → refl)
    proj : isEmbedding (fst {B = Fib})
    proj _ _ = isEmbeddingFstΣProp
      (λ y → isEmbedding→hasPropFibers emb (G .F-ob y))

  module Hom (x y : Obj) where
    private
      PathHom Back : I → Type ℓM'
      PathHom = λ i → M [ x .snd i , y .snd i ]
      Back = λ i → PathHom (~ i)

    across₁ : L [ π₁ ⟅ x ⟆ , π₁ ⟅ y ⟆ ] →
      M [ G ⟅ π₂ ⟅ x ⟆ ⟆ , G ⟅ π₂ ⟅ y ⟆ ⟆ ]
    across₁ f = transport (λ i → PathHom i) (F-hom F f)

    across₂ : R [ π₂ ⟅ x ⟆ , π₂ ⟅ y ⟆ ] →
      M [ F ⟅ π₁ ⟅ x ⟆ ⟆ , F ⟅ π₁ ⟅ y ⟆ ⟆ ]
    across₂ g = transport (λ i → Back i) (F-hom G g)

    lift₁ : ∀ f → fiber (F-hom G) (across₁ f) →
      fiber (F-hom π₁ {x} {y}) f
    lift₁ f (g , p) = ((f , g) , toPathP (sym p)) , refl

    lift₂ : ∀ g → fiber (F-hom F) (across₂ g) →
      fiber (F-hom π₂ {x} {y}) g
    lift₂ g (f , p) =
      ((f , g) , (λ i → toPathP {A = Back} (sym p) (~ i))) , refl

    faithful₁ : isFaithful G → ∀ (s t : apex [ x , y ]) →
      F-hom π₁ {x} {y} s ≡ F-hom π₁ {x} {y} t → s ≡ t
    faithful₁ faith ((f , g) , p) ((f' , g') , q) a =
      Σ≡Prop (unique x y) (λ i → a i , b i)
      where
      b = faith _ _ g g' (sym (fromPathP p) ∙ cong across₁ a ∙ fromPathP q)

    faithful₂ : isFaithful F → ∀ (s t : apex [ x , y ]) →
      F-hom π₂ {x} {y} s ≡ F-hom π₂ {x} {y} t → s ≡ t
    faithful₂ faith ((f , g) , p) ((f' , g') , q) b =
      Σ≡Prop (unique x y) (λ i → a i , b i)
      where
      a = faith _ _ f f' (sym (fromPathP {A = Back} (λ i → p (~ i))) ∙
        cong across₂ b ∙ fromPathP {A = Back} (λ i → q (~ i)))

  full₁ : isFull G → isFull π₁
  full₁ h x y f = PT.map (Hom.lift₁ x y f) (h _ _ (Hom.across₁ x y f))

  full₂ : isFull F → isFull π₂
  full₂ h x y g = PT.map (Hom.lift₂ x y g) (h _ _ (Hom.across₂ x y g))

  faithful₁ : isFaithful G → isFaithful π₁
  faithful₁ h x y = Hom.faithful₁ x y h

  faithful₂ : isFaithful F → isFaithful π₂
  faithful₂ h x y = Hom.faithful₂ x y h

  fullyFaithful₁ : isFullyFaithful G → isFullyFaithful π₁
  fullyFaithful₁ h = isFull+Faithful→isFullyFaithful {F = π₁}
    (full₁ (isFullyFaithful→Full {F = G} h))
    (faithful₁ (isFullyFaithful→Faithful {F = G} h))

  fullyFaithful₂ : isFullyFaithful F → isFullyFaithful π₂
  fullyFaithful₂ h = isFull+Faithful→isFullyFaithful {F = π₂}
    (full₂ (isFullyFaithful→Full {F = F} h))
    (faithful₂ (isFullyFaithful→Faithful {F = F} h))
