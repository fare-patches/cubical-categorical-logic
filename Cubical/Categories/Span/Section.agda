{-
  A section of the left leg chooses representations functorially.
  It lifts every effect between the chosen endpoints. SplitFull
  would require the same for arbitrary representatives.
-}
module Cubical.Categories.Span.Section where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Limits.Pullback.Path
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map

open Span
open Functor
open SpanMap

private variable
  ℓ ℓ' : Level
  A B C : Category ℓ ℓ'

record Section {A B : Category ℓ ℓ'} (S : Span A B ℓ ℓ') :
               Type (ℓ-max ℓ ℓ') where
  constructor section
  field
    σ : Functor A (S .apex)
    law : S .left ∘F σ ≡ 𝟙⟨ A ⟩

  objects : SplitSurjectiveOb (S .left)
  objects a = σ ⟅ a ⟆ , λ i → law i ⟅ a ⟆

  effects : ∀ {a b} (f : A [ a , b ]) →
    Σ[ g ∈ S .apex [ σ ⟅ a ⟆ , σ ⟅ b ⟆ ] ]
      PathP (λ i → A [ law i ⟅ a ⟆ , law i ⟅ b ⟆ ]) (S .left .F-hom g) f
  effects f = σ .F-hom f , λ i → law i .F-hom f

  -- The graph has the chosen concrete interpretation as its right leg.
  graph : Span A B ℓ ℓ'
  graph = span A 𝟙⟨ A ⟩ (S .right ∘F σ)

  inclusion : SpanMap graph S
  inclusion = spanMap σ law refl

open Section

identitySection : (A : Category ℓ ℓ') → Section (idSpan A)
identitySection A = section 𝟙⟨ A ⟩ (Functor≡ (λ _ → refl) (λ _ → refl))

composeSection : {S : Span A B ℓ ℓ'} {T : Span B C ℓ ℓ'} →
  Section S → Section T → Section (composeSpan S T)
composeSection {A = A} {S = S} {T} s t = section
  (P.Universal.pair A (s .σ , t .σ ∘F middle ,
    Functor≡ (λ a i → t .law (~ i) ⟅ middle ⟅ a ⟆ ⟆)
             (λ f i → t .law (~ i) .F-hom (middle .F-hom f))))
  (Functor≡ (λ a i → s .law i ⟅ a ⟆) (λ f i → s .law i .F-hom f))
  where
  module P = PathPullback (S .right) (T .left)
  middle = S .right ∘F s .σ

-- The right-leg comparison is induced. The left triangle must agree
-- with the path to the identity already carried by the target section.
PreservesSection : {S T : Span A B ℓ ℓ'} →
  Section S → Section T → SpanMap S T → Type _
PreservesSection {T = T} s t m =
  Σ[ p ∈ m .map ∘F s .σ ≡ t .σ ]
    Square ((inclusion s ⋆S m) .leg₁) (t .law)
           (λ i → T .left ∘F p i) refl
