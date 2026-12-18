{- Lifting with unique representatives and moving sections along maps. -}
module Cubical.Categories.Span.Section.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Section
open import Cubical.WildCat.Base using (WildCatIso)

open Span
open SpanSection
open Functor
open SpanMap
open WildCatIso

-- If the representation is unique over each abstract state, the
-- chosen-endpoint lifts suffice for SplitFull.
module _ {ℓ ℓ'} {A B : Category ℓ ℓ'} {S : Span A B ℓ ℓ'} where
  fullFromSection : (s : SpanSection S) → isEmbedding (S .left .F-ob) →
    SplitFull (S .left)
  fullFromSection s emb x y f = transport (λ i →
    Σ[ g ∈ S .apex [ p i .fst , q i .fst ] ]
      PathP (λ j → A [ p i .snd j , q i .snd j ]) (S .left .F-hom g) f)
    (effects s f)
    where
    same = isEmbedding→hasPropFibers emb
    p = same _ (objects s _) (x , refl)
    q = same _ (objects s _) (y , refl)

  module _ {T : Span A B ℓ ℓ'} (s : SpanSection S) where
    push : SpanMap S T → SpanSection T
    push m = section ((inclusion s ⋆S m) .map) ((inclusion s ⋆S m) .leg₁)

    -- Moving a section back along an isomorphism preserves the
    -- original choice in the forward direction, including its law.
    recover : (e : WildCatIso (SpanCat A B ℓ ℓ') T S) →
      PreservesSection (push (e .inv)) s (e .mor)
    recover e = (λ i → path i .map) , λ i → path i .leg₁
      where
      path = ⋆S-assoc (inclusion s) (e .inv) (e .mor) ∙
        cong (inclusion s ⋆S_) (e .sec) ∙ ⋆S-idR (inclusion s)
