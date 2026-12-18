{- A section which itself has a section is an inverse. -}
module Cubical.WildCat.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.WildCat.Base

open WildCat

module _ {ℓ ℓ'} (C : WildCat ℓ ℓ') {x y : C .ob}
         (f : C [ x , y ]) (g : C [ y , x ]) (h : C [ x , y ]) where
  twoSections : g ⋆⟨ C ⟩ f ≡ C .id → h ⋆⟨ C ⟩ g ≡ C .id →
    f ⋆⟨ C ⟩ g ≡ C .id
  twoSections p q = cong (λ k → k ⋆⟨ C ⟩ g) (sym unique) ∙ q
    where
    unique : h ≡ f
    unique = sym (C .⋆IdR h) ∙ cong (λ k → h ⋆⟨ C ⟩ k) (sym p) ∙
      sym (C .⋆Assoc h g f) ∙ cong (λ k → k ⋆⟨ C ⟩ f) q ∙ C .⋆IdL f
