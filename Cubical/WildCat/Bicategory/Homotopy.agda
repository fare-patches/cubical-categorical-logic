{-
  In the homotopy category, arrows are 1-cells modulo invertible 2-cells.
  Horizontal composition respects this relation in both arguments.
-}
module Cubical.WildCat.Bicategory.Homotopy where

open import Cubical.Foundations.Prelude
open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Product
open import Cubical.WildCat.Bicategory
open import Cubical.Categories.Category using (Category)
import Cubical.HITs.SetQuotients as Q

open WildCat
open WildCatIso
open WildFunctor
open WildNatIso
open WildNatTrans
open wildIsIso

private
  variable
    o h m : Level

composeIso : {C : WildCat h m} {x y z : C .ob} →
  WildCatIso C x y → WildCatIso C y z → WildCatIso C x z
composeIso {C = C} f g .mor = f .mor ⋆⟨ C ⟩ g .mor
composeIso {C = C} f g .inv = g .inv ⋆⟨ C ⟩ f .inv
composeIso {C = C} f g .sec =
  C .⋆Assoc _ _ _ ∙
  cong (λ t → g .inv ⋆⟨ C ⟩ t)
    (sym (C .⋆Assoc _ _ _) ∙ cong (λ t → t ⋆⟨ C ⟩ g .mor) (f .sec) ∙
     C .⋆IdL _) ∙ g .sec
composeIso {C = C} f g .ret =
  C .⋆Assoc _ _ _ ∙
  cong (λ t → f .mor ⋆⟨ C ⟩ t)
    (sym (C .⋆Assoc _ _ _) ∙ cong (λ t → t ⋆⟨ C ⟩ f .inv) (g .ret) ∙
     C .⋆IdL _) ∙ f .ret

pairIso : {C D E : WildCat h m} (F : WildFunctor (C × D) E)
          {x y : C .ob} {u v : D .ob} →
  WildCatIso C x y → WildCatIso D u v →
  WildCatIso E (F $ (x , u)) (F $ (y , v))
pairIso F f g .mor = F $→ (f .mor , g .mor)
pairIso F f g .inv = F $→ (f .inv , g .inv)
pairIso F f g .sec = sym (F .F-seq (f .inv , g .inv) (f .mor , g .mor)) ∙
  cong (F .F-hom) (λ i → f .sec i , g .sec i) ∙ F .F-id
pairIso F f g .ret = sym (F .F-seq (f .mor , g .mor) (f .inv , g .inv)) ∙
  cong (F .F-hom) (λ i → f .ret i , g .ret i) ∙ F .F-id

private
  component : {C D : WildCat h m} {F G : WildFunctor C D} →
    WildNatIso C D F G → (x : C .ob) → WildCatIso D (F $ x) (G $ x)
  component η x = wildiso (η .trans .N-ob x) (η .isIs x .inv')
    (η .isIs x .sect) (η .isIs x .retr)

module _ (B : WildBicategory o h m) where
  open WildBicategory B

  homotopyCategory : Category o (ℓ-max h m)
  homotopyCategory .Category.ob = Obj
  homotopyCategory .Category.Hom[_,_] a b =
    hom a b .ob Q./ WildCatIso (hom a b)
  homotopyCategory .Category.id {a} = Q.[ unit a ]
  homotopyCategory .Category._⋆_ {a} {b} {c} =
    Q.rec2 Q.squash/ (λ f g → Q.[ comp₁ a b c $ (f , g) ])
      (λ f f' g i → Q.eq/ _ _ (pairIso (comp₁ a b c) i idIso))
      (λ f g g' j → Q.eq/ _ _ (pairIso (comp₁ a b c) idIso j))
  homotopyCategory .Category.⋆IdL {a} {b} =
    Q.elimProp (λ _ → Q.squash/ _ _)
      (λ f → Q.eq/ _ _ (component (unitorL a b) f))
  homotopyCategory .Category.⋆IdR {a} {b} =
    Q.elimProp (λ _ → Q.squash/ _ _)
      (λ f → Q.eq/ _ _ (component (unitorR a b) f))
  homotopyCategory .Category.⋆Assoc {a} {b} {c} {d} =
    Q.elimProp3 (λ _ _ _ → Q.squash/ _ _)
      (λ f g k → Q.eq/ _ _ (component (associator a b c d) (f , g , k)))
  homotopyCategory .Category.isSetHom = Q.squash/
