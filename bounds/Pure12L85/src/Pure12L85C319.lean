import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t140282 : CertTree := (.conflictDup 7 9 9 11)
theorem t140282_ok : checkTreeNode 12 85 12 [1,9,6,0,4,3,0,8,5,11,2] [] [] t140282 = true := by
  decide +kernel
def t140281 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t140281_ok : checkTreeNode 12 85 12 [1,9,6,0,4,3,11,8,5,0,2] [] [] t140281 = true := by
  decide +kernel
def t140280 : CertTree := (.conflictDup 1 3 3 5)
theorem t140280_ok : checkTreeNode 12 85 12 [1,9,6,11,4,3,0,8,5,0,2] [] [] t140280 = true := by
  decide +kernel
def t140279 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140279_ok : checkTreeNode 12 85 12 [1,9,6,0,4,3,0,8,5,0,2] [11] [] t140279 = true := by
  decide +kernel
def t101424 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t101424_ok : checkTreeNode 12 85 11 [1,8,0,0,4,3,0,6,5,10,2] [] [] t101424 = true := by
  decide +kernel
def t101423 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t101423_ok : checkTreeNode 12 85 11 [1,8,0,0,4,3,10,6,5,0,2] [] [] t101423 = true := by
  decide +kernel
def t101422 : CertTree := (.dual 10001 [(405,p 0xb96a48b520b92730939441c834618830c2),(406,p 0xb96a48b520992730839439c834518828c2),(1081,p 0xb96a48739c18c6)] [])
theorem t101422_ok : checkTreeNode 12 85 11 [1,8,0,10,4,3,0,6,5,0,2] [] [] t101422 = true := by
  decide +kernel
def t101421 : CertTree := (.dual 10000 [(556,p 0xb96a48b520992730939468c41852082902),(555,p 0xb96a48b520992730939468c41842082102),(3333,p 0x5294)] [])
theorem t101421_ok : checkTreeNode 12 85 11 [1,8,10,0,4,3,0,6,5,0,2] [] [] t101421 = true := by
  decide +kernel
def t101420 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t101420_ok : checkTreeNode 12 85 11 [1,8,0,0,4,3,0,6,5,0,2] [10] [] t101420 = true := by
  decide +kernel
def t101419 : CertTree := (.branch false t140279 [(3,t140280),(6,t140281),(9,t140282)])
theorem t101419_ok : checkTreeNode 12 85 11 [1,9,6,0,4,3,0,8,5,0,2] [] [] t101419 = true := by
  dsimp only [t101419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140279_ok,t140280_ok,t140281_ok,t140282_ok]
  decide +kernel
def t101418 : CertTree := (.conflictDup 0 3 8 10)
theorem t101418_ok : checkTreeNode 12 85 11 [1,8,6,0,4,3,0,0,5,10,2] [] [] t101418 = true := by
  decide +kernel
def t101417 : CertTree := (.conflictDup 0 3 7 9)
theorem t101417_ok : checkTreeNode 12 85 11 [1,8,6,0,4,3,0,10,5,0,2] [] [] t101417 = true := by
  decide +kernel
def t101416 : CertTree := (.dual 9998 [(341,p 0xb96a4972d0716830a41478e41862083102),(293,p 0xb96a497250712830841478e41862083102),(1122,p 0xb96a4894202108)] [])
theorem t101416_ok : checkTreeNode 12 85 11 [1,8,6,0,4,3,10,0,5,0,2] [] [] t101416 = true := by
  decide +kernel
def t101415 : CertTree := (.conflictDup 1 3 3 5)
theorem t101415_ok : checkTreeNode 12 85 11 [1,8,6,10,4,3,0,0,5,0,2] [] [] t101415 = true := by
  decide +kernel
def t101414 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t101414_ok : checkTreeNode 12 85 11 [1,8,6,0,4,3,0,0,5,0,2] [10] [] t101414 = true := by
  decide +kernel
def t63431 : CertTree := (.branch false t101420 [(2,t101421),(3,t101422),(6,t101423),(9,t101424)])
theorem t63431_ok : checkTreeNode 12 85 10 [1,8,0,0,4,3,0,6,5,0,2] [] [] t63431 = true := by
  dsimp only [t63431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101420_ok,t101421_ok,t101422_ok,t101423_ok,t101424_ok]
  decide +kernel
def t63430 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t63430_ok : checkTreeNode 12 85 10 [1,0,6,0,4,3,0,9,5,8,2] [] [] t63430 = true := by
  decide +kernel
def t63429 : CertTree := (.dual 40 [(2,p 0x2e5a0e2d0614828f1c831a3082),(2,p 0x12840b10830e1882),(3,p 0x12840910830e1882)] [])
theorem t63429_ok : checkTreeNode 12 85 10 [1,0,6,0,4,3,9,0,5,8,2] [] [] t63429 = true := by
  decide +kernel
def t63428 : CertTree := (.conflictDup 2 4 8 11)
theorem t63428_ok : checkTreeNode 12 85 10 [1,0,6,9,4,3,0,0,5,8,2] [] [] t63428 = true := by
  decide +kernel
def t63427 : CertTree := (.conflictDup 0 2 9 11)
theorem t63427_ok : checkTreeNode 12 85 10 [1,9,6,0,4,3,0,0,5,8,2] [] [] t63427 = true := by
  decide +kernel
def t63426 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t63426_ok : checkTreeNode 12 85 10 [1,0,6,0,4,3,0,0,5,8,2] [9] [] t63426 = true := by
  decide +kernel
def t63425 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t63425_ok : checkTreeNode 12 85 10 [1,0,6,0,4,3,0,8,5,9,2] [] [] t63425 = true := by
  decide +kernel
def t63424 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t63424_ok : checkTreeNode 12 85 10 [1,0,6,0,4,3,9,8,5,0,2] [] [] t63424 = true := by
  decide +kernel
def t63423 : CertTree := (.conflictDup 3 5 7 9)
theorem t63423_ok : checkTreeNode 12 85 10 [1,0,6,9,4,3,0,8,5,0,2] [] [] t63423 = true := by
  decide +kernel
def t63422 : CertTree := (.advance 0 2 t101419)
theorem t63422_ok : checkTreeNode 12 85 10 [1,9,6,0,4,3,0,8,5,0,2] [] [] t63422 = true := by
  dsimp only [t63422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101419_ok]
  decide +kernel
def t63421 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t63421_ok : checkTreeNode 12 85 10 [1,0,6,0,4,3,0,8,5,0,2] [9] [] t63421 = true := by
  decide +kernel
def t63420 : CertTree := (.branch false t101414 [(3,t101415),(6,t101416),(7,t101417),(9,t101418)])
theorem t63420_ok : checkTreeNode 12 85 10 [1,8,6,0,4,3,0,0,5,0,2] [] [] t63420 = true := by
  dsimp only [t63420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101414_ok,t101415_ok,t101416_ok,t101417_ok,t101418_ok]
  decide +kernel
def t33855 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t33855_ok : checkTreeNode 12 85 9 [1,0,0,0,4,3,0,6,5,8,2] [] [] t33855 = true := by
  decide +kernel
def t33854 : CertTree := (.conflictDup 5 7 7 9)
theorem t33854_ok : checkTreeNode 12 85 9 [1,0,0,0,4,3,8,6,5,0,2] [] [] t33854 = true := by
  decide +kernel
def t33853 : CertTree := (.dual 125 [(7,p 0x172d4916a41728e612728839069a3082),(3,p 0x172d4916a41324e61072873906962882),(11,p 0x5cb52438a1082)] [])
theorem t33853_ok : checkTreeNode 12 85 9 [1,0,0,8,4,3,0,6,5,0,2] [] [] t33853 = true := by
  decide +kernel
def t33852 : CertTree := (.dual 16 [(1,p 0x172d4916a41324e612728d1883162882),(1,p 0x172d4916a41320e610728d18830e1882),(2,p 0x2d4a0a1082)] [])
theorem t33852_ok : checkTreeNode 12 85 9 [1,0,8,0,4,3,0,6,5,0,2] [] [] t33852 = true := by
  decide +kernel
def t33851 : CertTree := (.advance 0 2 t63431)
theorem t33851_ok : checkTreeNode 12 85 9 [1,8,0,0,4,3,0,6,5,0,2] [] [] t33851 = true := by
  dsimp only [t33851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63431_ok]
  decide +kernel
def t33850 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33850_ok : checkTreeNode 12 85 9 [1,0,0,0,4,3,0,6,5,0,2] [8] [] t33850 = true := by
  decide +kernel
def t33849 : CertTree := (.branch false t63426 [(1,t63427),(3,t63428),(6,t63429),(7,t63430)])
theorem t33849_ok : checkTreeNode 12 85 9 [1,0,6,0,4,3,0,0,5,8,2] [] [] t33849 = true := by
  dsimp only [t33849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63426_ok,t63427_ok,t63428_ok,t63429_ok,t63430_ok]
  decide +kernel
def t33848 : CertTree := (.branch false t63421 [(1,t63422),(3,t63423),(6,t63424),(9,t63425)])
theorem t33848_ok : checkTreeNode 12 85 9 [1,0,6,0,4,3,0,8,5,0,2] [] [] t33848 = true := by
  dsimp only [t33848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63421_ok,t63422_ok,t63423_ok,t63424_ok,t63425_ok]
  decide +kernel
def t33847 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e2d0612828f1c831a3082),(1111,p 0x172d4922420e14840e1882)] [])
theorem t33847_ok : checkTreeNode 12 85 9 [1,0,6,0,4,3,8,0,5,0,2] [] [] t33847 = true := by
  decide +kernel
def t33846 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t33846_ok : checkTreeNode 12 85 9 [1,0,6,8,4,3,0,0,5,0,2] [] [] t33846 = true := by
  decide +kernel
def t33845 : CertTree := (.advance 0 2 t63420)
theorem t33845_ok : checkTreeNode 12 85 9 [1,8,6,0,4,3,0,0,5,0,2] [] [] t33845 = true := by
  dsimp only [t33845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63420_ok]
  decide +kernel
def t33844 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t33844_ok : checkTreeNode 12 85 9 [1,0,6,0,4,3,0,0,5,0,2] [8] [] t33844 = true := by
  decide +kernel
def t17048 : CertTree := (.branch false t33850 [(1,t33851),(2,t33852),(3,t33853),(6,t33854),(9,t33855)])
theorem t17048_ok : checkTreeNode 12 85 8 [1,0,0,0,4,3,0,6,5,0,2] [] [] t17048 = true := by
  dsimp only [t17048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33850_ok,t33851_ok,t33852_ok,t33853_ok,t33854_ok,t33855_ok]
  decide +kernel
def t17047 : CertTree := (.branch false t33844 [(1,t33845),(3,t33846),(6,t33847),(7,t33848),(9,t33849)])
theorem t17047_ok : checkTreeNode 12 85 8 [1,0,6,0,4,3,0,0,5,0,2] [] [] t17047 = true := by
  dsimp only [t17047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33844_ok,t33845_ok,t33846_ok,t33847_ok,t33848_ok,t33849_ok]
  decide +kernel
def t7927 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce51a58e1882),(1666,p 0x44f1ce61238a1082)] [])
theorem t7927_ok : checkTreeNode 12 85 7 [1,0,0,0,4,3,0,0,5,6,2] [] [] t7927 = true := by
  decide +kernel
def t7926 : CertTree := (.advance 4 6 t17048)
theorem t7926_ok : checkTreeNode 12 85 7 [1,0,0,0,4,3,0,6,5,0,2] [] [] t7926 = true := by
  dsimp only [t7926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17048_ok]
  decide +kernel
def t7925 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t7925_ok : checkTreeNode 12 85 7 [1,0,0,0,4,3,6,0,5,0,2] [] [] t7925 = true := by
  decide +kernel
def t7924 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t7924_ok : checkTreeNode 12 85 7 [1,0,0,6,4,3,0,0,5,0,2] [] [] t7924 = true := by
  decide +kernel
def t7923 : CertTree := (.advance 4 6 t17047)
theorem t7923_ok : checkTreeNode 12 85 7 [1,0,6,0,4,3,0,0,5,0,2] [] [] t7923 = true := by
  dsimp only [t7923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17047_ok]
  decide +kernel
def t7922 : CertTree := (.conflictDup 0 2 4 6)
theorem t7922_ok : checkTreeNode 12 85 7 [1,6,0,0,4,3,0,0,5,0,2] [] [] t7922 = true := by
  decide +kernel
def t7921 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t7921_ok : checkTreeNode 12 85 7 [1,0,0,0,4,3,0,0,5,0,2] [6] [] t7921 = true := by
  decide +kernel
def t3035 : CertTree := (.dual 48 [(2,p 0xbaeb96838941889e6962882),(1,p 0xbaeb92838841879a5922082),(2,p 0xbaeb90838841879a4922082),(3,p 0x5d744841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t3035_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,4,0,0,0,2] [5] [] t3035 = true := by
  decide +kernel
def t3034 : CertTree := (.conflictDup 4 6 9 11)
theorem t3034_ok : checkTreeNode 12 85 6 [1,0,0,0,4,3,0,0,0,5,2] [] [] t3034 = true := by
  decide +kernel
def t3033 : CertTree := (.branch false t7921 [(1,t7922),(2,t7923),(3,t7924),(6,t7925),(7,t7926),(9,t7927)])
theorem t3033_ok : checkTreeNode 12 85 6 [1,0,0,0,4,3,0,0,5,0,2] [] [] t3033 = true := by
  dsimp only [t3033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7921_ok,t7922_ok,t7923_ok,t7924_ok,t7925_ok,t7926_ok,t7927_ok]
  decide +kernel
end Pure12L85
