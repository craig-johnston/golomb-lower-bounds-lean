import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228856 : CertTree := (.conflictDup 2 5 5 9)
theorem t228856_ok : checkTreeNode 11 72 17 [1,4,16,8,6,11,7,2,10,3] [] [] t228856 = true := by
  decide +kernel
def t228855 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228855_ok : checkTreeNode 11 72 17 [1,4,0,8,6,11,7,2,10,3] [16] [] t228855 = true := by
  decide +kernel
def t228854 : CertTree := (.conflictDup 0 5 5 9)
theorem t228854_ok : checkTreeNode 11 72 17 [1,4,16,7,6,15,8,2,9,3] [] [] t228854 = true := by
  decide +kernel
def t228853 : CertTree := (.dual 1 [] [])
theorem t228853_ok : checkTreeNode 11 72 17 [1,4,0,7,6,15,8,2,9,3] [16] [] t228853 = true := by
  decide +kernel
def t226458 : CertTree := (.branch false t228855 [(2,t228856)])
theorem t226458_ok : checkTreeNode 11 72 16 [1,4,0,8,6,11,7,2,10,3] [] [] t226458 = true := by
  dsimp only [t226458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228855_ok,t228856_ok]
  decide +kernel
def t226457 : CertTree := (.branch false t228853 [(2,t228854)])
theorem t226457_ok : checkTreeNode 11 72 16 [1,4,0,7,6,15,8,2,9,3] [] [] t226457 = true := by
  dsimp only [t226457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228853_ok,t228854_ok]
  decide +kernel
def t226456 : CertTree := (.conflictDup 2 4 6 10)
theorem t226456_ok : checkTreeNode 11 72 16 [1,4,15,7,6,0,8,2,9,3] [] [] t226456 = true := by
  decide +kernel
def t226455 : CertTree := (.dual 1 [] [])
theorem t226455_ok : checkTreeNode 11 72 16 [1,4,0,7,6,0,8,2,9,3] [15] [] t226455 = true := by
  decide +kernel
def t226454 : CertTree := (.conflictDup 4 6 6 10)
theorem t226454_ok : checkTreeNode 11 72 16 [1,4,0,6,7,15,8,2,9,3] [] [] t226454 = true := by
  decide +kernel
def t226453 : CertTree := (.conflictDup 1 3 6 9)
theorem t226453_ok : checkTreeNode 11 72 16 [1,4,15,6,7,0,8,2,9,3] [] [] t226453 = true := by
  decide +kernel
def t226452 : CertTree := (.dual 1 [] [])
theorem t226452_ok : checkTreeNode 11 72 16 [1,4,0,6,7,0,8,2,9,3] [15] [] t226452 = true := by
  decide +kernel
def t221697 : CertTree := (.advance 7 10 t226458)
theorem t221697_ok : checkTreeNode 11 72 15 [1,4,0,8,6,11,7,2,10,3] [] [] t221697 = true := by
  dsimp only [t221697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226458_ok]
  decide +kernel
def t221696 : CertTree := (.branch false t226455 [(2,t226456),(5,t226457)])
theorem t221696_ok : checkTreeNode 11 72 15 [1,4,0,7,6,0,8,2,9,3] [] [] t221696 = true := by
  dsimp only [t221696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226455_ok,t226456_ok,t226457_ok]
  decide +kernel
def t221695 : CertTree := (.conflictDup 3 5 6 9)
theorem t221695_ok : checkTreeNode 11 72 15 [1,4,0,6,14,8,11,2,7,3] [] [] t221695 = true := by
  decide +kernel
def t221694 : CertTree := (.conflictDup 2 4 6 9)
theorem t221694_ok : checkTreeNode 11 72 15 [1,4,14,6,0,8,11,2,7,3] [] [] t221694 = true := by
  decide +kernel
def t221693 : CertTree := (.dual 1 [] [])
theorem t221693_ok : checkTreeNode 11 72 15 [1,4,0,6,0,8,11,2,7,3] [14] [] t221693 = true := by
  decide +kernel
def t221692 : CertTree := (.conflictDup 4 6 6 8)
theorem t221692_ok : checkTreeNode 11 72 15 [1,4,0,6,9,7,14,2,8,3] [12] [] t221692 = true := by
  decide +kernel
def t221691 : CertTree := (.dual 5 [(1,p 0x2641cc)] [])
theorem t221691_ok : checkTreeNode 11 72 15 [1,4,14,6,9,7,0,2,8,3] [12] [] t221691 = true := by
  decide +kernel
def t221690 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t221690_ok : checkTreeNode 11 72 15 [1,4,0,6,9,7,0,2,8,3] [14,12] [] t221690 = true := by
  decide +kernel
def t221689 : CertTree := (.branch false t226452 [(2,t226453),(5,t226454)])
theorem t221689_ok : checkTreeNode 11 72 15 [1,4,0,6,7,0,8,2,9,3] [] [] t221689 = true := by
  dsimp only [t221689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226452_ok,t226453_ok,t226454_ok]
  decide +kernel
def t210729 : CertTree := (.conflictDup 3 6 6 10)
theorem t210729_ok : checkTreeNode 11 72 14 [1,4,0,11,6,8,13,2,7,3] [] [] t210729 = true := by
  decide +kernel
def t210728 : CertTree := (.conflictDup 1 3 3 5)
theorem t210728_ok : checkTreeNode 11 72 14 [1,4,13,11,6,8,0,2,7,3] [] [] t210728 = true := by
  decide +kernel
def t210727 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t210727_ok : checkTreeNode 11 72 14 [1,4,0,11,6,8,0,2,7,3] [13] [] t210727 = true := by
  decide +kernel
def t210726 : CertTree := (.conflictDup 3 6 6 10)
theorem t210726_ok : checkTreeNode 11 72 14 [1,4,0,8,6,11,13,2,7,3] [] [] t210726 = true := by
  decide +kernel
def t210725 : CertTree := (.conflictDup 1 3 4 6)
theorem t210725_ok : checkTreeNode 11 72 14 [1,4,13,8,6,11,0,2,7,3] [] [] t210725 = true := by
  decide +kernel
def t210724 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t210724_ok : checkTreeNode 11 72 14 [1,4,0,8,6,11,0,2,7,3] [13] [] t210724 = true := by
  decide +kernel
def t210723 : CertTree := (.advance 3 5 t221697)
theorem t210723_ok : checkTreeNode 11 72 14 [1,4,0,8,6,11,7,2,10,3] [] [] t210723 = true := by
  dsimp only [t210723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221697_ok]
  decide +kernel
def t210722 : CertTree := (.advance 7 10 t221696)
theorem t210722_ok : checkTreeNode 11 72 14 [1,4,0,7,6,0,8,2,9,3] [] [] t210722 = true := by
  dsimp only [t210722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221696_ok]
  decide +kernel
def t210721 : CertTree := (.conflictDup 4 6 7 9)
theorem t210721_ok : checkTreeNode 11 72 14 [1,4,7,0,6,9,8,2,13,3] [] [] t210721 = true := by
  decide +kernel
def t210720 : CertTree := (.conflictDup 3 5 5 8)
theorem t210720_ok : checkTreeNode 11 72 14 [1,4,7,13,6,9,8,2,0,3] [] [] t210720 = true := by
  decide +kernel
def t210719 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210719_ok : checkTreeNode 11 72 14 [1,4,7,0,6,9,8,2,0,3] [13] [] t210719 = true := by
  decide +kernel
def t210718 : CertTree := (.conflictDup 2 4 8 10)
theorem t210718_ok : checkTreeNode 11 72 14 [1,4,7,9,6,0,8,2,13,3] [] [] t210718 = true := by
  decide +kernel
def t210717 : CertTree := (.conflictDup 0 4 5 7)
theorem t210717_ok : checkTreeNode 11 72 14 [1,4,7,9,6,13,8,2,0,3] [] [] t210717 = true := by
  decide +kernel
def t210716 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t210716_ok : checkTreeNode 11 72 14 [1,4,7,9,6,0,8,2,0,3] [13] [] t210716 = true := by
  decide +kernel
def t210715 : CertTree := (.branch false t221693 [(2,t221694),(4,t221695)])
theorem t210715_ok : checkTreeNode 11 72 14 [1,4,0,6,0,8,11,2,7,3] [] [] t210715 = true := by
  dsimp only [t210715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221693_ok,t221694_ok,t221695_ok]
  decide +kernel
def t210714 : CertTree := (.conflictDup 3 6 6 10)
theorem t210714_ok : checkTreeNode 11 72 14 [1,4,0,6,11,8,13,2,7,3] [] [] t210714 = true := by
  decide +kernel
def t210713 : CertTree := (.conflictDup 2 4 4 6)
theorem t210713_ok : checkTreeNode 11 72 14 [1,4,13,6,11,8,0,2,7,3] [] [] t210713 = true := by
  decide +kernel
def t210712 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t210712_ok : checkTreeNode 11 72 14 [1,4,0,6,11,8,0,2,7,3] [13] [] t210712 = true := by
  decide +kernel
def t210711 : CertTree := (.conflictDup 0 4 6 9)
theorem t210711_ok : checkTreeNode 11 72 14 [1,4,11,6,0,8,13,2,7,3] [] [] t210711 = true := by
  decide +kernel
def t210710 : CertTree := (.conflictDup 1 4 4 6)
theorem t210710_ok : checkTreeNode 11 72 14 [1,4,11,6,13,8,0,2,7,3] [] [] t210710 = true := by
  decide +kernel
def t210709 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t210709_ok : checkTreeNode 11 72 14 [1,4,11,6,0,8,0,2,7,3] [13] [] t210709 = true := by
  decide +kernel
def t210708 : CertTree := (.conflictDup 3 6 6 10)
theorem t210708_ok : checkTreeNode 11 72 14 [1,4,0,6,8,11,13,2,7,3] [] [] t210708 = true := by
  decide +kernel
def t210707 : CertTree := (.conflictDup 2 4 4 6)
theorem t210707_ok : checkTreeNode 11 72 14 [1,4,13,6,8,11,0,2,7,3] [] [] t210707 = true := by
  decide +kernel
def t210706 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t210706_ok : checkTreeNode 11 72 14 [1,4,0,6,8,11,0,2,7,3] [13] [] t210706 = true := by
  decide +kernel
def t210705 : CertTree := (.branch false t221690 [(2,t221691),(6,t221692)])
theorem t210705_ok : checkTreeNode 11 72 14 [1,4,0,6,9,7,0,2,8,3] [12] [] t210705 = true := by
  dsimp only [t210705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221690_ok,t221691_ok,t221692_ok]
  decide +kernel
def t210704 : CertTree := (.conflictDup 3 5 6 9)
theorem t210704_ok : checkTreeNode 11 72 14 [1,4,0,6,13,7,8,2,9,3] [] [] t210704 = true := by
  decide +kernel
def t210703 : CertTree := (.conflictDup 2 4 6 9)
theorem t210703_ok : checkTreeNode 11 72 14 [1,4,13,6,0,7,8,2,9,3] [] [] t210703 = true := by
  decide +kernel
def t210702 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210702_ok : checkTreeNode 11 72 14 [1,4,0,6,0,7,8,2,9,3] [13] [] t210702 = true := by
  decide +kernel
def t210701 : CertTree := (.advance 7 10 t221689)
theorem t210701_ok : checkTreeNode 11 72 14 [1,4,0,6,7,0,8,2,9,3] [] [] t210701 = true := by
  dsimp only [t210701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221689_ok]
  decide +kernel
def t189401 : CertTree := (.branch false t210727 [(2,t210728),(6,t210729)])
theorem t189401_ok : checkTreeNode 11 72 13 [1,4,0,11,6,8,0,2,7,3] [] [] t189401 = true := by
  dsimp only [t189401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210727_ok,t210728_ok,t210729_ok]
  decide +kernel
def t189400 : CertTree := (.branch false t210724 [(2,t210725),(6,t210726)])
theorem t189400_ok : checkTreeNode 11 72 13 [1,4,0,8,6,11,0,2,7,3] [] [] t189400 = true := by
  dsimp only [t189400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210724_ok,t210725_ok,t210726_ok]
  decide +kernel
def t189399 : CertTree := (.advance 8 10 t210723)
theorem t189399_ok : checkTreeNode 11 72 13 [1,4,0,8,6,11,7,2,10,3] [] [] t189399 = true := by
  dsimp only [t189399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210723_ok]
  decide +kernel
def t189398 : CertTree := (.advance 3 5 t210722)
theorem t189398_ok : checkTreeNode 11 72 13 [1,4,0,7,6,0,8,2,9,3] [] [] t189398 = true := by
  dsimp only [t189398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210722_ok]
  decide +kernel
def t189397 : CertTree := (.branch false t210719 [(3,t210720),(8,t210721)])
theorem t189397_ok : checkTreeNode 11 72 13 [1,4,7,0,6,9,8,2,0,3] [] [] t189397 = true := by
  dsimp only [t189397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210719_ok,t210720_ok,t210721_ok]
  decide +kernel
def t189396 : CertTree := (.branch false t210716 [(5,t210717),(8,t210718)])
theorem t189396_ok : checkTreeNode 11 72 13 [1,4,7,9,6,0,8,2,0,3] [] [] t189396 = true := by
  dsimp only [t189396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210716_ok,t210717_ok,t210718_ok]
  decide +kernel
def t189395 : CertTree := (.advance 6 8 t210715)
theorem t189395_ok : checkTreeNode 11 72 13 [1,4,0,6,0,8,11,2,7,3] [] [] t189395 = true := by
  dsimp only [t189395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210715_ok]
  decide +kernel
def t189394 : CertTree := (.branch false t210712 [(2,t210713),(6,t210714)])
theorem t189394_ok : checkTreeNode 11 72 13 [1,4,0,6,11,8,0,2,7,3] [] [] t189394 = true := by
  dsimp only [t189394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210712_ok,t210713_ok,t210714_ok]
  decide +kernel
def t189393 : CertTree := (.branch false t210709 [(4,t210710),(6,t210711)])
theorem t189393_ok : checkTreeNode 11 72 13 [1,4,11,6,0,8,0,2,7,3] [] [] t189393 = true := by
  dsimp only [t189393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210709_ok,t210710_ok,t210711_ok]
  decide +kernel
def t189392 : CertTree := (.branch false t210706 [(2,t210707),(6,t210708)])
theorem t189392_ok : checkTreeNode 11 72 13 [1,4,0,6,8,11,0,2,7,3] [] [] t189392 = true := by
  dsimp only [t189392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210706_ok,t210707_ok,t210708_ok]
  decide +kernel
def t189391 : CertTree := (.conflictDup 3 6 6 9)
theorem t189391_ok : checkTreeNode 11 72 13 [1,4,0,6,9,7,12,2,8,3] [] [] t189391 = true := by
  decide +kernel
def t189390 : CertTree := (.conflictDup 1 3 4 6)
theorem t189390_ok : checkTreeNode 11 72 13 [1,4,12,6,9,7,0,2,8,3] [] [] t189390 = true := by
  decide +kernel
def t189389 : CertTree := (.advance 7 10 t210705)
theorem t189389_ok : checkTreeNode 11 72 13 [1,4,0,6,9,7,0,2,8,3] [12] [] t189389 = true := by
  dsimp only [t189389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210705_ok]
  decide +kernel
def t189388 : CertTree := (.branch false t210702 [(2,t210703),(4,t210704)])
theorem t189388_ok : checkTreeNode 11 72 13 [1,4,0,6,0,7,8,2,9,3] [] [] t189388 = true := by
  dsimp only [t189388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210702_ok,t210703_ok,t210704_ok]
  decide +kernel
def t189387 : CertTree := (.advance 3 5 t210701)
theorem t189387_ok : checkTreeNode 11 72 13 [1,4,0,6,7,0,8,2,9,3] [] [] t189387 = true := by
  dsimp only [t189387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210701_ok]
  decide +kernel
def t159258 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t159258_ok : checkTreeNode 11 72 12 [1,4,0,0,6,8,11,2,7,3] [] [] t159258 = true := by
  decide +kernel
def t159257 : CertTree := (.advance 7 10 t189401)
theorem t159257_ok : checkTreeNode 11 72 12 [1,4,0,11,6,8,0,2,7,3] [] [] t159257 = true := by
  dsimp only [t159257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189401_ok]
  decide +kernel
def t159256 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t159256_ok : checkTreeNode 11 72 12 [1,4,11,0,6,8,0,2,7,3] [] [] t159256 = true := by
  decide +kernel
def t159255 : CertTree := (.dual 10000 [(455,p 0xa92730d24418820c2),(227,p 0x990730d24418820c2),(454,p 0x990730d24418818c2),(1591,p 0x839c58e18c4),(228,p 0x739c48e18c4),(227,p 0x2108)] [])
theorem t159255_ok : checkTreeNode 11 72 12 [1,4,0,0,6,8,0,2,7,3] [11] [] t159255 = true := by
  decide +kernel
def t159254 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t159254_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,11,2,7,3] [] [] t159254 = true := by
  decide +kernel
def t159253 : CertTree := (.advance 7 10 t189400)
theorem t159253_ok : checkTreeNode 11 72 12 [1,4,0,8,6,11,0,2,7,3] [] [] t159253 = true := by
  dsimp only [t159253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189400_ok]
  decide +kernel
def t159252 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t159252_ok : checkTreeNode 11 72 12 [1,4,11,8,6,0,0,2,7,3] [] [] t159252 = true := by
  decide +kernel
def t159251 : CertTree := (.dual 10000 [(455,p 0x154c6314318824418820c2),(227,p 0x13446314318824418820c2),(454,p 0x13446314318824418818c2),(1591,p 0x44d18c50e18c4),(228,p 0x3cd18c50e18c4),(227,p 0x318c)] [])
theorem t159251_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,0,2,7,3] [11] [] t159251 = true := by
  decide +kernel
def t159250 : CertTree := (.conflictDup 4 6 8 10)
theorem t159250_ok : checkTreeNode 11 72 12 [1,4,0,10,6,8,7,2,11,3] [] [] t159250 = true := by
  decide +kernel
def t159249 : CertTree := (.conflictDup 1 3 5 7)
theorem t159249_ok : checkTreeNode 11 72 12 [1,4,11,10,6,8,7,2,0,3] [] [] t159249 = true := by
  decide +kernel
def t159248 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159248_ok : checkTreeNode 11 72 12 [1,4,0,10,6,8,7,2,0,3] [11] [] t159248 = true := by
  decide +kernel
def t159247 : CertTree := (.advance 7 9 t189399)
theorem t159247_ok : checkTreeNode 11 72 12 [1,4,0,8,6,11,7,2,10,3] [] [] t159247 = true := by
  dsimp only [t159247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189399_ok]
  decide +kernel
def t159246 : CertTree := (.conflictDup 1 3 7 10)
theorem t159246_ok : checkTreeNode 11 72 12 [1,4,11,8,6,0,7,2,10,3] [] [] t159246 = true := by
  decide +kernel
def t159245 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159245_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,7,2,10,3] [11] [] t159245 = true := by
  decide +kernel
def t159244 : CertTree := (.conflictDup 3 5 8 10)
theorem t159244_ok : checkTreeNode 11 72 12 [1,4,0,8,6,10,7,2,11,3] [] [] t159244 = true := by
  decide +kernel
def t159243 : CertTree := (.conflictDup 2 4 5 8)
theorem t159243_ok : checkTreeNode 11 72 12 [1,4,11,8,6,10,7,2,0,3] [] [] t159243 = true := by
  decide +kernel
def t159242 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159242_ok : checkTreeNode 11 72 12 [1,4,0,8,6,10,7,2,0,3] [11] [] t159242 = true := by
  decide +kernel
def t159241 : CertTree := (.conflictDup 4 6 7 10)
theorem t159241_ok : checkTreeNode 11 72 12 [1,4,8,0,6,10,7,2,11,3] [] [] t159241 = true := by
  decide +kernel
def t159240 : CertTree := (.conflictDup 2 4 5 8)
theorem t159240_ok : checkTreeNode 11 72 12 [1,4,8,11,6,10,7,2,0,3] [] [] t159240 = true := by
  decide +kernel
def t159239 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t159239_ok : checkTreeNode 11 72 12 [1,4,8,0,6,10,7,2,0,3] [11] [] t159239 = true := by
  decide +kernel
def t159238 : CertTree := (.conflictDup 3 5 7 10)
theorem t159238_ok : checkTreeNode 11 72 12 [1,4,8,10,6,0,7,2,11,3] [] [] t159238 = true := by
  decide +kernel
def t159237 : CertTree := (.conflictDup 2 4 5 7)
theorem t159237_ok : checkTreeNode 11 72 12 [1,4,8,10,6,11,7,2,0,3] [] [] t159237 = true := by
  decide +kernel
def t159236 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159236_ok : checkTreeNode 11 72 12 [1,4,8,10,6,0,7,2,0,3] [11] [] t159236 = true := by
  decide +kernel
def t159235 : CertTree := (.advance 8 10 t189398)
theorem t159235_ok : checkTreeNode 11 72 12 [1,4,0,7,6,0,8,2,9,3] [] [] t159235 = true := by
  dsimp only [t159235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189398_ok]
  decide +kernel
def t159234 : CertTree := (.conflictDup 3 5 7 9)
theorem t159234_ok : checkTreeNode 11 72 12 [1,4,0,7,6,9,8,2,11,3] [] [] t159234 = true := by
  decide +kernel
def t159233 : CertTree := (.conflictDup 0 4 4 7)
theorem t159233_ok : checkTreeNode 11 72 12 [1,4,11,7,6,9,8,2,0,3] [] [] t159233 = true := by
  decide +kernel
def t159232 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159232_ok : checkTreeNode 11 72 12 [1,4,0,7,6,9,8,2,0,3] [11] [] t159232 = true := by
  decide +kernel
def t159231 : CertTree := (.advance 0 3 t189397)
theorem t159231_ok : checkTreeNode 11 72 12 [1,4,7,0,6,9,8,2,0,3] [] [] t159231 = true := by
  dsimp only [t159231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189397_ok]
  decide +kernel
def t159230 : CertTree := (.advance 0 3 t189396)
theorem t159230_ok : checkTreeNode 11 72 12 [1,4,7,9,6,0,8,2,0,3] [] [] t159230 = true := by
  dsimp only [t159230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189396_ok]
  decide +kernel
def t159229 : CertTree := (.advance 7 10 t189395)
theorem t159229_ok : checkTreeNode 11 72 12 [1,4,0,6,0,8,11,2,7,3] [] [] t159229 = true := by
  dsimp only [t159229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189395_ok]
  decide +kernel
def t159228 : CertTree := (.advance 7 10 t189394)
theorem t159228_ok : checkTreeNode 11 72 12 [1,4,0,6,11,8,0,2,7,3] [] [] t159228 = true := by
  dsimp only [t159228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189394_ok]
  decide +kernel
def t159227 : CertTree := (.advance 7 10 t189393)
theorem t159227_ok : checkTreeNode 11 72 12 [1,4,11,6,0,8,0,2,7,3] [] [] t159227 = true := by
  dsimp only [t159227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189393_ok]
  decide +kernel
def t159226 : CertTree := (.dual 10000 [(455,p 0x1524e61a314824418820c2),(227,p 0x1320e61a314824418820c2),(454,p 0x1320e61a314824418818c2),(1591,p 0x10738d14a40e18c4),(228,p 0x39ce18a50e18c4),(227,p 0x294a)] [])
theorem t159226_ok : checkTreeNode 11 72 12 [1,4,0,6,0,8,0,2,7,3] [11] [] t159226 = true := by
  decide +kernel
def t159225 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t159225_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,11,2,7,3] [] [] t159225 = true := by
  decide +kernel
def t159224 : CertTree := (.advance 7 10 t189392)
theorem t159224_ok : checkTreeNode 11 72 12 [1,4,0,6,8,11,0,2,7,3] [] [] t159224 = true := by
  dsimp only [t159224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189392_ok]
  decide +kernel
def t159223 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t159223_ok : checkTreeNode 11 72 12 [1,4,11,6,8,0,0,2,7,3] [] [] t159223 = true := by
  decide +kernel
def t159222 : CertTree := (.dual 10000 [(455,p 0x154c6314318824418820c2),(227,p 0x13446314318824418820c2),(454,p 0x13446314318824418818c2),(1591,p 0x44d18c50e18c4),(228,p 0x3cd18c50e18c4),(227,p 0x318c)] [])
theorem t159222_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,0,2,7,3] [11] [] t159222 = true := by
  decide +kernel
def t159221 : CertTree := (.conflictDup 3 5 7 10)
theorem t159221_ok : checkTreeNode 11 72 12 [1,4,0,6,10,8,7,2,11,3] [] [] t159221 = true := by
  decide +kernel
def t159220 : CertTree := (.conflictDup 2 4 5 8)
theorem t159220_ok : checkTreeNode 11 72 12 [1,4,11,6,10,8,7,2,0,3] [] [] t159220 = true := by
  decide +kernel
def t159219 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159219_ok : checkTreeNode 11 72 12 [1,4,0,6,10,8,7,2,0,3] [11] [] t159219 = true := by
  decide +kernel
def t159218 : CertTree := (.conflictDup 4 6 6 9)
theorem t159218_ok : checkTreeNode 11 72 12 [1,4,0,6,8,11,7,2,10,3] [] [] t159218 = true := by
  decide +kernel
def t159217 : CertTree := (.conflictDup 1 3 7 10)
theorem t159217_ok : checkTreeNode 11 72 12 [1,4,11,6,8,0,7,2,10,3] [] [] t159217 = true := by
  decide +kernel
def t159216 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159216_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,7,2,10,3] [11] [] t159216 = true := by
  decide +kernel
def t159215 : CertTree := (.conflictDup 3 5 8 10)
theorem t159215_ok : checkTreeNode 11 72 12 [1,4,0,6,8,10,7,2,11,3] [] [] t159215 = true := by
  decide +kernel
def t159214 : CertTree := (.conflictDup 2 4 5 7)
theorem t159214_ok : checkTreeNode 11 72 12 [1,4,11,6,8,10,7,2,0,3] [] [] t159214 = true := by
  decide +kernel
def t159213 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159213_ok : checkTreeNode 11 72 12 [1,4,0,6,8,10,7,2,0,3] [11] [] t159213 = true := by
  decide +kernel
def t159212 : CertTree := (.conflictDup 2 4 8 10)
theorem t159212_ok : checkTreeNode 11 72 12 [1,4,8,6,10,0,7,2,11,3] [] [] t159212 = true := by
  decide +kernel
def t159211 : CertTree := (.conflictDup 1 4 5 7)
theorem t159211_ok : checkTreeNode 11 72 12 [1,4,8,6,10,11,7,2,0,3] [] [] t159211 = true := by
  decide +kernel
def t159210 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159210_ok : checkTreeNode 11 72 12 [1,4,8,6,10,0,7,2,0,3] [11] [] t159210 = true := by
  decide +kernel
def t159209 : CertTree := (.branch false t189389 [(2,t189390),(6,t189391)])
theorem t159209_ok : checkTreeNode 11 72 12 [1,4,0,6,9,7,0,2,8,3] [] [] t159209 = true := by
  dsimp only [t159209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189389_ok,t189390_ok,t189391_ok]
  decide +kernel
def t159208 : CertTree := (.advance 8 10 t189388)
theorem t159208_ok : checkTreeNode 11 72 12 [1,4,0,6,0,7,8,2,9,3] [] [] t159208 = true := by
  dsimp only [t159208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189388_ok]
  decide +kernel
def t159207 : CertTree := (.advance 8 10 t189387)
theorem t159207_ok : checkTreeNode 11 72 12 [1,4,0,6,7,0,8,2,9,3] [] [] t159207 = true := by
  dsimp only [t159207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189387_ok]
  decide +kernel
def t159206 : CertTree := (.conflictDup 4 6 7 10)
theorem t159206_ok : checkTreeNode 11 72 12 [1,4,0,6,7,9,8,2,11,3] [] [] t159206 = true := by
  decide +kernel
def t159205 : CertTree := (.conflictDup 2 4 5 7)
theorem t159205_ok : checkTreeNode 11 72 12 [1,4,11,6,7,9,8,2,0,3] [] [] t159205 = true := by
  decide +kernel
def t159204 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159204_ok : checkTreeNode 11 72 12 [1,4,0,6,7,9,8,2,0,3] [11] [] t159204 = true := by
  decide +kernel
def t122803 : CertTree := (.branch false t159255 [(2,t159256),(3,t159257),(6,t159258)])
theorem t122803_ok : checkTreeNode 11 72 11 [1,4,0,0,6,8,0,2,7,3] [] [] t122803 = true := by
  dsimp only [t122803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159255_ok,t159256_ok,t159257_ok,t159258_ok]
  decide +kernel
def t122802 : CertTree := (.branch false t159251 [(2,t159252),(5,t159253),(6,t159254)])
theorem t122802_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,0,2,7,3] [] [] t122802 = true := by
  dsimp only [t122802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159251_ok,t159252_ok,t159253_ok,t159254_ok]
  decide +kernel
def t122801 : CertTree := (.conflictDup 5 7 7 10)
theorem t122801_ok : checkTreeNode 11 72 11 [1,4,0,0,6,8,7,2,10,3] [] [] t122801 = true := by
  decide +kernel
def t122800 : CertTree := (.branch false t159248 [(2,t159249),(8,t159250)])
theorem t122800_ok : checkTreeNode 11 72 11 [1,4,0,10,6,8,7,2,0,3] [] [] t122800 = true := by
  dsimp only [t122800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159248_ok,t159249_ok,t159250_ok]
  decide +kernel
def t122799 : CertTree := (.conflictDup 0 3 5 7)
theorem t122799_ok : checkTreeNode 11 72 11 [1,4,10,0,6,8,7,2,0,3] [] [] t122799 = true := by
  decide +kernel
def t122798 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t122798_ok : checkTreeNode 11 72 11 [1,4,0,0,6,8,7,2,0,3] [10] [] t122798 = true := by
  decide +kernel
def t122797 : CertTree := (.branch false t159245 [(2,t159246),(5,t159247)])
theorem t122797_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,7,2,10,3] [] [] t122797 = true := by
  dsimp only [t122797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159245_ok,t159246_ok,t159247_ok]
  decide +kernel
def t122796 : CertTree := (.branch false t159242 [(2,t159243),(8,t159244)])
theorem t122796_ok : checkTreeNode 11 72 11 [1,4,0,8,6,10,7,2,0,3] [] [] t122796 = true := by
  dsimp only [t122796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159242_ok,t159243_ok,t159244_ok]
  decide +kernel
def t122795 : CertTree := (.conflictDup 1 3 3 5)
theorem t122795_ok : checkTreeNode 11 72 11 [1,4,10,8,6,0,7,2,0,3] [] [] t122795 = true := by
  decide +kernel
def t122794 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122794_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,7,2,0,3] [10] [] t122794 = true := by
  decide +kernel
def t122793 : CertTree := (.conflictDup 0 3 8 10)
theorem t122793_ok : checkTreeNode 11 72 11 [1,4,8,0,6,0,7,2,10,3] [] [] t122793 = true := by
  decide +kernel
def t122792 : CertTree := (.branch false t159239 [(3,t159240),(8,t159241)])
theorem t122792_ok : checkTreeNode 11 72 11 [1,4,8,0,6,10,7,2,0,3] [] [] t122792 = true := by
  dsimp only [t122792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159239_ok,t159240_ok,t159241_ok]
  decide +kernel
def t122791 : CertTree := (.branch false t159236 [(5,t159237),(8,t159238)])
theorem t122791_ok : checkTreeNode 11 72 11 [1,4,8,10,6,0,7,2,0,3] [] [] t122791 = true := by
  dsimp only [t122791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159236_ok,t159237_ok,t159238_ok]
  decide +kernel
def t122790 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122790_ok : checkTreeNode 11 72 11 [1,4,8,0,6,0,7,2,0,3] [10] [] t122790 = true := by
  decide +kernel
def t122789 : CertTree := (.conflictDup 4 6 8 10)
theorem t122789_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,9,2,10,3] [] [] t122789 = true := by
  decide +kernel
def t122788 : CertTree := (.conflictDup 2 4 5 8)
theorem t122788_ok : checkTreeNode 11 72 11 [1,4,10,8,6,7,9,2,0,3] [] [] t122788 = true := by
  decide +kernel
def t122787 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122787_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,9,2,0,3] [10] [] t122787 = true := by
  decide +kernel
def t122786 : CertTree := (.advance 7 9 t159235)
theorem t122786_ok : checkTreeNode 11 72 11 [1,4,0,7,6,0,8,2,9,3] [] [] t122786 = true := by
  dsimp only [t122786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159235_ok]
  decide +kernel
def t122785 : CertTree := (.branch false t159232 [(2,t159233),(8,t159234)])
theorem t122785_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,8,2,0,3] [] [] t122785 = true := by
  dsimp only [t122785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159232_ok,t159233_ok,t159234_ok]
  decide +kernel
def t122784 : CertTree := (.conflictDup 3 5 8 10)
theorem t122784_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,9,2,10,3] [] [] t122784 = true := by
  decide +kernel
def t122783 : CertTree := (.conflictDup 2 4 5 7)
theorem t122783_ok : checkTreeNode 11 72 11 [1,4,10,7,6,8,9,2,0,3] [] [] t122783 = true := by
  decide +kernel
def t122782 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122782_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,9,2,0,3] [10] [] t122782 = true := by
  decide +kernel
def t122781 : CertTree := (.advance 1 3 t159231)
theorem t122781_ok : checkTreeNode 11 72 11 [1,4,7,0,6,9,8,2,0,3] [] [] t122781 = true := by
  dsimp only [t122781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159231_ok]
  decide +kernel
def t122780 : CertTree := (.advance 1 3 t159230)
theorem t122780_ok : checkTreeNode 11 72 11 [1,4,7,9,6,0,8,2,0,3] [] [] t122780 = true := by
  dsimp only [t122780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159230_ok]
  decide +kernel
def t122779 : CertTree := (.conflictDup 3 5 7 10)
theorem t122779_ok : checkTreeNode 11 72 11 [1,4,7,9,6,8,0,2,10,3] [] [] t122779 = true := by
  decide +kernel
def t122778 : CertTree := (.conflictDup 0 3 6 8)
theorem t122778_ok : checkTreeNode 11 72 11 [1,4,7,9,6,8,10,2,0,3] [] [] t122778 = true := by
  decide +kernel
def t122777 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122777_ok : checkTreeNode 11 72 11 [1,4,7,9,6,8,0,2,0,3] [10] [] t122777 = true := by
  decide +kernel
def t122776 : CertTree := (.branch false t159226 [(2,t159227),(4,t159228),(6,t159229)])
theorem t122776_ok : checkTreeNode 11 72 11 [1,4,0,6,0,8,0,2,7,3] [] [] t122776 = true := by
  dsimp only [t122776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159226_ok,t159227_ok,t159228_ok,t159229_ok]
  decide +kernel
def t122775 : CertTree := (.branch false t159222 [(2,t159223),(5,t159224),(6,t159225)])
theorem t122775_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,0,2,7,3] [] [] t122775 = true := by
  dsimp only [t122775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159222_ok,t159223_ok,t159224_ok,t159225_ok]
  decide +kernel
def t122774 : CertTree := (.conflictDup 5 7 7 10)
theorem t122774_ok : checkTreeNode 11 72 11 [1,4,0,6,0,8,7,2,10,3] [] [] t122774 = true := by
  decide +kernel
def t122773 : CertTree := (.branch false t159219 [(2,t159220),(8,t159221)])
theorem t122773_ok : checkTreeNode 11 72 11 [1,4,0,6,10,8,7,2,0,3] [] [] t122773 = true := by
  dsimp only [t122773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159219_ok,t159220_ok,t159221_ok]
  decide +kernel
def t122772 : CertTree := (.conflictDup 0 3 5 7)
theorem t122772_ok : checkTreeNode 11 72 11 [1,4,10,6,0,8,7,2,0,3] [] [] t122772 = true := by
  decide +kernel
def t122771 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122771_ok : checkTreeNode 11 72 11 [1,4,0,6,0,8,7,2,0,3] [10] [] t122771 = true := by
  decide +kernel
def t122770 : CertTree := (.branch false t159216 [(2,t159217),(5,t159218)])
theorem t122770_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,7,2,10,3] [] [] t122770 = true := by
  dsimp only [t122770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159216_ok,t159217_ok,t159218_ok]
  decide +kernel
def t122769 : CertTree := (.branch false t159213 [(2,t159214),(8,t159215)])
theorem t122769_ok : checkTreeNode 11 72 11 [1,4,0,6,8,10,7,2,0,3] [] [] t122769 = true := by
  dsimp only [t122769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159213_ok,t159214_ok,t159215_ok]
  decide +kernel
def t122768 : CertTree := (.conflictDup 1 3 3 5)
theorem t122768_ok : checkTreeNode 11 72 11 [1,4,10,6,8,0,7,2,0,3] [] [] t122768 = true := by
  decide +kernel
def t122767 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122767_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,7,2,0,3] [10] [] t122767 = true := by
  decide +kernel
def t122766 : CertTree := (.conflictDup 0 3 8 10)
theorem t122766_ok : checkTreeNode 11 72 11 [1,4,8,6,0,0,7,2,10,3] [] [] t122766 = true := by
  decide +kernel
def t122765 : CertTree := (.conflictDup 0 4 5 8)
theorem t122765_ok : checkTreeNode 11 72 11 [1,4,8,6,0,10,7,2,0,3] [] [] t122765 = true := by
  decide +kernel
def t122764 : CertTree := (.branch false t159210 [(5,t159211),(8,t159212)])
theorem t122764_ok : checkTreeNode 11 72 11 [1,4,8,6,10,0,7,2,0,3] [] [] t122764 = true := by
  dsimp only [t122764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159210_ok,t159211_ok,t159212_ok]
  decide +kernel
def t122763 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t122763_ok : checkTreeNode 11 72 11 [1,4,8,6,0,0,7,2,0,3] [10] [] t122763 = true := by
  decide +kernel
def t122762 : CertTree := (.advance 8 10 t159209)
theorem t122762_ok : checkTreeNode 11 72 11 [1,4,0,6,9,7,0,2,8,3] [] [] t122762 = true := by
  dsimp only [t122762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159209_ok]
  decide +kernel
def t122761 : CertTree := (.advance 7 9 t159208)
theorem t122761_ok : checkTreeNode 11 72 11 [1,4,0,6,0,7,8,2,9,3] [] [] t122761 = true := by
  dsimp only [t122761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159208_ok]
  decide +kernel
def t122760 : CertTree := (.conflictDup 4 6 7 10)
theorem t122760_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,9,2,10,3] [] [] t122760 = true := by
  decide +kernel
def t122759 : CertTree := (.conflictDup 2 4 5 7)
theorem t122759_ok : checkTreeNode 11 72 11 [1,4,10,6,8,7,9,2,0,3] [] [] t122759 = true := by
  decide +kernel
def t122758 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122758_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,9,2,0,3] [10] [] t122758 = true := by
  decide +kernel
def t122757 : CertTree := (.advance 7 9 t159207)
theorem t122757_ok : checkTreeNode 11 72 11 [1,4,0,6,7,0,8,2,9,3] [] [] t122757 = true := by
  dsimp only [t122757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159207_ok]
  decide +kernel
def t122756 : CertTree := (.branch false t159204 [(2,t159205),(8,t159206)])
theorem t122756_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,8,2,0,3] [] [] t122756 = true := by
  dsimp only [t122756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159204_ok,t159205_ok,t159206_ok]
  decide +kernel
def t122755 : CertTree := (.conflictDup 6 8 8 10)
theorem t122755_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,10,2,9,3] [] [] t122755 = true := by
  decide +kernel
def t122754 : CertTree := (.conflictDup 1 3 7 10)
theorem t122754_ok : checkTreeNode 11 72 11 [1,4,10,6,7,8,0,2,9,3] [] [] t122754 = true := by
  decide +kernel
def t122753 : CertTree := (.dual 2 [(1,p 0x839c18c6),(1,p 0x18c6)] [])
theorem t122753_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,0,2,9,3] [10] [] t122753 = true := by
  decide +kernel
def t122752 : CertTree := (.conflictDup 3 5 8 10)
theorem t122752_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,9,2,10,3] [] [] t122752 = true := by
  decide +kernel
def t122751 : CertTree := (.conflictDup 0 3 4 6)
theorem t122751_ok : checkTreeNode 11 72 11 [1,4,10,6,7,8,9,2,0,3] [] [] t122751 = true := by
  decide +kernel
def t122750 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122750_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,9,2,0,3] [10] [] t122750 = true := by
  decide +kernel
def t84121 : CertTree := (.advance 8 10 t122803)
theorem t84121_ok : checkTreeNode 11 72 10 [1,4,0,0,6,8,0,2,7,3] [] [] t84121 = true := by
  dsimp only [t84121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122803_ok]
  decide +kernel
def t84120 : CertTree := (.advance 8 10 t122802)
theorem t84120_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,0,2,7,3] [] [] t84120 = true := by
  dsimp only [t84120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122802_ok]
  decide +kernel
def t84119 : CertTree := (.branch false t122798 [(2,t122799),(3,t122800),(8,t122801)])
theorem t84119_ok : checkTreeNode 11 72 10 [1,4,0,0,6,8,7,2,0,3] [] [] t84119 = true := by
  dsimp only [t84119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122798_ok,t122799_ok,t122800_ok,t122801_ok]
  decide +kernel
def t84118 : CertTree := (.branch false t122794 [(2,t122795),(5,t122796),(8,t122797)])
theorem t84118_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,7,2,0,3] [] [] t84118 = true := by
  dsimp only [t84118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122794_ok,t122795_ok,t122796_ok,t122797_ok]
  decide +kernel
def t84117 : CertTree := (.branch false t122790 [(3,t122791),(5,t122792),(8,t122793)])
theorem t84117_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,7,2,0,3] [] [] t84117 = true := by
  dsimp only [t84117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122790_ok,t122791_ok,t122792_ok,t122793_ok]
  decide +kernel
def t84116 : CertTree := (.dual 10 [(1,p 0xd2c318818c2),(5,p 0x1218c6)] [])
theorem t84116_ok : checkTreeNode 11 72 10 [1,4,0,0,6,7,8,2,9,3] [] [] t84116 = true := by
  decide +kernel
def t84115 : CertTree := (.conflictDup 3 5 5 7)
theorem t84115_ok : checkTreeNode 11 72 10 [1,4,0,9,6,7,8,2,0,3] [] [] t84115 = true := by
  decide +kernel
def t84114 : CertTree := (.conflictDup 1 3 4 6)
theorem t84114_ok : checkTreeNode 11 72 10 [1,4,9,0,6,7,8,2,0,3] [] [] t84114 = true := by
  decide +kernel
def t84113 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t84113_ok : checkTreeNode 11 72 10 [1,4,0,0,6,7,8,2,0,3] [9] [] t84113 = true := by
  decide +kernel
def t84112 : CertTree := (.conflictDup 3 5 7 10)
theorem t84112_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,0,2,9,3] [] [] t84112 = true := by
  decide +kernel
def t84111 : CertTree := (.branch false t122787 [(2,t122788),(8,t122789)])
theorem t84111_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,9,2,0,3] [] [] t84111 = true := by
  dsimp only [t84111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122787_ok,t122788_ok,t122789_ok]
  decide +kernel
def t84110 : CertTree := (.conflictDup 1 3 4 6)
theorem t84110_ok : checkTreeNode 11 72 10 [1,4,9,8,6,7,0,2,0,3] [] [] t84110 = true := by
  decide +kernel
def t84109 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84109_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,0,2,0,3] [9] [] t84109 = true := by
  decide +kernel
def t84108 : CertTree := (.advance 6 8 t122786)
theorem t84108_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,8,2,9,3] [] [] t84108 = true := by
  dsimp only [t84108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122786_ok]
  decide +kernel
def t84107 : CertTree := (.advance 6 8 t122785)
theorem t84107_ok : checkTreeNode 11 72 10 [1,4,0,7,6,9,8,2,0,3] [] [] t84107 = true := by
  dsimp only [t84107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122785_ok]
  decide +kernel
def t84106 : CertTree := (.conflictDup 1 3 3 5)
theorem t84106_ok : checkTreeNode 11 72 10 [1,4,9,7,6,0,8,2,0,3] [] [] t84106 = true := by
  decide +kernel
def t84105 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t84105_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,8,2,0,3] [9] [] t84105 = true := by
  decide +kernel
def t84104 : CertTree := (.conflictDup 4 6 7 10)
theorem t84104_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,0,2,9,3] [] [] t84104 = true := by
  decide +kernel
def t84103 : CertTree := (.branch false t122782 [(2,t122783),(8,t122784)])
theorem t84103_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,9,2,0,3] [] [] t84103 = true := by
  dsimp only [t84103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122782_ok,t122783_ok,t122784_ok]
  decide +kernel
def t84102 : CertTree := (.conflictDup 0 3 4 6)
theorem t84102_ok : checkTreeNode 11 72 10 [1,4,9,7,6,8,0,2,0,3] [] [] t84102 = true := by
  decide +kernel
def t84101 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84101_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,0,2,0,3] [9] [] t84101 = true := by
  decide +kernel
def t84100 : CertTree := (.conflictDup 0 3 8 10)
theorem t84100_ok : checkTreeNode 11 72 10 [1,4,7,0,6,0,8,2,9,3] [] [] t84100 = true := by
  decide +kernel
def t84099 : CertTree := (.advance 6 8 t122781)
theorem t84099_ok : checkTreeNode 11 72 10 [1,4,7,0,6,9,8,2,0,3] [] [] t84099 = true := by
  dsimp only [t84099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122781_ok]
  decide +kernel
def t84098 : CertTree := (.advance 6 8 t122780)
theorem t84098_ok : checkTreeNode 11 72 10 [1,4,7,9,6,0,8,2,0,3] [] [] t84098 = true := by
  dsimp only [t84098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122780_ok]
  decide +kernel
def t84097 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t84097_ok : checkTreeNode 11 72 10 [1,4,7,0,6,0,8,2,0,3] [9] [] t84097 = true := by
  decide +kernel
def t84096 : CertTree := (.conflictDup 0 3 8 10)
theorem t84096_ok : checkTreeNode 11 72 10 [1,4,7,0,6,8,0,2,9,3] [] [] t84096 = true := by
  decide +kernel
def t84095 : CertTree := (.conflictDup 1 3 6 8)
theorem t84095_ok : checkTreeNode 11 72 10 [1,4,7,0,6,8,9,2,0,3] [] [] t84095 = true := by
  decide +kernel
def t84094 : CertTree := (.branch false t122777 [(6,t122778),(8,t122779)])
theorem t84094_ok : checkTreeNode 11 72 10 [1,4,7,9,6,8,0,2,0,3] [] [] t84094 = true := by
  dsimp only [t84094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122777_ok,t122778_ok,t122779_ok]
  decide +kernel
def t84093 : CertTree := (.dual 16 [(2,p 0x54a4a0a90730739468a41842082102),(1,p 0x2a52503c73982908)] [])
theorem t84093_ok : checkTreeNode 11 72 10 [1,4,7,0,6,8,0,2,0,3] [9] [] t84093 = true := by
  decide +kernel
def t84092 : CertTree := (.conflictDup 0 3 8 10)
theorem t84092_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,0,2,9,3] [] [] t84092 = true := by
  decide +kernel
def t84091 : CertTree := (.conflictDup 1 3 6 8)
theorem t84091_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,9,2,0,3] [] [] t84091 = true := by
  decide +kernel
def t84090 : CertTree := (.conflictDup 2 4 4 6)
theorem t84090_ok : checkTreeNode 11 72 10 [1,4,7,8,6,9,0,2,0,3] [] [] t84090 = true := by
  decide +kernel
def t84089 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t84089_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,0,2,0,3] [9] [] t84089 = true := by
  decide +kernel
def t84088 : CertTree := (.advance 8 10 t122776)
theorem t84088_ok : checkTreeNode 11 72 10 [1,4,0,6,0,8,0,2,7,3] [] [] t84088 = true := by
  dsimp only [t84088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122776_ok]
  decide +kernel
def t84087 : CertTree := (.advance 8 10 t122775)
theorem t84087_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,0,2,7,3] [] [] t84087 = true := by
  dsimp only [t84087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122775_ok]
  decide +kernel
def t84086 : CertTree := (.branch false t122771 [(2,t122772),(4,t122773),(8,t122774)])
theorem t84086_ok : checkTreeNode 11 72 10 [1,4,0,6,0,8,7,2,0,3] [] [] t84086 = true := by
  dsimp only [t84086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122771_ok,t122772_ok,t122773_ok,t122774_ok]
  decide +kernel
def t84085 : CertTree := (.branch false t122767 [(2,t122768),(5,t122769),(8,t122770)])
theorem t84085_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,7,2,0,3] [] [] t84085 = true := by
  dsimp only [t84085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122767_ok,t122768_ok,t122769_ok,t122770_ok]
  decide +kernel
def t84084 : CertTree := (.branch false t122763 [(4,t122764),(5,t122765),(8,t122766)])
theorem t84084_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,7,2,0,3] [] [] t84084 = true := by
  dsimp only [t84084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122763_ok,t122764_ok,t122765_ok,t122766_ok]
  decide +kernel
def t84083 : CertTree := (.conflictDup 6 8 8 10)
theorem t84083_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,9,2,8,3] [] [] t84083 = true := by
  decide +kernel
def t84082 : CertTree := (.advance 7 9 t122762)
theorem t84082_ok : checkTreeNode 11 72 10 [1,4,0,6,9,7,0,2,8,3] [] [] t84082 = true := by
  dsimp only [t84082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122762_ok]
  decide +kernel
def t84081 : CertTree := (.conflictDup 1 3 7 10)
theorem t84081_ok : checkTreeNode 11 72 10 [1,4,9,6,0,7,0,2,8,3] [] [] t84081 = true := by
  decide +kernel
def t84080 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t84080_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,0,2,8,3] [9] [] t84080 = true := by
  decide +kernel
def t84079 : CertTree := (.advance 6 8 t122761)
theorem t84079_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,8,2,9,3] [] [] t84079 = true := by
  dsimp only [t84079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122761_ok]
  decide +kernel
def t84078 : CertTree := (.conflictDup 3 5 5 7)
theorem t84078_ok : checkTreeNode 11 72 10 [1,4,0,6,9,7,8,2,0,3] [] [] t84078 = true := by
  decide +kernel
def t84077 : CertTree := (.conflictDup 2 4 5 7)
theorem t84077_ok : checkTreeNode 11 72 10 [1,4,9,6,0,7,8,2,0,3] [] [] t84077 = true := by
  decide +kernel
def t84076 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t84076_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,8,2,0,3] [9] [] t84076 = true := by
  decide +kernel
def t84075 : CertTree := (.conflictDup 3 5 7 10)
theorem t84075_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,0,2,9,3] [] [] t84075 = true := by
  decide +kernel
def t84074 : CertTree := (.branch false t122758 [(2,t122759),(8,t122760)])
theorem t84074_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,9,2,0,3] [] [] t84074 = true := by
  dsimp only [t84074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122758_ok,t122759_ok,t122760_ok]
  decide +kernel
def t84073 : CertTree := (.conflictDup 2 4 4 6)
theorem t84073_ok : checkTreeNode 11 72 10 [1,4,9,6,8,7,0,2,0,3] [] [] t84073 = true := by
  decide +kernel
def t84072 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84072_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,0,2,0,3] [9] [] t84072 = true := by
  decide +kernel
def t84071 : CertTree := (.conflictDup 1 3 8 10)
theorem t84071_ok : checkTreeNode 11 72 10 [1,4,8,6,0,7,0,2,9,3] [] [] t84071 = true := by
  decide +kernel
def t84070 : CertTree := (.conflictDup 1 4 5 8)
theorem t84070_ok : checkTreeNode 11 72 10 [1,4,8,6,0,7,9,2,0,3] [] [] t84070 = true := by
  decide +kernel
def t84069 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t84069_ok : checkTreeNode 11 72 10 [1,4,8,6,9,7,0,2,0,3] [] [] t84069 = true := by
  decide +kernel
def t84068 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t84068_ok : checkTreeNode 11 72 10 [1,4,8,6,0,7,0,2,0,3] [9] [] t84068 = true := by
  decide +kernel
def t84067 : CertTree := (.advance 6 8 t122757)
theorem t84067_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,8,2,9,3] [] [] t84067 = true := by
  dsimp only [t84067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122757_ok]
  decide +kernel
def t84066 : CertTree := (.advance 6 8 t122756)
theorem t84066_ok : checkTreeNode 11 72 10 [1,4,0,6,7,9,8,2,0,3] [] [] t84066 = true := by
  dsimp only [t84066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122756_ok]
  decide +kernel
def t84065 : CertTree := (.conflictDup 1 3 3 5)
theorem t84065_ok : checkTreeNode 11 72 10 [1,4,9,6,7,0,8,2,0,3] [] [] t84065 = true := by
  decide +kernel
def t84064 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t84064_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,8,2,0,3] [9] [] t84064 = true := by
  decide +kernel
def t84063 : CertTree := (.branch false t122753 [(2,t122754),(6,t122755)])
theorem t84063_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,0,2,9,3] [] [] t84063 = true := by
  dsimp only [t84063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122753_ok,t122754_ok,t122755_ok]
  decide +kernel
def t84062 : CertTree := (.branch false t122750 [(2,t122751),(8,t122752)])
theorem t84062_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,9,2,0,3] [] [] t84062 = true := by
  dsimp only [t84062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122750_ok,t122751_ok,t122752_ok]
  decide +kernel
def t84061 : CertTree := (.conflictDup 2 4 4 6)
theorem t84061_ok : checkTreeNode 11 72 10 [1,4,9,6,7,8,0,2,0,3] [] [] t84061 = true := by
  decide +kernel
def t84060 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84060_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,0,2,0,3] [9] [] t84060 = true := by
  decide +kernel
def t50091 : CertTree := (.conflictDup 6 8 8 10)
theorem t50091_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,8,2,7,3] [] [] t50091 = true := by
  decide +kernel
def t50090 : CertTree := (.advance 7 9 t84121)
theorem t50090_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,0,2,7,3] [] [] t50090 = true := by
  dsimp only [t50090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84121_ok]
  decide +kernel
def t50089 : CertTree := (.advance 7 9 t84120)
theorem t50089_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,0,2,7,3] [] [] t50089 = true := by
  dsimp only [t50089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84120_ok]
  decide +kernel
def t50088 : CertTree := (.conflictDup 1 3 7 10)
theorem t50088_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,0,2,7,3] [] [] t50088 = true := by
  decide +kernel
def t50087 : CertTree := (.dual 8 [(1,p 0x2668c628b1c318818c2),(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0x3cd18c51618c6)] [])
theorem t50087_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,0,2,7,3] [8] [] t50087 = true := by
  decide +kernel
def t50086 : CertTree := (.dual 4 [(1,p 0x78c628b1c318818c2),(1,p 0x18c61218c6),(1,p 0x2108)] [])
theorem t50086_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,7,2,8,3] [] [] t50086 = true := by
  decide +kernel
def t50085 : CertTree := (.advance 6 8 t84119)
theorem t50085_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,7,2,0,3] [] [] t50085 = true := by
  dsimp only [t50085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84119_ok]
  decide +kernel
def t50084 : CertTree := (.advance 6 8 t84118)
theorem t50084_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,7,2,0,3] [] [] t50084 = true := by
  dsimp only [t50084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84118_ok]
  decide +kernel
def t50083 : CertTree := (.advance 6 8 t84117)
theorem t50083_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,7,2,0,3] [] [] t50083 = true := by
  dsimp only [t50083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84117_ok]
  decide +kernel
def t50082 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t50082_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,7,2,0,3] [8] [] t50082 = true := by
  decide +kernel
def t50081 : CertTree := (.conflictDup 4 6 7 10)
theorem t50081_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,0,2,8,3] [] [] t50081 = true := by
  decide +kernel
def t50080 : CertTree := (.branch false t84113 [(2,t84114),(3,t84115),(8,t84116)])
theorem t50080_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,8,2,0,3] [] [] t50080 = true := by
  dsimp only [t50080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84113_ok,t84114_ok,t84115_ok,t84116_ok]
  decide +kernel
def t50079 : CertTree := (.branch false t84109 [(2,t84110),(6,t84111),(8,t84112)])
theorem t50079_ok : checkTreeNode 11 72 9 [1,4,0,8,6,7,0,2,0,3] [] [] t50079 = true := by
  dsimp only [t50079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84109_ok,t84110_ok,t84111_ok,t84112_ok]
  decide +kernel
def t50078 : CertTree := (.conflictDup 0 3 4 6)
theorem t50078_ok : checkTreeNode 11 72 9 [1,4,8,0,6,7,0,2,0,3] [] [] t50078 = true := by
  decide +kernel
def t50077 : CertTree := (.dual 10002 [(656,p 0xa94941528e610728f34518828c2),(164,p 0x54a4a0990730d1c318818c2),(983,p 0x15292810738b1c318818c2)] [])
theorem t50077_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,0,2,0,3] [8] [] t50077 = true := by
  decide +kernel
def t50076 : CertTree := (.conflictDup 3 5 7 10)
theorem t50076_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,0,2,8,3] [] [] t50076 = true := by
  decide +kernel
def t50075 : CertTree := (.branch false t84105 [(2,t84106),(5,t84107),(8,t84108)])
theorem t50075_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,8,2,0,3] [] [] t50075 = true := by
  dsimp only [t50075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84105_ok,t84106_ok,t84107_ok,t84108_ok]
  decide +kernel
def t50074 : CertTree := (.branch false t84101 [(2,t84102),(6,t84103),(8,t84104)])
theorem t50074_ok : checkTreeNode 11 72 9 [1,4,0,7,6,8,0,2,0,3] [] [] t50074 = true := by
  dsimp only [t50074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84101_ok,t84102_ok,t84103_ok,t84104_ok]
  decide +kernel
def t50073 : CertTree := (.conflictDup 0 3 3 5)
theorem t50073_ok : checkTreeNode 11 72 9 [1,4,8,7,6,0,0,2,0,3] [] [] t50073 = true := by
  decide +kernel
def t50072 : CertTree := (.dual 10003 [(1429,p 0xa94941544731431882c418820c2),(1428,p 0x94a4318c)] [])
theorem t50072_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,0,2,0,3] [8] [] t50072 = true := by
  decide +kernel
def t50071 : CertTree := (.conflictDup 1 3 8 10)
theorem t50071_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,0,2,8,3] [] [] t50071 = true := by
  decide +kernel
def t50070 : CertTree := (.branch false t84097 [(3,t84098),(5,t84099),(8,t84100)])
theorem t50070_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,8,2,0,3] [] [] t50070 = true := by
  dsimp only [t50070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84097_ok,t84098_ok,t84099_ok,t84100_ok]
  decide +kernel
def t50069 : CertTree := (.branch false t84093 [(3,t84094),(6,t84095),(8,t84096)])
theorem t50069_ok : checkTreeNode 11 72 9 [1,4,7,0,6,8,0,2,0,3] [] [] t50069 = true := by
  dsimp only [t50069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84093_ok,t84094_ok,t84095_ok,t84096_ok]
  decide +kernel
def t50068 : CertTree := (.branch false t84089 [(5,t84090),(6,t84091),(8,t84092)])
theorem t50068_ok : checkTreeNode 11 72 9 [1,4,7,8,6,0,0,2,0,3] [] [] t50068 = true := by
  dsimp only [t50068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84089_ok,t84090_ok,t84091_ok,t84092_ok]
  decide +kernel
def t50067 : CertTree := (.dual 8 [(1,p 0xa94941544731468a41842082102),(1,p 0x14948f3463142108)] [])
theorem t50067_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,0,2,0,3] [8] [] t50067 = true := by
  decide +kernel
def t50066 : CertTree := (.conflictDup 6 8 8 10)
theorem t50066_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,8,2,7,3] [] [] t50066 = true := by
  decide +kernel
def t50065 : CertTree := (.advance 7 9 t84088)
theorem t50065_ok : checkTreeNode 11 72 9 [1,4,0,6,0,8,0,2,7,3] [] [] t50065 = true := by
  dsimp only [t50065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84088_ok]
  decide +kernel
def t50064 : CertTree := (.advance 7 9 t84087)
theorem t50064_ok : checkTreeNode 11 72 9 [1,4,0,6,8,0,0,2,7,3] [] [] t50064 = true := by
  dsimp only [t50064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84087_ok]
  decide +kernel
def t50063 : CertTree := (.conflictDup 1 3 7 10)
theorem t50063_ok : checkTreeNode 11 72 9 [1,4,8,6,0,0,0,2,7,3] [] [] t50063 = true := by
  decide +kernel
def t50062 : CertTree := (.dual 10004 [(78,p 0x2aaa6494834618828c2),(310,p 0x2a99e31482c418820c2),(620,p 0x2a99a31482c418820c2),(310,p 0x2a89a31482c418820c2),(232,p 0x3cd34629020c6),(698,p 0x6962948)] [])
theorem t50062_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,0,2,7,3] [8] [] t50062 = true := by
  decide +kernel
def t50061 : CertTree := (.dual 10002 [(1429,p 0x896294824418820c2),(1428,p 0x34529418c6),(4286,p 0x1a294a),(1428,p 0x294a)] [])
theorem t50061_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,7,2,8,3] [] [] t50061 = true := by
  decide +kernel
def t50060 : CertTree := (.advance 6 8 t84086)
theorem t50060_ok : checkTreeNode 11 72 9 [1,4,0,6,0,8,7,2,0,3] [] [] t50060 = true := by
  dsimp only [t50060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84086_ok]
  decide +kernel
def t50059 : CertTree := (.advance 6 8 t84085)
theorem t50059_ok : checkTreeNode 11 72 9 [1,4,0,6,8,0,7,2,0,3] [] [] t50059 = true := by
  dsimp only [t50059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84085_ok]
  decide +kernel
def t50058 : CertTree := (.advance 6 8 t84084)
theorem t50058_ok : checkTreeNode 11 72 9 [1,4,8,6,0,0,7,2,0,3] [] [] t50058 = true := by
  dsimp only [t50058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84084_ok]
  decide +kernel
def t50057 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t50057_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,7,2,0,3] [8] [] t50057 = true := by
  decide +kernel
def t50056 : CertTree := (.branch false t84080 [(2,t84081),(4,t84082),(6,t84083)])
theorem t50056_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,0,2,8,3] [] [] t50056 = true := by
  dsimp only [t50056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84080_ok,t84081_ok,t84082_ok,t84083_ok]
  decide +kernel
def t50055 : CertTree := (.branch false t84076 [(2,t84077),(4,t84078),(8,t84079)])
theorem t50055_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,8,2,0,3] [] [] t50055 = true := by
  dsimp only [t50055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84076_ok,t84077_ok,t84078_ok,t84079_ok]
  decide +kernel
def t50054 : CertTree := (.branch false t84072 [(2,t84073),(6,t84074),(8,t84075)])
theorem t50054_ok : checkTreeNode 11 72 9 [1,4,0,6,8,7,0,2,0,3] [] [] t50054 = true := by
  dsimp only [t50054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84072_ok,t84073_ok,t84074_ok,t84075_ok]
  decide +kernel
def t50053 : CertTree := (.branch false t84068 [(4,t84069),(6,t84070),(8,t84071)])
theorem t50053_ok : checkTreeNode 11 72 9 [1,4,8,6,0,7,0,2,0,3] [] [] t50053 = true := by
  dsimp only [t50053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84068_ok,t84069_ok,t84070_ok,t84071_ok]
  decide +kernel
def t50052 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t50052_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,0,2,0,3] [8] [] t50052 = true := by
  decide +kernel
def t50051 : CertTree := (.conflictDup 3 5 7 10)
theorem t50051_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,0,2,8,3] [] [] t50051 = true := by
  decide +kernel
def t50050 : CertTree := (.branch false t84064 [(2,t84065),(5,t84066),(8,t84067)])
theorem t50050_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,8,2,0,3] [] [] t50050 = true := by
  dsimp only [t50050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84064_ok,t84065_ok,t84066_ok,t84067_ok]
  decide +kernel
def t50049 : CertTree := (.branch false t84060 [(2,t84061),(6,t84062),(8,t84063)])
theorem t50049_ok : checkTreeNode 11 72 9 [1,4,0,6,7,8,0,2,0,3] [] [] t50049 = true := by
  dsimp only [t50049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84060_ok,t84061_ok,t84062_ok,t84063_ok]
  decide +kernel
def t50048 : CertTree := (.conflictDup 0 3 3 5)
theorem t50048_ok : checkTreeNode 11 72 9 [1,4,8,6,7,0,0,2,0,3] [] [] t50048 = true := by
  decide +kernel
def t50047 : CertTree := (.dual 7 [(1,p 0xa94941544731431882c418820c2)] [])
theorem t50047_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,0,2,0,3] [8] [] t50047 = true := by
  decide +kernel
def t25592 : CertTree := (.branch false t50087 [(2,t50088),(3,t50089),(5,t50090),(6,t50091)])
theorem t25592_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,0,2,7,3] [] [] t25592 = true := by
  dsimp only [t25592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50087_ok,t50088_ok,t50089_ok,t50090_ok,t50091_ok]
  decide +kernel
def t25591 : CertTree := (.branch false t50082 [(2,t50083),(3,t50084),(5,t50085),(8,t50086)])
theorem t25591_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,7,2,0,3] [] [] t25591 = true := by
  dsimp only [t25591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50082_ok,t50083_ok,t50084_ok,t50085_ok,t50086_ok]
  decide +kernel
def t25590 : CertTree := (.branch false t50077 [(2,t50078),(3,t50079),(6,t50080),(8,t50081)])
theorem t25590_ok : checkTreeNode 11 72 8 [1,4,0,0,6,7,0,2,0,3] [] [] t25590 = true := by
  dsimp only [t25590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50077_ok,t50078_ok,t50079_ok,t50080_ok,t50081_ok]
  decide +kernel
def t25589 : CertTree := (.branch false t50072 [(2,t50073),(5,t50074),(6,t50075),(8,t50076)])
theorem t25589_ok : checkTreeNode 11 72 8 [1,4,0,7,6,0,0,2,0,3] [] [] t25589 = true := by
  dsimp only [t25589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50072_ok,t50073_ok,t50074_ok,t50075_ok,t50076_ok]
  decide +kernel
def t25588 : CertTree := (.branch false t50067 [(3,t50068),(5,t50069),(6,t50070),(8,t50071)])
theorem t25588_ok : checkTreeNode 11 72 8 [1,4,7,0,6,0,0,2,0,3] [] [] t25588 = true := by
  dsimp only [t25588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50067_ok,t50068_ok,t50069_ok,t50070_ok,t50071_ok]
  decide +kernel
def t25587 : CertTree := (.dual 10001 [(695,p 0x1529282a890628f2c518828c2),(193,p 0x1529282a890628d1c318818c2),(965,p 0x1529282268c628b1c318818c2),(271,p 0x2a4a503cd18c51618c6)] [])
theorem t25587_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,0,2,0,3] [7] [] t25587 = true := by
  decide +kernel
def t25586 : CertTree := (.branch false t50062 [(2,t50063),(4,t50064),(5,t50065),(6,t50066)])
theorem t25586_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,0,2,7,3] [] [] t25586 = true := by
  dsimp only [t25586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50062_ok,t50063_ok,t50064_ok,t50065_ok,t50066_ok]
  decide +kernel
def t25585 : CertTree := (.branch false t50057 [(2,t50058),(4,t50059),(5,t50060),(8,t50061)])
theorem t25585_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,7,2,0,3] [] [] t25585 = true := by
  dsimp only [t25585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50057_ok,t50058_ok,t50059_ok,t50060_ok,t50061_ok]
  decide +kernel
def t25584 : CertTree := (.branch false t50052 [(2,t50053),(4,t50054),(6,t50055),(8,t50056)])
theorem t25584_ok : checkTreeNode 11 72 8 [1,4,0,6,0,7,0,2,0,3] [] [] t25584 = true := by
  dsimp only [t25584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50052_ok,t50053_ok,t50054_ok,t50055_ok,t50056_ok]
  decide +kernel
def t25583 : CertTree := (.branch false t50047 [(2,t50048),(5,t50049),(6,t50050),(8,t50051)])
theorem t25583_ok : checkTreeNode 11 72 8 [1,4,0,6,7,0,0,2,0,3] [] [] t25583 = true := by
  dsimp only [t25583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50047_ok,t50048_ok,t50049_ok,t50050_ok,t50051_ok]
  decide +kernel
def t25582 : CertTree := (.dual 4 [(1,p 0x2a52504513452902946)] [])
theorem t25582_ok : checkTreeNode 11 72 8 [1,4,7,6,0,0,0,2,0,3] [] [] t25582 = true := by
  decide +kernel
def t25581 : CertTree := (.dual 7 [(1,p 0x1529282a89e31482c418820c2)] [])
theorem t25581_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,0,2,0,3] [7] [] t25581 = true := by
  decide +kernel
def t10376 : CertTree := (.branch false t25587 [(2,t25588),(3,t25589),(5,t25590),(6,t25591),(8,t25592)])
theorem t10376_ok : checkTreeNode 11 72 7 [1,4,0,0,6,0,0,2,0,3] [] [] t10376 = true := by
  dsimp only [t10376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25587_ok,t25588_ok,t25589_ok,t25590_ok,t25591_ok,t25592_ok]
  decide +kernel
def t10375 : CertTree := (.branch false t25581 [(2,t25582),(4,t25583),(5,t25584),(6,t25585),(8,t25586)])
theorem t10375_ok : checkTreeNode 11 72 7 [1,4,0,6,0,0,0,2,0,3] [] [] t10375 = true := by
  dsimp only [t10375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25581_ok,t25582_ok,t25583_ok,t25584_ok,t25585_ok,t25586_ok]
  decide +kernel
end Pure11L72
