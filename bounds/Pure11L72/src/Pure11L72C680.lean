import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228750 : CertTree := (.conflictDup 3 7 7 10)
theorem t228750_ok : checkTreeNode 11 72 17 [1,3,10,11,9,6,2,16,7,5] [] [] t228750 = true := by
  decide +kernel
def t228749 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t228749_ok : checkTreeNode 11 72 17 [1,3,10,11,9,6,2,0,7,5] [16] [] t228749 = true := by
  decide +kernel
def t226295 : CertTree := (.conflictDup 0 4 7 10)
theorem t226295_ok : checkTreeNode 11 72 16 [1,3,10,12,7,9,2,6,15,5] [] [] t226295 = true := by
  decide +kernel
def t226294 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t226294_ok : checkTreeNode 11 72 16 [1,3,10,12,7,9,2,6,0,5] [15] [] t226294 = true := by
  decide +kernel
def t226293 : CertTree := (.branch false t228749 [(7,t228750)])
theorem t226293_ok : checkTreeNode 11 72 16 [1,3,10,11,9,6,2,0,7,5] [] [] t226293 = true := by
  dsimp only [t226293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228749_ok,t228750_ok]
  decide +kernel
def t221384 : CertTree := (.branch false t226294 [(8,t226295)])
theorem t221384_ok : checkTreeNode 11 72 15 [1,3,10,12,7,9,2,6,0,5] [] [] t221384 = true := by
  dsimp only [t221384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226294_ok,t226295_ok]
  decide +kernel
def t221383 : CertTree := (.advance 4 6 t226293)
theorem t221383_ok : checkTreeNode 11 72 15 [1,3,10,11,9,6,2,0,7,5] [] [] t221383 = true := by
  dsimp only [t221383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226293_ok]
  decide +kernel
def t210063 : CertTree := (.advance 0 3 t221384)
theorem t210063_ok : checkTreeNode 11 72 14 [1,3,10,12,7,9,2,6,0,5] [] [] t210063 = true := by
  dsimp only [t210063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221384_ok]
  decide +kernel
def t210062 : CertTree := (.advance 0 3 t221383)
theorem t210062_ok : checkTreeNode 11 72 14 [1,3,10,11,9,6,2,0,7,5] [] [] t210062 = true := by
  dsimp only [t210062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221383_ok]
  decide +kernel
def t210061 : CertTree := (.conflictDup 3 6 7 10)
theorem t210061_ok : checkTreeNode 11 72 14 [1,3,11,9,10,6,2,13,7,5] [] [] t210061 = true := by
  decide +kernel
def t210060 : CertTree := (.dual 12 [(1,p 0x1529071483094144208)] [])
theorem t210060_ok : checkTreeNode 11 72 14 [1,3,11,9,10,6,2,0,7,5] [13] [] t210060 = true := by
  decide +kernel
def t188099 : CertTree := (.conflictDup 4 6 8 10)
theorem t188099_ok : checkTreeNode 11 72 13 [1,3,0,11,10,7,2,6,12,5] [] [] t188099 = true := by
  decide +kernel
def t188098 : CertTree := (.conflictDup 1 3 5 8)
theorem t188098_ok : checkTreeNode 11 72 13 [1,3,12,11,10,7,2,6,0,5] [] [] t188098 = true := by
  decide +kernel
def t188097 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188097_ok : checkTreeNode 11 72 13 [1,3,0,11,10,7,2,6,0,5] [12] [] t188097 = true := by
  decide +kernel
def t188096 : CertTree := (.conflictDup 4 6 7 9)
theorem t188096_ok : checkTreeNode 11 72 13 [1,3,0,10,11,7,2,6,12,5] [] [] t188096 = true := by
  decide +kernel
def t188095 : CertTree := (.conflictDup 1 3 5 8)
theorem t188095_ok : checkTreeNode 11 72 13 [1,3,12,10,11,7,2,6,0,5] [] [] t188095 = true := by
  decide +kernel
def t188094 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188094_ok : checkTreeNode 11 72 13 [1,3,0,10,11,7,2,6,0,5] [12] [] t188094 = true := by
  decide +kernel
def t188093 : CertTree := (.conflictDup 5 8 8 10)
theorem t188093_ok : checkTreeNode 11 72 13 [1,3,10,0,7,9,2,6,12,5] [] [] t188093 = true := by
  decide +kernel
def t188092 : CertTree := (.advance 1 3 t210063)
theorem t188092_ok : checkTreeNode 11 72 13 [1,3,10,12,7,9,2,6,0,5] [] [] t188092 = true := by
  dsimp only [t188092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210063_ok]
  decide +kernel
def t188091 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t188091_ok : checkTreeNode 11 72 13 [1,3,10,0,7,9,2,6,0,5] [12] [] t188091 = true := by
  decide +kernel
def t188090 : CertTree := (.conflictDup 4 6 7 10)
theorem t188090_ok : checkTreeNode 11 72 13 [1,3,0,7,12,9,2,6,10,5] [] [] t188090 = true := by
  decide +kernel
def t188089 : CertTree := (.conflictDup 1 3 8 10)
theorem t188089_ok : checkTreeNode 11 72 13 [1,3,12,7,0,9,2,6,10,5] [] [] t188089 = true := by
  decide +kernel
def t188088 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188088_ok : checkTreeNode 11 72 13 [1,3,0,7,0,9,2,6,10,5] [12] [] t188088 = true := by
  decide +kernel
def t188087 : CertTree := (.advance 1 3 t210062)
theorem t188087_ok : checkTreeNode 11 72 13 [1,3,10,11,9,6,2,0,7,5] [] [] t188087 = true := by
  dsimp only [t188087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210062_ok]
  decide +kernel
def t188086 : CertTree := (.branch false t210060 [(7,t210061)])
theorem t188086_ok : checkTreeNode 11 72 13 [1,3,11,9,10,6,2,0,7,5] [] [] t188086 = true := by
  dsimp only [t188086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210060_ok,t210061_ok]
  decide +kernel
def t188085 : CertTree := (.conflictDup 3 5 6 9)
theorem t188085_ok : checkTreeNode 11 72 13 [1,3,0,11,10,6,2,7,12,5] [] [] t188085 = true := by
  decide +kernel
def t188084 : CertTree := (.conflictDup 1 3 5 8)
theorem t188084_ok : checkTreeNode 11 72 13 [1,3,12,11,10,6,2,7,0,5] [] [] t188084 = true := by
  decide +kernel
def t188083 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188083_ok : checkTreeNode 11 72 13 [1,3,0,11,10,6,2,7,0,5] [12] [] t188083 = true := by
  decide +kernel
def t188082 : CertTree := (.conflictDup 4 6 8 10)
theorem t188082_ok : checkTreeNode 11 72 13 [1,3,0,10,11,6,2,7,12,5] [] [] t188082 = true := by
  decide +kernel
def t188081 : CertTree := (.conflictDup 1 3 5 8)
theorem t188081_ok : checkTreeNode 11 72 13 [1,3,12,10,11,6,2,7,0,5] [] [] t188081 = true := by
  decide +kernel
def t188080 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188080_ok : checkTreeNode 11 72 13 [1,3,0,10,11,6,2,7,0,5] [12] [] t188080 = true := by
  decide +kernel
def t188079 : CertTree := (.conflictDup 3 5 7 9)
theorem t188079_ok : checkTreeNode 11 72 13 [1,3,0,7,12,6,2,9,10,5] [] [] t188079 = true := by
  decide +kernel
def t188078 : CertTree := (.conflictDup 1 3 8 10)
theorem t188078_ok : checkTreeNode 11 72 13 [1,3,12,7,0,6,2,9,10,5] [] [] t188078 = true := by
  decide +kernel
def t188077 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188077_ok : checkTreeNode 11 72 13 [1,3,0,7,0,6,2,9,10,5] [12] [] t188077 = true := by
  decide +kernel
def t157489 : CertTree := (.conflictDup 5 7 7 9)
theorem t157489_ok : checkTreeNode 11 72 12 [1,3,0,10,9,11,2,6,7,5] [] [] t157489 = true := by
  decide +kernel
def t157488 : CertTree := (.conflictDup 0 3 6 9)
theorem t157488_ok : checkTreeNode 11 72 12 [1,3,11,10,9,0,2,6,7,5] [] [] t157488 = true := by
  decide +kernel
def t157487 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157487_ok : checkTreeNode 11 72 12 [1,3,0,10,9,0,2,6,7,5] [11] [] t157487 = true := by
  decide +kernel
def t157486 : CertTree := (.conflictDup 5 7 7 9)
theorem t157486_ok : checkTreeNode 11 72 12 [1,3,0,9,10,11,2,6,7,5] [] [] t157486 = true := by
  decide +kernel
def t157485 : CertTree := (.conflictDup 2 4 6 10)
theorem t157485_ok : checkTreeNode 11 72 12 [1,3,11,9,10,0,2,6,7,5] [] [] t157485 = true := by
  decide +kernel
def t157484 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157484_ok : checkTreeNode 11 72 12 [1,3,0,9,10,0,2,6,7,5] [11] [] t157484 = true := by
  decide +kernel
def t157483 : CertTree := (.conflictDup 4 6 7 9)
theorem t157483_ok : checkTreeNode 11 72 12 [1,3,0,0,10,7,2,6,11,5] [] [] t157483 = true := by
  decide +kernel
def t157482 : CertTree := (.branch false t188097 [(2,t188098),(8,t188099)])
theorem t157482_ok : checkTreeNode 11 72 12 [1,3,0,11,10,7,2,6,0,5] [] [] t157482 = true := by
  dsimp only [t157482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188097_ok,t188098_ok,t188099_ok]
  decide +kernel
def t157481 : CertTree := (.conflictDup 0 3 5 8)
theorem t157481_ok : checkTreeNode 11 72 12 [1,3,11,0,10,7,2,6,0,5] [] [] t157481 = true := by
  decide +kernel
def t157480 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t157480_ok : checkTreeNode 11 72 12 [1,3,0,0,10,7,2,6,0,5] [11] [] t157480 = true := by
  decide +kernel
def t157479 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t157479_ok : checkTreeNode 11 72 12 [1,3,0,10,0,7,2,6,11,5] [] [] t157479 = true := by
  decide +kernel
def t157478 : CertTree := (.branch false t188094 [(2,t188095),(8,t188096)])
theorem t157478_ok : checkTreeNode 11 72 12 [1,3,0,10,11,7,2,6,0,5] [] [] t157478 = true := by
  dsimp only [t157478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188094_ok,t188095_ok,t188096_ok]
  decide +kernel
def t157477 : CertTree := (.conflictDup 0 3 5 8)
theorem t157477_ok : checkTreeNode 11 72 12 [1,3,11,10,0,7,2,6,0,5] [] [] t157477 = true := by
  decide +kernel
def t157476 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t157476_ok : checkTreeNode 11 72 12 [1,3,0,10,0,7,2,6,0,5] [11] [] t157476 = true := by
  decide +kernel
def t157475 : CertTree := (.branch false t188091 [(3,t188092),(8,t188093)])
theorem t157475_ok : checkTreeNode 11 72 12 [1,3,10,0,7,9,2,6,0,5] [] [] t157475 = true := by
  dsimp only [t157475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188091_ok,t188092_ok,t188093_ok]
  decide +kernel
def t157474 : CertTree := (.conflictDup 3 5 8 10)
theorem t157474_ok : checkTreeNode 11 72 12 [1,3,0,9,7,10,2,6,11,5] [] [] t157474 = true := by
  decide +kernel
def t157473 : CertTree := (.dual 6 [(1,p 0x54a4a0524e)] [])
theorem t157473_ok : checkTreeNode 11 72 12 [1,3,11,9,7,10,2,6,0,5] [] [] t157473 = true := by
  decide +kernel
def t157472 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t157472_ok : checkTreeNode 11 72 12 [1,3,0,9,7,10,2,6,0,5] [11] [] t157472 = true := by
  decide +kernel
def t157471 : CertTree := (.conflictDup 3 5 8 10)
theorem t157471_ok : checkTreeNode 11 72 12 [1,3,10,9,7,0,2,6,11,5] [] [] t157471 = true := by
  decide +kernel
def t157470 : CertTree := (.conflictDup 2 4 5 8)
theorem t157470_ok : checkTreeNode 11 72 12 [1,3,10,9,7,11,2,6,0,5] [] [] t157470 = true := by
  decide +kernel
def t157469 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157469_ok : checkTreeNode 11 72 12 [1,3,10,9,7,0,2,6,0,5] [11] [] t157469 = true := by
  decide +kernel
def t157468 : CertTree := (.conflictDup 4 6 6 9)
theorem t157468_ok : checkTreeNode 11 72 12 [1,3,9,0,7,11,2,6,10,5] [] [] t157468 = true := by
  decide +kernel
def t157467 : CertTree := (.conflictDup 1 4 6 10)
theorem t157467_ok : checkTreeNode 11 72 12 [1,3,9,11,7,0,2,6,10,5] [] [] t157467 = true := by
  decide +kernel
def t157466 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t157466_ok : checkTreeNode 11 72 12 [1,3,9,0,7,0,2,6,10,5] [11] [] t157466 = true := by
  decide +kernel
def t157465 : CertTree := (.conflictDup 1 4 7 10)
theorem t157465_ok : checkTreeNode 11 72 12 [1,3,9,10,7,0,2,6,11,5] [] [] t157465 = true := by
  decide +kernel
def t157464 : CertTree := (.conflictDup 2 4 5 8)
theorem t157464_ok : checkTreeNode 11 72 12 [1,3,9,10,7,11,2,6,0,5] [] [] t157464 = true := by
  decide +kernel
def t157463 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157463_ok : checkTreeNode 11 72 12 [1,3,9,10,7,0,2,6,0,5] [11] [] t157463 = true := by
  decide +kernel
def t157462 : CertTree := (.conflictDup 3 5 5 8)
theorem t157462_ok : checkTreeNode 11 72 12 [1,3,0,7,11,10,2,6,9,5] [] [] t157462 = true := by
  decide +kernel
def t157461 : CertTree := (.conflictDup 1 3 8 10)
theorem t157461_ok : checkTreeNode 11 72 12 [1,3,11,7,0,10,2,6,9,5] [] [] t157461 = true := by
  decide +kernel
def t157460 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157460_ok : checkTreeNode 11 72 12 [1,3,0,7,0,10,2,6,9,5] [11] [] t157460 = true := by
  decide +kernel
def t157459 : CertTree := (.branch false t188088 [(2,t188089),(4,t188090)])
theorem t157459_ok : checkTreeNode 11 72 12 [1,3,0,7,0,9,2,6,10,5] [] [] t157459 = true := by
  dsimp only [t157459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188088_ok,t188089_ok,t188090_ok]
  decide +kernel
def t157458 : CertTree := (.conflictDup 3 5 8 10)
theorem t157458_ok : checkTreeNode 11 72 12 [1,3,0,7,9,10,2,6,11,5] [] [] t157458 = true := by
  decide +kernel
def t157457 : CertTree := (.conflictDup 2 4 5 8)
theorem t157457_ok : checkTreeNode 11 72 12 [1,3,11,7,9,10,2,6,0,5] [] [] t157457 = true := by
  decide +kernel
def t157456 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t157456_ok : checkTreeNode 11 72 12 [1,3,0,7,9,10,2,6,0,5] [11] [] t157456 = true := by
  decide +kernel
def t157455 : CertTree := (.conflictDup 3 5 8 10)
theorem t157455_ok : checkTreeNode 11 72 12 [1,3,10,7,9,0,2,6,11,5] [] [] t157455 = true := by
  decide +kernel
def t157454 : CertTree := (.conflictDup 1 3 5 7)
theorem t157454_ok : checkTreeNode 11 72 12 [1,3,10,7,9,11,2,6,0,5] [] [] t157454 = true := by
  decide +kernel
def t157453 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157453_ok : checkTreeNode 11 72 12 [1,3,10,7,9,0,2,6,0,5] [11] [] t157453 = true := by
  decide +kernel
def t157452 : CertTree := (.conflictDup 2 4 8 10)
theorem t157452_ok : checkTreeNode 11 72 12 [1,3,9,7,10,0,2,6,11,5] [] [] t157452 = true := by
  decide +kernel
def t157451 : CertTree := (.conflictDup 1 4 5 8)
theorem t157451_ok : checkTreeNode 11 72 12 [1,3,9,7,10,11,2,6,0,5] [] [] t157451 = true := by
  decide +kernel
def t157450 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157450_ok : checkTreeNode 11 72 12 [1,3,9,7,10,0,2,6,0,5] [11] [] t157450 = true := by
  decide +kernel
def t157449 : CertTree := (.conflictDup 3 6 6 10)
theorem t157449_ok : checkTreeNode 11 72 12 [1,3,0,10,9,6,2,11,7,5] [] [] t157449 = true := by
  decide +kernel
def t157448 : CertTree := (.conflictDup 0 3 4 6)
theorem t157448_ok : checkTreeNode 11 72 12 [1,3,11,10,9,6,2,0,7,5] [] [] t157448 = true := by
  decide +kernel
def t157447 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t157447_ok : checkTreeNode 11 72 12 [1,3,0,10,9,6,2,0,7,5] [11] [] t157447 = true := by
  decide +kernel
def t157446 : CertTree := (.conflictDup 1 3 6 8)
theorem t157446_ok : checkTreeNode 11 72 12 [1,3,10,0,9,6,2,11,7,5] [] [] t157446 = true := by
  decide +kernel
def t157445 : CertTree := (.advance 8 10 t188087)
theorem t157445_ok : checkTreeNode 11 72 12 [1,3,10,11,9,6,2,0,7,5] [] [] t157445 = true := by
  dsimp only [t157445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188087_ok]
  decide +kernel
def t157444 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t157444_ok : checkTreeNode 11 72 12 [1,3,10,0,9,6,2,0,7,5] [11] [] t157444 = true := by
  decide +kernel
def t157443 : CertTree := (.conflictDup 4 7 7 9)
theorem t157443_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,2,11,7,5] [] [] t157443 = true := by
  decide +kernel
def t157442 : CertTree := (.advance 8 10 t188086)
theorem t157442_ok : checkTreeNode 11 72 12 [1,3,11,9,10,6,2,0,7,5] [] [] t157442 = true := by
  dsimp only [t157442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188086_ok]
  decide +kernel
def t157441 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t157441_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,2,0,7,5] [11] [] t157441 = true := by
  decide +kernel
def t157440 : CertTree := (.conflictDup 0 4 7 10)
theorem t157440_ok : checkTreeNode 11 72 12 [1,3,10,9,0,6,2,11,7,5] [] [] t157440 = true := by
  decide +kernel
def t157439 : CertTree := (.conflictDup 2 4 4 7)
theorem t157439_ok : checkTreeNode 11 72 12 [1,3,10,9,11,6,2,0,7,5] [] [] t157439 = true := by
  decide +kernel
def t157438 : CertTree := (.dual 10 [(1,p 0x54a41c520c4472903146),(1,p 0x294a)] [])
theorem t157438_ok : checkTreeNode 11 72 12 [1,3,10,9,0,6,2,0,7,5] [11] [] t157438 = true := by
  decide +kernel
def t157437 : CertTree := (.conflictDup 4 6 8 10)
theorem t157437_ok : checkTreeNode 11 72 12 [1,3,0,0,10,6,2,7,11,5] [] [] t157437 = true := by
  decide +kernel
def t157436 : CertTree := (.branch false t188083 [(2,t188084),(8,t188085)])
theorem t157436_ok : checkTreeNode 11 72 12 [1,3,0,11,10,6,2,7,0,5] [] [] t157436 = true := by
  dsimp only [t157436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188083_ok,t188084_ok,t188085_ok]
  decide +kernel
def t157435 : CertTree := (.conflictDup 0 3 5 8)
theorem t157435_ok : checkTreeNode 11 72 12 [1,3,11,0,10,6,2,7,0,5] [] [] t157435 = true := by
  decide +kernel
def t157434 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t157434_ok : checkTreeNode 11 72 12 [1,3,0,0,10,6,2,7,0,5] [11] [] t157434 = true := by
  decide +kernel
def t157433 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t157433_ok : checkTreeNode 11 72 12 [1,3,0,10,0,6,2,7,11,5] [] [] t157433 = true := by
  decide +kernel
def t157432 : CertTree := (.branch false t188080 [(2,t188081),(8,t188082)])
theorem t157432_ok : checkTreeNode 11 72 12 [1,3,0,10,11,6,2,7,0,5] [] [] t157432 = true := by
  dsimp only [t157432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188080_ok,t188081_ok,t188082_ok]
  decide +kernel
def t157431 : CertTree := (.conflictDup 0 3 5 8)
theorem t157431_ok : checkTreeNode 11 72 12 [1,3,11,10,0,6,2,7,0,5] [] [] t157431 = true := by
  decide +kernel
def t157430 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t157430_ok : checkTreeNode 11 72 12 [1,3,0,10,0,6,2,7,0,5] [11] [] t157430 = true := by
  decide +kernel
def t157429 : CertTree := (.conflictDup 3 6 7 10)
theorem t157429_ok : checkTreeNode 11 72 12 [1,3,0,11,7,6,2,10,9,5] [] [] t157429 = true := by
  decide +kernel
def t157428 : CertTree := (.conflictDup 1 3 8 10)
theorem t157428_ok : checkTreeNode 11 72 12 [1,3,11,0,7,6,2,10,9,5] [] [] t157428 = true := by
  decide +kernel
def t157427 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t157427_ok : checkTreeNode 11 72 12 [1,3,0,0,7,6,2,10,9,5] [11] [] t157427 = true := by
  decide +kernel
def t157426 : CertTree := (.conflictDup 3 7 7 10)
theorem t157426_ok : checkTreeNode 11 72 12 [1,3,0,10,7,6,2,11,9,5] [] [] t157426 = true := by
  decide +kernel
def t157425 : CertTree := (.conflictDup 1 3 8 10)
theorem t157425_ok : checkTreeNode 11 72 12 [1,3,11,10,7,6,2,0,9,5] [] [] t157425 = true := by
  decide +kernel
def t157424 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157424_ok : checkTreeNode 11 72 12 [1,3,0,10,7,6,2,0,9,5] [11] [] t157424 = true := by
  decide +kernel
def t157423 : CertTree := (.conflictDup 3 5 8 10)
theorem t157423_ok : checkTreeNode 11 72 12 [1,3,0,9,7,6,2,10,11,5] [] [] t157423 = true := by
  decide +kernel
def t157422 : CertTree := (.conflictDup 0 3 4 7)
theorem t157422_ok : checkTreeNode 11 72 12 [1,3,11,9,7,6,2,10,0,5] [] [] t157422 = true := by
  decide +kernel
def t157421 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t157421_ok : checkTreeNode 11 72 12 [1,3,0,9,7,6,2,10,0,5] [11] [] t157421 = true := by
  decide +kernel
def t157420 : CertTree := (.conflictDup 3 6 7 10)
theorem t157420_ok : checkTreeNode 11 72 12 [1,3,0,7,11,6,2,10,9,5] [] [] t157420 = true := by
  decide +kernel
def t157419 : CertTree := (.conflictDup 1 3 8 10)
theorem t157419_ok : checkTreeNode 11 72 12 [1,3,11,7,0,6,2,10,9,5] [] [] t157419 = true := by
  decide +kernel
def t157418 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157418_ok : checkTreeNode 11 72 12 [1,3,0,7,0,6,2,10,9,5] [11] [] t157418 = true := by
  decide +kernel
def t157417 : CertTree := (.conflictDup 3 7 7 10)
theorem t157417_ok : checkTreeNode 11 72 12 [1,3,0,7,10,6,2,11,9,5] [] [] t157417 = true := by
  decide +kernel
def t157416 : CertTree := (.conflictDup 1 3 8 10)
theorem t157416_ok : checkTreeNode 11 72 12 [1,3,11,7,10,6,2,0,9,5] [] [] t157416 = true := by
  decide +kernel
def t157415 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157415_ok : checkTreeNode 11 72 12 [1,3,0,7,10,6,2,0,9,5] [11] [] t157415 = true := by
  decide +kernel
def t157414 : CertTree := (.branch false t188077 [(2,t188078),(4,t188079)])
theorem t157414_ok : checkTreeNode 11 72 12 [1,3,0,7,0,6,2,9,10,5] [] [] t157414 = true := by
  dsimp only [t157414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188077_ok,t188078_ok,t188079_ok]
  decide +kernel
def t157413 : CertTree := (.conflictDup 3 5 8 10)
theorem t157413_ok : checkTreeNode 11 72 12 [1,3,0,7,9,6,2,10,11,5] [] [] t157413 = true := by
  decide +kernel
def t157412 : CertTree := (.conflictDup 2 4 5 8)
theorem t157412_ok : checkTreeNode 11 72 12 [1,3,11,7,9,6,2,10,0,5] [] [] t157412 = true := by
  decide +kernel
def t157411 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t157411_ok : checkTreeNode 11 72 12 [1,3,0,7,9,6,2,10,0,5] [11] [] t157411 = true := by
  decide +kernel
def t157410 : CertTree := (.conflictDup 0 3 6 8)
theorem t157410_ok : checkTreeNode 11 72 12 [1,3,9,7,0,6,2,11,10,5] [] [] t157410 = true := by
  decide +kernel
def t157409 : CertTree := (.conflictDup 1 4 4 7)
theorem t157409_ok : checkTreeNode 11 72 12 [1,3,9,7,11,6,2,0,10,5] [] [] t157409 = true := by
  decide +kernel
def t157408 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157408_ok : checkTreeNode 11 72 12 [1,3,9,7,0,6,2,0,10,5] [11] [] t157408 = true := by
  decide +kernel
def t120479 : CertTree := (.conflictDup 5 7 8 10)
theorem t120479_ok : checkTreeNode 11 72 11 [1,3,0,0,9,10,2,6,7,5] [] [] t120479 = true := by
  decide +kernel
def t120478 : CertTree := (.branch false t157487 [(2,t157488),(5,t157489)])
theorem t120478_ok : checkTreeNode 11 72 11 [1,3,0,10,9,0,2,6,7,5] [] [] t120478 = true := by
  dsimp only [t120478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157487_ok,t157488_ok,t157489_ok]
  decide +kernel
def t120477 : CertTree := (.conflictDup 1 3 7 9)
theorem t120477_ok : checkTreeNode 11 72 11 [1,3,10,0,9,0,2,6,7,5] [] [] t120477 = true := by
  decide +kernel
def t120476 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120476_ok : checkTreeNode 11 72 11 [1,3,0,0,9,0,2,6,7,5] [10] [] t120476 = true := by
  decide +kernel
def t120475 : CertTree := (.conflictDup 5 7 8 10)
theorem t120475_ok : checkTreeNode 11 72 11 [1,3,0,9,0,10,2,6,7,5] [] [] t120475 = true := by
  decide +kernel
def t120474 : CertTree := (.branch false t157484 [(2,t157485),(5,t157486)])
theorem t120474_ok : checkTreeNode 11 72 11 [1,3,0,9,10,0,2,6,7,5] [] [] t120474 = true := by
  dsimp only [t120474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157484_ok,t157485_ok,t157486_ok]
  decide +kernel
def t120473 : CertTree := (.conflictDup 1 3 7 9)
theorem t120473_ok : checkTreeNode 11 72 11 [1,3,10,9,0,0,2,6,7,5] [] [] t120473 = true := by
  decide +kernel
def t120472 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120472_ok : checkTreeNode 11 72 11 [1,3,0,9,0,0,2,6,7,5] [10] [] t120472 = true := by
  decide +kernel
def t120471 : CertTree := (.conflictDup 5 8 8 10)
theorem t120471_ok : checkTreeNode 11 72 11 [1,3,0,0,0,7,2,6,10,5] [] [] t120471 = true := by
  decide +kernel
def t120470 : CertTree := (.branch false t157480 [(2,t157481),(3,t157482),(8,t157483)])
theorem t120470_ok : checkTreeNode 11 72 11 [1,3,0,0,10,7,2,6,0,5] [] [] t120470 = true := by
  dsimp only [t120470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157480_ok,t157481_ok,t157482_ok,t157483_ok]
  decide +kernel
def t120469 : CertTree := (.branch false t157476 [(2,t157477),(4,t157478),(8,t157479)])
theorem t120469_ok : checkTreeNode 11 72 11 [1,3,0,10,0,7,2,6,0,5] [] [] t120469 = true := by
  dsimp only [t120469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157476_ok,t157477_ok,t157478_ok,t157479_ok]
  decide +kernel
def t120468 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t120468_ok : checkTreeNode 11 72 11 [1,3,10,0,0,7,2,6,0,5] [] [] t120468 = true := by
  decide +kernel
def t120467 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t120467_ok : checkTreeNode 11 72 11 [1,3,0,0,0,7,2,6,0,5] [10] [] t120467 = true := by
  decide +kernel
def t120466 : CertTree := (.conflictDup 4 6 6 9)
theorem t120466_ok : checkTreeNode 11 72 11 [1,3,0,0,7,10,2,6,9,5] [] [] t120466 = true := by
  decide +kernel
def t120465 : CertTree := (.conflictDup 3 5 6 9)
theorem t120465_ok : checkTreeNode 11 72 11 [1,3,0,10,7,0,2,6,9,5] [] [] t120465 = true := by
  decide +kernel
def t120464 : CertTree := (.conflictDup 0 3 8 10)
theorem t120464_ok : checkTreeNode 11 72 11 [1,3,10,0,7,0,2,6,9,5] [] [] t120464 = true := by
  decide +kernel
def t120463 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120463_ok : checkTreeNode 11 72 11 [1,3,0,0,7,0,2,6,9,5] [10] [] t120463 = true := by
  decide +kernel
def t120462 : CertTree := (.conflictDup 4 6 7 9)
theorem t120462_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,2,6,10,5] [] [] t120462 = true := by
  decide +kernel
def t120461 : CertTree := (.conflictDup 3 5 5 8)
theorem t120461_ok : checkTreeNode 11 72 11 [1,3,0,10,7,9,2,6,0,5] [] [] t120461 = true := by
  decide +kernel
def t120460 : CertTree := (.advance 5 7 t157475)
theorem t120460_ok : checkTreeNode 11 72 11 [1,3,10,0,7,9,2,6,0,5] [] [] t120460 = true := by
  dsimp only [t120460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157475_ok]
  decide +kernel
def t120459 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t120459_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,2,6,0,5] [10] [] t120459 = true := by
  decide +kernel
def t120458 : CertTree := (.conflictDup 3 5 7 9)
theorem t120458_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,2,6,10,5] [] [] t120458 = true := by
  decide +kernel
def t120457 : CertTree := (.branch false t157472 [(2,t157473),(8,t157474)])
theorem t120457_ok : checkTreeNode 11 72 11 [1,3,0,9,7,10,2,6,0,5] [] [] t120457 = true := by
  dsimp only [t120457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157472_ok,t157473_ok,t157474_ok]
  decide +kernel
def t120456 : CertTree := (.branch false t157469 [(5,t157470),(8,t157471)])
theorem t120456_ok : checkTreeNode 11 72 11 [1,3,10,9,7,0,2,6,0,5] [] [] t120456 = true := by
  dsimp only [t120456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157469_ok,t157470_ok,t157471_ok]
  decide +kernel
def t120455 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120455_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,2,6,0,5] [10] [] t120455 = true := by
  decide +kernel
def t120454 : CertTree := (.branch false t157466 [(3,t157467),(5,t157468)])
theorem t120454_ok : checkTreeNode 11 72 11 [1,3,9,0,7,0,2,6,10,5] [] [] t120454 = true := by
  dsimp only [t120454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157466_ok,t157467_ok,t157468_ok]
  decide +kernel
def t120453 : CertTree := (.conflictDup 1 3 5 7)
theorem t120453_ok : checkTreeNode 11 72 11 [1,3,9,0,7,10,2,6,0,5] [] [] t120453 = true := by
  decide +kernel
def t120452 : CertTree := (.branch false t157463 [(5,t157464),(8,t157465)])
theorem t120452_ok : checkTreeNode 11 72 11 [1,3,9,10,7,0,2,6,0,5] [] [] t120452 = true := by
  dsimp only [t120452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157463_ok,t157464_ok,t157465_ok]
  decide +kernel
def t120451 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120451_ok : checkTreeNode 11 72 11 [1,3,9,0,7,0,2,6,0,5] [10] [] t120451 = true := by
  decide +kernel
def t120450 : CertTree := (.branch false t157460 [(2,t157461),(4,t157462)])
theorem t120450_ok : checkTreeNode 11 72 11 [1,3,0,7,0,10,2,6,9,5] [] [] t120450 = true := by
  dsimp only [t120450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157460_ok,t157461_ok,t157462_ok]
  decide +kernel
def t120449 : CertTree := (.conflictDup 3 5 6 9)
theorem t120449_ok : checkTreeNode 11 72 11 [1,3,0,7,10,0,2,6,9,5] [] [] t120449 = true := by
  decide +kernel
def t120448 : CertTree := (.conflictDup 0 3 8 10)
theorem t120448_ok : checkTreeNode 11 72 11 [1,3,10,7,0,0,2,6,9,5] [] [] t120448 = true := by
  decide +kernel
def t120447 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120447_ok : checkTreeNode 11 72 11 [1,3,0,7,0,0,2,6,9,5] [10] [] t120447 = true := by
  decide +kernel
def t120446 : CertTree := (.advance 5 7 t157459)
theorem t120446_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,2,6,10,5] [] [] t120446 = true := by
  dsimp only [t120446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157459_ok]
  decide +kernel
def t120445 : CertTree := (.conflictDup 3 5 5 8)
theorem t120445_ok : checkTreeNode 11 72 11 [1,3,0,7,10,9,2,6,0,5] [] [] t120445 = true := by
  decide +kernel
def t120444 : CertTree := (.conflictDup 2 4 5 8)
theorem t120444_ok : checkTreeNode 11 72 11 [1,3,10,7,0,9,2,6,0,5] [] [] t120444 = true := by
  decide +kernel
def t120443 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t120443_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,2,6,0,5] [10] [] t120443 = true := by
  decide +kernel
def t120442 : CertTree := (.conflictDup 3 5 7 9)
theorem t120442_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,2,6,10,5] [] [] t120442 = true := by
  decide +kernel
def t120441 : CertTree := (.branch false t157456 [(2,t157457),(8,t157458)])
theorem t120441_ok : checkTreeNode 11 72 11 [1,3,0,7,9,10,2,6,0,5] [] [] t120441 = true := by
  dsimp only [t120441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157456_ok,t157457_ok,t157458_ok]
  decide +kernel
def t120440 : CertTree := (.branch false t157453 [(5,t157454),(8,t157455)])
theorem t120440_ok : checkTreeNode 11 72 11 [1,3,10,7,9,0,2,6,0,5] [] [] t120440 = true := by
  dsimp only [t120440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157453_ok,t157454_ok,t157455_ok]
  decide +kernel
def t120439 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120439_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,2,6,0,5] [10] [] t120439 = true := by
  decide +kernel
def t120438 : CertTree := (.conflictDup 2 4 7 9)
theorem t120438_ok : checkTreeNode 11 72 11 [1,3,9,7,0,0,2,6,10,5] [] [] t120438 = true := by
  decide +kernel
def t120437 : CertTree := (.conflictDup 1 3 5 7)
theorem t120437_ok : checkTreeNode 11 72 11 [1,3,9,7,0,10,2,6,0,5] [] [] t120437 = true := by
  decide +kernel
def t120436 : CertTree := (.branch false t157450 [(5,t157451),(8,t157452)])
theorem t120436_ok : checkTreeNode 11 72 11 [1,3,9,7,10,0,2,6,0,5] [] [] t120436 = true := by
  dsimp only [t120436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157450_ok,t157451_ok,t157452_ok]
  decide +kernel
def t120435 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t120435_ok : checkTreeNode 11 72 11 [1,3,9,7,0,0,2,6,0,5] [10] [] t120435 = true := by
  decide +kernel
def t120434 : CertTree := (.conflictDup 6 8 8 10)
theorem t120434_ok : checkTreeNode 11 72 11 [1,3,0,0,9,6,2,10,7,5] [] [] t120434 = true := by
  decide +kernel
def t120433 : CertTree := (.branch false t157447 [(2,t157448),(7,t157449)])
theorem t120433_ok : checkTreeNode 11 72 11 [1,3,0,10,9,6,2,0,7,5] [] [] t120433 = true := by
  dsimp only [t120433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157447_ok,t157448_ok,t157449_ok]
  decide +kernel
def t120432 : CertTree := (.branch false t157444 [(3,t157445),(7,t157446)])
theorem t120432_ok : checkTreeNode 11 72 11 [1,3,10,0,9,6,2,0,7,5] [] [] t120432 = true := by
  dsimp only [t120432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157444_ok,t157445_ok,t157446_ok]
  decide +kernel
def t120431 : CertTree := (.dual 8 [(1,p 0x15290710830d2c418820c2),(1,p 0x21081218c6)] [])
theorem t120431_ok : checkTreeNode 11 72 11 [1,3,0,0,9,6,2,0,7,5] [10] [] t120431 = true := by
  decide +kernel
def t120430 : CertTree := (.conflictDup 6 8 8 10)
theorem t120430_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,2,10,7,5] [] [] t120430 = true := by
  decide +kernel
def t120429 : CertTree := (.branch false t157441 [(2,t157442),(7,t157443)])
theorem t120429_ok : checkTreeNode 11 72 11 [1,3,0,9,10,6,2,0,7,5] [] [] t120429 = true := by
  dsimp only [t120429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157441_ok,t157442_ok,t157443_ok]
  decide +kernel
def t120428 : CertTree := (.branch false t157438 [(4,t157439),(7,t157440)])
theorem t120428_ok : checkTreeNode 11 72 11 [1,3,10,9,0,6,2,0,7,5] [] [] t120428 = true := by
  dsimp only [t120428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157438_ok,t157439_ok,t157440_ok]
  decide +kernel
def t120427 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t120427_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,2,0,7,5] [10] [] t120427 = true := by
  decide +kernel
def t120426 : CertTree := (.conflictDup 5 8 8 10)
theorem t120426_ok : checkTreeNode 11 72 11 [1,3,0,0,0,6,2,7,10,5] [] [] t120426 = true := by
  decide +kernel
def t120425 : CertTree := (.branch false t157434 [(2,t157435),(3,t157436),(8,t157437)])
theorem t120425_ok : checkTreeNode 11 72 11 [1,3,0,0,10,6,2,7,0,5] [] [] t120425 = true := by
  dsimp only [t120425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157434_ok,t157435_ok,t157436_ok,t157437_ok]
  decide +kernel
def t120424 : CertTree := (.branch false t157430 [(2,t157431),(4,t157432),(8,t157433)])
theorem t120424_ok : checkTreeNode 11 72 11 [1,3,0,10,0,6,2,7,0,5] [] [] t120424 = true := by
  dsimp only [t120424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157430_ok,t157431_ok,t157432_ok,t157433_ok]
  decide +kernel
def t120423 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t120423_ok : checkTreeNode 11 72 11 [1,3,10,0,0,6,2,7,0,5] [] [] t120423 = true := by
  decide +kernel
def t120422 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t120422_ok : checkTreeNode 11 72 11 [1,3,0,0,0,6,2,7,0,5] [10] [] t120422 = true := by
  decide +kernel
def t120421 : CertTree := (.branch false t157427 [(2,t157428),(3,t157429)])
theorem t120421_ok : checkTreeNode 11 72 11 [1,3,0,0,7,6,2,10,9,5] [] [] t120421 = true := by
  dsimp only [t120421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157427_ok,t157428_ok,t157429_ok]
  decide +kernel
def t120420 : CertTree := (.branch false t157424 [(2,t157425),(7,t157426)])
theorem t120420_ok : checkTreeNode 11 72 11 [1,3,0,10,7,6,2,0,9,5] [] [] t120420 = true := by
  dsimp only [t120420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157424_ok,t157425_ok,t157426_ok]
  decide +kernel
def t120419 : CertTree := (.conflictDup 0 3 8 10)
theorem t120419_ok : checkTreeNode 11 72 11 [1,3,10,0,7,6,2,0,9,5] [] [] t120419 = true := by
  decide +kernel
def t120418 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t120418_ok : checkTreeNode 11 72 11 [1,3,0,0,7,6,2,0,9,5] [10] [] t120418 = true := by
  decide +kernel
def t120417 : CertTree := (.conflictDup 4 7 8 10)
theorem t120417_ok : checkTreeNode 11 72 11 [1,3,0,0,7,6,2,9,10,5] [] [] t120417 = true := by
  decide +kernel
def t120416 : CertTree := (.conflictDup 3 5 5 8)
theorem t120416_ok : checkTreeNode 11 72 11 [1,3,0,10,7,6,2,9,0,5] [] [] t120416 = true := by
  decide +kernel
def t120415 : CertTree := (.conflictDup 1 3 4 6)
theorem t120415_ok : checkTreeNode 11 72 11 [1,3,10,0,7,6,2,9,0,5] [] [] t120415 = true := by
  decide +kernel
def t120414 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t120414_ok : checkTreeNode 11 72 11 [1,3,0,0,7,6,2,9,0,5] [10] [] t120414 = true := by
  decide +kernel
def t120413 : CertTree := (.conflictDup 4 7 8 10)
theorem t120413_ok : checkTreeNode 11 72 11 [1,3,0,9,7,6,2,0,10,5] [] [] t120413 = true := by
  decide +kernel
def t120412 : CertTree := (.branch false t157421 [(2,t157422),(8,t157423)])
theorem t120412_ok : checkTreeNode 11 72 11 [1,3,0,9,7,6,2,10,0,5] [] [] t120412 = true := by
  dsimp only [t120412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157421_ok,t157422_ok,t157423_ok]
  decide +kernel
def t120411 : CertTree := (.conflictDup 1 3 4 6)
theorem t120411_ok : checkTreeNode 11 72 11 [1,3,10,9,7,6,2,0,0,5] [] [] t120411 = true := by
  decide +kernel
def t120410 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120410_ok : checkTreeNode 11 72 11 [1,3,0,9,7,6,2,0,0,5] [10] [] t120410 = true := by
  decide +kernel
def t120409 : CertTree := (.branch false t157418 [(2,t157419),(4,t157420)])
theorem t120409_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,2,10,9,5] [] [] t120409 = true := by
  dsimp only [t120409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157418_ok,t157419_ok,t157420_ok]
  decide +kernel
def t120408 : CertTree := (.branch false t157415 [(2,t157416),(7,t157417)])
theorem t120408_ok : checkTreeNode 11 72 11 [1,3,0,7,10,6,2,0,9,5] [] [] t120408 = true := by
  dsimp only [t120408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157415_ok,t157416_ok,t157417_ok]
  decide +kernel
def t120407 : CertTree := (.conflictDup 0 3 8 10)
theorem t120407_ok : checkTreeNode 11 72 11 [1,3,10,7,0,6,2,0,9,5] [] [] t120407 = true := by
  decide +kernel
def t120406 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t120406_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,2,0,9,5] [10] [] t120406 = true := by
  decide +kernel
def t120405 : CertTree := (.advance 6 8 t157414)
theorem t120405_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,2,9,10,5] [] [] t120405 = true := by
  dsimp only [t120405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157414_ok]
  decide +kernel
def t120404 : CertTree := (.conflictDup 3 5 5 8)
theorem t120404_ok : checkTreeNode 11 72 11 [1,3,0,7,10,6,2,9,0,5] [] [] t120404 = true := by
  decide +kernel
def t120403 : CertTree := (.conflictDup 2 4 5 8)
theorem t120403_ok : checkTreeNode 11 72 11 [1,3,10,7,0,6,2,9,0,5] [] [] t120403 = true := by
  decide +kernel
def t120402 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t120402_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,2,9,0,5] [10] [] t120402 = true := by
  decide +kernel
def t120401 : CertTree := (.conflictDup 4 6 8 10)
theorem t120401_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,2,0,10,5] [] [] t120401 = true := by
  decide +kernel
def t120400 : CertTree := (.branch false t157411 [(2,t157412),(8,t157413)])
theorem t120400_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,2,10,0,5] [] [] t120400 = true := by
  dsimp only [t120400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157411_ok,t157412_ok,t157413_ok]
  decide +kernel
def t120399 : CertTree := (.conflictDup 2 4 4 7)
theorem t120399_ok : checkTreeNode 11 72 11 [1,3,10,7,9,6,2,0,0,5] [] [] t120399 = true := by
  decide +kernel
def t120398 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120398_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,2,0,0,5] [10] [] t120398 = true := by
  decide +kernel
def t120397 : CertTree := (.branch false t157408 [(4,t157409),(7,t157410)])
theorem t120397_ok : checkTreeNode 11 72 11 [1,3,9,7,0,6,2,0,10,5] [] [] t120397 = true := by
  dsimp only [t120397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157408_ok,t157409_ok,t157410_ok]
  decide +kernel
def t120396 : CertTree := (.conflictDup 1 3 6 8)
theorem t120396_ok : checkTreeNode 11 72 11 [1,3,9,7,0,6,2,10,0,5] [] [] t120396 = true := by
  decide +kernel
def t120395 : CertTree := (.conflictDup 2 4 4 6)
theorem t120395_ok : checkTreeNode 11 72 11 [1,3,9,7,10,6,2,0,0,5] [] [] t120395 = true := by
  decide +kernel
def t120394 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t120394_ok : checkTreeNode 11 72 11 [1,3,9,7,0,6,2,0,0,5] [10] [] t120394 = true := by
  decide +kernel
def t81899 : CertTree := (.dual 4 [(1,p 0x34b1c318818c2),(1,p 0x59218c6)] [])
theorem t81899_ok : checkTreeNode 11 72 10 [1,3,0,0,0,9,2,6,7,5] [] [] t81899 = true := by
  decide +kernel
def t81898 : CertTree := (.branch false t120476 [(2,t120477),(3,t120478),(5,t120479)])
theorem t81898_ok : checkTreeNode 11 72 10 [1,3,0,0,9,0,2,6,7,5] [] [] t81898 = true := by
  dsimp only [t81898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120476_ok,t120477_ok,t120478_ok,t120479_ok]
  decide +kernel
def t81897 : CertTree := (.branch false t120472 [(2,t120473),(4,t120474),(5,t120475)])
theorem t81897_ok : checkTreeNode 11 72 10 [1,3,0,9,0,0,2,6,7,5] [] [] t81897 = true := by
  dsimp only [t81897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120472_ok,t120473_ok,t120474_ok,t120475_ok]
  decide +kernel
def t81896 : CertTree := (.conflictDup 1 3 8 10)
theorem t81896_ok : checkTreeNode 11 72 10 [1,3,9,0,0,0,2,6,7,5] [] [] t81896 = true := by
  decide +kernel
def t81895 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t81895_ok : checkTreeNode 11 72 10 [1,3,0,0,0,0,2,6,7,5] [9] [] t81895 = true := by
  decide +kernel
def t81894 : CertTree := (.branch false t120467 [(2,t120468),(3,t120469),(4,t120470),(8,t120471)])
theorem t81894_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,2,6,0,5] [] [] t81894 = true := by
  dsimp only [t81894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120467_ok,t120468_ok,t120469_ok,t120470_ok,t120471_ok]
  decide +kernel
def t81893 : CertTree := (.branch false t120463 [(2,t120464),(3,t120465),(5,t120466)])
theorem t81893_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,2,6,9,5] [] [] t81893 = true := by
  dsimp only [t81893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120463_ok,t120464_ok,t120465_ok,t120466_ok]
  decide +kernel
def t81892 : CertTree := (.branch false t120459 [(2,t120460),(3,t120461),(8,t120462)])
theorem t81892_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,2,6,0,5] [] [] t81892 = true := by
  dsimp only [t81892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120459_ok,t120460_ok,t120461_ok,t120462_ok]
  decide +kernel
def t81891 : CertTree := (.branch false t120455 [(2,t120456),(5,t120457),(8,t120458)])
theorem t81891_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,2,6,0,5] [] [] t81891 = true := by
  dsimp only [t81891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120455_ok,t120456_ok,t120457_ok,t120458_ok]
  decide +kernel
def t81890 : CertTree := (.branch false t120451 [(3,t120452),(5,t120453),(8,t120454)])
theorem t81890_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,2,6,0,5] [] [] t81890 = true := by
  dsimp only [t81890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120451_ok,t120452_ok,t120453_ok,t120454_ok]
  decide +kernel
def t81889 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t81889_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,2,6,0,5] [9] [] t81889 = true := by
  decide +kernel
def t81888 : CertTree := (.branch false t120447 [(2,t120448),(4,t120449),(5,t120450)])
theorem t81888_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,2,6,9,5] [] [] t81888 = true := by
  dsimp only [t81888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120447_ok,t120448_ok,t120449_ok,t120450_ok]
  decide +kernel
def t81887 : CertTree := (.branch false t120443 [(2,t120444),(4,t120445),(8,t120446)])
theorem t81887_ok : checkTreeNode 11 72 10 [1,3,0,7,0,9,2,6,0,5] [] [] t81887 = true := by
  dsimp only [t81887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120443_ok,t120444_ok,t120445_ok,t120446_ok]
  decide +kernel
def t81886 : CertTree := (.branch false t120439 [(2,t120440),(5,t120441),(8,t120442)])
theorem t81886_ok : checkTreeNode 11 72 10 [1,3,0,7,9,0,2,6,0,5] [] [] t81886 = true := by
  dsimp only [t81886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120439_ok,t120440_ok,t120441_ok,t120442_ok]
  decide +kernel
def t81885 : CertTree := (.branch false t120435 [(4,t120436),(5,t120437),(8,t120438)])
theorem t81885_ok : checkTreeNode 11 72 10 [1,3,9,7,0,0,2,6,0,5] [] [] t81885 = true := by
  dsimp only [t81885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120435_ok,t120436_ok,t120437_ok,t120438_ok]
  decide +kernel
def t81884 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t81884_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,2,6,0,5] [9] [] t81884 = true := by
  decide +kernel
def t81883 : CertTree := (.dual 10001 [(909,p 0x44f24418820c2),(455,p 0x3cd24418820c2),(454,p 0x3c924318818c2)] [])
theorem t81883_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,2,9,7,5] [] [] t81883 = true := by
  decide +kernel
def t81882 : CertTree := (.branch false t120431 [(2,t120432),(3,t120433),(7,t120434)])
theorem t81882_ok : checkTreeNode 11 72 10 [1,3,0,0,9,6,2,0,7,5] [] [] t81882 = true := by
  dsimp only [t81882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120431_ok,t120432_ok,t120433_ok,t120434_ok]
  decide +kernel
def t81881 : CertTree := (.branch false t120427 [(2,t120428),(4,t120429),(7,t120430)])
theorem t81881_ok : checkTreeNode 11 72 10 [1,3,0,9,0,6,2,0,7,5] [] [] t81881 = true := by
  dsimp only [t81881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120427_ok,t120428_ok,t120429_ok,t120430_ok]
  decide +kernel
def t81880 : CertTree := (.conflictDup 1 3 8 10)
theorem t81880_ok : checkTreeNode 11 72 10 [1,3,9,0,0,6,2,0,7,5] [] [] t81880 = true := by
  decide +kernel
def t81879 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t81879_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,2,0,7,5] [9] [] t81879 = true := by
  decide +kernel
def t81878 : CertTree := (.branch false t120422 [(2,t120423),(3,t120424),(4,t120425),(8,t120426)])
theorem t81878_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,2,7,0,5] [] [] t81878 = true := by
  dsimp only [t81878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120422_ok,t120423_ok,t120424_ok,t120425_ok,t120426_ok]
  decide +kernel
def t81877 : CertTree := (.branch false t120418 [(2,t120419),(3,t120420),(7,t120421)])
theorem t81877_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,2,0,9,5] [] [] t81877 = true := by
  dsimp only [t81877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120418_ok,t120419_ok,t120420_ok,t120421_ok]
  decide +kernel
def t81876 : CertTree := (.branch false t120414 [(2,t120415),(3,t120416),(8,t120417)])
theorem t81876_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,2,9,0,5] [] [] t81876 = true := by
  dsimp only [t81876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120414_ok,t120415_ok,t120416_ok,t120417_ok]
  decide +kernel
def t81875 : CertTree := (.branch false t120410 [(2,t120411),(7,t120412),(8,t120413)])
theorem t81875_ok : checkTreeNode 11 72 10 [1,3,0,9,7,6,2,0,0,5] [] [] t81875 = true := by
  dsimp only [t81875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120410_ok,t120411_ok,t120412_ok,t120413_ok]
  decide +kernel
def t81874 : CertTree := (.conflictDup 0 3 4 6)
theorem t81874_ok : checkTreeNode 11 72 10 [1,3,9,0,7,6,2,0,0,5] [] [] t81874 = true := by
  decide +kernel
def t81873 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t81873_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,2,0,0,5] [9] [] t81873 = true := by
  decide +kernel
def t81872 : CertTree := (.branch false t120406 [(2,t120407),(4,t120408),(7,t120409)])
theorem t81872_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,2,0,9,5] [] [] t81872 = true := by
  dsimp only [t81872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120406_ok,t120407_ok,t120408_ok,t120409_ok]
  decide +kernel
def t81871 : CertTree := (.branch false t120402 [(2,t120403),(4,t120404),(8,t120405)])
theorem t81871_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,2,9,0,5] [] [] t81871 = true := by
  dsimp only [t81871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120402_ok,t120403_ok,t120404_ok,t120405_ok]
  decide +kernel
def t81870 : CertTree := (.branch false t120398 [(2,t120399),(7,t120400),(8,t120401)])
theorem t81870_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,2,0,0,5] [] [] t81870 = true := by
  dsimp only [t81870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120398_ok,t120399_ok,t120400_ok,t120401_ok]
  decide +kernel
def t81869 : CertTree := (.branch false t120394 [(4,t120395),(7,t120396),(8,t120397)])
theorem t81869_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,2,0,0,5] [] [] t81869 = true := by
  dsimp only [t81869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120394_ok,t120395_ok,t120396_ok,t120397_ok]
  decide +kernel
def t81868 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t81868_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,2,0,0,5] [9] [] t81868 = true := by
  decide +kernel
def t47989 : CertTree := (.branch false t81895 [(2,t81896),(3,t81897),(4,t81898),(5,t81899)])
theorem t47989_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,2,6,7,5] [] [] t47989 = true := by
  dsimp only [t47989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81895_ok,t81896_ok,t81897_ok,t81898_ok,t81899_ok]
  decide +kernel
def t47988 : CertTree := (.advance 5 7 t81894)
theorem t47988_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,2,6,0,5] [] [] t47988 = true := by
  dsimp only [t47988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81894_ok]
  decide +kernel
def t47987 : CertTree := (.branch false t81889 [(2,t81890),(3,t81891),(5,t81892),(8,t81893)])
theorem t47987_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,2,6,0,5] [] [] t47987 = true := by
  dsimp only [t47987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81889_ok,t81890_ok,t81891_ok,t81892_ok,t81893_ok]
  decide +kernel
def t47986 : CertTree := (.branch false t81884 [(2,t81885),(4,t81886),(5,t81887),(8,t81888)])
theorem t47986_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,2,6,0,5] [] [] t47986 = true := by
  dsimp only [t47986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81884_ok,t81885_ok,t81886_ok,t81887_ok,t81888_ok]
  decide +kernel
def t47985 : CertTree := (.branch false t81879 [(2,t81880),(3,t81881),(4,t81882),(7,t81883)])
theorem t47985_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,2,0,7,5] [] [] t47985 = true := by
  dsimp only [t47985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81879_ok,t81880_ok,t81881_ok,t81882_ok,t81883_ok]
  decide +kernel
def t47984 : CertTree := (.advance 6 8 t81878)
theorem t47984_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,2,7,0,5] [] [] t47984 = true := by
  dsimp only [t47984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81878_ok]
  decide +kernel
def t47983 : CertTree := (.branch false t81873 [(2,t81874),(3,t81875),(7,t81876),(8,t81877)])
theorem t47983_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,2,0,0,5] [] [] t47983 = true := by
  dsimp only [t47983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81873_ok,t81874_ok,t81875_ok,t81876_ok,t81877_ok]
  decide +kernel
def t47982 : CertTree := (.branch false t81868 [(2,t81869),(4,t81870),(7,t81871),(8,t81872)])
theorem t47982_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,2,0,0,5] [] [] t47982 = true := by
  dsimp only [t47982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81868_ok,t81869_ok,t81870_ok,t81871_ok,t81872_ok]
  decide +kernel
def t24131 : CertTree := (.advance 6 8 t47989)
theorem t24131_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,2,6,7,5] [] [] t24131 = true := by
  dsimp only [t24131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47989_ok]
  decide +kernel
def t24130 : CertTree := (.advance 6 8 t47988)
theorem t24130_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,2,6,0,5] [] [] t24130 = true := by
  dsimp only [t24130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47988_ok]
  decide +kernel
def t24129 : CertTree := (.advance 6 8 t47987)
theorem t24129_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,2,6,0,5] [] [] t24129 = true := by
  dsimp only [t24129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47987_ok]
  decide +kernel
def t24128 : CertTree := (.advance 6 8 t47986)
theorem t24128_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,2,6,0,5] [] [] t24128 = true := by
  dsimp only [t24128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47986_ok]
  decide +kernel
def t24127 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t24127_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,2,6,0,5] [] [] t24127 = true := by
  decide +kernel
def t24126 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t24126_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,2,6,0,5] [7] [] t24126 = true := by
  decide +kernel
def t24125 : CertTree := (.advance 5 7 t47985)
theorem t24125_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,2,0,7,5] [] [] t24125 = true := by
  dsimp only [t24125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47985_ok]
  decide +kernel
def t24124 : CertTree := (.advance 5 7 t47984)
theorem t24124_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,2,7,0,5] [] [] t24124 = true := by
  dsimp only [t24124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47984_ok]
  decide +kernel
def t24123 : CertTree := (.advance 5 7 t47983)
theorem t24123_ok : checkTreeNode 11 72 8 [1,3,0,0,7,6,2,0,0,5] [] [] t24123 = true := by
  dsimp only [t24123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47983_ok]
  decide +kernel
def t24122 : CertTree := (.advance 5 7 t47982)
theorem t24122_ok : checkTreeNode 11 72 8 [1,3,0,7,0,6,2,0,0,5] [] [] t24122 = true := by
  dsimp only [t24122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47982_ok]
  decide +kernel
def t24121 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t24121_ok : checkTreeNode 11 72 8 [1,3,7,0,0,6,2,0,0,5] [] [] t24121 = true := by
  decide +kernel
def t24120 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t24120_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,2,0,0,5] [7] [] t24120 = true := by
  decide +kernel
def t9515 : CertTree := (.branch false t24126 [(2,t24127),(3,t24128),(4,t24129),(5,t24130),(8,t24131)])
theorem t9515_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,2,6,0,5] [] [] t9515 = true := by
  dsimp only [t9515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24126_ok,t24127_ok,t24128_ok,t24129_ok,t24130_ok,t24131_ok]
  decide +kernel
def t9514 : CertTree := (.branch false t24120 [(2,t24121),(3,t24122),(4,t24123),(7,t24124),(8,t24125)])
theorem t9514_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,2,0,0,5] [] [] t9514 = true := by
  dsimp only [t9514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24120_ok,t24121_ok,t24122_ok,t24123_ok,t24124_ok,t24125_ok]
  decide +kernel
end Pure11L72
