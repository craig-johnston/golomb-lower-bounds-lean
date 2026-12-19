import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226460 : CertTree := (.conflictDup 2 4 6 9)
theorem t226460_ok : checkTreeNode 11 72 16 [1,4,13,11,8,6,15,2,7,3] [] [] t226460 = true := by
  decide +kernel
def t226459 : CertTree := (.dual 2 [(1,p 0x41ce)] [])
theorem t226459_ok : checkTreeNode 11 72 16 [1,4,13,11,8,6,0,2,7,3] [15] [] t226459 = true := by
  decide +kernel
def t221706 : CertTree := (.conflictDup 2 4 6 10)
theorem t221706_ok : checkTreeNode 11 72 15 [1,4,14,7,9,11,6,2,10,3] [] [] t221706 = true := by
  decide +kernel
def t221705 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221705_ok : checkTreeNode 11 72 15 [1,4,0,7,9,11,6,2,10,3] [14] [] t221705 = true := by
  decide +kernel
def t221704 : CertTree := (.branch false t226459 [(6,t226460)])
theorem t221704_ok : checkTreeNode 11 72 15 [1,4,13,11,8,6,0,2,7,3] [] [] t221704 = true := by
  dsimp only [t221704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226459_ok,t226460_ok]
  decide +kernel
def t221703 : CertTree := (.conflictDup 4 6 6 9)
theorem t221703_ok : checkTreeNode 11 72 15 [1,4,0,8,14,6,11,2,7,3] [] [] t221703 = true := by
  decide +kernel
def t221702 : CertTree := (.conflictDup 1 4 5 9)
theorem t221702_ok : checkTreeNode 11 72 15 [1,4,14,8,0,6,11,2,7,3] [] [] t221702 = true := by
  decide +kernel
def t221701 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t221701_ok : checkTreeNode 11 72 15 [1,4,0,8,0,6,11,2,7,3] [14] [] t221701 = true := by
  decide +kernel
def t221700 : CertTree := (.conflictDup 3 5 6 8)
theorem t221700_ok : checkTreeNode 11 72 15 [1,4,0,7,9,6,14,2,8,3] [12] [] t221700 = true := by
  decide +kernel
def t221699 : CertTree := (.dual 2 [(1,p 0x41ce)] [])
theorem t221699_ok : checkTreeNode 11 72 15 [1,4,14,7,9,6,0,2,8,3] [12] [] t221699 = true := by
  decide +kernel
def t221698 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t221698_ok : checkTreeNode 11 72 15 [1,4,0,7,9,6,0,2,8,3] [14,12] [] t221698 = true := by
  decide +kernel
def t210756 : CertTree := (.branch false t221705 [(2,t221706)])
theorem t210756_ok : checkTreeNode 11 72 14 [1,4,0,7,9,11,6,2,10,3] [] [] t210756 = true := by
  dsimp only [t210756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221705_ok,t221706_ok]
  decide +kernel
def t210755 : CertTree := (.conflictDup 5 7 7 9)
theorem t210755_ok : checkTreeNode 11 72 14 [1,4,7,0,10,9,6,2,13,3] [] [] t210755 = true := by
  decide +kernel
def t210754 : CertTree := (.conflictDup 0 4 4 7)
theorem t210754_ok : checkTreeNode 11 72 14 [1,4,7,13,10,9,6,2,0,3] [] [] t210754 = true := by
  decide +kernel
def t210753 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210753_ok : checkTreeNode 11 72 14 [1,4,7,0,10,9,6,2,0,3] [13] [] t210753 = true := by
  decide +kernel
def t210752 : CertTree := (.conflictDup 5 7 8 10)
theorem t210752_ok : checkTreeNode 11 72 14 [1,4,7,0,9,10,6,2,13,3] [] [] t210752 = true := by
  decide +kernel
def t210751 : CertTree := (.conflictDup 0 4 4 7)
theorem t210751_ok : checkTreeNode 11 72 14 [1,4,7,13,9,10,6,2,0,3] [] [] t210751 = true := by
  decide +kernel
def t210750 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210750_ok : checkTreeNode 11 72 14 [1,4,7,0,9,10,6,2,0,3] [13] [] t210750 = true := by
  decide +kernel
def t210749 : CertTree := (.conflictDup 1 4 6 9)
theorem t210749_ok : checkTreeNode 11 72 14 [1,4,7,10,9,0,6,2,13,3] [] [] t210749 = true := by
  decide +kernel
def t210748 : CertTree := (.conflictDup 1 4 5 8)
theorem t210748_ok : checkTreeNode 11 72 14 [1,4,7,10,9,13,6,2,0,3] [] [] t210748 = true := by
  decide +kernel
def t210747 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t210747_ok : checkTreeNode 11 72 14 [1,4,7,10,9,0,6,2,0,3] [13] [] t210747 = true := by
  decide +kernel
def t210746 : CertTree := (.conflictDup 2 4 8 10)
theorem t210746_ok : checkTreeNode 11 72 14 [1,4,7,9,10,0,6,2,13,3] [] [] t210746 = true := by
  decide +kernel
def t210745 : CertTree := (.conflictDup 0 4 5 8)
theorem t210745_ok : checkTreeNode 11 72 14 [1,4,7,9,10,13,6,2,0,3] [] [] t210745 = true := by
  decide +kernel
def t210744 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t210744_ok : checkTreeNode 11 72 14 [1,4,7,9,10,0,6,2,0,3] [13] [] t210744 = true := by
  decide +kernel
def t210743 : CertTree := (.conflictDup 3 6 6 10)
theorem t210743_ok : checkTreeNode 11 72 14 [1,4,0,11,8,6,13,2,7,3] [] [] t210743 = true := by
  decide +kernel
def t210742 : CertTree := (.advance 4 6 t221704)
theorem t210742_ok : checkTreeNode 11 72 14 [1,4,13,11,8,6,0,2,7,3] [] [] t210742 = true := by
  dsimp only [t210742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221704_ok]
  decide +kernel
def t210741 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t210741_ok : checkTreeNode 11 72 14 [1,4,0,11,8,6,0,2,7,3] [13] [] t210741 = true := by
  decide +kernel
def t210740 : CertTree := (.branch false t221701 [(2,t221702),(4,t221703)])
theorem t210740_ok : checkTreeNode 11 72 14 [1,4,0,8,0,6,11,2,7,3] [] [] t210740 = true := by
  dsimp only [t210740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221701_ok,t221702_ok,t221703_ok]
  decide +kernel
def t210739 : CertTree := (.conflictDup 3 6 6 10)
theorem t210739_ok : checkTreeNode 11 72 14 [1,4,0,8,11,6,13,2,7,3] [] [] t210739 = true := by
  decide +kernel
def t210738 : CertTree := (.conflictDup 1 3 4 6)
theorem t210738_ok : checkTreeNode 11 72 14 [1,4,13,8,11,6,0,2,7,3] [] [] t210738 = true := by
  decide +kernel
def t210737 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t210737_ok : checkTreeNode 11 72 14 [1,4,0,8,11,6,0,2,7,3] [13] [] t210737 = true := by
  decide +kernel
def t210736 : CertTree := (.conflictDup 1 3 6 8)
theorem t210736_ok : checkTreeNode 11 72 14 [1,4,11,8,0,6,13,2,7,3] [] [] t210736 = true := by
  decide +kernel
def t210735 : CertTree := (.conflictDup 2 4 4 6)
theorem t210735_ok : checkTreeNode 11 72 14 [1,4,11,8,13,6,0,2,7,3] [] [] t210735 = true := by
  decide +kernel
def t210734 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t210734_ok : checkTreeNode 11 72 14 [1,4,11,8,0,6,0,2,7,3] [13] [] t210734 = true := by
  decide +kernel
def t210733 : CertTree := (.branch false t221698 [(2,t221699),(6,t221700)])
theorem t210733_ok : checkTreeNode 11 72 14 [1,4,0,7,9,6,0,2,8,3] [12] [] t210733 = true := by
  dsimp only [t210733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221698_ok,t221699_ok,t221700_ok]
  decide +kernel
def t210732 : CertTree := (.conflictDup 5 8 8 10)
theorem t210732_ok : checkTreeNode 11 72 14 [1,4,7,0,9,6,8,2,13,3] [] [] t210732 = true := by
  decide +kernel
def t210731 : CertTree := (.conflictDup 0 4 4 8)
theorem t210731_ok : checkTreeNode 11 72 14 [1,4,7,13,9,6,8,2,0,3] [] [] t210731 = true := by
  decide +kernel
def t210730 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210730_ok : checkTreeNode 11 72 14 [1,4,7,0,9,6,8,2,0,3] [13] [] t210730 = true := by
  decide +kernel
def t189414 : CertTree := (.advance 8 10 t210756)
theorem t189414_ok : checkTreeNode 11 72 13 [1,4,0,7,9,11,6,2,10,3] [] [] t189414 = true := by
  dsimp only [t189414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210756_ok]
  decide +kernel
def t189413 : CertTree := (.branch false t210753 [(3,t210754),(8,t210755)])
theorem t189413_ok : checkTreeNode 11 72 13 [1,4,7,0,10,9,6,2,0,3] [] [] t189413 = true := by
  dsimp only [t189413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210753_ok,t210754_ok,t210755_ok]
  decide +kernel
def t189412 : CertTree := (.branch false t210750 [(3,t210751),(8,t210752)])
theorem t189412_ok : checkTreeNode 11 72 13 [1,4,7,0,9,10,6,2,0,3] [] [] t189412 = true := by
  dsimp only [t189412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210750_ok,t210751_ok,t210752_ok]
  decide +kernel
def t189411 : CertTree := (.branch false t210747 [(5,t210748),(8,t210749)])
theorem t189411_ok : checkTreeNode 11 72 13 [1,4,7,10,9,0,6,2,0,3] [] [] t189411 = true := by
  dsimp only [t189411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210747_ok,t210748_ok,t210749_ok]
  decide +kernel
def t189410 : CertTree := (.branch false t210744 [(5,t210745),(8,t210746)])
theorem t189410_ok : checkTreeNode 11 72 13 [1,4,7,9,10,0,6,2,0,3] [] [] t189410 = true := by
  dsimp only [t189410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210744_ok,t210745_ok,t210746_ok]
  decide +kernel
def t189409 : CertTree := (.branch false t210741 [(2,t210742),(6,t210743)])
theorem t189409_ok : checkTreeNode 11 72 13 [1,4,0,11,8,6,0,2,7,3] [] [] t189409 = true := by
  dsimp only [t189409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210741_ok,t210742_ok,t210743_ok]
  decide +kernel
def t189408 : CertTree := (.advance 6 8 t210740)
theorem t189408_ok : checkTreeNode 11 72 13 [1,4,0,8,0,6,11,2,7,3] [] [] t189408 = true := by
  dsimp only [t189408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210740_ok]
  decide +kernel
def t189407 : CertTree := (.branch false t210737 [(2,t210738),(6,t210739)])
theorem t189407_ok : checkTreeNode 11 72 13 [1,4,0,8,11,6,0,2,7,3] [] [] t189407 = true := by
  dsimp only [t189407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210737_ok,t210738_ok,t210739_ok]
  decide +kernel
def t189406 : CertTree := (.branch false t210734 [(4,t210735),(6,t210736)])
theorem t189406_ok : checkTreeNode 11 72 13 [1,4,11,8,0,6,0,2,7,3] [] [] t189406 = true := by
  dsimp only [t189406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210734_ok,t210735_ok,t210736_ok]
  decide +kernel
def t189405 : CertTree := (.conflictDup 3 6 6 9)
theorem t189405_ok : checkTreeNode 11 72 13 [1,4,0,7,9,6,12,2,8,3] [] [] t189405 = true := by
  decide +kernel
def t189404 : CertTree := (.conflictDup 1 3 3 5)
theorem t189404_ok : checkTreeNode 11 72 13 [1,4,12,7,9,6,0,2,8,3] [] [] t189404 = true := by
  decide +kernel
def t189403 : CertTree := (.advance 7 10 t210733)
theorem t189403_ok : checkTreeNode 11 72 13 [1,4,0,7,9,6,0,2,8,3] [12] [] t189403 = true := by
  dsimp only [t189403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210733_ok]
  decide +kernel
def t189402 : CertTree := (.branch false t210730 [(3,t210731),(8,t210732)])
theorem t189402_ok : checkTreeNode 11 72 13 [1,4,7,0,9,6,8,2,0,3] [] [] t189402 = true := by
  dsimp only [t189402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210730_ok,t210731_ok,t210732_ok]
  decide +kernel
def t159305 : CertTree := (.conflictDup 4 6 7 10)
theorem t159305_ok : checkTreeNode 11 72 12 [1,4,0,10,9,7,6,2,11,3] [] [] t159305 = true := by
  decide +kernel
def t159304 : CertTree := (.conflictDup 1 3 5 8)
theorem t159304_ok : checkTreeNode 11 72 12 [1,4,11,10,9,7,6,2,0,3] [] [] t159304 = true := by
  decide +kernel
def t159303 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159303_ok : checkTreeNode 11 72 12 [1,4,0,10,9,7,6,2,0,3] [11] [] t159303 = true := by
  decide +kernel
def t159302 : CertTree := (.conflictDup 5 7 7 9)
theorem t159302_ok : checkTreeNode 11 72 12 [1,4,0,9,10,7,6,2,11,3] [] [] t159302 = true := by
  decide +kernel
def t159301 : CertTree := (.conflictDup 1 3 5 8)
theorem t159301_ok : checkTreeNode 11 72 12 [1,4,11,9,10,7,6,2,0,3] [] [] t159301 = true := by
  decide +kernel
def t159300 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159300_ok : checkTreeNode 11 72 12 [1,4,0,9,10,7,6,2,0,3] [11] [] t159300 = true := by
  decide +kernel
def t159299 : CertTree := (.conflictDup 4 6 6 9)
theorem t159299_ok : checkTreeNode 11 72 12 [1,4,0,9,7,11,6,2,10,3] [] [] t159299 = true := by
  decide +kernel
def t159298 : CertTree := (.conflictDup 1 3 7 10)
theorem t159298_ok : checkTreeNode 11 72 12 [1,4,11,9,7,0,6,2,10,3] [] [] t159298 = true := by
  decide +kernel
def t159297 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159297_ok : checkTreeNode 11 72 12 [1,4,0,9,7,0,6,2,10,3] [11] [] t159297 = true := by
  decide +kernel
def t159296 : CertTree := (.conflictDup 1 3 8 10)
theorem t159296_ok : checkTreeNode 11 72 12 [1,4,10,9,7,0,6,2,11,3] [] [] t159296 = true := by
  decide +kernel
def t159295 : CertTree := (.conflictDup 2 4 5 8)
theorem t159295_ok : checkTreeNode 11 72 12 [1,4,10,9,7,11,6,2,0,3] [] [] t159295 = true := by
  decide +kernel
def t159294 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159294_ok : checkTreeNode 11 72 12 [1,4,10,9,7,0,6,2,0,3] [11] [] t159294 = true := by
  decide +kernel
def t159293 : CertTree := (.conflictDup 0 3 8 10)
theorem t159293_ok : checkTreeNode 11 72 12 [1,4,9,0,7,10,6,2,11,3] [] [] t159293 = true := by
  decide +kernel
def t159292 : CertTree := (.conflictDup 3 5 5 8)
theorem t159292_ok : checkTreeNode 11 72 12 [1,4,9,11,7,10,6,2,0,3] [] [] t159292 = true := by
  decide +kernel
def t159291 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t159291_ok : checkTreeNode 11 72 12 [1,4,9,0,7,10,6,2,0,3] [11] [] t159291 = true := by
  decide +kernel
def t159290 : CertTree := (.conflictDup 0 3 8 10)
theorem t159290_ok : checkTreeNode 11 72 12 [1,4,9,10,7,0,6,2,11,3] [] [] t159290 = true := by
  decide +kernel
def t159289 : CertTree := (.conflictDup 2 4 5 8)
theorem t159289_ok : checkTreeNode 11 72 12 [1,4,9,10,7,11,6,2,0,3] [] [] t159289 = true := by
  decide +kernel
def t159288 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159288_ok : checkTreeNode 11 72 12 [1,4,9,10,7,0,6,2,0,3] [11] [] t159288 = true := by
  decide +kernel
def t159287 : CertTree := (.advance 7 9 t189414)
theorem t159287_ok : checkTreeNode 11 72 12 [1,4,0,7,9,11,6,2,10,3] [] [] t159287 = true := by
  dsimp only [t159287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189414_ok]
  decide +kernel
def t159286 : CertTree := (.conflictDup 1 3 7 10)
theorem t159286_ok : checkTreeNode 11 72 12 [1,4,11,7,9,0,6,2,10,3] [] [] t159286 = true := by
  decide +kernel
def t159285 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159285_ok : checkTreeNode 11 72 12 [1,4,0,7,9,0,6,2,10,3] [11] [] t159285 = true := by
  decide +kernel
def t159284 : CertTree := (.conflictDup 1 3 8 10)
theorem t159284_ok : checkTreeNode 11 72 12 [1,4,10,7,9,0,6,2,11,3] [] [] t159284 = true := by
  decide +kernel
def t159283 : CertTree := (.conflictDup 2 4 5 7)
theorem t159283_ok : checkTreeNode 11 72 12 [1,4,10,7,9,11,6,2,0,3] [] [] t159283 = true := by
  decide +kernel
def t159282 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159282_ok : checkTreeNode 11 72 12 [1,4,10,7,9,0,6,2,0,3] [11] [] t159282 = true := by
  decide +kernel
def t159281 : CertTree := (.conflictDup 0 3 8 10)
theorem t159281_ok : checkTreeNode 11 72 12 [1,4,9,7,10,0,6,2,11,3] [] [] t159281 = true := by
  decide +kernel
def t159280 : CertTree := (.conflictDup 3 5 5 7)
theorem t159280_ok : checkTreeNode 11 72 12 [1,4,9,7,10,11,6,2,0,3] [] [] t159280 = true := by
  decide +kernel
def t159279 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159279_ok : checkTreeNode 11 72 12 [1,4,9,7,10,0,6,2,0,3] [11] [] t159279 = true := by
  decide +kernel
def t159278 : CertTree := (.advance 0 3 t189413)
theorem t159278_ok : checkTreeNode 11 72 12 [1,4,7,0,10,9,6,2,0,3] [] [] t159278 = true := by
  dsimp only [t159278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189413_ok]
  decide +kernel
def t159277 : CertTree := (.advance 0 3 t189412)
theorem t159277_ok : checkTreeNode 11 72 12 [1,4,7,0,9,10,6,2,0,3] [] [] t159277 = true := by
  dsimp only [t159277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189412_ok]
  decide +kernel
def t159276 : CertTree := (.advance 0 3 t189411)
theorem t159276_ok : checkTreeNode 11 72 12 [1,4,7,10,9,0,6,2,0,3] [] [] t159276 = true := by
  dsimp only [t159276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189411_ok]
  decide +kernel
def t159275 : CertTree := (.advance 0 3 t189410)
theorem t159275_ok : checkTreeNode 11 72 12 [1,4,7,9,10,0,6,2,0,3] [] [] t159275 = true := by
  dsimp only [t159275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189410_ok]
  decide +kernel
def t159274 : CertTree := (.dual 10001 [(1429,p 0xb24318818c2),(4285,p 0x1218c6)] [])
theorem t159274_ok : checkTreeNode 11 72 12 [1,4,0,0,8,6,11,2,7,3] [] [] t159274 = true := by
  decide +kernel
def t159273 : CertTree := (.advance 7 10 t189409)
theorem t159273_ok : checkTreeNode 11 72 12 [1,4,0,11,8,6,0,2,7,3] [] [] t159273 = true := by
  dsimp only [t159273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189409_ok]
  decide +kernel
def t159272 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t159272_ok : checkTreeNode 11 72 12 [1,4,11,0,8,6,0,2,7,3] [] [] t159272 = true := by
  decide +kernel
def t159271 : CertTree := (.dual 10000 [(455,p 0xa92730d24418820c2),(227,p 0x990730d24418820c2),(454,p 0x990730d24418818c2),(1591,p 0x839c58e18c4),(228,p 0x739c48e18c4),(227,p 0x2108)] [])
theorem t159271_ok : checkTreeNode 11 72 12 [1,4,0,0,8,6,0,2,7,3] [11] [] t159271 = true := by
  decide +kernel
def t159270 : CertTree := (.advance 7 10 t189408)
theorem t159270_ok : checkTreeNode 11 72 12 [1,4,0,8,0,6,11,2,7,3] [] [] t159270 = true := by
  dsimp only [t159270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189408_ok]
  decide +kernel
def t159269 : CertTree := (.advance 7 10 t189407)
theorem t159269_ok : checkTreeNode 11 72 12 [1,4,0,8,11,6,0,2,7,3] [] [] t159269 = true := by
  dsimp only [t159269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189407_ok]
  decide +kernel
def t159268 : CertTree := (.advance 7 10 t189406)
theorem t159268_ok : checkTreeNode 11 72 12 [1,4,11,8,0,6,0,2,7,3] [] [] t159268 = true := by
  dsimp only [t159268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189406_ok]
  decide +kernel
def t159267 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t159267_ok : checkTreeNode 11 72 12 [1,4,0,8,0,6,0,2,7,3] [11] [] t159267 = true := by
  decide +kernel
def t159266 : CertTree := (.conflictDup 4 6 8 10)
theorem t159266_ok : checkTreeNode 11 72 12 [1,4,0,10,8,6,7,2,11,3] [] [] t159266 = true := by
  decide +kernel
def t159265 : CertTree := (.conflictDup 1 3 5 8)
theorem t159265_ok : checkTreeNode 11 72 12 [1,4,11,10,8,6,7,2,0,3] [] [] t159265 = true := by
  decide +kernel
def t159264 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159264_ok : checkTreeNode 11 72 12 [1,4,0,10,8,6,7,2,0,3] [11] [] t159264 = true := by
  decide +kernel
def t159263 : CertTree := (.conflictDup 4 6 7 10)
theorem t159263_ok : checkTreeNode 11 72 12 [1,4,0,8,10,6,7,2,11,3] [] [] t159263 = true := by
  decide +kernel
def t159262 : CertTree := (.conflictDup 1 3 5 8)
theorem t159262_ok : checkTreeNode 11 72 12 [1,4,11,8,10,6,7,2,0,3] [] [] t159262 = true := by
  decide +kernel
def t159261 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159261_ok : checkTreeNode 11 72 12 [1,4,0,8,10,6,7,2,0,3] [11] [] t159261 = true := by
  decide +kernel
def t159260 : CertTree := (.branch false t189403 [(2,t189404),(6,t189405)])
theorem t159260_ok : checkTreeNode 11 72 12 [1,4,0,7,9,6,0,2,8,3] [] [] t159260 = true := by
  dsimp only [t159260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189403_ok,t189404_ok,t189405_ok]
  decide +kernel
def t159259 : CertTree := (.advance 0 3 t189402)
theorem t159259_ok : checkTreeNode 11 72 12 [1,4,7,0,9,6,8,2,0,3] [] [] t159259 = true := by
  dsimp only [t159259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189402_ok]
  decide +kernel
def t122873 : CertTree := (.conflictDup 5 7 8 10)
theorem t122873_ok : checkTreeNode 11 72 11 [1,4,0,0,9,7,6,2,10,3] [] [] t122873 = true := by
  decide +kernel
def t122872 : CertTree := (.branch false t159303 [(2,t159304),(8,t159305)])
theorem t122872_ok : checkTreeNode 11 72 11 [1,4,0,10,9,7,6,2,0,3] [] [] t122872 = true := by
  dsimp only [t122872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159303_ok,t159304_ok,t159305_ok]
  decide +kernel
def t122871 : CertTree := (.conflictDup 0 3 5 8)
theorem t122871_ok : checkTreeNode 11 72 11 [1,4,10,0,9,7,6,2,0,3] [] [] t122871 = true := by
  decide +kernel
def t122870 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t122870_ok : checkTreeNode 11 72 11 [1,4,0,0,9,7,6,2,0,3] [10] [] t122870 = true := by
  decide +kernel
def t122869 : CertTree := (.conflictDup 5 7 8 10)
theorem t122869_ok : checkTreeNode 11 72 11 [1,4,0,9,0,7,6,2,10,3] [] [] t122869 = true := by
  decide +kernel
def t122868 : CertTree := (.branch false t159300 [(2,t159301),(8,t159302)])
theorem t122868_ok : checkTreeNode 11 72 11 [1,4,0,9,10,7,6,2,0,3] [] [] t122868 = true := by
  dsimp only [t122868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159300_ok,t159301_ok,t159302_ok]
  decide +kernel
def t122867 : CertTree := (.conflictDup 0 3 5 8)
theorem t122867_ok : checkTreeNode 11 72 11 [1,4,10,9,0,7,6,2,0,3] [] [] t122867 = true := by
  decide +kernel
def t122866 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122866_ok : checkTreeNode 11 72 11 [1,4,0,9,0,7,6,2,0,3] [10] [] t122866 = true := by
  decide +kernel
def t122865 : CertTree := (.conflictDup 4 6 6 9)
theorem t122865_ok : checkTreeNode 11 72 11 [1,4,0,0,7,10,6,2,9,3] [] [] t122865 = true := by
  decide +kernel
def t122864 : CertTree := (.conflictDup 3 5 6 9)
theorem t122864_ok : checkTreeNode 11 72 11 [1,4,0,10,7,0,6,2,9,3] [] [] t122864 = true := by
  decide +kernel
def t122863 : CertTree := (.conflictDup 1 3 7 10)
theorem t122863_ok : checkTreeNode 11 72 11 [1,4,10,0,7,0,6,2,9,3] [] [] t122863 = true := by
  decide +kernel
def t122862 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122862_ok : checkTreeNode 11 72 11 [1,4,0,0,7,0,6,2,9,3] [10] [] t122862 = true := by
  decide +kernel
def t122861 : CertTree := (.conflictDup 5 7 7 10)
theorem t122861_ok : checkTreeNode 11 72 11 [1,4,0,0,7,9,6,2,10,3] [] [] t122861 = true := by
  decide +kernel
def t122860 : CertTree := (.conflictDup 3 5 5 8)
theorem t122860_ok : checkTreeNode 11 72 11 [1,4,0,10,7,9,6,2,0,3] [] [] t122860 = true := by
  decide +kernel
def t122859 : CertTree := (.conflictDup 0 3 5 7)
theorem t122859_ok : checkTreeNode 11 72 11 [1,4,10,0,7,9,6,2,0,3] [] [] t122859 = true := by
  decide +kernel
def t122858 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t122858_ok : checkTreeNode 11 72 11 [1,4,0,0,7,9,6,2,0,3] [10] [] t122858 = true := by
  decide +kernel
def t122857 : CertTree := (.branch false t159297 [(2,t159298),(5,t159299)])
theorem t122857_ok : checkTreeNode 11 72 11 [1,4,0,9,7,0,6,2,10,3] [] [] t122857 = true := by
  dsimp only [t122857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159297_ok,t159298_ok,t159299_ok]
  decide +kernel
def t122856 : CertTree := (.conflictDup 3 5 5 7)
theorem t122856_ok : checkTreeNode 11 72 11 [1,4,0,9,7,10,6,2,0,3] [] [] t122856 = true := by
  decide +kernel
def t122855 : CertTree := (.branch false t159294 [(5,t159295),(8,t159296)])
theorem t122855_ok : checkTreeNode 11 72 11 [1,4,10,9,7,0,6,2,0,3] [] [] t122855 = true := by
  dsimp only [t122855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159294_ok,t159295_ok,t159296_ok]
  decide +kernel
def t122854 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122854_ok : checkTreeNode 11 72 11 [1,4,0,9,7,0,6,2,0,3] [10] [] t122854 = true := by
  decide +kernel
def t122853 : CertTree := (.conflictDup 1 3 8 10)
theorem t122853_ok : checkTreeNode 11 72 11 [1,4,9,0,7,0,6,2,10,3] [] [] t122853 = true := by
  decide +kernel
def t122852 : CertTree := (.branch false t159291 [(3,t159292),(8,t159293)])
theorem t122852_ok : checkTreeNode 11 72 11 [1,4,9,0,7,10,6,2,0,3] [] [] t122852 = true := by
  dsimp only [t122852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159291_ok,t159292_ok,t159293_ok]
  decide +kernel
def t122851 : CertTree := (.branch false t159288 [(5,t159289),(8,t159290)])
theorem t122851_ok : checkTreeNode 11 72 11 [1,4,9,10,7,0,6,2,0,3] [] [] t122851 = true := by
  dsimp only [t122851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159288_ok,t159289_ok,t159290_ok]
  decide +kernel
def t122850 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122850_ok : checkTreeNode 11 72 11 [1,4,9,0,7,0,6,2,0,3] [10] [] t122850 = true := by
  decide +kernel
def t122849 : CertTree := (.dual 4 [(1,p 0x1a294824318818c2),(1,p 0x294a)] [])
theorem t122849_ok : checkTreeNode 11 72 11 [1,4,0,7,0,10,6,2,9,3] [] [] t122849 = true := by
  decide +kernel
def t122848 : CertTree := (.conflictDup 3 5 6 9)
theorem t122848_ok : checkTreeNode 11 72 11 [1,4,0,7,10,0,6,2,9,3] [] [] t122848 = true := by
  decide +kernel
def t122847 : CertTree := (.conflictDup 1 3 7 10)
theorem t122847_ok : checkTreeNode 11 72 11 [1,4,10,7,0,0,6,2,9,3] [] [] t122847 = true := by
  decide +kernel
def t122846 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t122846_ok : checkTreeNode 11 72 11 [1,4,0,7,0,0,6,2,9,3] [10] [] t122846 = true := by
  decide +kernel
def t122845 : CertTree := (.conflictDup 5 7 7 10)
theorem t122845_ok : checkTreeNode 11 72 11 [1,4,0,7,0,9,6,2,10,3] [] [] t122845 = true := by
  decide +kernel
def t122844 : CertTree := (.conflictDup 3 5 5 8)
theorem t122844_ok : checkTreeNode 11 72 11 [1,4,0,7,10,9,6,2,0,3] [] [] t122844 = true := by
  decide +kernel
def t122843 : CertTree := (.conflictDup 2 4 5 8)
theorem t122843_ok : checkTreeNode 11 72 11 [1,4,10,7,0,9,6,2,0,3] [] [] t122843 = true := by
  decide +kernel
def t122842 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122842_ok : checkTreeNode 11 72 11 [1,4,0,7,0,9,6,2,0,3] [10] [] t122842 = true := by
  decide +kernel
def t122841 : CertTree := (.branch false t159285 [(2,t159286),(5,t159287)])
theorem t122841_ok : checkTreeNode 11 72 11 [1,4,0,7,9,0,6,2,10,3] [] [] t122841 = true := by
  dsimp only [t122841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159285_ok,t159286_ok,t159287_ok]
  decide +kernel
def t122840 : CertTree := (.conflictDup 3 5 5 7)
theorem t122840_ok : checkTreeNode 11 72 11 [1,4,0,7,9,10,6,2,0,3] [] [] t122840 = true := by
  decide +kernel
def t122839 : CertTree := (.branch false t159282 [(5,t159283),(8,t159284)])
theorem t122839_ok : checkTreeNode 11 72 11 [1,4,10,7,9,0,6,2,0,3] [] [] t122839 = true := by
  dsimp only [t122839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159282_ok,t159283_ok,t159284_ok]
  decide +kernel
def t122838 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122838_ok : checkTreeNode 11 72 11 [1,4,0,7,9,0,6,2,0,3] [10] [] t122838 = true := by
  decide +kernel
def t122837 : CertTree := (.conflictDup 1 3 8 10)
theorem t122837_ok : checkTreeNode 11 72 11 [1,4,9,7,0,0,6,2,10,3] [] [] t122837 = true := by
  decide +kernel
def t122836 : CertTree := (.conflictDup 2 4 5 7)
theorem t122836_ok : checkTreeNode 11 72 11 [1,4,9,7,0,10,6,2,0,3] [] [] t122836 = true := by
  decide +kernel
def t122835 : CertTree := (.branch false t159279 [(5,t159280),(8,t159281)])
theorem t122835_ok : checkTreeNode 11 72 11 [1,4,9,7,10,0,6,2,0,3] [] [] t122835 = true := by
  dsimp only [t122835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159279_ok,t159280_ok,t159281_ok]
  decide +kernel
def t122834 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t122834_ok : checkTreeNode 11 72 11 [1,4,9,7,0,0,6,2,0,3] [10] [] t122834 = true := by
  decide +kernel
def t122833 : CertTree := (.conflictDup 5 7 7 10)
theorem t122833_ok : checkTreeNode 11 72 11 [1,4,7,0,0,9,6,2,10,3] [] [] t122833 = true := by
  decide +kernel
def t122832 : CertTree := (.advance 1 3 t159278)
theorem t122832_ok : checkTreeNode 11 72 11 [1,4,7,0,10,9,6,2,0,3] [] [] t122832 = true := by
  dsimp only [t122832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159278_ok]
  decide +kernel
def t122831 : CertTree := (.conflictDup 2 4 5 8)
theorem t122831_ok : checkTreeNode 11 72 11 [1,4,7,10,0,9,6,2,0,3] [] [] t122831 = true := by
  decide +kernel
def t122830 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t122830_ok : checkTreeNode 11 72 11 [1,4,7,0,0,9,6,2,0,3] [10] [] t122830 = true := by
  decide +kernel
def t122829 : CertTree := (.conflictDup 0 3 7 9)
theorem t122829_ok : checkTreeNode 11 72 11 [1,4,7,0,9,0,6,2,10,3] [] [] t122829 = true := by
  decide +kernel
def t122828 : CertTree := (.advance 1 3 t159277)
theorem t122828_ok : checkTreeNode 11 72 11 [1,4,7,0,9,10,6,2,0,3] [] [] t122828 = true := by
  dsimp only [t122828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159277_ok]
  decide +kernel
def t122827 : CertTree := (.advance 1 3 t159276)
theorem t122827_ok : checkTreeNode 11 72 11 [1,4,7,10,9,0,6,2,0,3] [] [] t122827 = true := by
  dsimp only [t122827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159276_ok]
  decide +kernel
def t122826 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122826_ok : checkTreeNode 11 72 11 [1,4,7,0,9,0,6,2,0,3] [10] [] t122826 = true := by
  decide +kernel
def t122825 : CertTree := (.conflictDup 0 3 7 9)
theorem t122825_ok : checkTreeNode 11 72 11 [1,4,7,9,0,0,6,2,10,3] [] [] t122825 = true := by
  decide +kernel
def t122824 : CertTree := (.conflictDup 2 4 5 7)
theorem t122824_ok : checkTreeNode 11 72 11 [1,4,7,9,0,10,6,2,0,3] [] [] t122824 = true := by
  decide +kernel
def t122823 : CertTree := (.advance 1 3 t159275)
theorem t122823_ok : checkTreeNode 11 72 11 [1,4,7,9,10,0,6,2,0,3] [] [] t122823 = true := by
  dsimp only [t122823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159275_ok]
  decide +kernel
def t122822 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t122822_ok : checkTreeNode 11 72 11 [1,4,7,9,0,0,6,2,0,3] [10] [] t122822 = true := by
  decide +kernel
def t122821 : CertTree := (.branch false t159271 [(2,t159272),(3,t159273),(6,t159274)])
theorem t122821_ok : checkTreeNode 11 72 11 [1,4,0,0,8,6,0,2,7,3] [] [] t122821 = true := by
  dsimp only [t122821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159271_ok,t159272_ok,t159273_ok,t159274_ok]
  decide +kernel
def t122820 : CertTree := (.branch false t159267 [(2,t159268),(4,t159269),(6,t159270)])
theorem t122820_ok : checkTreeNode 11 72 11 [1,4,0,8,0,6,0,2,7,3] [] [] t122820 = true := by
  dsimp only [t122820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159267_ok,t159268_ok,t159269_ok,t159270_ok]
  decide +kernel
def t122819 : CertTree := (.conflictDup 5 7 8 10)
theorem t122819_ok : checkTreeNode 11 72 11 [1,4,0,0,8,6,7,2,10,3] [] [] t122819 = true := by
  decide +kernel
def t122818 : CertTree := (.branch false t159264 [(2,t159265),(8,t159266)])
theorem t122818_ok : checkTreeNode 11 72 11 [1,4,0,10,8,6,7,2,0,3] [] [] t122818 = true := by
  dsimp only [t122818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159264_ok,t159265_ok,t159266_ok]
  decide +kernel
def t122817 : CertTree := (.conflictDup 0 3 5 8)
theorem t122817_ok : checkTreeNode 11 72 11 [1,4,10,0,8,6,7,2,0,3] [] [] t122817 = true := by
  decide +kernel
def t122816 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t122816_ok : checkTreeNode 11 72 11 [1,4,0,0,8,6,7,2,0,3] [10] [] t122816 = true := by
  decide +kernel
def t122815 : CertTree := (.conflictDup 5 7 8 10)
theorem t122815_ok : checkTreeNode 11 72 11 [1,4,0,8,0,6,7,2,10,3] [] [] t122815 = true := by
  decide +kernel
def t122814 : CertTree := (.branch false t159261 [(2,t159262),(8,t159263)])
theorem t122814_ok : checkTreeNode 11 72 11 [1,4,0,8,10,6,7,2,0,3] [] [] t122814 = true := by
  dsimp only [t122814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159261_ok,t159262_ok,t159263_ok]
  decide +kernel
def t122813 : CertTree := (.conflictDup 0 3 5 8)
theorem t122813_ok : checkTreeNode 11 72 11 [1,4,10,8,0,6,7,2,0,3] [] [] t122813 = true := by
  decide +kernel
def t122812 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122812_ok : checkTreeNode 11 72 11 [1,4,0,8,0,6,7,2,0,3] [10] [] t122812 = true := by
  decide +kernel
def t122811 : CertTree := (.conflictDup 6 8 8 10)
theorem t122811_ok : checkTreeNode 11 72 11 [1,4,0,8,7,6,10,2,9,3] [] [] t122811 = true := by
  decide +kernel
def t122810 : CertTree := (.conflictDup 1 3 7 10)
theorem t122810_ok : checkTreeNode 11 72 11 [1,4,10,8,7,6,0,2,9,3] [] [] t122810 = true := by
  decide +kernel
def t122809 : CertTree := (.dual 2 [(1,p 0x839c18c6),(1,p 0x18c6)] [])
theorem t122809_ok : checkTreeNode 11 72 11 [1,4,0,8,7,6,0,2,9,3] [10] [] t122809 = true := by
  decide +kernel
def t122808 : CertTree := (.advance 8 10 t159260)
theorem t122808_ok : checkTreeNode 11 72 11 [1,4,0,7,9,6,0,2,8,3] [] [] t122808 = true := by
  dsimp only [t122808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159260_ok]
  decide +kernel
def t122807 : CertTree := (.advance 1 3 t159259)
theorem t122807_ok : checkTreeNode 11 72 11 [1,4,7,0,9,6,8,2,0,3] [] [] t122807 = true := by
  dsimp only [t122807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159259_ok]
  decide +kernel
def t122806 : CertTree := (.conflictDup 0 3 7 9)
theorem t122806_ok : checkTreeNode 11 72 11 [1,4,7,9,8,6,0,2,10,3] [] [] t122806 = true := by
  decide +kernel
def t122805 : CertTree := (.conflictDup 0 3 6 8)
theorem t122805_ok : checkTreeNode 11 72 11 [1,4,7,9,8,6,10,2,0,3] [] [] t122805 = true := by
  decide +kernel
def t122804 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122804_ok : checkTreeNode 11 72 11 [1,4,7,9,8,6,0,2,0,3] [10] [] t122804 = true := by
  decide +kernel
def t84181 : CertTree := (.dual 5 [(1,p 0x3c924318818c2),(1,p 0x59218c6),(1,p 0x162108),(1,p 0x2108)] [])
theorem t84181_ok : checkTreeNode 11 72 10 [1,4,0,0,0,7,6,2,9,3] [] [] t84181 = true := by
  decide +kernel
def t84180 : CertTree := (.branch false t122870 [(2,t122871),(3,t122872),(8,t122873)])
theorem t84180_ok : checkTreeNode 11 72 10 [1,4,0,0,9,7,6,2,0,3] [] [] t84180 = true := by
  dsimp only [t84180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122870_ok,t122871_ok,t122872_ok,t122873_ok]
  decide +kernel
def t84179 : CertTree := (.branch false t122866 [(2,t122867),(4,t122868),(8,t122869)])
theorem t84179_ok : checkTreeNode 11 72 10 [1,4,0,9,0,7,6,2,0,3] [] [] t84179 = true := by
  dsimp only [t84179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122866_ok,t122867_ok,t122868_ok,t122869_ok]
  decide +kernel
def t84178 : CertTree := (.conflictDup 1 3 5 7)
theorem t84178_ok : checkTreeNode 11 72 10 [1,4,9,0,0,7,6,2,0,3] [] [] t84178 = true := by
  decide +kernel
def t84177 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t84177_ok : checkTreeNode 11 72 10 [1,4,0,0,0,7,6,2,0,3] [9] [] t84177 = true := by
  decide +kernel
def t84176 : CertTree := (.branch false t122862 [(2,t122863),(3,t122864),(5,t122865)])
theorem t84176_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,6,2,9,3] [] [] t84176 = true := by
  dsimp only [t84176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122862_ok,t122863_ok,t122864_ok,t122865_ok]
  decide +kernel
def t84175 : CertTree := (.branch false t122858 [(2,t122859),(3,t122860),(8,t122861)])
theorem t84175_ok : checkTreeNode 11 72 10 [1,4,0,0,7,9,6,2,0,3] [] [] t84175 = true := by
  dsimp only [t84175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122858_ok,t122859_ok,t122860_ok,t122861_ok]
  decide +kernel
def t84174 : CertTree := (.branch false t122854 [(2,t122855),(5,t122856),(8,t122857)])
theorem t84174_ok : checkTreeNode 11 72 10 [1,4,0,9,7,0,6,2,0,3] [] [] t84174 = true := by
  dsimp only [t84174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122854_ok,t122855_ok,t122856_ok,t122857_ok]
  decide +kernel
def t84173 : CertTree := (.branch false t122850 [(3,t122851),(5,t122852),(8,t122853)])
theorem t84173_ok : checkTreeNode 11 72 10 [1,4,9,0,7,0,6,2,0,3] [] [] t84173 = true := by
  dsimp only [t84173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122850_ok,t122851_ok,t122852_ok,t122853_ok]
  decide +kernel
def t84172 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t84172_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,6,2,0,3] [9] [] t84172 = true := by
  decide +kernel
def t84171 : CertTree := (.branch false t122846 [(2,t122847),(4,t122848),(5,t122849)])
theorem t84171_ok : checkTreeNode 11 72 10 [1,4,0,7,0,0,6,2,9,3] [] [] t84171 = true := by
  dsimp only [t84171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122846_ok,t122847_ok,t122848_ok,t122849_ok]
  decide +kernel
def t84170 : CertTree := (.branch false t122842 [(2,t122843),(4,t122844),(8,t122845)])
theorem t84170_ok : checkTreeNode 11 72 10 [1,4,0,7,0,9,6,2,0,3] [] [] t84170 = true := by
  dsimp only [t84170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122842_ok,t122843_ok,t122844_ok,t122845_ok]
  decide +kernel
def t84169 : CertTree := (.branch false t122838 [(2,t122839),(5,t122840),(8,t122841)])
theorem t84169_ok : checkTreeNode 11 72 10 [1,4,0,7,9,0,6,2,0,3] [] [] t84169 = true := by
  dsimp only [t84169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122838_ok,t122839_ok,t122840_ok,t122841_ok]
  decide +kernel
def t84168 : CertTree := (.branch false t122834 [(4,t122835),(5,t122836),(8,t122837)])
theorem t84168_ok : checkTreeNode 11 72 10 [1,4,9,7,0,0,6,2,0,3] [] [] t84168 = true := by
  dsimp only [t84168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122834_ok,t122835_ok,t122836_ok,t122837_ok]
  decide +kernel
def t84167 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t84167_ok : checkTreeNode 11 72 10 [1,4,0,7,0,0,6,2,0,3] [9] [] t84167 = true := by
  decide +kernel
def t84166 : CertTree := (.conflictDup 0 3 8 10)
theorem t84166_ok : checkTreeNode 11 72 10 [1,4,7,0,0,0,6,2,9,3] [] [] t84166 = true := by
  decide +kernel
def t84165 : CertTree := (.branch false t122830 [(3,t122831),(4,t122832),(8,t122833)])
theorem t84165_ok : checkTreeNode 11 72 10 [1,4,7,0,0,9,6,2,0,3] [] [] t84165 = true := by
  dsimp only [t84165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122830_ok,t122831_ok,t122832_ok,t122833_ok]
  decide +kernel
def t84164 : CertTree := (.branch false t122826 [(3,t122827),(5,t122828),(8,t122829)])
theorem t84164_ok : checkTreeNode 11 72 10 [1,4,7,0,9,0,6,2,0,3] [] [] t84164 = true := by
  dsimp only [t84164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122826_ok,t122827_ok,t122828_ok,t122829_ok]
  decide +kernel
def t84163 : CertTree := (.branch false t122822 [(4,t122823),(5,t122824),(8,t122825)])
theorem t84163_ok : checkTreeNode 11 72 10 [1,4,7,9,0,0,6,2,0,3] [] [] t84163 = true := by
  dsimp only [t84163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122822_ok,t122823_ok,t122824_ok,t122825_ok]
  decide +kernel
def t84162 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t84162_ok : checkTreeNode 11 72 10 [1,4,7,0,0,0,6,2,0,3] [9] [] t84162 = true := by
  decide +kernel
def t84161 : CertTree := (.advance 8 10 t122821)
theorem t84161_ok : checkTreeNode 11 72 10 [1,4,0,0,8,6,0,2,7,3] [] [] t84161 = true := by
  dsimp only [t84161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122821_ok]
  decide +kernel
def t84160 : CertTree := (.advance 8 10 t122820)
theorem t84160_ok : checkTreeNode 11 72 10 [1,4,0,8,0,6,0,2,7,3] [] [] t84160 = true := by
  dsimp only [t84160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122820_ok]
  decide +kernel
def t84159 : CertTree := (.branch false t122816 [(2,t122817),(3,t122818),(8,t122819)])
theorem t84159_ok : checkTreeNode 11 72 10 [1,4,0,0,8,6,7,2,0,3] [] [] t84159 = true := by
  dsimp only [t84159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122816_ok,t122817_ok,t122818_ok,t122819_ok]
  decide +kernel
def t84158 : CertTree := (.branch false t122812 [(2,t122813),(4,t122814),(8,t122815)])
theorem t84158_ok : checkTreeNode 11 72 10 [1,4,0,8,0,6,7,2,0,3] [] [] t84158 = true := by
  dsimp only [t84158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122812_ok,t122813_ok,t122814_ok,t122815_ok]
  decide +kernel
def t84157 : CertTree := (.conflictDup 5 7 7 10)
theorem t84157_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,8,2,9,3] [] [] t84157 = true := by
  decide +kernel
def t84156 : CertTree := (.conflictDup 3 5 5 8)
theorem t84156_ok : checkTreeNode 11 72 10 [1,4,0,9,7,6,8,2,0,3] [] [] t84156 = true := by
  decide +kernel
def t84155 : CertTree := (.conflictDup 0 3 5 7)
theorem t84155_ok : checkTreeNode 11 72 10 [1,4,9,0,7,6,8,2,0,3] [] [] t84155 = true := by
  decide +kernel
def t84154 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t84154_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,8,2,0,3] [9] [] t84154 = true := by
  decide +kernel
def t84153 : CertTree := (.branch false t122809 [(2,t122810),(6,t122811)])
theorem t84153_ok : checkTreeNode 11 72 10 [1,4,0,8,7,6,0,2,9,3] [] [] t84153 = true := by
  dsimp only [t84153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122809_ok,t122810_ok,t122811_ok]
  decide +kernel
def t84152 : CertTree := (.conflictDup 3 5 5 7)
theorem t84152_ok : checkTreeNode 11 72 10 [1,4,0,8,7,6,9,2,0,3] [] [] t84152 = true := by
  decide +kernel
def t84151 : CertTree := (.conflictDup 1 3 4 6)
theorem t84151_ok : checkTreeNode 11 72 10 [1,4,9,8,7,6,0,2,0,3] [] [] t84151 = true := by
  decide +kernel
def t84150 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84150_ok : checkTreeNode 11 72 10 [1,4,0,8,7,6,0,2,0,3] [9] [] t84150 = true := by
  decide +kernel
def t84149 : CertTree := (.conflictDup 6 8 8 10)
theorem t84149_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,9,2,8,3] [] [] t84149 = true := by
  decide +kernel
def t84148 : CertTree := (.advance 7 9 t122808)
theorem t84148_ok : checkTreeNode 11 72 10 [1,4,0,7,9,6,0,2,8,3] [] [] t84148 = true := by
  dsimp only [t84148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122808_ok]
  decide +kernel
def t84147 : CertTree := (.conflictDup 1 3 7 10)
theorem t84147_ok : checkTreeNode 11 72 10 [1,4,9,7,0,6,0,2,8,3] [] [] t84147 = true := by
  decide +kernel
def t84146 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t84146_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,0,2,8,3] [9] [] t84146 = true := by
  decide +kernel
def t84145 : CertTree := (.conflictDup 5 7 7 10)
theorem t84145_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,8,2,9,3] [] [] t84145 = true := by
  decide +kernel
def t84144 : CertTree := (.conflictDup 3 5 5 8)
theorem t84144_ok : checkTreeNode 11 72 10 [1,4,0,7,9,6,8,2,0,3] [] [] t84144 = true := by
  decide +kernel
def t84143 : CertTree := (.conflictDup 2 4 5 8)
theorem t84143_ok : checkTreeNode 11 72 10 [1,4,9,7,0,6,8,2,0,3] [] [] t84143 = true := by
  decide +kernel
def t84142 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t84142_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,8,2,0,3] [9] [] t84142 = true := by
  decide +kernel
def t84141 : CertTree := (.conflictDup 4 6 7 10)
theorem t84141_ok : checkTreeNode 11 72 10 [1,4,0,7,8,6,0,2,9,3] [] [] t84141 = true := by
  decide +kernel
def t84140 : CertTree := (.conflictDup 3 5 5 7)
theorem t84140_ok : checkTreeNode 11 72 10 [1,4,0,7,8,6,9,2,0,3] [] [] t84140 = true := by
  decide +kernel
def t84139 : CertTree := (.conflictDup 0 3 4 6)
theorem t84139_ok : checkTreeNode 11 72 10 [1,4,9,7,8,6,0,2,0,3] [] [] t84139 = true := by
  decide +kernel
def t84138 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84138_ok : checkTreeNode 11 72 10 [1,4,0,7,8,6,0,2,0,3] [9] [] t84138 = true := by
  decide +kernel
def t84137 : CertTree := (.conflictDup 1 3 8 10)
theorem t84137_ok : checkTreeNode 11 72 10 [1,4,8,7,0,6,0,2,9,3] [] [] t84137 = true := by
  decide +kernel
def t84136 : CertTree := (.conflictDup 2 4 5 7)
theorem t84136_ok : checkTreeNode 11 72 10 [1,4,8,7,0,6,9,2,0,3] [] [] t84136 = true := by
  decide +kernel
def t84135 : CertTree := (.conflictDup 2 4 4 6)
theorem t84135_ok : checkTreeNode 11 72 10 [1,4,8,7,9,6,0,2,0,3] [] [] t84135 = true := by
  decide +kernel
def t84134 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t84134_ok : checkTreeNode 11 72 10 [1,4,8,7,0,6,0,2,0,3] [9] [] t84134 = true := by
  decide +kernel
def t84133 : CertTree := (.conflictDup 0 3 8 10)
theorem t84133_ok : checkTreeNode 11 72 10 [1,4,7,0,0,6,8,2,9,3] [] [] t84133 = true := by
  decide +kernel
def t84132 : CertTree := (.advance 6 8 t122807)
theorem t84132_ok : checkTreeNode 11 72 10 [1,4,7,0,9,6,8,2,0,3] [] [] t84132 = true := by
  dsimp only [t84132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122807_ok]
  decide +kernel
def t84131 : CertTree := (.conflictDup 2 4 5 8)
theorem t84131_ok : checkTreeNode 11 72 10 [1,4,7,9,0,6,8,2,0,3] [] [] t84131 = true := by
  decide +kernel
def t84130 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t84130_ok : checkTreeNode 11 72 10 [1,4,7,0,0,6,8,2,0,3] [9] [] t84130 = true := by
  decide +kernel
def t84129 : CertTree := (.conflictDup 0 3 8 10)
theorem t84129_ok : checkTreeNode 11 72 10 [1,4,7,0,8,6,0,2,9,3] [] [] t84129 = true := by
  decide +kernel
def t84128 : CertTree := (.conflictDup 1 3 6 8)
theorem t84128_ok : checkTreeNode 11 72 10 [1,4,7,0,8,6,9,2,0,3] [] [] t84128 = true := by
  decide +kernel
def t84127 : CertTree := (.branch false t122804 [(6,t122805),(8,t122806)])
theorem t84127_ok : checkTreeNode 11 72 10 [1,4,7,9,8,6,0,2,0,3] [] [] t84127 = true := by
  dsimp only [t84127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122804_ok,t122805_ok,t122806_ok]
  decide +kernel
def t84126 : CertTree := (.dual 16 [(2,p 0x54a4a0a90730739468a41842082102),(1,p 0x2a52503c73982908)] [])
theorem t84126_ok : checkTreeNode 11 72 10 [1,4,7,0,8,6,0,2,0,3] [9] [] t84126 = true := by
  decide +kernel
def t84125 : CertTree := (.conflictDup 0 3 8 10)
theorem t84125_ok : checkTreeNode 11 72 10 [1,4,7,8,0,6,0,2,9,3] [] [] t84125 = true := by
  decide +kernel
def t84124 : CertTree := (.conflictDup 1 3 6 8)
theorem t84124_ok : checkTreeNode 11 72 10 [1,4,7,8,0,6,9,2,0,3] [] [] t84124 = true := by
  decide +kernel
def t84123 : CertTree := (.conflictDup 2 4 4 6)
theorem t84123_ok : checkTreeNode 11 72 10 [1,4,7,8,9,6,0,2,0,3] [] [] t84123 = true := by
  decide +kernel
def t84122 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t84122_ok : checkTreeNode 11 72 10 [1,4,7,8,0,6,0,2,0,3] [9] [] t84122 = true := by
  decide +kernel
def t50120 : CertTree := (.branch false t84177 [(2,t84178),(3,t84179),(4,t84180),(8,t84181)])
theorem t50120_ok : checkTreeNode 11 72 9 [1,4,0,0,0,7,6,2,0,3] [] [] t50120 = true := by
  dsimp only [t50120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84177_ok,t84178_ok,t84179_ok,t84180_ok,t84181_ok]
  decide +kernel
def t50119 : CertTree := (.branch false t84172 [(2,t84173),(3,t84174),(5,t84175),(8,t84176)])
theorem t50119_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,6,2,0,3] [] [] t50119 = true := by
  dsimp only [t50119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84172_ok,t84173_ok,t84174_ok,t84175_ok,t84176_ok]
  decide +kernel
def t50118 : CertTree := (.branch false t84167 [(2,t84168),(4,t84169),(5,t84170),(8,t84171)])
theorem t50118_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,6,2,0,3] [] [] t50118 = true := by
  dsimp only [t50118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84167_ok,t84168_ok,t84169_ok,t84170_ok,t84171_ok]
  decide +kernel
def t50117 : CertTree := (.branch false t84162 [(3,t84163),(4,t84164),(5,t84165),(8,t84166)])
theorem t50117_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,6,2,0,3] [] [] t50117 = true := by
  dsimp only [t50117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84162_ok,t84163_ok,t84164_ok,t84165_ok,t84166_ok]
  decide +kernel
def t50116 : CertTree := (.conflictDup 6 8 8 10)
theorem t50116_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,8,2,7,3] [] [] t50116 = true := by
  decide +kernel
def t50115 : CertTree := (.advance 7 9 t84161)
theorem t50115_ok : checkTreeNode 11 72 9 [1,4,0,0,8,6,0,2,7,3] [] [] t50115 = true := by
  dsimp only [t50115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84161_ok]
  decide +kernel
def t50114 : CertTree := (.advance 7 9 t84160)
theorem t50114_ok : checkTreeNode 11 72 9 [1,4,0,8,0,6,0,2,7,3] [] [] t50114 = true := by
  dsimp only [t50114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84160_ok]
  decide +kernel
def t50113 : CertTree := (.conflictDup 1 3 7 10)
theorem t50113_ok : checkTreeNode 11 72 9 [1,4,8,0,0,6,0,2,7,3] [] [] t50113 = true := by
  decide +kernel
def t50112 : CertTree := (.dual 10002 [(286,p 0x2a51cc3cd24418820c2),(1143,p 0x1e39cc34b1c318818c2),(1142,p 0x1e39cc3491c318818c2),(1429,p 0x3c739869218c6)] [])
theorem t50112_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,0,2,7,3] [8] [] t50112 = true := by
  decide +kernel
def t50111 : CertTree := (.conflictDup 5 7 7 10)
theorem t50111_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,7,2,8,3] [] [] t50111 = true := by
  decide +kernel
def t50110 : CertTree := (.advance 6 8 t84159)
theorem t50110_ok : checkTreeNode 11 72 9 [1,4,0,0,8,6,7,2,0,3] [] [] t50110 = true := by
  dsimp only [t50110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84159_ok]
  decide +kernel
def t50109 : CertTree := (.advance 6 8 t84158)
theorem t50109_ok : checkTreeNode 11 72 9 [1,4,0,8,0,6,7,2,0,3] [] [] t50109 = true := by
  dsimp only [t50109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84158_ok]
  decide +kernel
def t50108 : CertTree := (.conflictDup 0 3 5 7)
theorem t50108_ok : checkTreeNode 11 72 9 [1,4,8,0,0,6,7,2,0,3] [] [] t50108 = true := by
  decide +kernel
def t50107 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t50107_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,7,2,0,3] [8] [] t50107 = true := by
  decide +kernel
def t50106 : CertTree := (.conflictDup 4 6 7 10)
theorem t50106_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,0,2,8,3] [] [] t50106 = true := by
  decide +kernel
def t50105 : CertTree := (.branch false t84154 [(2,t84155),(3,t84156),(8,t84157)])
theorem t50105_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,8,2,0,3] [] [] t50105 = true := by
  dsimp only [t50105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84154_ok,t84155_ok,t84156_ok,t84157_ok]
  decide +kernel
def t50104 : CertTree := (.branch false t84150 [(2,t84151),(6,t84152),(8,t84153)])
theorem t50104_ok : checkTreeNode 11 72 9 [1,4,0,8,7,6,0,2,0,3] [] [] t50104 = true := by
  dsimp only [t50104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84150_ok,t84151_ok,t84152_ok,t84153_ok]
  decide +kernel
def t50103 : CertTree := (.conflictDup 0 3 4 6)
theorem t50103_ok : checkTreeNode 11 72 9 [1,4,8,0,7,6,0,2,0,3] [] [] t50103 = true := by
  decide +kernel
def t50102 : CertTree := (.dual 10002 [(656,p 0xa94941528e610728f34518828c2),(164,p 0x54a4a0990730d1c318818c2),(983,p 0x15292810738b1c318818c2)] [])
theorem t50102_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,0,2,0,3] [8] [] t50102 = true := by
  decide +kernel
def t50101 : CertTree := (.branch false t84146 [(2,t84147),(4,t84148),(6,t84149)])
theorem t50101_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,0,2,8,3] [] [] t50101 = true := by
  dsimp only [t50101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84146_ok,t84147_ok,t84148_ok,t84149_ok]
  decide +kernel
def t50100 : CertTree := (.branch false t84142 [(2,t84143),(4,t84144),(8,t84145)])
theorem t50100_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,8,2,0,3] [] [] t50100 = true := by
  dsimp only [t50100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84142_ok,t84143_ok,t84144_ok,t84145_ok]
  decide +kernel
def t50099 : CertTree := (.branch false t84138 [(2,t84139),(6,t84140),(8,t84141)])
theorem t50099_ok : checkTreeNode 11 72 9 [1,4,0,7,8,6,0,2,0,3] [] [] t50099 = true := by
  dsimp only [t50099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84138_ok,t84139_ok,t84140_ok,t84141_ok]
  decide +kernel
def t50098 : CertTree := (.branch false t84134 [(4,t84135),(6,t84136),(8,t84137)])
theorem t50098_ok : checkTreeNode 11 72 9 [1,4,8,7,0,6,0,2,0,3] [] [] t50098 = true := by
  dsimp only [t50098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84134_ok,t84135_ok,t84136_ok,t84137_ok]
  decide +kernel
def t50097 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t50097_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,0,2,0,3] [8] [] t50097 = true := by
  decide +kernel
def t50096 : CertTree := (.conflictDup 1 3 8 10)
theorem t50096_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,0,2,8,3] [] [] t50096 = true := by
  decide +kernel
def t50095 : CertTree := (.branch false t84130 [(3,t84131),(4,t84132),(8,t84133)])
theorem t50095_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,8,2,0,3] [] [] t50095 = true := by
  dsimp only [t50095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84130_ok,t84131_ok,t84132_ok,t84133_ok]
  decide +kernel
def t50094 : CertTree := (.branch false t84126 [(3,t84127),(6,t84128),(8,t84129)])
theorem t50094_ok : checkTreeNode 11 72 9 [1,4,7,0,8,6,0,2,0,3] [] [] t50094 = true := by
  dsimp only [t50094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84126_ok,t84127_ok,t84128_ok,t84129_ok]
  decide +kernel
def t50093 : CertTree := (.branch false t84122 [(4,t84123),(6,t84124),(8,t84125)])
theorem t50093_ok : checkTreeNode 11 72 9 [1,4,7,8,0,6,0,2,0,3] [] [] t50093 = true := by
  dsimp only [t50093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84122_ok,t84123_ok,t84124_ok,t84125_ok]
  decide +kernel
def t50092 : CertTree := (.dual 10001 [(909,p 0xa94941120e61e68841842082102),(1364,p 0x2a52504483986962106),(454,p 0x29291a2108)] [])
theorem t50092_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,0,2,0,3] [8] [] t50092 = true := by
  decide +kernel
def t25604 : CertTree := (.dual 10000 [(3333,p 0x112cb1c318818c2),(3334,p 0x162108)] [])
theorem t25604_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,6,2,7,3] [] [] t25604 = true := by
  decide +kernel
def t25603 : CertTree := (.advance 6 8 t50120)
theorem t25603_ok : checkTreeNode 11 72 8 [1,4,0,0,0,7,6,2,0,3] [] [] t25603 = true := by
  dsimp only [t25603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50120_ok]
  decide +kernel
def t25602 : CertTree := (.advance 6 8 t50119)
theorem t25602_ok : checkTreeNode 11 72 8 [1,4,0,0,7,0,6,2,0,3] [] [] t25602 = true := by
  dsimp only [t25602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50119_ok]
  decide +kernel
def t25601 : CertTree := (.advance 6 8 t50118)
theorem t25601_ok : checkTreeNode 11 72 8 [1,4,0,7,0,0,6,2,0,3] [] [] t25601 = true := by
  dsimp only [t25601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50118_ok]
  decide +kernel
def t25600 : CertTree := (.advance 6 8 t50117)
theorem t25600_ok : checkTreeNode 11 72 8 [1,4,7,0,0,0,6,2,0,3] [] [] t25600 = true := by
  dsimp only [t25600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50117_ok]
  decide +kernel
def t25599 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t25599_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,6,2,0,3] [7] [] t25599 = true := by
  decide +kernel
def t25598 : CertTree := (.branch false t50112 [(2,t50113),(3,t50114),(4,t50115),(6,t50116)])
theorem t25598_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,0,2,7,3] [] [] t25598 = true := by
  dsimp only [t25598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50112_ok,t50113_ok,t50114_ok,t50115_ok,t50116_ok]
  decide +kernel
def t25597 : CertTree := (.branch false t50107 [(2,t50108),(3,t50109),(4,t50110),(8,t50111)])
theorem t25597_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,7,2,0,3] [] [] t25597 = true := by
  dsimp only [t25597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50107_ok,t50108_ok,t50109_ok,t50110_ok,t50111_ok]
  decide +kernel
def t25596 : CertTree := (.branch false t50102 [(2,t50103),(3,t50104),(6,t50105),(8,t50106)])
theorem t25596_ok : checkTreeNode 11 72 8 [1,4,0,0,7,6,0,2,0,3] [] [] t25596 = true := by
  dsimp only [t25596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50102_ok,t50103_ok,t50104_ok,t50105_ok,t50106_ok]
  decide +kernel
def t25595 : CertTree := (.branch false t50097 [(2,t50098),(4,t50099),(6,t50100),(8,t50101)])
theorem t25595_ok : checkTreeNode 11 72 8 [1,4,0,7,0,6,0,2,0,3] [] [] t25595 = true := by
  dsimp only [t25595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50097_ok,t50098_ok,t50099_ok,t50100_ok,t50101_ok]
  decide +kernel
def t25594 : CertTree := (.branch false t50092 [(3,t50093),(4,t50094),(6,t50095),(8,t50096)])
theorem t25594_ok : checkTreeNode 11 72 8 [1,4,7,0,0,6,0,2,0,3] [] [] t25594 = true := by
  dsimp only [t25594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50092_ok,t50093_ok,t50094_ok,t50095_ok,t50096_ok]
  decide +kernel
def t25593 : CertTree := (.dual 20 [(2,p 0x1529282a41cc3cd2c418820c2),(1,p 0x1529282241cc34d1c318818c2),(1,p 0x1529281e39cc34b1c318818c2)] [])
theorem t25593_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,0,2,0,3] [7] [] t25593 = true := by
  decide +kernel
def t10506 : CertTree := (.dual 10000 [(294,p 0x1529492aa9e78a520528c2944),(1471,p 0x54a524aa279e2948),(588,p 0x1529492a79e314a),(294,p 0x1529492679a294a),(882,p 0x54a52479a294a)] [])
theorem t10506_ok : checkTreeNode 11 72 7 [1,3,6,5,0,0,0,0,2,0] [] [] t10506 = true := by
  decide +kernel
def t10505 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t10505_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,0,0,2,0] [6] [] t10505 = true := by
  decide +kernel
def t10379 : CertTree := (.dual 2 [(1,p 0x89a59218c6),(1,p 0x1a59218c6)] [])
theorem t10379_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,0,2,6,3] [] [] t10379 = true := by
  decide +kernel
def t10378 : CertTree := (.branch false t25599 [(2,t25600),(3,t25601),(4,t25602),(5,t25603),(8,t25604)])
theorem t10378_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,6,2,0,3] [] [] t10378 = true := by
  dsimp only [t10378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25599_ok,t25600_ok,t25601_ok,t25602_ok,t25603_ok,t25604_ok]
  decide +kernel
def t10377 : CertTree := (.branch false t25593 [(2,t25594),(3,t25595),(4,t25596),(6,t25597),(8,t25598)])
theorem t10377_ok : checkTreeNode 11 72 7 [1,4,0,0,0,6,0,2,0,3] [] [] t10377 = true := by
  dsimp only [t10377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25593_ok,t25594_ok,t25595_ok,t25596_ok,t25597_ok,t25598_ok]
  decide +kernel
end Pure11L72
