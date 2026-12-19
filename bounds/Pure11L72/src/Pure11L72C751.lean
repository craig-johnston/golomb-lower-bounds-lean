import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229063 : CertTree := (.conflictDup 1 4 6 10)
theorem t229063_ok : checkTreeNode 11 72 17 [1,3,9,16,6,8,11,10,5,2] [] [] t229063 = true := by
  decide +kernel
def t229062 : CertTree := (.dual 1 [] [])
theorem t229062_ok : checkTreeNode 11 72 17 [1,3,9,0,6,8,11,10,5,2] [16] [] t229062 = true := by
  decide +kernel
def t226853 : CertTree := (.branch false t229062 [(3,t229063)])
theorem t226853_ok : checkTreeNode 11 72 16 [1,3,9,0,6,8,11,10,5,2] [] [] t226853 = true := by
  dsimp only [t226853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229062_ok,t229063_ok]
  decide +kernel
def t222615 : CertTree := (.advance 7 9 t226853)
theorem t222615_ok : checkTreeNode 11 72 15 [1,3,9,0,6,8,11,10,5,2] [] [] t222615 = true := by
  dsimp only [t222615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226853_ok]
  decide +kernel
def t222614 : CertTree := (.conflictDup 3 5 7 10)
theorem t222614_ok : checkTreeNode 11 72 15 [1,3,8,14,6,10,9,13,5,2] [] [] t222614 = true := by
  decide +kernel
def t222613 : CertTree := (.dual 1 [] [])
theorem t222613_ok : checkTreeNode 11 72 15 [1,3,8,0,6,10,9,13,5,2] [14] [] t222613 = true := by
  decide +kernel
def t222612 : CertTree := (.conflictDup 3 5 7 10)
theorem t222612_ok : checkTreeNode 11 72 15 [1,3,8,14,6,9,10,13,5,2] [] [] t222612 = true := by
  decide +kernel
def t222611 : CertTree := (.dual 1 [] [])
theorem t222611_ok : checkTreeNode 11 72 15 [1,3,8,0,6,9,10,13,5,2] [14] [] t222611 = true := by
  decide +kernel
def t212742 : CertTree := (.conflictDup 5 7 7 10)
theorem t212742_ok : checkTreeNode 11 72 14 [1,3,11,10,6,12,8,13,5,2] [9] [] t212742 = true := by
  decide +kernel
def t212741 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212741_ok : checkTreeNode 11 72 14 [1,3,11,10,6,12,8,0,5,2] [13,9] [] t212741 = true := by
  decide +kernel
def t212740 : CertTree := (.conflictDup 0 3 7 9)
theorem t212740_ok : checkTreeNode 11 72 14 [1,3,13,9,6,8,10,12,5,2] [11] [] t212740 = true := by
  decide +kernel
def t212739 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212739_ok : checkTreeNode 11 72 14 [1,3,0,9,6,8,10,12,5,2] [13,11] [] t212739 = true := by
  decide +kernel
def t212738 : CertTree := (.advance 4 6 t222615)
theorem t212738_ok : checkTreeNode 11 72 14 [1,3,9,0,6,8,11,10,5,2] [] [] t212738 = true := by
  dsimp only [t212738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222615_ok]
  decide +kernel
def t212737 : CertTree := (.conflictDup 1 3 7 9)
theorem t212737_ok : checkTreeNode 11 72 14 [1,3,13,8,6,9,10,11,5,2] [12] [] t212737 = true := by
  decide +kernel
def t212736 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212736_ok : checkTreeNode 11 72 14 [1,3,0,8,6,9,10,11,5,2] [13,12] [] t212736 = true := by
  decide +kernel
def t212735 : CertTree := (.conflictDup 2 4 7 10)
theorem t212735_ok : checkTreeNode 11 72 14 [1,3,12,8,6,11,10,13,5,2] [9] [] t212735 = true := by
  decide +kernel
def t212734 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212734_ok : checkTreeNode 11 72 14 [1,3,12,8,6,11,10,0,5,2] [13,9] [] t212734 = true := by
  decide +kernel
def t212733 : CertTree := (.conflictDup 0 3 7 9)
theorem t212733_ok : checkTreeNode 11 72 14 [1,3,13,8,6,10,11,12,5,2] [9] [] t212733 = true := by
  decide +kernel
def t212732 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212732_ok : checkTreeNode 11 72 14 [1,3,0,8,6,10,11,12,5,2] [13,9] [] t212732 = true := by
  decide +kernel
def t212731 : CertTree := (.conflictDup 4 6 6 8)
theorem t212731_ok : checkTreeNode 11 72 14 [1,3,8,0,6,13,9,10,5,2] [] [] t212731 = true := by
  decide +kernel
def t212730 : CertTree := (.conflictDup 1 4 6 9)
theorem t212730_ok : checkTreeNode 11 72 14 [1,3,8,13,6,0,9,10,5,2] [] [] t212730 = true := by
  decide +kernel
def t212729 : CertTree := (.dual 1 [] [])
theorem t212729_ok : checkTreeNode 11 72 14 [1,3,8,0,6,0,9,10,5,2] [13] [] t212729 = true := by
  decide +kernel
def t212728 : CertTree := (.branch false t222613 [(3,t222614)])
theorem t212728_ok : checkTreeNode 11 72 14 [1,3,8,0,6,10,9,13,5,2] [] [] t212728 = true := by
  dsimp only [t212728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222613_ok,t222614_ok]
  decide +kernel
def t212727 : CertTree := (.conflictDup 3 5 5 7)
theorem t212727_ok : checkTreeNode 11 72 14 [1,3,8,13,6,10,9,0,5,2] [] [] t212727 = true := by
  decide +kernel
def t212726 : CertTree := (.dual 1 [] [])
theorem t212726_ok : checkTreeNode 11 72 14 [1,3,8,0,6,10,9,0,5,2] [13] [] t212726 = true := by
  decide +kernel
def t212725 : CertTree := (.conflictDup 2 4 7 9)
theorem t212725_ok : checkTreeNode 11 72 14 [1,3,8,10,6,0,9,13,5,2] [] [] t212725 = true := by
  decide +kernel
def t212724 : CertTree := (.conflictDup 0 4 5 7)
theorem t212724_ok : checkTreeNode 11 72 14 [1,3,8,10,6,13,9,0,5,2] [] [] t212724 = true := by
  decide +kernel
def t212723 : CertTree := (.dual 1 [] [])
theorem t212723_ok : checkTreeNode 11 72 14 [1,3,8,10,6,0,9,0,5,2] [13] [] t212723 = true := by
  decide +kernel
def t212722 : CertTree := (.branch false t222611 [(3,t222612)])
theorem t212722_ok : checkTreeNode 11 72 14 [1,3,8,0,6,9,10,13,5,2] [] [] t212722 = true := by
  dsimp only [t212722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222611_ok,t222612_ok]
  decide +kernel
def t212721 : CertTree := (.conflictDup 3 5 5 7)
theorem t212721_ok : checkTreeNode 11 72 14 [1,3,8,13,6,9,10,0,5,2] [] [] t212721 = true := by
  decide +kernel
def t212720 : CertTree := (.dual 1 [] [])
theorem t212720_ok : checkTreeNode 11 72 14 [1,3,8,0,6,9,10,0,5,2] [13] [] t212720 = true := by
  decide +kernel
def t212719 : CertTree := (.conflictDup 2 4 7 9)
theorem t212719_ok : checkTreeNode 11 72 14 [1,3,8,10,6,9,0,13,5,2] [] [] t212719 = true := by
  decide +kernel
def t212718 : CertTree := (.conflictDup 0 4 5 7)
theorem t212718_ok : checkTreeNode 11 72 14 [1,3,8,10,6,9,13,0,5,2] [] [] t212718 = true := by
  decide +kernel
def t212717 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t212717_ok : checkTreeNode 11 72 14 [1,3,8,10,6,9,0,0,5,2] [13] [] t212717 = true := by
  decide +kernel
def t212716 : CertTree := (.conflictDup 1 4 7 10)
theorem t212716_ok : checkTreeNode 11 72 14 [1,3,8,9,6,0,10,13,5,2] [] [] t212716 = true := by
  decide +kernel
def t212715 : CertTree := (.conflictDup 2 5 5 7)
theorem t212715_ok : checkTreeNode 11 72 14 [1,3,8,9,6,13,10,0,5,2] [] [] t212715 = true := by
  decide +kernel
def t212714 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t212714_ok : checkTreeNode 11 72 14 [1,3,8,9,6,0,10,0,5,2] [13] [] t212714 = true := by
  decide +kernel
def t212713 : CertTree := (.conflictDup 1 4 7 10)
theorem t212713_ok : checkTreeNode 11 72 14 [1,3,8,9,6,10,0,13,5,2] [] [] t212713 = true := by
  decide +kernel
def t212712 : CertTree := (.conflictDup 2 5 5 7)
theorem t212712_ok : checkTreeNode 11 72 14 [1,3,8,9,6,10,13,0,5,2] [] [] t212712 = true := by
  decide +kernel
def t212711 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t212711_ok : checkTreeNode 11 72 14 [1,3,8,9,6,10,0,0,5,2] [13] [] t212711 = true := by
  decide +kernel
def t193322 : CertTree := (.conflictDup 5 7 7 9)
theorem t193322_ok : checkTreeNode 11 72 13 [1,3,0,10,6,9,8,12,5,2] [11] [] t193322 = true := by
  decide +kernel
def t193321 : CertTree := (.conflictDup 1 3 4 6)
theorem t193321_ok : checkTreeNode 11 72 13 [1,3,12,10,6,9,8,0,5,2] [11] [] t193321 = true := by
  decide +kernel
def t193320 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193320_ok : checkTreeNode 11 72 13 [1,3,0,10,6,9,8,0,5,2] [12,11] [] t193320 = true := by
  decide +kernel
def t193319 : CertTree := (.conflictDup 3 5 7 10)
theorem t193319_ok : checkTreeNode 11 72 13 [1,3,10,12,6,9,8,11,5,2] [] [] t193319 = true := by
  decide +kernel
def t193318 : CertTree := (.dual 8 [(1,p 0x1a2106),(4,p 0x2108)] [])
theorem t193318_ok : checkTreeNode 11 72 13 [1,3,10,0,6,9,8,11,5,2] [12] [] t193318 = true := by
  decide +kernel
def t193317 : CertTree := (.conflictDup 3 6 6 9)
theorem t193317_ok : checkTreeNode 11 72 13 [1,3,0,9,6,10,8,12,5,2] [11] [] t193317 = true := by
  decide +kernel
def t193316 : CertTree := (.conflictDup 1 4 4 7)
theorem t193316_ok : checkTreeNode 11 72 13 [1,3,12,9,6,10,8,0,5,2] [11] [] t193316 = true := by
  decide +kernel
def t193315 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193315_ok : checkTreeNode 11 72 13 [1,3,0,9,6,10,8,0,5,2] [12,11] [] t193315 = true := by
  decide +kernel
def t193314 : CertTree := (.conflictDup 4 6 7 10)
theorem t193314_ok : checkTreeNode 11 72 13 [1,3,0,9,6,12,8,11,5,2] [10] [] t193314 = true := by
  decide +kernel
def t193313 : CertTree := (.conflictDup 0 3 7 9)
theorem t193313_ok : checkTreeNode 11 72 13 [1,3,12,9,6,0,8,11,5,2] [10] [] t193313 = true := by
  decide +kernel
def t193312 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193312_ok : checkTreeNode 11 72 13 [1,3,0,9,6,0,8,11,5,2] [12,10] [] t193312 = true := by
  decide +kernel
def t193311 : CertTree := (.conflictDup 5 7 7 10)
theorem t193311_ok : checkTreeNode 11 72 13 [1,3,0,9,6,11,8,12,5,2] [10] [] t193311 = true := by
  decide +kernel
def t193310 : CertTree := (.conflictDup 0 4 4 7)
theorem t193310_ok : checkTreeNode 11 72 13 [1,3,12,9,6,11,8,0,5,2] [10] [] t193310 = true := by
  decide +kernel
def t193309 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193309_ok : checkTreeNode 11 72 13 [1,3,0,9,6,11,8,0,5,2] [12,10] [] t193309 = true := by
  decide +kernel
def t193308 : CertTree := (.conflictDup 3 5 7 9)
theorem t193308_ok : checkTreeNode 11 72 13 [1,3,0,11,6,10,8,12,5,2] [9] [] t193308 = true := by
  decide +kernel
def t193307 : CertTree := (.conflictDup 0 3 4 6)
theorem t193307_ok : checkTreeNode 11 72 13 [1,3,12,11,6,10,8,0,5,2] [9] [] t193307 = true := by
  decide +kernel
def t193306 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193306_ok : checkTreeNode 11 72 13 [1,3,0,11,6,10,8,0,5,2] [12,9] [] t193306 = true := by
  decide +kernel
def t193305 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t193305_ok : checkTreeNode 11 72 13 [1,3,11,0,6,10,8,12,5,2] [9] [] t193305 = true := by
  decide +kernel
def t193304 : CertTree := (.conflictDup 3 5 5 7)
theorem t193304_ok : checkTreeNode 11 72 13 [1,3,11,12,6,10,8,0,5,2] [9] [] t193304 = true := by
  decide +kernel
def t193303 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t193303_ok : checkTreeNode 11 72 13 [1,3,11,0,6,10,8,0,5,2] [12,9] [] t193303 = true := by
  decide +kernel
def t193302 : CertTree := (.conflictDup 5 7 7 10)
theorem t193302_ok : checkTreeNode 11 72 13 [1,3,0,10,6,11,8,12,5,2] [9] [] t193302 = true := by
  decide +kernel
def t193301 : CertTree := (.conflictDup 1 4 4 7)
theorem t193301_ok : checkTreeNode 11 72 13 [1,3,12,10,6,11,8,0,5,2] [9] [] t193301 = true := by
  decide +kernel
def t193300 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193300_ok : checkTreeNode 11 72 13 [1,3,0,10,6,11,8,0,5,2] [12,9] [] t193300 = true := by
  decide +kernel
def t193299 : CertTree := (.conflictDup 2 5 6 10)
theorem t193299_ok : checkTreeNode 11 72 13 [1,3,11,10,6,0,8,12,5,2] [9] [] t193299 = true := by
  decide +kernel
def t193298 : CertTree := (.branch false t212741 [(7,t212742)])
theorem t193298_ok : checkTreeNode 11 72 13 [1,3,11,10,6,12,8,0,5,2] [9] [] t193298 = true := by
  dsimp only [t193298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212741_ok,t212742_ok]
  decide +kernel
def t193297 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t193297_ok : checkTreeNode 11 72 13 [1,3,11,10,6,0,8,0,5,2] [12,9] [] t193297 = true := by
  decide +kernel
def t193296 : CertTree := (.conflictDup 5 7 7 9)
theorem t193296_ok : checkTreeNode 11 72 13 [1,3,0,10,6,8,9,12,5,2] [11] [] t193296 = true := by
  decide +kernel
def t193295 : CertTree := (.conflictDup 0 3 3 5)
theorem t193295_ok : checkTreeNode 11 72 13 [1,3,12,10,6,8,9,0,5,2] [11] [] t193295 = true := by
  decide +kernel
def t193294 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193294_ok : checkTreeNode 11 72 13 [1,3,0,10,6,8,9,0,5,2] [12,11] [] t193294 = true := by
  decide +kernel
def t193293 : CertTree := (.branch false t212739 [(2,t212740)])
theorem t193293_ok : checkTreeNode 11 72 13 [1,3,0,9,6,8,10,12,5,2] [11] [] t193293 = true := by
  dsimp only [t193293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212739_ok,t212740_ok]
  decide +kernel
def t193292 : CertTree := (.conflictDup 1 4 4 7)
theorem t193292_ok : checkTreeNode 11 72 13 [1,3,12,9,6,8,10,0,5,2] [11] [] t193292 = true := by
  decide +kernel
def t193291 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193291_ok : checkTreeNode 11 72 13 [1,3,0,9,6,8,10,0,5,2] [12,11] [] t193291 = true := by
  decide +kernel
def t193290 : CertTree := (.conflictDup 3 6 6 8)
theorem t193290_ok : checkTreeNode 11 72 13 [1,3,0,9,6,8,12,11,5,2] [10] [] t193290 = true := by
  decide +kernel
def t193289 : CertTree := (.conflictDup 0 3 7 9)
theorem t193289_ok : checkTreeNode 11 72 13 [1,3,12,9,6,8,0,11,5,2] [10] [] t193289 = true := by
  decide +kernel
def t193288 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193288_ok : checkTreeNode 11 72 13 [1,3,0,9,6,8,0,11,5,2] [12,10] [] t193288 = true := by
  decide +kernel
def t193287 : CertTree := (.conflictDup 5 7 7 10)
theorem t193287_ok : checkTreeNode 11 72 13 [1,3,0,9,6,8,11,12,5,2] [10] [] t193287 = true := by
  decide +kernel
def t193286 : CertTree := (.conflictDup 0 4 4 7)
theorem t193286_ok : checkTreeNode 11 72 13 [1,3,12,9,6,8,11,0,5,2] [10] [] t193286 = true := by
  decide +kernel
def t193285 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193285_ok : checkTreeNode 11 72 13 [1,3,0,9,6,8,11,0,5,2] [12,10] [] t193285 = true := by
  decide +kernel
def t193284 : CertTree := (.advance 0 3 t212738)
theorem t193284_ok : checkTreeNode 11 72 13 [1,3,9,0,6,8,11,10,5,2] [] [] t193284 = true := by
  dsimp only [t193284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212738_ok]
  decide +kernel
def t193283 : CertTree := (.conflictDup 3 6 6 10)
theorem t193283_ok : checkTreeNode 11 72 13 [1,3,0,8,6,12,9,10,5,2] [11] [] t193283 = true := by
  decide +kernel
def t193282 : CertTree := (.conflictDup 1 3 7 9)
theorem t193282_ok : checkTreeNode 11 72 13 [1,3,12,8,6,0,9,10,5,2] [11] [] t193282 = true := by
  decide +kernel
def t193281 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193281_ok : checkTreeNode 11 72 13 [1,3,0,8,6,0,9,10,5,2] [12,11] [] t193281 = true := by
  decide +kernel
def t193280 : CertTree := (.conflictDup 5 7 7 10)
theorem t193280_ok : checkTreeNode 11 72 13 [1,3,0,8,6,10,9,12,5,2] [11] [] t193280 = true := by
  decide +kernel
def t193279 : CertTree := (.conflictDup 0 3 4 6)
theorem t193279_ok : checkTreeNode 11 72 13 [1,3,12,8,6,10,9,0,5,2] [11] [] t193279 = true := by
  decide +kernel
def t193278 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193278_ok : checkTreeNode 11 72 13 [1,3,0,8,6,10,9,0,5,2] [12,11] [] t193278 = true := by
  decide +kernel
def t193277 : CertTree := (.conflictDup 4 6 7 10)
theorem t193277_ok : checkTreeNode 11 72 13 [1,3,0,8,6,12,9,11,5,2] [10] [] t193277 = true := by
  decide +kernel
def t193276 : CertTree := (.conflictDup 0 3 7 9)
theorem t193276_ok : checkTreeNode 11 72 13 [1,3,12,8,6,0,9,11,5,2] [10] [] t193276 = true := by
  decide +kernel
def t193275 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193275_ok : checkTreeNode 11 72 13 [1,3,0,8,6,0,9,11,5,2] [12,10] [] t193275 = true := by
  decide +kernel
def t193274 : CertTree := (.conflictDup 4 6 7 9)
theorem t193274_ok : checkTreeNode 11 72 13 [1,3,0,8,6,11,9,12,5,2] [10] [] t193274 = true := by
  decide +kernel
def t193273 : CertTree := (.conflictDup 2 4 5 7)
theorem t193273_ok : checkTreeNode 11 72 13 [1,3,12,8,6,11,9,0,5,2] [10] [] t193273 = true := by
  decide +kernel
def t193272 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193272_ok : checkTreeNode 11 72 13 [1,3,0,8,6,11,9,0,5,2] [12,10] [] t193272 = true := by
  decide +kernel
def t193271 : CertTree := (.conflictDup 0 3 7 9)
theorem t193271_ok : checkTreeNode 11 72 13 [1,3,12,8,6,9,10,11,5,2] [] [] t193271 = true := by
  decide +kernel
def t193270 : CertTree := (.branch false t212736 [(2,t212737)])
theorem t193270_ok : checkTreeNode 11 72 13 [1,3,0,8,6,9,10,11,5,2] [12] [] t193270 = true := by
  dsimp only [t193270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212736_ok,t212737_ok]
  decide +kernel
def t193269 : CertTree := (.conflictDup 5 7 7 10)
theorem t193269_ok : checkTreeNode 11 72 13 [1,3,0,8,6,9,10,12,5,2] [11] [] t193269 = true := by
  decide +kernel
def t193268 : CertTree := (.conflictDup 1 3 4 6)
theorem t193268_ok : checkTreeNode 11 72 13 [1,3,12,8,6,9,10,0,5,2] [11] [] t193268 = true := by
  decide +kernel
def t193267 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193267_ok : checkTreeNode 11 72 13 [1,3,0,8,6,9,10,0,5,2] [12,11] [] t193267 = true := by
  decide +kernel
def t193266 : CertTree := (.conflictDup 3 6 6 8)
theorem t193266_ok : checkTreeNode 11 72 13 [1,3,0,8,6,9,12,11,5,2] [10] [] t193266 = true := by
  decide +kernel
def t193265 : CertTree := (.conflictDup 0 3 7 9)
theorem t193265_ok : checkTreeNode 11 72 13 [1,3,12,8,6,9,0,11,5,2] [10] [] t193265 = true := by
  decide +kernel
def t193264 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193264_ok : checkTreeNode 11 72 13 [1,3,0,8,6,9,0,11,5,2] [12,10] [] t193264 = true := by
  decide +kernel
def t193263 : CertTree := (.conflictDup 3 6 6 8)
theorem t193263_ok : checkTreeNode 11 72 13 [1,3,0,8,6,9,11,12,5,2] [10] [] t193263 = true := by
  decide +kernel
def t193262 : CertTree := (.conflictDup 2 4 5 7)
theorem t193262_ok : checkTreeNode 11 72 13 [1,3,12,8,6,9,11,0,5,2] [10] [] t193262 = true := by
  decide +kernel
def t193261 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193261_ok : checkTreeNode 11 72 13 [1,3,0,8,6,9,11,0,5,2] [12,10] [] t193261 = true := by
  decide +kernel
def t193260 : CertTree := (.conflictDup 4 6 7 10)
theorem t193260_ok : checkTreeNode 11 72 13 [1,3,0,8,6,12,10,11,5,2] [9] [] t193260 = true := by
  decide +kernel
def t193259 : CertTree := (.conflictDup 0 3 7 9)
theorem t193259_ok : checkTreeNode 11 72 13 [1,3,12,8,6,0,10,11,5,2] [9] [] t193259 = true := by
  decide +kernel
def t193258 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193258_ok : checkTreeNode 11 72 13 [1,3,0,8,6,0,10,11,5,2] [12,9] [] t193258 = true := by
  decide +kernel
def t193257 : CertTree := (.conflictDup 4 6 7 9)
theorem t193257_ok : checkTreeNode 11 72 13 [1,3,0,8,6,11,10,12,5,2] [9] [] t193257 = true := by
  decide +kernel
def t193256 : CertTree := (.branch false t212734 [(7,t212735)])
theorem t193256_ok : checkTreeNode 11 72 13 [1,3,12,8,6,11,10,0,5,2] [9] [] t193256 = true := by
  dsimp only [t193256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212734_ok,t212735_ok]
  decide +kernel
def t193255 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193255_ok : checkTreeNode 11 72 13 [1,3,0,8,6,11,10,0,5,2] [12,9] [] t193255 = true := by
  decide +kernel
def t193254 : CertTree := (.branch false t212732 [(2,t212733)])
theorem t193254_ok : checkTreeNode 11 72 13 [1,3,0,8,6,10,11,12,5,2] [9] [] t193254 = true := by
  dsimp only [t193254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212732_ok,t212733_ok]
  decide +kernel
def t193253 : CertTree := (.conflictDup 0 3 4 6)
theorem t193253_ok : checkTreeNode 11 72 13 [1,3,12,8,6,10,11,0,5,2] [9] [] t193253 = true := by
  decide +kernel
def t193252 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193252_ok : checkTreeNode 11 72 13 [1,3,0,8,6,10,11,0,5,2] [12,9] [] t193252 = true := by
  decide +kernel
def t193251 : CertTree := (.branch false t212729 [(3,t212730),(5,t212731)])
theorem t193251_ok : checkTreeNode 11 72 13 [1,3,8,0,6,0,9,10,5,2] [] [] t193251 = true := by
  dsimp only [t193251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212729_ok,t212730_ok,t212731_ok]
  decide +kernel
def t193250 : CertTree := (.branch false t212726 [(3,t212727),(7,t212728)])
theorem t193250_ok : checkTreeNode 11 72 13 [1,3,8,0,6,10,9,0,5,2] [] [] t193250 = true := by
  dsimp only [t193250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212726_ok,t212727_ok,t212728_ok]
  decide +kernel
def t193249 : CertTree := (.branch false t212723 [(5,t212724),(7,t212725)])
theorem t193249_ok : checkTreeNode 11 72 13 [1,3,8,10,6,0,9,0,5,2] [] [] t193249 = true := by
  dsimp only [t193249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212723_ok,t212724_ok,t212725_ok]
  decide +kernel
def t193248 : CertTree := (.branch false t212720 [(3,t212721),(7,t212722)])
theorem t193248_ok : checkTreeNode 11 72 13 [1,3,8,0,6,9,10,0,5,2] [] [] t193248 = true := by
  dsimp only [t193248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212720_ok,t212721_ok,t212722_ok]
  decide +kernel
def t193247 : CertTree := (.branch false t212717 [(6,t212718),(7,t212719)])
theorem t193247_ok : checkTreeNode 11 72 13 [1,3,8,10,6,9,0,0,5,2] [] [] t193247 = true := by
  dsimp only [t193247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212717_ok,t212718_ok,t212719_ok]
  decide +kernel
def t193246 : CertTree := (.branch false t212714 [(5,t212715),(7,t212716)])
theorem t193246_ok : checkTreeNode 11 72 13 [1,3,8,9,6,0,10,0,5,2] [] [] t193246 = true := by
  dsimp only [t193246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212714_ok,t212715_ok,t212716_ok]
  decide +kernel
def t193245 : CertTree := (.branch false t212711 [(6,t212712),(7,t212713)])
theorem t193245_ok : checkTreeNode 11 72 13 [1,3,8,9,6,10,0,0,5,2] [] [] t193245 = true := by
  dsimp only [t193245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212711_ok,t212712_ok,t212713_ok]
  decide +kernel
def t164276 : CertTree := (.conflictDup 3 5 6 8)
theorem t164276_ok : checkTreeNode 11 72 12 [1,3,0,11,6,10,9,8,5,2] [] [] t164276 = true := by
  decide +kernel
def t164275 : CertTree := (.conflictDup 0 3 7 10)
theorem t164275_ok : checkTreeNode 11 72 12 [1,3,11,0,6,10,9,8,5,2] [] [] t164275 = true := by
  decide +kernel
def t164274 : CertTree := (.dual 5 [(1,p 0xb1c318818c2),(1,p 0x1618c6),(1,p 0x1218c6)] [])
theorem t164274_ok : checkTreeNode 11 72 12 [1,3,0,0,6,10,9,8,5,2] [11] [] t164274 = true := by
  decide +kernel
def t164273 : CertTree := (.conflictDup 4 6 6 8)
theorem t164273_ok : checkTreeNode 11 72 12 [1,3,0,10,6,11,9,8,5,2] [] [] t164273 = true := by
  decide +kernel
def t164272 : CertTree := (.conflictDup 0 3 7 10)
theorem t164272_ok : checkTreeNode 11 72 12 [1,3,11,10,6,0,9,8,5,2] [] [] t164272 = true := by
  decide +kernel
def t164271 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t164271_ok : checkTreeNode 11 72 12 [1,3,0,10,6,0,9,8,5,2] [11] [] t164271 = true := by
  decide +kernel
def t164270 : CertTree := (.conflictDup 3 5 7 9)
theorem t164270_ok : checkTreeNode 11 72 12 [1,3,0,10,6,9,8,11,5,2] [] [] t164270 = true := by
  decide +kernel
def t164269 : CertTree := (.conflictDup 0 3 4 6)
theorem t164269_ok : checkTreeNode 11 72 12 [1,3,11,10,6,9,8,0,5,2] [] [] t164269 = true := by
  decide +kernel
def t164268 : CertTree := (.branch false t193320 [(2,t193321),(7,t193322)])
theorem t164268_ok : checkTreeNode 11 72 12 [1,3,0,10,6,9,8,0,5,2] [11] [] t164268 = true := by
  dsimp only [t164268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193320_ok,t193321_ok,t193322_ok]
  decide +kernel
def t164267 : CertTree := (.branch false t193318 [(3,t193319)])
theorem t164267_ok : checkTreeNode 11 72 12 [1,3,10,0,6,9,8,11,5,2] [] [] t164267 = true := by
  dsimp only [t164267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193318_ok,t193319_ok]
  decide +kernel
def t164266 : CertTree := (.conflictDup 3 5 5 7)
theorem t164266_ok : checkTreeNode 11 72 12 [1,3,10,11,6,9,8,0,5,2] [] [] t164266 = true := by
  decide +kernel
def t164265 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t164265_ok : checkTreeNode 11 72 12 [1,3,10,0,6,9,8,0,5,2] [11] [] t164265 = true := by
  decide +kernel
def t164264 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t164264_ok : checkTreeNode 11 72 12 [1,3,0,0,6,9,8,11,5,2] [10] [] t164264 = true := by
  decide +kernel
def t164263 : CertTree := (.conflictDup 3 5 5 7)
theorem t164263_ok : checkTreeNode 11 72 12 [1,3,0,11,6,9,8,0,5,2] [10] [] t164263 = true := by
  decide +kernel
def t164262 : CertTree := (.conflictDup 0 3 4 6)
theorem t164262_ok : checkTreeNode 11 72 12 [1,3,11,0,6,9,8,0,5,2] [10] [] t164262 = true := by
  decide +kernel
def t164261 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t164261_ok : checkTreeNode 11 72 12 [1,3,0,0,6,9,8,0,5,2] [11,10] [] t164261 = true := by
  decide +kernel
def t164260 : CertTree := (.conflictDup 5 7 7 10)
theorem t164260_ok : checkTreeNode 11 72 12 [1,3,0,9,6,10,8,11,5,2] [] [] t164260 = true := by
  decide +kernel
def t164259 : CertTree := (.conflictDup 0 4 4 7)
theorem t164259_ok : checkTreeNode 11 72 12 [1,3,11,9,6,10,8,0,5,2] [] [] t164259 = true := by
  decide +kernel
def t164258 : CertTree := (.branch false t193315 [(2,t193316),(7,t193317)])
theorem t164258_ok : checkTreeNode 11 72 12 [1,3,0,9,6,10,8,0,5,2] [11] [] t164258 = true := by
  dsimp only [t164258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193315_ok,t193316_ok,t193317_ok]
  decide +kernel
def t164257 : CertTree := (.conflictDup 2 4 6 8)
theorem t164257_ok : checkTreeNode 11 72 12 [1,3,10,9,6,0,8,11,5,2] [] [] t164257 = true := by
  decide +kernel
def t164256 : CertTree := (.conflictDup 2 4 5 7)
theorem t164256_ok : checkTreeNode 11 72 12 [1,3,10,9,6,11,8,0,5,2] [] [] t164256 = true := by
  decide +kernel
def t164255 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t164255_ok : checkTreeNode 11 72 12 [1,3,10,9,6,0,8,0,5,2] [11] [] t164255 = true := by
  decide +kernel
def t164254 : CertTree := (.branch false t193312 [(2,t193313),(5,t193314)])
theorem t164254_ok : checkTreeNode 11 72 12 [1,3,0,9,6,0,8,11,5,2] [10] [] t164254 = true := by
  dsimp only [t164254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193312_ok,t193313_ok,t193314_ok]
  decide +kernel
def t164253 : CertTree := (.branch false t193309 [(2,t193310),(7,t193311)])
theorem t164253_ok : checkTreeNode 11 72 12 [1,3,0,9,6,11,8,0,5,2] [10] [] t164253 = true := by
  dsimp only [t164253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193309_ok,t193310_ok,t193311_ok]
  decide +kernel
def t164252 : CertTree := (.conflictDup 0 3 3 5)
theorem t164252_ok : checkTreeNode 11 72 12 [1,3,11,9,6,0,8,0,5,2] [10] [] t164252 = true := by
  decide +kernel
def t164251 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164251_ok : checkTreeNode 11 72 12 [1,3,0,9,6,0,8,0,5,2] [11,10] [] t164251 = true := by
  decide +kernel
def t164250 : CertTree := (.conflictDup 4 6 7 10)
theorem t164250_ok : checkTreeNode 11 72 12 [1,3,9,0,6,11,8,10,5,2] [] [] t164250 = true := by
  decide +kernel
def t164249 : CertTree := (.conflictDup 3 5 7 10)
theorem t164249_ok : checkTreeNode 11 72 12 [1,3,9,11,6,0,8,10,5,2] [] [] t164249 = true := by
  decide +kernel
def t164248 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(1,p 0x3463142908)] [])
theorem t164248_ok : checkTreeNode 11 72 12 [1,3,9,0,6,0,8,10,5,2] [11] [] t164248 = true := by
  decide +kernel
def t164247 : CertTree := (.conflictDup 5 7 7 10)
theorem t164247_ok : checkTreeNode 11 72 12 [1,3,9,0,6,10,8,11,5,2] [] [] t164247 = true := by
  decide +kernel
def t164246 : CertTree := (.conflictDup 0 4 4 7)
theorem t164246_ok : checkTreeNode 11 72 12 [1,3,9,11,6,10,8,0,5,2] [] [] t164246 = true := by
  decide +kernel
def t164245 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t164245_ok : checkTreeNode 11 72 12 [1,3,9,0,6,10,8,0,5,2] [11] [] t164245 = true := by
  decide +kernel
def t164244 : CertTree := (.conflictDup 3 5 7 9)
theorem t164244_ok : checkTreeNode 11 72 12 [1,3,9,10,6,0,8,11,5,2] [] [] t164244 = true := by
  decide +kernel
def t164243 : CertTree := (.conflictDup 2 4 5 7)
theorem t164243_ok : checkTreeNode 11 72 12 [1,3,9,10,6,11,8,0,5,2] [] [] t164243 = true := by
  decide +kernel
def t164242 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t164242_ok : checkTreeNode 11 72 12 [1,3,9,10,6,0,8,0,5,2] [11] [] t164242 = true := by
  decide +kernel
def t164241 : CertTree := (.conflictDup 5 7 7 10)
theorem t164241_ok : checkTreeNode 11 72 12 [1,3,0,0,6,10,8,11,5,2] [9] [] t164241 = true := by
  decide +kernel
def t164240 : CertTree := (.branch false t193306 [(2,t193307),(7,t193308)])
theorem t164240_ok : checkTreeNode 11 72 12 [1,3,0,11,6,10,8,0,5,2] [9] [] t164240 = true := by
  dsimp only [t164240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193306_ok,t193307_ok,t193308_ok]
  decide +kernel
def t164239 : CertTree := (.branch false t193303 [(3,t193304),(7,t193305)])
theorem t164239_ok : checkTreeNode 11 72 12 [1,3,11,0,6,10,8,0,5,2] [9] [] t164239 = true := by
  dsimp only [t164239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193303_ok,t193304_ok,t193305_ok]
  decide +kernel
def t164238 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t164238_ok : checkTreeNode 11 72 12 [1,3,0,0,6,10,8,0,5,2] [11,9] [] t164238 = true := by
  decide +kernel
def t164237 : CertTree := (.conflictDup 3 5 7 9)
theorem t164237_ok : checkTreeNode 11 72 12 [1,3,0,10,6,0,8,11,5,2] [9] [] t164237 = true := by
  decide +kernel
def t164236 : CertTree := (.branch false t193300 [(2,t193301),(7,t193302)])
theorem t164236_ok : checkTreeNode 11 72 12 [1,3,0,10,6,11,8,0,5,2] [9] [] t164236 = true := by
  dsimp only [t164236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193300_ok,t193301_ok,t193302_ok]
  decide +kernel
def t164235 : CertTree := (.branch false t193297 [(5,t193298),(7,t193299)])
theorem t164235_ok : checkTreeNode 11 72 12 [1,3,11,10,6,0,8,0,5,2] [9] [] t164235 = true := by
  dsimp only [t164235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193297_ok,t193298_ok,t193299_ok]
  decide +kernel
def t164234 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164234_ok : checkTreeNode 11 72 12 [1,3,0,10,6,0,8,0,5,2] [11,9] [] t164234 = true := by
  decide +kernel
def t164233 : CertTree := (.conflictDup 3 5 7 9)
theorem t164233_ok : checkTreeNode 11 72 12 [1,3,0,10,6,8,9,11,5,2] [] [] t164233 = true := by
  decide +kernel
def t164232 : CertTree := (.conflictDup 1 3 4 6)
theorem t164232_ok : checkTreeNode 11 72 12 [1,3,11,10,6,8,9,0,5,2] [] [] t164232 = true := by
  decide +kernel
def t164231 : CertTree := (.branch false t193294 [(2,t193295),(7,t193296)])
theorem t164231_ok : checkTreeNode 11 72 12 [1,3,0,10,6,8,9,0,5,2] [11] [] t164231 = true := by
  dsimp only [t164231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193294_ok,t193295_ok,t193296_ok]
  decide +kernel
def t164230 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t164230_ok : checkTreeNode 11 72 12 [1,3,0,0,6,8,9,11,5,2] [10] [] t164230 = true := by
  decide +kernel
def t164229 : CertTree := (.conflictDup 3 5 5 7)
theorem t164229_ok : checkTreeNode 11 72 12 [1,3,0,11,6,8,9,0,5,2] [10] [] t164229 = true := by
  decide +kernel
def t164228 : CertTree := (.conflictDup 1 3 4 6)
theorem t164228_ok : checkTreeNode 11 72 12 [1,3,11,0,6,8,9,0,5,2] [10] [] t164228 = true := by
  decide +kernel
def t164227 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t164227_ok : checkTreeNode 11 72 12 [1,3,0,0,6,8,9,0,5,2] [11,10] [] t164227 = true := by
  decide +kernel
def t164226 : CertTree := (.conflictDup 5 7 7 10)
theorem t164226_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,10,11,5,2] [] [] t164226 = true := by
  decide +kernel
def t164225 : CertTree := (.conflictDup 0 4 4 7)
theorem t164225_ok : checkTreeNode 11 72 12 [1,3,11,9,6,8,10,0,5,2] [] [] t164225 = true := by
  decide +kernel
def t164224 : CertTree := (.branch false t193291 [(2,t193292),(7,t193293)])
theorem t164224_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,10,0,5,2] [11] [] t164224 = true := by
  dsimp only [t164224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193291_ok,t193292_ok,t193293_ok]
  decide +kernel
def t164223 : CertTree := (.branch false t193288 [(2,t193289),(6,t193290)])
theorem t164223_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,0,11,5,2] [10] [] t164223 = true := by
  dsimp only [t164223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193288_ok,t193289_ok,t193290_ok]
  decide +kernel
def t164222 : CertTree := (.branch false t193285 [(2,t193286),(7,t193287)])
theorem t164222_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,11,0,5,2] [10] [] t164222 = true := by
  dsimp only [t164222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193285_ok,t193286_ok,t193287_ok]
  decide +kernel
def t164221 : CertTree := (.conflictDup 1 3 4 6)
theorem t164221_ok : checkTreeNode 11 72 12 [1,3,11,9,6,8,0,0,5,2] [10] [] t164221 = true := by
  decide +kernel
def t164220 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t164220_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,0,0,5,2] [11,10] [] t164220 = true := by
  decide +kernel
def t164219 : CertTree := (.advance 1 3 t193284)
theorem t164219_ok : checkTreeNode 11 72 12 [1,3,9,0,6,8,11,10,5,2] [] [] t164219 = true := by
  dsimp only [t164219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193284_ok]
  decide +kernel
def t164218 : CertTree := (.conflictDup 3 5 7 10)
theorem t164218_ok : checkTreeNode 11 72 12 [1,3,9,11,6,8,0,10,5,2] [] [] t164218 = true := by
  decide +kernel
def t164217 : CertTree := (.dual 10001 [(1667,p 0x44739858841842082102),(1666,p 0x739c2108)] [])
theorem t164217_ok : checkTreeNode 11 72 12 [1,3,9,0,6,8,0,10,5,2] [11] [] t164217 = true := by
  decide +kernel
def t164216 : CertTree := (.conflictDup 5 7 7 10)
theorem t164216_ok : checkTreeNode 11 72 12 [1,3,9,0,6,8,10,11,5,2] [] [] t164216 = true := by
  decide +kernel
def t164215 : CertTree := (.conflictDup 0 4 4 7)
theorem t164215_ok : checkTreeNode 11 72 12 [1,3,9,11,6,8,10,0,5,2] [] [] t164215 = true := by
  decide +kernel
def t164214 : CertTree := (.dual 5 [(1,p 0xa4202908),(1,p 0x94202908),(1,p 0x2108)] [])
theorem t164214_ok : checkTreeNode 11 72 12 [1,3,9,0,6,8,10,0,5,2] [11] [] t164214 = true := by
  decide +kernel
def t164213 : CertTree := (.conflictDup 3 5 7 9)
theorem t164213_ok : checkTreeNode 11 72 12 [1,3,9,10,6,8,0,11,5,2] [] [] t164213 = true := by
  decide +kernel
def t164212 : CertTree := (.conflictDup 2 4 5 7)
theorem t164212_ok : checkTreeNode 11 72 12 [1,3,9,10,6,8,11,0,5,2] [] [] t164212 = true := by
  decide +kernel
def t164211 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t164211_ok : checkTreeNode 11 72 12 [1,3,9,10,6,8,0,0,5,2] [11] [] t164211 = true := by
  decide +kernel
def t164210 : CertTree := (.conflictDup 4 6 7 10)
theorem t164210_ok : checkTreeNode 11 72 12 [1,3,0,8,6,11,9,10,5,2] [] [] t164210 = true := by
  decide +kernel
def t164209 : CertTree := (.conflictDup 0 3 7 9)
theorem t164209_ok : checkTreeNode 11 72 12 [1,3,11,8,6,0,9,10,5,2] [] [] t164209 = true := by
  decide +kernel
def t164208 : CertTree := (.branch false t193281 [(2,t193282),(5,t193283)])
theorem t164208_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,9,10,5,2] [11] [] t164208 = true := by
  dsimp only [t164208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193281_ok,t193282_ok,t193283_ok]
  decide +kernel
def t164207 : CertTree := (.conflictDup 4 6 7 9)
theorem t164207_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,9,11,5,2] [] [] t164207 = true := by
  decide +kernel
def t164206 : CertTree := (.conflictDup 2 4 5 7)
theorem t164206_ok : checkTreeNode 11 72 12 [1,3,11,8,6,10,9,0,5,2] [] [] t164206 = true := by
  decide +kernel
def t164205 : CertTree := (.branch false t193278 [(2,t193279),(7,t193280)])
theorem t164205_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,9,0,5,2] [11] [] t164205 = true := by
  dsimp only [t164205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193278_ok,t193279_ok,t193280_ok]
  decide +kernel
def t164204 : CertTree := (.branch false t193275 [(2,t193276),(5,t193277)])
theorem t164204_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,9,11,5,2] [10] [] t164204 = true := by
  dsimp only [t164204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193275_ok,t193276_ok,t193277_ok]
  decide +kernel
def t164203 : CertTree := (.branch false t193272 [(2,t193273),(7,t193274)])
theorem t164203_ok : checkTreeNode 11 72 12 [1,3,0,8,6,11,9,0,5,2] [10] [] t164203 = true := by
  dsimp only [t164203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193272_ok,t193273_ok,t193274_ok]
  decide +kernel
def t164202 : CertTree := (.conflictDup 1 3 3 5)
theorem t164202_ok : checkTreeNode 11 72 12 [1,3,11,8,6,0,9,0,5,2] [10] [] t164202 = true := by
  decide +kernel
def t164201 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164201_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,9,0,5,2] [11,10] [] t164201 = true := by
  decide +kernel
def t164200 : CertTree := (.branch false t193270 [(2,t193271)])
theorem t164200_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,10,11,5,2] [] [] t164200 = true := by
  dsimp only [t164200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193270_ok,t193271_ok]
  decide +kernel
def t164199 : CertTree := (.conflictDup 2 4 5 7)
theorem t164199_ok : checkTreeNode 11 72 12 [1,3,11,8,6,9,10,0,5,2] [] [] t164199 = true := by
  decide +kernel
def t164198 : CertTree := (.branch false t193267 [(2,t193268),(7,t193269)])
theorem t164198_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,10,0,5,2] [11] [] t164198 = true := by
  dsimp only [t164198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193267_ok,t193268_ok,t193269_ok]
  decide +kernel
def t164197 : CertTree := (.branch false t193264 [(2,t193265),(6,t193266)])
theorem t164197_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,0,11,5,2] [10] [] t164197 = true := by
  dsimp only [t164197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193264_ok,t193265_ok,t193266_ok]
  decide +kernel
def t164196 : CertTree := (.branch false t193261 [(2,t193262),(7,t193263)])
theorem t164196_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,11,0,5,2] [10] [] t164196 = true := by
  dsimp only [t164196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193261_ok,t193262_ok,t193263_ok]
  decide +kernel
def t164195 : CertTree := (.conflictDup 0 3 4 6)
theorem t164195_ok : checkTreeNode 11 72 12 [1,3,11,8,6,9,0,0,5,2] [10] [] t164195 = true := by
  decide +kernel
def t164194 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t164194_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,0,0,5,2] [11,10] [] t164194 = true := by
  decide +kernel
def t164193 : CertTree := (.conflictDup 1 5 6 9)
theorem t164193_ok : checkTreeNode 11 72 12 [1,3,9,8,6,0,10,11,5,2] [] [] t164193 = true := by
  decide +kernel
def t164192 : CertTree := (.conflictDup 0 4 5 7)
theorem t164192_ok : checkTreeNode 11 72 12 [1,3,9,8,6,11,10,0,5,2] [] [] t164192 = true := by
  decide +kernel
def t164191 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t164191_ok : checkTreeNode 11 72 12 [1,3,9,8,6,0,10,0,5,2] [11] [] t164191 = true := by
  decide +kernel
def t164190 : CertTree := (.conflictDup 4 6 7 9)
theorem t164190_ok : checkTreeNode 11 72 12 [1,3,9,8,6,10,0,11,5,2] [] [] t164190 = true := by
  decide +kernel
def t164189 : CertTree := (.conflictDup 0 4 5 7)
theorem t164189_ok : checkTreeNode 11 72 12 [1,3,9,8,6,10,11,0,5,2] [] [] t164189 = true := by
  decide +kernel
def t164188 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t164188_ok : checkTreeNode 11 72 12 [1,3,9,8,6,10,0,0,5,2] [11] [] t164188 = true := by
  decide +kernel
def t164187 : CertTree := (.branch false t193258 [(2,t193259),(5,t193260)])
theorem t164187_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,10,11,5,2] [9] [] t164187 = true := by
  dsimp only [t164187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193258_ok,t193259_ok,t193260_ok]
  decide +kernel
def t164186 : CertTree := (.branch false t193255 [(2,t193256),(7,t193257)])
theorem t164186_ok : checkTreeNode 11 72 12 [1,3,0,8,6,11,10,0,5,2] [9] [] t164186 = true := by
  dsimp only [t164186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193255_ok,t193256_ok,t193257_ok]
  decide +kernel
def t164185 : CertTree := (.conflictDup 1 3 3 5)
theorem t164185_ok : checkTreeNode 11 72 12 [1,3,11,8,6,0,10,0,5,2] [9] [] t164185 = true := by
  decide +kernel
def t164184 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164184_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,10,0,5,2] [11,9] [] t164184 = true := by
  decide +kernel
def t164183 : CertTree := (.conflictDup 4 6 7 9)
theorem t164183_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,0,11,5,2] [9] [] t164183 = true := by
  decide +kernel
def t164182 : CertTree := (.branch false t193252 [(2,t193253),(7,t193254)])
theorem t164182_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,11,0,5,2] [9] [] t164182 = true := by
  dsimp only [t164182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193252_ok,t193253_ok,t193254_ok]
  decide +kernel
def t164181 : CertTree := (.conflictDup 1 3 3 5)
theorem t164181_ok : checkTreeNode 11 72 12 [1,3,11,8,6,10,0,0,5,2] [9] [] t164181 = true := by
  decide +kernel
def t164180 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t164180_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,0,0,5,2] [11,9] [] t164180 = true := by
  decide +kernel
def t164179 : CertTree := (.advance 0 3 t193251)
theorem t164179_ok : checkTreeNode 11 72 12 [1,3,8,0,6,0,9,10,5,2] [] [] t164179 = true := by
  dsimp only [t164179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193251_ok]
  decide +kernel
def t164178 : CertTree := (.advance 0 3 t193250)
theorem t164178_ok : checkTreeNode 11 72 12 [1,3,8,0,6,10,9,0,5,2] [] [] t164178 = true := by
  dsimp only [t164178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193250_ok]
  decide +kernel
def t164177 : CertTree := (.advance 0 3 t193249)
theorem t164177_ok : checkTreeNode 11 72 12 [1,3,8,10,6,0,9,0,5,2] [] [] t164177 = true := by
  dsimp only [t164177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193249_ok]
  decide +kernel
def t164176 : CertTree := (.advance 0 3 t193248)
theorem t164176_ok : checkTreeNode 11 72 12 [1,3,8,0,6,9,10,0,5,2] [] [] t164176 = true := by
  dsimp only [t164176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193248_ok]
  decide +kernel
def t164175 : CertTree := (.advance 0 3 t193247)
theorem t164175_ok : checkTreeNode 11 72 12 [1,3,8,10,6,9,0,0,5,2] [] [] t164175 = true := by
  dsimp only [t164175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193247_ok]
  decide +kernel
def t164174 : CertTree := (.advance 0 3 t193246)
theorem t164174_ok : checkTreeNode 11 72 12 [1,3,8,9,6,0,10,0,5,2] [] [] t164174 = true := by
  dsimp only [t164174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193246_ok]
  decide +kernel
def t164173 : CertTree := (.advance 0 3 t193245)
theorem t164173_ok : checkTreeNode 11 72 12 [1,3,8,9,6,10,0,0,5,2] [] [] t164173 = true := by
  dsimp only [t164173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193245_ok]
  decide +kernel
def t127775 : CertTree := (.branch false t164274 [(2,t164275),(3,t164276)])
theorem t127775_ok : checkTreeNode 11 72 11 [1,3,0,0,6,10,9,8,5,2] [] [] t127775 = true := by
  dsimp only [t127775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164274_ok,t164275_ok,t164276_ok]
  decide +kernel
def t127774 : CertTree := (.branch false t164271 [(2,t164272),(5,t164273)])
theorem t127774_ok : checkTreeNode 11 72 11 [1,3,0,10,6,0,9,8,5,2] [] [] t127774 = true := by
  dsimp only [t127774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164271_ok,t164272_ok,t164273_ok]
  decide +kernel
def t127773 : CertTree := (.conflictDup 1 3 7 9)
theorem t127773_ok : checkTreeNode 11 72 11 [1,3,10,0,6,0,9,8,5,2] [] [] t127773 = true := by
  decide +kernel
def t127772 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t127772_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,9,8,5,2] [10] [] t127772 = true := by
  decide +kernel
def t127771 : CertTree := (.conflictDup 4 6 7 10)
theorem t127771_ok : checkTreeNode 11 72 11 [1,3,0,0,6,10,8,9,5,2] [] [] t127771 = true := by
  decide +kernel
def t127770 : CertTree := (.conflictDup 3 5 7 10)
theorem t127770_ok : checkTreeNode 11 72 11 [1,3,0,10,6,0,8,9,5,2] [] [] t127770 = true := by
  decide +kernel
def t127769 : CertTree := (.conflictDup 0 3 7 9)
theorem t127769_ok : checkTreeNode 11 72 11 [1,3,10,0,6,0,8,9,5,2] [] [] t127769 = true := by
  decide +kernel
def t127768 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t127768_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,8,9,5,2] [10] [] t127768 = true := by
  decide +kernel
def t127767 : CertTree := (.conflictDup 5 7 7 10)
theorem t127767_ok : checkTreeNode 11 72 11 [1,3,0,0,6,9,8,10,5,2] [] [] t127767 = true := by
  decide +kernel
def t127766 : CertTree := (.branch false t164268 [(2,t164269),(7,t164270)])
theorem t127766_ok : checkTreeNode 11 72 11 [1,3,0,10,6,9,8,0,5,2] [] [] t127766 = true := by
  dsimp only [t127766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164268_ok,t164269_ok,t164270_ok]
  decide +kernel
def t127765 : CertTree := (.branch false t164265 [(3,t164266),(7,t164267)])
theorem t127765_ok : checkTreeNode 11 72 11 [1,3,10,0,6,9,8,0,5,2] [] [] t127765 = true := by
  dsimp only [t127765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164265_ok,t164266_ok,t164267_ok]
  decide +kernel
def t127764 : CertTree := (.branch false t164261 [(2,t164262),(3,t164263),(7,t164264)])
theorem t127764_ok : checkTreeNode 11 72 11 [1,3,0,0,6,9,8,0,5,2] [10] [] t127764 = true := by
  dsimp only [t127764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164261_ok,t164262_ok,t164263_ok,t164264_ok]
  decide +kernel
def t127763 : CertTree := (.conflictDup 3 5 7 9)
theorem t127763_ok : checkTreeNode 11 72 11 [1,3,0,9,6,0,8,10,5,2] [] [] t127763 = true := by
  decide +kernel
def t127762 : CertTree := (.branch false t164258 [(2,t164259),(7,t164260)])
theorem t127762_ok : checkTreeNode 11 72 11 [1,3,0,9,6,10,8,0,5,2] [] [] t127762 = true := by
  dsimp only [t127762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164258_ok,t164259_ok,t164260_ok]
  decide +kernel
def t127761 : CertTree := (.branch false t164255 [(5,t164256),(7,t164257)])
theorem t127761_ok : checkTreeNode 11 72 11 [1,3,10,9,6,0,8,0,5,2] [] [] t127761 = true := by
  dsimp only [t127761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164255_ok,t164256_ok,t164257_ok]
  decide +kernel
def t127760 : CertTree := (.branch false t164251 [(2,t164252),(5,t164253),(7,t164254)])
theorem t127760_ok : checkTreeNode 11 72 11 [1,3,0,9,6,0,8,0,5,2] [10] [] t127760 = true := by
  dsimp only [t127760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164251_ok,t164252_ok,t164253_ok,t164254_ok]
  decide +kernel
def t127759 : CertTree := (.branch false t164248 [(3,t164249),(5,t164250)])
theorem t127759_ok : checkTreeNode 11 72 11 [1,3,9,0,6,0,8,10,5,2] [] [] t127759 = true := by
  dsimp only [t127759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164248_ok,t164249_ok,t164250_ok]
  decide +kernel
def t127758 : CertTree := (.branch false t164245 [(3,t164246),(7,t164247)])
theorem t127758_ok : checkTreeNode 11 72 11 [1,3,9,0,6,10,8,0,5,2] [] [] t127758 = true := by
  dsimp only [t127758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164245_ok,t164246_ok,t164247_ok]
  decide +kernel
def t127757 : CertTree := (.branch false t164242 [(5,t164243),(7,t164244)])
theorem t127757_ok : checkTreeNode 11 72 11 [1,3,9,10,6,0,8,0,5,2] [] [] t127757 = true := by
  dsimp only [t127757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164242_ok,t164243_ok,t164244_ok]
  decide +kernel
def t127756 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t127756_ok : checkTreeNode 11 72 11 [1,3,9,0,6,0,8,0,5,2] [10] [] t127756 = true := by
  decide +kernel
def t127755 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t127755_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,8,10,5,2] [9] [] t127755 = true := by
  decide +kernel
def t127754 : CertTree := (.branch false t164238 [(2,t164239),(3,t164240),(7,t164241)])
theorem t127754_ok : checkTreeNode 11 72 11 [1,3,0,0,6,10,8,0,5,2] [9] [] t127754 = true := by
  dsimp only [t127754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164238_ok,t164239_ok,t164240_ok,t164241_ok]
  decide +kernel
def t127753 : CertTree := (.branch false t164234 [(2,t164235),(5,t164236),(7,t164237)])
theorem t127753_ok : checkTreeNode 11 72 11 [1,3,0,10,6,0,8,0,5,2] [9] [] t127753 = true := by
  dsimp only [t127753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164234_ok,t164235_ok,t164236_ok,t164237_ok]
  decide +kernel
def t127752 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t127752_ok : checkTreeNode 11 72 11 [1,3,10,0,6,0,8,0,5,2] [9] [] t127752 = true := by
  decide +kernel
def t127751 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t127751_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,8,0,5,2] [10,9] [] t127751 = true := by
  decide +kernel
def t127750 : CertTree := (.conflictDup 5 7 7 10)
theorem t127750_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,9,10,5,2] [] [] t127750 = true := by
  decide +kernel
def t127749 : CertTree := (.branch false t164231 [(2,t164232),(7,t164233)])
theorem t127749_ok : checkTreeNode 11 72 11 [1,3,0,10,6,8,9,0,5,2] [] [] t127749 = true := by
  dsimp only [t127749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164231_ok,t164232_ok,t164233_ok]
  decide +kernel
def t127748 : CertTree := (.conflictDup 0 3 4 6)
theorem t127748_ok : checkTreeNode 11 72 11 [1,3,10,0,6,8,9,0,5,2] [] [] t127748 = true := by
  decide +kernel
def t127747 : CertTree := (.branch false t164227 [(2,t164228),(3,t164229),(7,t164230)])
theorem t127747_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,9,0,5,2] [10] [] t127747 = true := by
  dsimp only [t127747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164227_ok,t164228_ok,t164229_ok,t164230_ok]
  decide +kernel
def t127746 : CertTree := (.conflictDup 3 5 7 9)
theorem t127746_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,0,10,5,2] [] [] t127746 = true := by
  decide +kernel
def t127745 : CertTree := (.branch false t164224 [(2,t164225),(7,t164226)])
theorem t127745_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,10,0,5,2] [] [] t127745 = true := by
  dsimp only [t127745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164224_ok,t164225_ok,t164226_ok]
  decide +kernel
def t127744 : CertTree := (.conflictDup 0 3 4 6)
theorem t127744_ok : checkTreeNode 11 72 11 [1,3,10,9,6,8,0,0,5,2] [] [] t127744 = true := by
  decide +kernel
def t127743 : CertTree := (.branch false t164220 [(2,t164221),(6,t164222),(7,t164223)])
theorem t127743_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,0,0,5,2] [10] [] t127743 = true := by
  dsimp only [t127743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164220_ok,t164221_ok,t164222_ok,t164223_ok]
  decide +kernel
def t127742 : CertTree := (.branch false t164217 [(3,t164218),(6,t164219)])
theorem t127742_ok : checkTreeNode 11 72 11 [1,3,9,0,6,8,0,10,5,2] [] [] t127742 = true := by
  dsimp only [t127742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164217_ok,t164218_ok,t164219_ok]
  decide +kernel
def t127741 : CertTree := (.branch false t164214 [(3,t164215),(7,t164216)])
theorem t127741_ok : checkTreeNode 11 72 11 [1,3,9,0,6,8,10,0,5,2] [] [] t127741 = true := by
  dsimp only [t127741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164214_ok,t164215_ok,t164216_ok]
  decide +kernel
def t127740 : CertTree := (.branch false t164211 [(6,t164212),(7,t164213)])
theorem t127740_ok : checkTreeNode 11 72 11 [1,3,9,10,6,8,0,0,5,2] [] [] t127740 = true := by
  dsimp only [t127740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164211_ok,t164212_ok,t164213_ok]
  decide +kernel
def t127739 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t127739_ok : checkTreeNode 11 72 11 [1,3,9,0,6,8,0,0,5,2] [10] [] t127739 = true := by
  decide +kernel
def t127738 : CertTree := (.branch false t164208 [(2,t164209),(5,t164210)])
theorem t127738_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,9,10,5,2] [] [] t127738 = true := by
  dsimp only [t127738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164208_ok,t164209_ok,t164210_ok]
  decide +kernel
def t127737 : CertTree := (.branch false t164205 [(2,t164206),(7,t164207)])
theorem t127737_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,9,0,5,2] [] [] t127737 = true := by
  dsimp only [t127737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164205_ok,t164206_ok,t164207_ok]
  decide +kernel
def t127736 : CertTree := (.conflictDup 0 3 3 5)
theorem t127736_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,9,0,5,2] [] [] t127736 = true := by
  decide +kernel
def t127735 : CertTree := (.branch false t164201 [(2,t164202),(5,t164203),(7,t164204)])
theorem t127735_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,9,0,5,2] [10] [] t127735 = true := by
  dsimp only [t127735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164201_ok,t164202_ok,t164203_ok,t164204_ok]
  decide +kernel
def t127734 : CertTree := (.conflictDup 4 6 7 9)
theorem t127734_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,0,10,5,2] [] [] t127734 = true := by
  decide +kernel
def t127733 : CertTree := (.branch false t164198 [(2,t164199),(7,t164200)])
theorem t127733_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,10,0,5,2] [] [] t127733 = true := by
  dsimp only [t127733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164198_ok,t164199_ok,t164200_ok]
  decide +kernel
def t127732 : CertTree := (.conflictDup 0 3 3 5)
theorem t127732_ok : checkTreeNode 11 72 11 [1,3,10,8,6,9,0,0,5,2] [] [] t127732 = true := by
  decide +kernel
def t127731 : CertTree := (.branch false t164194 [(2,t164195),(6,t164196),(7,t164197)])
theorem t127731_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,0,0,5,2] [10] [] t127731 = true := by
  dsimp only [t127731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164194_ok,t164195_ok,t164196_ok,t164197_ok]
  decide +kernel
def t127730 : CertTree := (.conflictDup 2 4 7 10)
theorem t127730_ok : checkTreeNode 11 72 11 [1,3,9,8,6,0,0,10,5,2] [] [] t127730 = true := by
  decide +kernel
def t127729 : CertTree := (.branch false t164191 [(5,t164192),(7,t164193)])
theorem t127729_ok : checkTreeNode 11 72 11 [1,3,9,8,6,0,10,0,5,2] [] [] t127729 = true := by
  dsimp only [t127729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164191_ok,t164192_ok,t164193_ok]
  decide +kernel
def t127728 : CertTree := (.branch false t164188 [(6,t164189),(7,t164190)])
theorem t127728_ok : checkTreeNode 11 72 11 [1,3,9,8,6,10,0,0,5,2] [] [] t127728 = true := by
  dsimp only [t127728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164188_ok,t164189_ok,t164190_ok]
  decide +kernel
def t127727 : CertTree := (.dual 10001 [(667,p 0x5554483143188),(666,p 0x2a99e398a),(1334,p 0x2279a318a)] [])
theorem t127727_ok : checkTreeNode 11 72 11 [1,3,9,8,6,0,0,0,5,2] [10] [] t127727 = true := by
  decide +kernel
def t127726 : CertTree := (.dual 10000 [(3333,p 0x79a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t127726_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,0,10,5,2] [9] [] t127726 = true := by
  decide +kernel
def t127725 : CertTree := (.branch false t164184 [(2,t164185),(5,t164186),(7,t164187)])
theorem t127725_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,10,0,5,2] [9] [] t127725 = true := by
  dsimp only [t127725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164184_ok,t164185_ok,t164186_ok,t164187_ok]
  decide +kernel
def t127724 : CertTree := (.branch false t164180 [(2,t164181),(6,t164182),(7,t164183)])
theorem t127724_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,0,0,5,2] [9] [] t127724 = true := by
  dsimp only [t127724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164180_ok,t164181_ok,t164182_ok,t164183_ok]
  decide +kernel
def t127723 : CertTree := (.conflictDup 0 3 3 5)
theorem t127723_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,0,0,5,2] [9] [] t127723 = true := by
  decide +kernel
def t127722 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t127722_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,0,0,5,2] [10,9] [] t127722 = true := by
  decide +kernel
def t127721 : CertTree := (.advance 1 3 t164179)
theorem t127721_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,9,10,5,2] [] [] t127721 = true := by
  dsimp only [t127721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164179_ok]
  decide +kernel
def t127720 : CertTree := (.advance 1 3 t164178)
theorem t127720_ok : checkTreeNode 11 72 11 [1,3,8,0,6,10,9,0,5,2] [] [] t127720 = true := by
  dsimp only [t127720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164178_ok]
  decide +kernel
def t127719 : CertTree := (.advance 1 3 t164177)
theorem t127719_ok : checkTreeNode 11 72 11 [1,3,8,10,6,0,9,0,5,2] [] [] t127719 = true := by
  dsimp only [t127719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164177_ok]
  decide +kernel
def t127718 : CertTree := (.dual 2 [(2,p 0x63182108)] [])
theorem t127718_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,9,0,5,2] [10] [] t127718 = true := by
  decide +kernel
def t127717 : CertTree := (.conflictDup 4 6 7 9)
theorem t127717_ok : checkTreeNode 11 72 11 [1,3,8,0,6,9,0,10,5,2] [] [] t127717 = true := by
  decide +kernel
def t127716 : CertTree := (.advance 1 3 t164176)
theorem t127716_ok : checkTreeNode 11 72 11 [1,3,8,0,6,9,10,0,5,2] [] [] t127716 = true := by
  dsimp only [t127716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164176_ok]
  decide +kernel
def t127715 : CertTree := (.advance 1 3 t164175)
theorem t127715_ok : checkTreeNode 11 72 11 [1,3,8,10,6,9,0,0,5,2] [] [] t127715 = true := by
  dsimp only [t127715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164175_ok]
  decide +kernel
def t127714 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t127714_ok : checkTreeNode 11 72 11 [1,3,8,0,6,9,0,0,5,2] [10] [] t127714 = true := by
  decide +kernel
def t127713 : CertTree := (.conflictDup 2 4 7 10)
theorem t127713_ok : checkTreeNode 11 72 11 [1,3,8,9,6,0,0,10,5,2] [] [] t127713 = true := by
  decide +kernel
def t127712 : CertTree := (.advance 1 3 t164174)
theorem t127712_ok : checkTreeNode 11 72 11 [1,3,8,9,6,0,10,0,5,2] [] [] t127712 = true := by
  dsimp only [t127712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164174_ok]
  decide +kernel
def t127711 : CertTree := (.advance 1 3 t164173)
theorem t127711_ok : checkTreeNode 11 72 11 [1,3,8,9,6,10,0,0,5,2] [] [] t127711 = true := by
  dsimp only [t127711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164173_ok]
  decide +kernel
def t127710 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t127710_ok : checkTreeNode 11 72 11 [1,3,8,9,6,0,0,0,5,2] [10] [] t127710 = true := by
  decide +kernel
def t88396 : CertTree := (.branch false t127772 [(2,t127773),(3,t127774),(5,t127775)])
theorem t88396_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,9,8,5,2] [] [] t88396 = true := by
  dsimp only [t88396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127772_ok,t127773_ok,t127774_ok,t127775_ok]
  decide +kernel
def t88395 : CertTree := (.conflictDup 4 6 7 10)
theorem t88395_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,0,8,5,2] [] [] t88395 = true := by
  decide +kernel
def t88394 : CertTree := (.conflictDup 3 5 7 10)
theorem t88394_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,0,8,5,2] [] [] t88394 = true := by
  decide +kernel
def t88393 : CertTree := (.conflictDup 0 3 7 9)
theorem t88393_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,0,8,5,2] [] [] t88393 = true := by
  decide +kernel
def t88392 : CertTree := (.dual 10001 [(1429,p 0x2678c628b24318818c2),(1428,p 0x1e68c628b1c318818c2),(2857,p 0x3c63182108)] [])
theorem t88392_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,0,8,5,2] [9] [] t88392 = true := by
  decide +kernel
def t88391 : CertTree := (.branch false t127768 [(2,t127769),(3,t127770),(5,t127771)])
theorem t88391_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,8,9,5,2] [] [] t88391 = true := by
  dsimp only [t88391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127768_ok,t127769_ok,t127770_ok,t127771_ok]
  decide +kernel
def t88390 : CertTree := (.branch false t127764 [(2,t127765),(3,t127766),(7,t127767)])
theorem t88390_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,8,0,5,2] [] [] t88390 = true := by
  dsimp only [t88390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127764_ok,t127765_ok,t127766_ok,t127767_ok]
  decide +kernel
def t88389 : CertTree := (.branch false t127760 [(2,t127761),(5,t127762),(7,t127763)])
theorem t88389_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,8,0,5,2] [] [] t88389 = true := by
  dsimp only [t88389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127760_ok,t127761_ok,t127762_ok,t127763_ok]
  decide +kernel
def t88388 : CertTree := (.branch false t127756 [(3,t127757),(5,t127758),(7,t127759)])
theorem t88388_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,8,0,5,2] [] [] t88388 = true := by
  dsimp only [t88388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127756_ok,t127757_ok,t127758_ok,t127759_ok]
  decide +kernel
def t88387 : CertTree := (.branch false t127751 [(2,t127752),(3,t127753),(5,t127754),(7,t127755)])
theorem t88387_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,8,0,5,2] [9] [] t88387 = true := by
  dsimp only [t88387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127751_ok,t127752_ok,t127753_ok,t127754_ok,t127755_ok]
  decide +kernel
def t88386 : CertTree := (.conflictDup 4 6 7 9)
theorem t88386_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,0,9,5,2] [] [] t88386 = true := by
  decide +kernel
def t88385 : CertTree := (.branch false t127747 [(2,t127748),(3,t127749),(7,t127750)])
theorem t88385_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,9,0,5,2] [] [] t88385 = true := by
  dsimp only [t88385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127747_ok,t127748_ok,t127749_ok,t127750_ok]
  decide +kernel
def t88384 : CertTree := (.branch false t127743 [(2,t127744),(6,t127745),(7,t127746)])
theorem t88384_ok : checkTreeNode 11 72 10 [1,3,0,9,6,8,0,0,5,2] [] [] t88384 = true := by
  dsimp only [t88384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127743_ok,t127744_ok,t127745_ok,t127746_ok]
  decide +kernel
def t88383 : CertTree := (.branch false t127739 [(3,t127740),(6,t127741),(7,t127742)])
theorem t88383_ok : checkTreeNode 11 72 10 [1,3,9,0,6,8,0,0,5,2] [] [] t88383 = true := by
  dsimp only [t88383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127739_ok,t127740_ok,t127741_ok,t127742_ok]
  decide +kernel
def t88382 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t88382_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,0,0,5,2] [9] [] t88382 = true := by
  decide +kernel
def t88381 : CertTree := (.conflictDup 3 5 7 9)
theorem t88381_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,0,9,5,2] [] [] t88381 = true := by
  decide +kernel
def t88380 : CertTree := (.branch false t127735 [(2,t127736),(5,t127737),(7,t127738)])
theorem t88380_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,9,0,5,2] [] [] t88380 = true := by
  dsimp only [t88380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127735_ok,t127736_ok,t127737_ok,t127738_ok]
  decide +kernel
def t88379 : CertTree := (.branch false t127731 [(2,t127732),(6,t127733),(7,t127734)])
theorem t88379_ok : checkTreeNode 11 72 10 [1,3,0,8,6,9,0,0,5,2] [] [] t88379 = true := by
  dsimp only [t88379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127731_ok,t127732_ok,t127733_ok,t127734_ok]
  decide +kernel
def t88378 : CertTree := (.branch false t127727 [(5,t127728),(6,t127729),(7,t127730)])
theorem t88378_ok : checkTreeNode 11 72 10 [1,3,9,8,6,0,0,0,5,2] [] [] t88378 = true := by
  dsimp only [t88378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127727_ok,t127728_ok,t127729_ok,t127730_ok]
  decide +kernel
def t88377 : CertTree := (.branch false t127722 [(2,t127723),(5,t127724),(6,t127725),(7,t127726)])
theorem t88377_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,0,0,5,2] [9] [] t88377 = true := by
  dsimp only [t88377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127722_ok,t127723_ok,t127724_ok,t127725_ok,t127726_ok]
  decide +kernel
def t88376 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t88376_ok : checkTreeNode 11 72 10 [1,3,8,0,6,0,0,9,5,2] [] [] t88376 = true := by
  decide +kernel
def t88375 : CertTree := (.branch false t127718 [(3,t127719),(5,t127720),(7,t127721)])
theorem t88375_ok : checkTreeNode 11 72 10 [1,3,8,0,6,0,9,0,5,2] [] [] t88375 = true := by
  dsimp only [t88375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127718_ok,t127719_ok,t127720_ok,t127721_ok]
  decide +kernel
def t88374 : CertTree := (.branch false t127714 [(3,t127715),(6,t127716),(7,t127717)])
theorem t88374_ok : checkTreeNode 11 72 10 [1,3,8,0,6,9,0,0,5,2] [] [] t88374 = true := by
  dsimp only [t88374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127714_ok,t127715_ok,t127716_ok,t127717_ok]
  decide +kernel
def t88373 : CertTree := (.branch false t127710 [(5,t127711),(6,t127712),(7,t127713)])
theorem t88373_ok : checkTreeNode 11 72 10 [1,3,8,9,6,0,0,0,5,2] [] [] t88373 = true := by
  dsimp only [t88373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127710_ok,t127711_ok,t127712_ok,t127713_ok]
  decide +kernel
def t88372 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t88372_ok : checkTreeNode 11 72 10 [1,3,8,0,6,0,0,0,5,2] [9] [] t88372 = true := by
  decide +kernel
def t52996 : CertTree := (.branch false t88392 [(2,t88393),(3,t88394),(5,t88395),(6,t88396)])
theorem t52996_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,8,5,2] [] [] t52996 = true := by
  dsimp only [t52996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88392_ok,t88393_ok,t88394_ok,t88395_ok,t88396_ok]
  decide +kernel
def t52995 : CertTree := (.branch false t88387 [(2,t88388),(3,t88389),(5,t88390),(7,t88391)])
theorem t52995_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,8,0,5,2] [] [] t52995 = true := by
  dsimp only [t52995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88387_ok,t88388_ok,t88389_ok,t88390_ok,t88391_ok]
  decide +kernel
def t52994 : CertTree := (.branch false t88382 [(2,t88383),(3,t88384),(6,t88385),(7,t88386)])
theorem t52994_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,0,0,5,2] [] [] t52994 = true := by
  dsimp only [t52994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88382_ok,t88383_ok,t88384_ok,t88385_ok,t88386_ok]
  decide +kernel
def t52993 : CertTree := (.branch false t88377 [(2,t88378),(5,t88379),(6,t88380),(7,t88381)])
theorem t52993_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,0,0,5,2] [] [] t52993 = true := by
  dsimp only [t52993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88377_ok,t88378_ok,t88379_ok,t88380_ok,t88381_ok]
  decide +kernel
def t52992 : CertTree := (.branch false t88372 [(3,t88373),(5,t88374),(6,t88375),(7,t88376)])
theorem t52992_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,0,0,5,2] [] [] t52992 = true := by
  dsimp only [t52992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88372_ok,t88373_ok,t88374_ok,t88375_ok,t88376_ok]
  decide +kernel
def t52991 : CertTree := (.dual 1 [(1,p 0x44f18c61218c6)] [])
theorem t52991_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,0,5,2] [8] [] t52991 = true := by
  decide +kernel
def t27062 : CertTree := (.branch false t52991 [(2,t52992),(3,t52993),(5,t52994),(6,t52995),(7,t52996)])
theorem t27062_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,0,5,2] [] [] t27062 = true := by
  dsimp only [t27062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52991_ok,t52992_ok,t52993_ok,t52994_ok,t52995_ok,t52996_ok]
  decide +kernel
def t11104 : CertTree := (.advance 8 10 t27062)
theorem t11104_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,0,0,5,2] [] [] t11104 = true := by
  dsimp only [t11104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27062_ok]
  decide +kernel
end Pure11L72
