import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210995 : CertTree := (.conflictDup 0 4 8 11)
theorem t210995_ok : checkTreeNode 12 85 18 [1,3,12,10,13,8,6,5,17,7,2] [] [] t210995 = true := by
  decide +kernel
def t210994 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210994_ok : checkTreeNode 12 85 18 [1,3,12,10,13,8,6,5,0,7,2] [17] [] t210994 = true := by
  decide +kernel
def t210473 : CertTree := (.branch false t210994 [(8,t210995)])
theorem t210473_ok : checkTreeNode 12 85 17 [1,3,12,10,13,8,6,5,0,7,2] [] [] t210473 = true := by
  dsimp only [t210473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210994_ok,t210995_ok]
  decide +kernel
def t209028 : CertTree := (.advance 0 3 t210473)
theorem t209028_ok : checkTreeNode 12 85 16 [1,3,12,10,13,8,6,5,0,7,2] [] [] t209028 = true := by
  dsimp only [t209028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210473_ok]
  decide +kernel
def t204468 : CertTree := (.advance 1 3 t209028)
theorem t204468_ok : checkTreeNode 12 85 15 [1,3,12,10,13,8,6,5,0,7,2] [] [] t204468 = true := by
  dsimp only [t204468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209028_ok]
  decide +kernel
def t204467 : CertTree := (.conflictDup 4 6 8 10)
theorem t204467_ok : checkTreeNode 12 85 15 [1,3,12,10,8,13,6,5,14,7,2] [] [] t204467 = true := by
  decide +kernel
def t204466 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t204466_ok : checkTreeNode 12 85 15 [1,3,12,10,8,13,6,5,0,7,2] [14] [] t204466 = true := by
  decide +kernel
def t204465 : CertTree := (.conflictDup 4 7 8 10)
theorem t204465_ok : checkTreeNode 12 85 15 [1,3,0,12,9,7,6,5,14,8,2] [] [] t204465 = true := by
  decide +kernel
def t204464 : CertTree := (.conflictDup 0 3 5 8)
theorem t204464_ok : checkTreeNode 12 85 15 [1,3,14,12,9,7,6,5,0,8,2] [] [] t204464 = true := by
  decide +kernel
def t204463 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204463_ok : checkTreeNode 12 85 15 [1,3,0,12,9,7,6,5,0,8,2] [14] [] t204463 = true := by
  decide +kernel
def t204462 : CertTree := (.conflictDup 4 6 7 9)
theorem t204462_ok : checkTreeNode 12 85 15 [1,3,0,9,12,7,6,5,14,8,2] [] [] t204462 = true := by
  decide +kernel
def t204461 : CertTree := (.conflictDup 0 3 5 8)
theorem t204461_ok : checkTreeNode 12 85 15 [1,3,14,9,12,7,6,5,0,8,2] [] [] t204461 = true := by
  decide +kernel
def t204460 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204460_ok : checkTreeNode 12 85 15 [1,3,0,9,12,7,6,5,0,8,2] [14] [] t204460 = true := by
  decide +kernel
def t204459 : CertTree := (.conflictDup 1 4 8 11)
theorem t204459_ok : checkTreeNode 12 85 15 [1,3,12,9,0,7,6,5,14,8,2] [] [] t204459 = true := by
  decide +kernel
def t204458 : CertTree := (.conflictDup 2 4 4 6)
theorem t204458_ok : checkTreeNode 12 85 15 [1,3,12,9,14,7,6,5,0,8,2] [] [] t204458 = true := by
  decide +kernel
def t204457 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t204457_ok : checkTreeNode 12 85 15 [1,3,12,9,0,7,6,5,0,8,2] [14] [] t204457 = true := by
  decide +kernel
def t204456 : CertTree := (.conflictDup 4 8 8 11)
theorem t204456_ok : checkTreeNode 12 85 15 [1,3,0,9,8,7,6,5,14,10,2] [] [] t204456 = true := by
  decide +kernel
def t204455 : CertTree := (.conflictDup 0 3 5 8)
theorem t204455_ok : checkTreeNode 12 85 15 [1,3,14,9,8,7,6,5,0,10,2] [] [] t204455 = true := by
  decide +kernel
def t204454 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204454_ok : checkTreeNode 12 85 15 [1,3,0,9,8,7,6,5,0,10,2] [14] [] t204454 = true := by
  decide +kernel
def t204453 : CertTree := (.conflictDup 3 6 8 10)
theorem t204453_ok : checkTreeNode 12 85 15 [1,3,0,8,9,7,6,5,14,10,2] [] [] t204453 = true := by
  decide +kernel
def t204452 : CertTree := (.conflictDup 0 3 5 8)
theorem t204452_ok : checkTreeNode 12 85 15 [1,3,14,8,9,7,6,5,0,10,2] [] [] t204452 = true := by
  decide +kernel
def t204451 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204451_ok : checkTreeNode 12 85 15 [1,3,0,8,9,7,6,5,0,10,2] [14] [] t204451 = true := by
  decide +kernel
def t193336 : CertTree := (.conflictDup 3 5 8 11)
theorem t193336_ok : checkTreeNode 12 85 14 [1,3,0,12,10,8,6,5,13,7,2] [] [] t193336 = true := by
  decide +kernel
def t193335 : CertTree := (.conflictDup 0 4 4 8)
theorem t193335_ok : checkTreeNode 12 85 14 [1,3,13,12,10,8,6,5,0,7,2] [] [] t193335 = true := by
  decide +kernel
def t193334 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193334_ok : checkTreeNode 12 85 14 [1,3,0,12,10,8,6,5,0,7,2] [13] [] t193334 = true := by
  decide +kernel
def t193333 : CertTree := (.conflictDup 4 6 7 9)
theorem t193333_ok : checkTreeNode 12 85 14 [1,3,12,0,10,8,6,5,13,7,2] [] [] t193333 = true := by
  decide +kernel
def t193332 : CertTree := (.conflictDup 0 4 4 8)
theorem t193332_ok : checkTreeNode 12 85 14 [1,3,12,13,10,8,6,5,0,7,2] [] [] t193332 = true := by
  decide +kernel
def t193331 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t193331_ok : checkTreeNode 12 85 14 [1,3,12,0,10,8,6,5,0,7,2] [13] [] t193331 = true := by
  decide +kernel
def t193330 : CertTree := (.conflictDup 3 5 8 11)
theorem t193330_ok : checkTreeNode 12 85 14 [1,3,0,10,12,8,6,5,13,7,2] [] [] t193330 = true := by
  decide +kernel
def t193329 : CertTree := (.conflictDup 1 4 4 7)
theorem t193329_ok : checkTreeNode 12 85 14 [1,3,13,10,12,8,6,5,0,7,2] [] [] t193329 = true := by
  decide +kernel
def t193328 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193328_ok : checkTreeNode 12 85 14 [1,3,0,10,12,8,6,5,0,7,2] [13] [] t193328 = true := by
  decide +kernel
def t193327 : CertTree := (.conflictDup 2 4 8 11)
theorem t193327_ok : checkTreeNode 12 85 14 [1,3,12,10,0,8,6,5,13,7,2] [] [] t193327 = true := by
  decide +kernel
def t193326 : CertTree := (.advance 5 7 t204468)
theorem t193326_ok : checkTreeNode 12 85 14 [1,3,12,10,13,8,6,5,0,7,2] [] [] t193326 = true := by
  dsimp only [t193326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204468_ok]
  decide +kernel
def t193325 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t193325_ok : checkTreeNode 12 85 14 [1,3,12,10,0,8,6,5,0,7,2] [13] [] t193325 = true := by
  decide +kernel
def t193324 : CertTree := (.conflictDup 5 7 8 11)
theorem t193324_ok : checkTreeNode 12 85 14 [1,3,0,12,8,13,6,5,10,7,2] [] [] t193324 = true := by
  decide +kernel
def t193323 : CertTree := (.conflictDup 0 3 8 10)
theorem t193323_ok : checkTreeNode 12 85 14 [1,3,13,12,8,0,6,5,10,7,2] [] [] t193323 = true := by
  decide +kernel
def t193322 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193322_ok : checkTreeNode 12 85 14 [1,3,0,12,8,0,6,5,10,7,2] [13] [] t193322 = true := by
  decide +kernel
def t193321 : CertTree := (.conflictDup 3 5 8 10)
theorem t193321_ok : checkTreeNode 12 85 14 [1,3,0,12,8,10,6,5,13,7,2] [] [] t193321 = true := by
  decide +kernel
def t193320 : CertTree := (.conflictDup 1 3 5 7)
theorem t193320_ok : checkTreeNode 12 85 14 [1,3,13,12,8,10,6,5,0,7,2] [] [] t193320 = true := by
  decide +kernel
def t193319 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193319_ok : checkTreeNode 12 85 14 [1,3,0,12,8,10,6,5,0,7,2] [13] [] t193319 = true := by
  decide +kernel
def t193318 : CertTree := (.conflictDup 4 6 8 11)
theorem t193318_ok : checkTreeNode 12 85 14 [1,3,0,10,8,13,6,5,12,7,2] [] [] t193318 = true := by
  decide +kernel
def t193317 : CertTree := (.conflictDup 1 4 7 11)
theorem t193317_ok : checkTreeNode 12 85 14 [1,3,13,10,8,0,6,5,12,7,2] [] [] t193317 = true := by
  decide +kernel
def t193316 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193316_ok : checkTreeNode 12 85 14 [1,3,0,10,8,0,6,5,12,7,2] [13] [] t193316 = true := by
  decide +kernel
def t193315 : CertTree := (.conflictDup 2 4 8 11)
theorem t193315_ok : checkTreeNode 12 85 14 [1,3,12,10,8,0,6,5,13,7,2] [] [] t193315 = true := by
  decide +kernel
def t193314 : CertTree := (.branch false t204466 [(8,t204467)])
theorem t193314_ok : checkTreeNode 12 85 14 [1,3,12,10,8,13,6,5,0,7,2] [] [] t193314 = true := by
  dsimp only [t193314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204466_ok,t204467_ok]
  decide +kernel
def t193313 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t193313_ok : checkTreeNode 12 85 14 [1,3,12,10,8,0,6,5,0,7,2] [13] [] t193313 = true := by
  decide +kernel
def t193312 : CertTree := (.conflictDup 4 6 8 11)
theorem t193312_ok : checkTreeNode 12 85 14 [1,3,0,8,12,10,6,5,13,7,2] [] [] t193312 = true := by
  decide +kernel
def t193311 : CertTree := (.conflictDup 2 4 5 8)
theorem t193311_ok : checkTreeNode 12 85 14 [1,3,13,8,12,10,6,5,0,7,2] [] [] t193311 = true := by
  decide +kernel
def t193310 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193310_ok : checkTreeNode 12 85 14 [1,3,0,8,12,10,6,5,0,7,2] [13] [] t193310 = true := by
  decide +kernel
def t193309 : CertTree := (.conflictDup 5 7 8 10)
theorem t193309_ok : checkTreeNode 12 85 14 [1,3,0,8,10,13,6,5,12,7,2] [] [] t193309 = true := by
  decide +kernel
def t193308 : CertTree := (.conflictDup 2 4 8 11)
theorem t193308_ok : checkTreeNode 12 85 14 [1,3,13,8,10,0,6,5,12,7,2] [] [] t193308 = true := by
  decide +kernel
def t193307 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193307_ok : checkTreeNode 12 85 14 [1,3,0,8,10,0,6,5,12,7,2] [13] [] t193307 = true := by
  decide +kernel
def t193306 : CertTree := (.conflictDup 2 4 8 10)
theorem t193306_ok : checkTreeNode 12 85 14 [1,3,12,8,10,0,6,5,13,7,2] [] [] t193306 = true := by
  decide +kernel
def t193305 : CertTree := (.conflictDup 0 4 5 8)
theorem t193305_ok : checkTreeNode 12 85 14 [1,3,12,8,10,13,6,5,0,7,2] [] [] t193305 = true := by
  decide +kernel
def t193304 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t193304_ok : checkTreeNode 12 85 14 [1,3,12,8,10,0,6,5,0,7,2] [13] [] t193304 = true := by
  decide +kernel
def t193303 : CertTree := (.branch false t204463 [(2,t204464),(8,t204465)])
theorem t193303_ok : checkTreeNode 12 85 14 [1,3,0,12,9,7,6,5,0,8,2] [] [] t193303 = true := by
  dsimp only [t193303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204463_ok,t204464_ok,t204465_ok]
  decide +kernel
def t193302 : CertTree := (.branch false t204460 [(2,t204461),(8,t204462)])
theorem t193302_ok : checkTreeNode 12 85 14 [1,3,0,9,12,7,6,5,0,8,2] [] [] t193302 = true := by
  dsimp only [t193302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204460_ok,t204461_ok,t204462_ok]
  decide +kernel
def t193301 : CertTree := (.branch false t204457 [(4,t204458),(8,t204459)])
theorem t193301_ok : checkTreeNode 12 85 14 [1,3,12,9,0,7,6,5,0,8,2] [] [] t193301 = true := by
  dsimp only [t193301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204457_ok,t204458_ok,t204459_ok]
  decide +kernel
def t193300 : CertTree := (.branch false t204454 [(2,t204455),(8,t204456)])
theorem t193300_ok : checkTreeNode 12 85 14 [1,3,0,9,8,7,6,5,0,10,2] [] [] t193300 = true := by
  dsimp only [t193300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204454_ok,t204455_ok,t204456_ok]
  decide +kernel
def t193299 : CertTree := (.branch false t204451 [(2,t204452),(8,t204453)])
theorem t193299_ok : checkTreeNode 12 85 14 [1,3,0,8,9,7,6,5,0,10,2] [] [] t193299 = true := by
  dsimp only [t193299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204451_ok,t204452_ok,t204453_ok]
  decide +kernel
def t193298 : CertTree := (.conflictDup 3 6 7 11)
theorem t193298_ok : checkTreeNode 12 85 14 [1,3,0,12,7,9,6,5,13,8,2] [] [] t193298 = true := by
  decide +kernel
def t193297 : CertTree := (.conflictDup 1 3 4 6)
theorem t193297_ok : checkTreeNode 12 85 14 [1,3,13,12,7,9,6,5,0,8,2] [] [] t193297 = true := by
  decide +kernel
def t193296 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193296_ok : checkTreeNode 12 85 14 [1,3,0,12,7,9,6,5,0,8,2] [13] [] t193296 = true := by
  decide +kernel
def t193295 : CertTree := (.conflictDup 4 6 8 10)
theorem t193295_ok : checkTreeNode 12 85 14 [1,3,0,9,7,13,6,5,12,8,2] [] [] t193295 = true := by
  decide +kernel
def t193294 : CertTree := (.conflictDup 2 4 8 11)
theorem t193294_ok : checkTreeNode 12 85 14 [1,3,13,9,7,0,6,5,12,8,2] [] [] t193294 = true := by
  decide +kernel
def t193293 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193293_ok : checkTreeNode 12 85 14 [1,3,0,9,7,0,6,5,12,8,2] [13] [] t193293 = true := by
  decide +kernel
def t193292 : CertTree := (.conflictDup 5 8 8 11)
theorem t193292_ok : checkTreeNode 12 85 14 [1,3,0,9,7,12,6,5,13,8,2] [] [] t193292 = true := by
  decide +kernel
def t193291 : CertTree := (.conflictDup 1 4 4 7)
theorem t193291_ok : checkTreeNode 12 85 14 [1,3,13,9,7,12,6,5,0,8,2] [] [] t193291 = true := by
  decide +kernel
def t193290 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193290_ok : checkTreeNode 12 85 14 [1,3,0,9,7,12,6,5,0,8,2] [13] [] t193290 = true := by
  decide +kernel
def t193289 : CertTree := (.conflictDup 3 7 7 11)
theorem t193289_ok : checkTreeNode 12 85 14 [1,3,0,9,7,8,6,5,13,10,2] [] [] t193289 = true := by
  decide +kernel
def t193288 : CertTree := (.conflictDup 0 4 4 8)
theorem t193288_ok : checkTreeNode 12 85 14 [1,3,13,9,7,8,6,5,0,10,2] [] [] t193288 = true := by
  decide +kernel
def t193287 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193287_ok : checkTreeNode 12 85 14 [1,3,0,9,7,8,6,5,0,10,2] [13] [] t193287 = true := by
  decide +kernel
def t193286 : CertTree := (.conflictDup 4 6 8 10)
theorem t193286_ok : checkTreeNode 12 85 14 [1,3,0,7,12,9,6,5,13,8,2] [] [] t193286 = true := by
  decide +kernel
def t193285 : CertTree := (.conflictDup 2 4 5 8)
theorem t193285_ok : checkTreeNode 12 85 14 [1,3,13,7,12,9,6,5,0,8,2] [] [] t193285 = true := by
  decide +kernel
def t193284 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193284_ok : checkTreeNode 12 85 14 [1,3,0,7,12,9,6,5,0,8,2] [13] [] t193284 = true := by
  decide +kernel
def t193283 : CertTree := (.conflictDup 4 6 8 11)
theorem t193283_ok : checkTreeNode 12 85 14 [1,3,0,7,9,13,6,5,12,8,2] [] [] t193283 = true := by
  decide +kernel
def t193282 : CertTree := (.conflictDup 2 4 8 10)
theorem t193282_ok : checkTreeNode 12 85 14 [1,3,13,7,9,0,6,5,12,8,2] [] [] t193282 = true := by
  decide +kernel
def t193281 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193281_ok : checkTreeNode 12 85 14 [1,3,0,7,9,0,6,5,12,8,2] [13] [] t193281 = true := by
  decide +kernel
def t193280 : CertTree := (.conflictDup 5 8 8 11)
theorem t193280_ok : checkTreeNode 12 85 14 [1,3,0,7,9,12,6,5,13,8,2] [] [] t193280 = true := by
  decide +kernel
def t193279 : CertTree := (.conflictDup 1 4 5 8)
theorem t193279_ok : checkTreeNode 12 85 14 [1,3,13,7,9,12,6,5,0,8,2] [] [] t193279 = true := by
  decide +kernel
def t193278 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193278_ok : checkTreeNode 12 85 14 [1,3,0,7,9,12,6,5,0,8,2] [13] [] t193278 = true := by
  decide +kernel
def t193277 : CertTree := (.conflictDup 4 7 8 10)
theorem t193277_ok : checkTreeNode 12 85 14 [1,3,0,7,9,8,6,5,13,10,2] [] [] t193277 = true := by
  decide +kernel
def t193276 : CertTree := (.conflictDup 1 4 4 7)
theorem t193276_ok : checkTreeNode 12 85 14 [1,3,13,7,9,8,6,5,0,10,2] [] [] t193276 = true := by
  decide +kernel
def t193275 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193275_ok : checkTreeNode 12 85 14 [1,3,0,7,9,8,6,5,0,10,2] [13] [] t193275 = true := by
  decide +kernel
def t170326 : CertTree := (.conflictDup 5 8 8 10)
theorem t170326_ok : checkTreeNode 12 85 13 [1,3,0,0,10,8,6,5,12,7,2] [] [] t170326 = true := by
  decide +kernel
def t170325 : CertTree := (.branch false t193334 [(2,t193335),(8,t193336)])
theorem t170325_ok : checkTreeNode 12 85 13 [1,3,0,12,10,8,6,5,0,7,2] [] [] t170325 = true := by
  dsimp only [t170325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193334_ok,t193335_ok,t193336_ok]
  decide +kernel
def t170324 : CertTree := (.branch false t193331 [(3,t193332),(8,t193333)])
theorem t170324_ok : checkTreeNode 12 85 13 [1,3,12,0,10,8,6,5,0,7,2] [] [] t170324 = true := by
  dsimp only [t170324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193331_ok,t193332_ok,t193333_ok]
  decide +kernel
def t170323 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t170323_ok : checkTreeNode 12 85 13 [1,3,0,0,10,8,6,5,0,7,2] [12] [] t170323 = true := by
  decide +kernel
def t170322 : CertTree := (.conflictDup 5 8 8 10)
theorem t170322_ok : checkTreeNode 12 85 13 [1,3,0,10,0,8,6,5,12,7,2] [] [] t170322 = true := by
  decide +kernel
def t170321 : CertTree := (.branch false t193328 [(2,t193329),(8,t193330)])
theorem t170321_ok : checkTreeNode 12 85 13 [1,3,0,10,12,8,6,5,0,7,2] [] [] t170321 = true := by
  dsimp only [t170321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193328_ok,t193329_ok,t193330_ok]
  decide +kernel
def t170320 : CertTree := (.branch false t193325 [(4,t193326),(8,t193327)])
theorem t170320_ok : checkTreeNode 12 85 13 [1,3,12,10,0,8,6,5,0,7,2] [] [] t170320 = true := by
  dsimp only [t170320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193325_ok,t193326_ok,t193327_ok]
  decide +kernel
def t170319 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t170319_ok : checkTreeNode 12 85 13 [1,3,0,10,0,8,6,5,0,7,2] [12] [] t170319 = true := by
  decide +kernel
def t170318 : CertTree := (.dual 5 [(1,p 0xd24418818c2)] [])
theorem t170318_ok : checkTreeNode 12 85 13 [1,3,0,0,8,12,6,5,10,7,2] [] [] t170318 = true := by
  decide +kernel
def t170317 : CertTree := (.branch false t193322 [(2,t193323),(5,t193324)])
theorem t170317_ok : checkTreeNode 12 85 13 [1,3,0,12,8,0,6,5,10,7,2] [] [] t170317 = true := by
  dsimp only [t170317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193322_ok,t193323_ok,t193324_ok]
  decide +kernel
def t170316 : CertTree := (.conflictDup 1 3 7 9)
theorem t170316_ok : checkTreeNode 12 85 13 [1,3,12,0,8,0,6,5,10,7,2] [] [] t170316 = true := by
  decide +kernel
def t170315 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t170315_ok : checkTreeNode 12 85 13 [1,3,0,0,8,0,6,5,10,7,2] [12] [] t170315 = true := by
  decide +kernel
def t170314 : CertTree := (.conflictDup 5 8 8 11)
theorem t170314_ok : checkTreeNode 12 85 13 [1,3,0,0,8,10,6,5,12,7,2] [] [] t170314 = true := by
  decide +kernel
def t170313 : CertTree := (.branch false t193319 [(2,t193320),(8,t193321)])
theorem t170313_ok : checkTreeNode 12 85 13 [1,3,0,12,8,10,6,5,0,7,2] [] [] t170313 = true := by
  dsimp only [t170313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193319_ok,t193320_ok,t193321_ok]
  decide +kernel
def t170312 : CertTree := (.conflictDup 0 3 5 7)
theorem t170312_ok : checkTreeNode 12 85 13 [1,3,12,0,8,10,6,5,0,7,2] [] [] t170312 = true := by
  decide +kernel
def t170311 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t170311_ok : checkTreeNode 12 85 13 [1,3,0,0,8,10,6,5,0,7,2] [12] [] t170311 = true := by
  decide +kernel
def t170310 : CertTree := (.branch false t193316 [(2,t193317),(5,t193318)])
theorem t170310_ok : checkTreeNode 12 85 13 [1,3,0,10,8,0,6,5,12,7,2] [] [] t170310 = true := by
  dsimp only [t170310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193316_ok,t193317_ok,t193318_ok]
  decide +kernel
def t170309 : CertTree := (.conflictDup 3 5 5 7)
theorem t170309_ok : checkTreeNode 12 85 13 [1,3,0,10,8,12,6,5,0,7,2] [] [] t170309 = true := by
  decide +kernel
def t170308 : CertTree := (.branch false t193313 [(5,t193314),(8,t193315)])
theorem t170308_ok : checkTreeNode 12 85 13 [1,3,12,10,8,0,6,5,0,7,2] [] [] t170308 = true := by
  dsimp only [t170308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193313_ok,t193314_ok,t193315_ok]
  decide +kernel
def t170307 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t170307_ok : checkTreeNode 12 85 13 [1,3,0,10,8,0,6,5,0,7,2] [12] [] t170307 = true := by
  decide +kernel
def t170306 : CertTree := (.conflictDup 5 8 8 11)
theorem t170306_ok : checkTreeNode 12 85 13 [1,3,0,8,0,10,6,5,12,7,2] [] [] t170306 = true := by
  decide +kernel
def t170305 : CertTree := (.branch false t193310 [(2,t193311),(8,t193312)])
theorem t170305_ok : checkTreeNode 12 85 13 [1,3,0,8,12,10,6,5,0,7,2] [] [] t170305 = true := by
  dsimp only [t170305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193310_ok,t193311_ok,t193312_ok]
  decide +kernel
def t170304 : CertTree := (.conflictDup 0 3 5 7)
theorem t170304_ok : checkTreeNode 12 85 13 [1,3,12,8,0,10,6,5,0,7,2] [] [] t170304 = true := by
  decide +kernel
def t170303 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t170303_ok : checkTreeNode 12 85 13 [1,3,0,8,0,10,6,5,0,7,2] [12] [] t170303 = true := by
  decide +kernel
def t170302 : CertTree := (.branch false t193307 [(2,t193308),(5,t193309)])
theorem t170302_ok : checkTreeNode 12 85 13 [1,3,0,8,10,0,6,5,12,7,2] [] [] t170302 = true := by
  dsimp only [t170302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193307_ok,t193308_ok,t193309_ok]
  decide +kernel
def t170301 : CertTree := (.conflictDup 3 5 5 7)
theorem t170301_ok : checkTreeNode 12 85 13 [1,3,0,8,10,12,6,5,0,7,2] [] [] t170301 = true := by
  decide +kernel
def t170300 : CertTree := (.branch false t193304 [(5,t193305),(8,t193306)])
theorem t170300_ok : checkTreeNode 12 85 13 [1,3,12,8,10,0,6,5,0,7,2] [] [] t170300 = true := by
  dsimp only [t170300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193304_ok,t193305_ok,t193306_ok]
  decide +kernel
def t170299 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t170299_ok : checkTreeNode 12 85 13 [1,3,0,8,10,0,6,5,0,7,2] [12] [] t170299 = true := by
  decide +kernel
def t170298 : CertTree := (.conflictDup 4 7 8 11)
theorem t170298_ok : checkTreeNode 12 85 13 [1,3,0,0,9,7,6,5,12,8,2] [] [] t170298 = true := by
  decide +kernel
def t170297 : CertTree := (.advance 5 7 t193303)
theorem t170297_ok : checkTreeNode 12 85 13 [1,3,0,12,9,7,6,5,0,8,2] [] [] t170297 = true := by
  dsimp only [t170297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193303_ok]
  decide +kernel
def t170296 : CertTree := (.conflictDup 0 3 4 6)
theorem t170296_ok : checkTreeNode 12 85 13 [1,3,12,0,9,7,6,5,0,8,2] [] [] t170296 = true := by
  decide +kernel
def t170295 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t170295_ok : checkTreeNode 12 85 13 [1,3,0,0,9,7,6,5,0,8,2] [12] [] t170295 = true := by
  decide +kernel
def t170294 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t170294_ok : checkTreeNode 12 85 13 [1,3,0,9,0,7,6,5,12,8,2] [] [] t170294 = true := by
  decide +kernel
def t170293 : CertTree := (.advance 5 7 t193302)
theorem t170293_ok : checkTreeNode 12 85 13 [1,3,0,9,12,7,6,5,0,8,2] [] [] t170293 = true := by
  dsimp only [t170293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193302_ok]
  decide +kernel
def t170292 : CertTree := (.advance 5 7 t193301)
theorem t170292_ok : checkTreeNode 12 85 13 [1,3,12,9,0,7,6,5,0,8,2] [] [] t170292 = true := by
  dsimp only [t170292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193301_ok]
  decide +kernel
def t170291 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t170291_ok : checkTreeNode 12 85 13 [1,3,0,9,0,7,6,5,0,8,2] [12] [] t170291 = true := by
  decide +kernel
def t170290 : CertTree := (.advance 5 7 t193300)
theorem t170290_ok : checkTreeNode 12 85 13 [1,3,0,9,8,7,6,5,0,10,2] [] [] t170290 = true := by
  dsimp only [t170290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193300_ok]
  decide +kernel
def t170289 : CertTree := (.advance 5 7 t193299)
theorem t170289_ok : checkTreeNode 12 85 13 [1,3,0,8,9,7,6,5,0,10,2] [] [] t170289 = true := by
  dsimp only [t170289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193299_ok]
  decide +kernel
def t170288 : CertTree := (.conflictDup 4 6 8 11)
theorem t170288_ok : checkTreeNode 12 85 13 [1,3,0,0,7,12,6,5,9,8,2] [] [] t170288 = true := by
  decide +kernel
def t170287 : CertTree := (.conflictDup 3 5 8 11)
theorem t170287_ok : checkTreeNode 12 85 13 [1,3,0,12,7,0,6,5,9,8,2] [] [] t170287 = true := by
  decide +kernel
def t170286 : CertTree := (.dual 3 [(1,p 0xf18c5162106)] [])
theorem t170286_ok : checkTreeNode 12 85 13 [1,3,12,0,7,0,6,5,9,8,2] [] [] t170286 = true := by
  decide +kernel
def t170285 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t170285_ok : checkTreeNode 12 85 13 [1,3,0,0,7,0,6,5,9,8,2] [12] [] t170285 = true := by
  decide +kernel
def t170284 : CertTree := (.conflictDup 4 7 8 11)
theorem t170284_ok : checkTreeNode 12 85 13 [1,3,0,0,7,9,6,5,12,8,2] [] [] t170284 = true := by
  decide +kernel
def t170283 : CertTree := (.branch false t193296 [(2,t193297),(8,t193298)])
theorem t170283_ok : checkTreeNode 12 85 13 [1,3,0,12,7,9,6,5,0,8,2] [] [] t170283 = true := by
  dsimp only [t170283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193296_ok,t193297_ok,t193298_ok]
  decide +kernel
def t170282 : CertTree := (.conflictDup 1 3 5 7)
theorem t170282_ok : checkTreeNode 12 85 13 [1,3,12,0,7,9,6,5,0,8,2] [] [] t170282 = true := by
  decide +kernel
def t170281 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t170281_ok : checkTreeNode 12 85 13 [1,3,0,0,7,9,6,5,0,8,2] [12] [] t170281 = true := by
  decide +kernel
def t170280 : CertTree := (.branch false t193293 [(2,t193294),(5,t193295)])
theorem t170280_ok : checkTreeNode 12 85 13 [1,3,0,9,7,0,6,5,12,8,2] [] [] t170280 = true := by
  dsimp only [t170280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193293_ok,t193294_ok,t193295_ok]
  decide +kernel
def t170279 : CertTree := (.branch false t193290 [(2,t193291),(8,t193292)])
theorem t170279_ok : checkTreeNode 12 85 13 [1,3,0,9,7,12,6,5,0,8,2] [] [] t170279 = true := by
  dsimp only [t170279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193290_ok,t193291_ok,t193292_ok]
  decide +kernel
def t170278 : CertTree := (.conflictDup 0 3 3 5)
theorem t170278_ok : checkTreeNode 12 85 13 [1,3,12,9,7,0,6,5,0,8,2] [] [] t170278 = true := by
  decide +kernel
def t170277 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t170277_ok : checkTreeNode 12 85 13 [1,3,0,9,7,0,6,5,0,8,2] [12] [] t170277 = true := by
  decide +kernel
def t170276 : CertTree := (.branch false t193287 [(2,t193288),(8,t193289)])
theorem t170276_ok : checkTreeNode 12 85 13 [1,3,0,9,7,8,6,5,0,10,2] [] [] t170276 = true := by
  dsimp only [t170276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193287_ok,t193288_ok,t193289_ok]
  decide +kernel
def t170275 : CertTree := (.conflictDup 5 8 8 10)
theorem t170275_ok : checkTreeNode 12 85 13 [1,3,0,7,0,9,6,5,12,8,2] [] [] t170275 = true := by
  decide +kernel
def t170274 : CertTree := (.branch false t193284 [(2,t193285),(8,t193286)])
theorem t170274_ok : checkTreeNode 12 85 13 [1,3,0,7,12,9,6,5,0,8,2] [] [] t170274 = true := by
  dsimp only [t170274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193284_ok,t193285_ok,t193286_ok]
  decide +kernel
def t170273 : CertTree := (.conflictDup 1 3 5 7)
theorem t170273_ok : checkTreeNode 12 85 13 [1,3,12,7,0,9,6,5,0,8,2] [] [] t170273 = true := by
  decide +kernel
def t170272 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t170272_ok : checkTreeNode 12 85 13 [1,3,0,7,0,9,6,5,0,8,2] [12] [] t170272 = true := by
  decide +kernel
def t170271 : CertTree := (.branch false t193281 [(2,t193282),(5,t193283)])
theorem t170271_ok : checkTreeNode 12 85 13 [1,3,0,7,9,0,6,5,12,8,2] [] [] t170271 = true := by
  dsimp only [t170271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193281_ok,t193282_ok,t193283_ok]
  decide +kernel
def t170270 : CertTree := (.branch false t193278 [(2,t193279),(8,t193280)])
theorem t170270_ok : checkTreeNode 12 85 13 [1,3,0,7,9,12,6,5,0,8,2] [] [] t170270 = true := by
  dsimp only [t170270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193278_ok,t193279_ok,t193280_ok]
  decide +kernel
def t170269 : CertTree := (.conflictDup 0 3 3 5)
theorem t170269_ok : checkTreeNode 12 85 13 [1,3,12,7,9,0,6,5,0,8,2] [] [] t170269 = true := by
  decide +kernel
def t170268 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t170268_ok : checkTreeNode 12 85 13 [1,3,0,7,9,0,6,5,0,8,2] [12] [] t170268 = true := by
  decide +kernel
def t170267 : CertTree := (.branch false t193275 [(2,t193276),(8,t193277)])
theorem t170267_ok : checkTreeNode 12 85 13 [1,3,0,7,9,8,6,5,0,10,2] [] [] t170267 = true := by
  dsimp only [t170267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193275_ok,t193276_ok,t193277_ok]
  decide +kernel
def t135208 : CertTree := (.branch false t170323 [(2,t170324),(3,t170325),(8,t170326)])
theorem t135208_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,6,5,0,7,2] [] [] t135208 = true := by
  dsimp only [t135208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170323_ok,t170324_ok,t170325_ok,t170326_ok]
  decide +kernel
def t135207 : CertTree := (.branch false t170319 [(2,t170320),(4,t170321),(8,t170322)])
theorem t135207_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,6,5,0,7,2] [] [] t135207 = true := by
  dsimp only [t135207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170319_ok,t170320_ok,t170321_ok,t170322_ok]
  decide +kernel
def t135206 : CertTree := (.branch false t170315 [(2,t170316),(3,t170317),(5,t170318)])
theorem t135206_ok : checkTreeNode 12 85 12 [1,3,0,0,8,0,6,5,10,7,2] [] [] t135206 = true := by
  dsimp only [t135206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170315_ok,t170316_ok,t170317_ok,t170318_ok]
  decide +kernel
def t135205 : CertTree := (.branch false t170311 [(2,t170312),(3,t170313),(8,t170314)])
theorem t135205_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,6,5,0,7,2] [] [] t135205 = true := by
  dsimp only [t135205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170311_ok,t170312_ok,t170313_ok,t170314_ok]
  decide +kernel
def t135204 : CertTree := (.branch false t170307 [(2,t170308),(5,t170309),(8,t170310)])
theorem t135204_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,5,0,7,2] [] [] t135204 = true := by
  dsimp only [t135204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170307_ok,t170308_ok,t170309_ok,t170310_ok]
  decide +kernel
def t135203 : CertTree := (.branch false t170303 [(2,t170304),(4,t170305),(8,t170306)])
theorem t135203_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,6,5,0,7,2] [] [] t135203 = true := by
  dsimp only [t135203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170303_ok,t170304_ok,t170305_ok,t170306_ok]
  decide +kernel
def t135202 : CertTree := (.branch false t170299 [(2,t170300),(5,t170301),(8,t170302)])
theorem t135202_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,5,0,7,2] [] [] t135202 = true := by
  dsimp only [t135202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170299_ok,t170300_ok,t170301_ok,t170302_ok]
  decide +kernel
def t135201 : CertTree := (.branch false t170295 [(2,t170296),(3,t170297),(8,t170298)])
theorem t135201_ok : checkTreeNode 12 85 12 [1,3,0,0,9,7,6,5,0,8,2] [] [] t135201 = true := by
  dsimp only [t135201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170295_ok,t170296_ok,t170297_ok,t170298_ok]
  decide +kernel
def t135200 : CertTree := (.branch false t170291 [(2,t170292),(4,t170293),(8,t170294)])
theorem t135200_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,6,5,0,8,2] [] [] t135200 = true := by
  dsimp only [t135200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170291_ok,t170292_ok,t170293_ok,t170294_ok]
  decide +kernel
def t135199 : CertTree := (.advance 9 11 t170290)
theorem t135199_ok : checkTreeNode 12 85 12 [1,3,0,9,8,7,6,5,0,10,2] [] [] t135199 = true := by
  dsimp only [t135199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170290_ok]
  decide +kernel
def t135198 : CertTree := (.advance 9 11 t170289)
theorem t135198_ok : checkTreeNode 12 85 12 [1,3,0,8,9,7,6,5,0,10,2] [] [] t135198 = true := by
  dsimp only [t135198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170289_ok]
  decide +kernel
def t135197 : CertTree := (.branch false t170285 [(2,t170286),(3,t170287),(5,t170288)])
theorem t135197_ok : checkTreeNode 12 85 12 [1,3,0,0,7,0,6,5,9,8,2] [] [] t135197 = true := by
  dsimp only [t135197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170285_ok,t170286_ok,t170287_ok,t170288_ok]
  decide +kernel
def t135196 : CertTree := (.branch false t170281 [(2,t170282),(3,t170283),(8,t170284)])
theorem t135196_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,6,5,0,8,2] [] [] t135196 = true := by
  dsimp only [t135196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170281_ok,t170282_ok,t170283_ok,t170284_ok]
  decide +kernel
def t135195 : CertTree := (.branch false t170277 [(2,t170278),(5,t170279),(8,t170280)])
theorem t135195_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,6,5,0,8,2] [] [] t135195 = true := by
  dsimp only [t135195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170277_ok,t170278_ok,t170279_ok,t170280_ok]
  decide +kernel
def t135194 : CertTree := (.advance 9 11 t170276)
theorem t135194_ok : checkTreeNode 12 85 12 [1,3,0,9,7,8,6,5,0,10,2] [] [] t135194 = true := by
  dsimp only [t135194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170276_ok]
  decide +kernel
def t135193 : CertTree := (.branch false t170272 [(2,t170273),(4,t170274),(8,t170275)])
theorem t135193_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,6,5,0,8,2] [] [] t135193 = true := by
  dsimp only [t135193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170272_ok,t170273_ok,t170274_ok,t170275_ok]
  decide +kernel
def t135192 : CertTree := (.branch false t170268 [(2,t170269),(5,t170270),(8,t170271)])
theorem t135192_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,6,5,0,8,2] [] [] t135192 = true := by
  dsimp only [t135192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170268_ok,t170269_ok,t170270_ok,t170271_ok]
  decide +kernel
def t135191 : CertTree := (.advance 9 11 t170267)
theorem t135191_ok : checkTreeNode 12 85 12 [1,3,0,7,9,8,6,5,0,10,2] [] [] t135191 = true := by
  dsimp only [t135191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170267_ok]
  decide +kernel
def t96962 : CertTree := (.conflictDup 5 8 8 11)
theorem t96962_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,6,5,10,7,2] [] [] t96962 = true := by
  decide +kernel
def t96961 : CertTree := (.advance 6 8 t135208)
theorem t96961_ok : checkTreeNode 12 85 11 [1,3,0,0,10,8,6,5,0,7,2] [] [] t96961 = true := by
  dsimp only [t96961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135208_ok]
  decide +kernel
def t96960 : CertTree := (.advance 6 8 t135207)
theorem t96960_ok : checkTreeNode 12 85 11 [1,3,0,10,0,8,6,5,0,7,2] [] [] t96960 = true := by
  dsimp only [t96960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135207_ok]
  decide +kernel
def t96959 : CertTree := (.conflictDup 0 3 5 7)
theorem t96959_ok : checkTreeNode 12 85 11 [1,3,10,0,0,8,6,5,0,7,2] [] [] t96959 = true := by
  decide +kernel
def t96958 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t96958_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,6,5,0,7,2] [10] [] t96958 = true := by
  decide +kernel
def t96957 : CertTree := (.advance 6 8 t135206)
theorem t96957_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,5,10,7,2] [] [] t96957 = true := by
  dsimp only [t96957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135206_ok]
  decide +kernel
def t96956 : CertTree := (.advance 6 8 t135205)
theorem t96956_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,6,5,0,7,2] [] [] t96956 = true := by
  dsimp only [t96956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135205_ok]
  decide +kernel
def t96955 : CertTree := (.advance 6 8 t135204)
theorem t96955_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,6,5,0,7,2] [] [] t96955 = true := by
  dsimp only [t96955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135204_ok]
  decide +kernel
def t96954 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t96954_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,6,5,0,7,2] [] [] t96954 = true := by
  decide +kernel
def t96953 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96953_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,5,0,7,2] [10] [] t96953 = true := by
  decide +kernel
def t96952 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t96952_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,5,10,7,2] [] [] t96952 = true := by
  decide +kernel
def t96951 : CertTree := (.advance 6 8 t135203)
theorem t96951_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,6,5,0,7,2] [] [] t96951 = true := by
  dsimp only [t96951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135203_ok]
  decide +kernel
def t96950 : CertTree := (.advance 6 8 t135202)
theorem t96950_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,6,5,0,7,2] [] [] t96950 = true := by
  dsimp only [t96950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135202_ok]
  decide +kernel
def t96949 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t96949_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,6,5,0,7,2] [] [] t96949 = true := by
  decide +kernel
def t96948 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96948_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,5,0,7,2] [10] [] t96948 = true := by
  decide +kernel
def t96947 : CertTree := (.advance 6 8 t135201)
theorem t96947_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,6,5,0,8,2] [] [] t96947 = true := by
  dsimp only [t96947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135201_ok]
  decide +kernel
def t96946 : CertTree := (.advance 6 8 t135200)
theorem t96946_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,6,5,0,8,2] [] [] t96946 = true := by
  dsimp only [t96946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135200_ok]
  decide +kernel
def t96945 : CertTree := (.advance 6 8 t135199)
theorem t96945_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,6,5,0,10,2] [] [] t96945 = true := by
  dsimp only [t96945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135199_ok]
  decide +kernel
def t96944 : CertTree := (.conflictDup 4 6 7 9)
theorem t96944_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,6,5,10,0,2] [] [] t96944 = true := by
  decide +kernel
def t96943 : CertTree := (.conflictDup 1 3 5 7)
theorem t96943_ok : checkTreeNode 12 85 11 [1,3,10,9,8,7,6,5,0,0,2] [] [] t96943 = true := by
  decide +kernel
def t96942 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96942_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,6,5,0,0,2] [10] [] t96942 = true := by
  decide +kernel
def t96941 : CertTree := (.advance 6 8 t135198)
theorem t96941_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,6,5,0,10,2] [] [] t96941 = true := by
  dsimp only [t96941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135198_ok]
  decide +kernel
def t96940 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t96940_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,6,5,10,0,2] [] [] t96940 = true := by
  decide +kernel
def t96939 : CertTree := (.conflictDup 2 4 5 8)
theorem t96939_ok : checkTreeNode 12 85 11 [1,3,10,8,9,7,6,5,0,0,2] [] [] t96939 = true := by
  decide +kernel
def t96938 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96938_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,6,5,0,0,2] [10] [] t96938 = true := by
  decide +kernel
def t96937 : CertTree := (.advance 6 8 t135197)
theorem t96937_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,6,5,9,8,2] [] [] t96937 = true := by
  dsimp only [t96937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135197_ok]
  decide +kernel
def t96936 : CertTree := (.advance 6 8 t135196)
theorem t96936_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,6,5,0,8,2] [] [] t96936 = true := by
  dsimp only [t96936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135196_ok]
  decide +kernel
def t96935 : CertTree := (.advance 6 8 t135195)
theorem t96935_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,6,5,0,8,2] [] [] t96935 = true := by
  dsimp only [t96935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135195_ok]
  decide +kernel
def t96934 : CertTree := (.advance 6 8 t135194)
theorem t96934_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,6,5,0,10,2] [] [] t96934 = true := by
  dsimp only [t96934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135194_ok]
  decide +kernel
def t96933 : CertTree := (.conflictDup 4 6 7 9)
theorem t96933_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,6,5,10,0,2] [] [] t96933 = true := by
  decide +kernel
def t96932 : CertTree := (.conflictDup 2 4 5 8)
theorem t96932_ok : checkTreeNode 12 85 11 [1,3,10,9,7,8,6,5,0,0,2] [] [] t96932 = true := by
  decide +kernel
def t96931 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96931_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,6,5,0,0,2] [10] [] t96931 = true := by
  decide +kernel
def t96930 : CertTree := (.advance 6 8 t135193)
theorem t96930_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,6,5,0,8,2] [] [] t96930 = true := by
  dsimp only [t96930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135193_ok]
  decide +kernel
def t96929 : CertTree := (.advance 6 8 t135192)
theorem t96929_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,6,5,0,8,2] [] [] t96929 = true := by
  dsimp only [t96929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135192_ok]
  decide +kernel
def t96928 : CertTree := (.advance 6 8 t135191)
theorem t96928_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,6,5,0,10,2] [] [] t96928 = true := by
  dsimp only [t96928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135191_ok]
  decide +kernel
def t96927 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t96927_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,6,5,10,0,2] [] [] t96927 = true := by
  decide +kernel
def t96926 : CertTree := (.conflictDup 0 3 5 7)
theorem t96926_ok : checkTreeNode 12 85 11 [1,3,10,7,9,8,6,5,0,0,2] [] [] t96926 = true := by
  decide +kernel
def t96925 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96925_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,6,5,0,0,2] [10] [] t96925 = true := by
  decide +kernel
def t59445 : CertTree := (.branch false t96958 [(2,t96959),(3,t96960),(4,t96961),(8,t96962)])
theorem t59445_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,6,5,0,7,2] [] [] t59445 = true := by
  dsimp only [t59445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96958_ok,t96959_ok,t96960_ok,t96961_ok,t96962_ok]
  decide +kernel
def t59444 : CertTree := (.branch false t96953 [(2,t96954),(3,t96955),(5,t96956),(8,t96957)])
theorem t59444_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,6,5,0,7,2] [] [] t59444 = true := by
  dsimp only [t59444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96953_ok,t96954_ok,t96955_ok,t96956_ok,t96957_ok]
  decide +kernel
def t59443 : CertTree := (.branch false t96948 [(2,t96949),(4,t96950),(5,t96951),(8,t96952)])
theorem t59443_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,6,5,0,7,2] [] [] t59443 = true := by
  dsimp only [t59443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96948_ok,t96949_ok,t96950_ok,t96951_ok,t96952_ok]
  decide +kernel
def t59442 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t59442_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,6,5,9,8,2] [] [] t59442 = true := by
  decide +kernel
def t59441 : CertTree := (.advance 9 11 t96947)
theorem t59441_ok : checkTreeNode 12 85 10 [1,3,0,0,9,7,6,5,0,8,2] [] [] t59441 = true := by
  dsimp only [t59441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96947_ok]
  decide +kernel
def t59440 : CertTree := (.advance 9 11 t96946)
theorem t59440_ok : checkTreeNode 12 85 10 [1,3,0,9,0,7,6,5,0,8,2] [] [] t59440 = true := by
  dsimp only [t59440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96946_ok]
  decide +kernel
def t59439 : CertTree := (.conflictDup 0 3 5 7)
theorem t59439_ok : checkTreeNode 12 85 10 [1,3,9,0,0,7,6,5,0,8,2] [] [] t59439 = true := by
  decide +kernel
def t59438 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t59438_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,6,5,0,8,2] [9] [] t59438 = true := by
  decide +kernel
def t59437 : CertTree := (.conflictDup 6 8 9 11)
theorem t59437_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,6,5,0,9,2] [] [] t59437 = true := by
  decide +kernel
def t59436 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t59436_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,6,5,9,0,2] [] [] t59436 = true := by
  decide +kernel
def t59435 : CertTree := (.branch false t96942 [(2,t96943),(8,t96944),(9,t96945)])
theorem t59435_ok : checkTreeNode 12 85 10 [1,3,0,9,8,7,6,5,0,0,2] [] [] t59435 = true := by
  dsimp only [t59435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96942_ok,t96943_ok,t96944_ok,t96945_ok]
  decide +kernel
def t59434 : CertTree := (.conflictDup 0 3 5 7)
theorem t59434_ok : checkTreeNode 12 85 10 [1,3,9,0,8,7,6,5,0,0,2] [] [] t59434 = true := by
  decide +kernel
def t59433 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t59433_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,6,5,0,0,2] [9] [] t59433 = true := by
  decide +kernel
def t59432 : CertTree := (.conflictDup 6 8 9 11)
theorem t59432_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,6,5,0,9,2] [] [] t59432 = true := by
  decide +kernel
def t59431 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59431_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,6,5,9,0,2] [] [] t59431 = true := by
  decide +kernel
def t59430 : CertTree := (.branch false t96938 [(2,t96939),(8,t96940),(9,t96941)])
theorem t59430_ok : checkTreeNode 12 85 10 [1,3,0,8,9,7,6,5,0,0,2] [] [] t59430 = true := by
  dsimp only [t59430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96938_ok,t96939_ok,t96940_ok,t96941_ok]
  decide +kernel
def t59429 : CertTree := (.conflictDup 0 3 5 7)
theorem t59429_ok : checkTreeNode 12 85 10 [1,3,9,8,0,7,6,5,0,0,2] [] [] t59429 = true := by
  decide +kernel
def t59428 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t59428_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,6,5,0,0,2] [9] [] t59428 = true := by
  decide +kernel
def t59427 : CertTree := (.advance 9 11 t96937)
theorem t59427_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,6,5,9,8,2] [] [] t59427 = true := by
  dsimp only [t59427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96937_ok]
  decide +kernel
def t59426 : CertTree := (.advance 9 11 t96936)
theorem t59426_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,6,5,0,8,2] [] [] t59426 = true := by
  dsimp only [t59426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96936_ok]
  decide +kernel
def t59425 : CertTree := (.advance 9 11 t96935)
theorem t59425_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,6,5,0,8,2] [] [] t59425 = true := by
  dsimp only [t59425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96935_ok]
  decide +kernel
def t59424 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t59424_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,6,5,0,8,2] [] [] t59424 = true := by
  decide +kernel
def t59423 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59423_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,6,5,0,8,2] [9] [] t59423 = true := by
  decide +kernel
def t59422 : CertTree := (.conflictDup 6 8 9 11)
theorem t59422_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,6,5,0,9,2] [] [] t59422 = true := by
  decide +kernel
def t59421 : CertTree := (.conflictDup 5 7 7 9)
theorem t59421_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,6,5,9,0,2] [] [] t59421 = true := by
  decide +kernel
def t59420 : CertTree := (.branch false t96931 [(2,t96932),(8,t96933),(9,t96934)])
theorem t59420_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,6,5,0,0,2] [] [] t59420 = true := by
  dsimp only [t59420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96931_ok,t96932_ok,t96933_ok,t96934_ok]
  decide +kernel
def t59419 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t59419_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,6,5,0,0,2] [] [] t59419 = true := by
  decide +kernel
def t59418 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t59418_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,6,5,0,0,2] [9] [] t59418 = true := by
  decide +kernel
def t59417 : CertTree := (.conflictDup 6 8 9 11)
theorem t59417_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,6,5,0,9,2] [] [] t59417 = true := by
  decide +kernel
def t59416 : CertTree := (.dual 25 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0xb96a48b5205a8e4c831431882c518828c2),(1,p 0xb96a48b5205a8e4c831431882c418820c2)] [])
theorem t59416_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,6,5,9,0,2] [] [] t59416 = true := by
  decide +kernel
def t59415 : CertTree := (.conflictDup 3 5 5 7)
theorem t59415_ok : checkTreeNode 12 85 10 [1,3,0,8,7,9,6,5,0,0,2] [] [] t59415 = true := by
  decide +kernel
def t59414 : CertTree := (.dual 10001 [(417,p 0x2eb96940b49c99062873103186),(833,p 0x175cb4a04a4e4473143188),(833,p 0xb528318c)] [])
theorem t59414_ok : checkTreeNode 12 85 10 [1,3,9,8,7,0,6,5,0,0,2] [] [] t59414 = true := by
  decide +kernel
def t59413 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t59413_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,6,5,0,0,2] [9] [] t59413 = true := by
  decide +kernel
def t59412 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t59412_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,6,5,9,8,2] [] [] t59412 = true := by
  decide +kernel
def t59411 : CertTree := (.advance 9 11 t96930)
theorem t59411_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,6,5,0,8,2] [] [] t59411 = true := by
  dsimp only [t59411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96930_ok]
  decide +kernel
def t59410 : CertTree := (.advance 9 11 t96929)
theorem t59410_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,6,5,0,8,2] [] [] t59410 = true := by
  dsimp only [t59410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96929_ok]
  decide +kernel
def t59409 : CertTree := (.dual 5 [(1,p 0xb92940949c7962948),(3,p 0x1a294a)] [])
theorem t59409_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,6,5,0,8,2] [] [] t59409 = true := by
  decide +kernel
def t59408 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59408_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,6,5,0,8,2] [9] [] t59408 = true := by
  decide +kernel
def t59407 : CertTree := (.conflictDup 6 8 9 11)
theorem t59407_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,6,5,0,9,2] [] [] t59407 = true := by
  decide +kernel
def t59406 : CertTree := (.conflictDup 5 7 7 9)
theorem t59406_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,6,5,9,0,2] [] [] t59406 = true := by
  decide +kernel
def t59405 : CertTree := (.branch false t96925 [(2,t96926),(8,t96927),(9,t96928)])
theorem t59405_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,6,5,0,0,2] [] [] t59405 = true := by
  dsimp only [t59405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96925_ok,t96926_ok,t96927_ok,t96928_ok]
  decide +kernel
def t59404 : CertTree := (.conflictDup 1 4 5 8)
theorem t59404_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,6,5,0,0,2] [] [] t59404 = true := by
  decide +kernel
def t59403 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t59403_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,6,5,0,0,2] [9] [] t59403 = true := by
  decide +kernel
def t59402 : CertTree := (.conflictDup 6 8 9 11)
theorem t59402_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,6,5,0,9,2] [] [] t59402 = true := by
  decide +kernel
def t59401 : CertTree := (.dual 25 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0xb96a48b5205a8e4c831431882c518828c2),(1,p 0xb96a48b5205a8e4c831431882c418820c2)] [])
theorem t59401_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,6,5,9,0,2] [] [] t59401 = true := by
  decide +kernel
def t59400 : CertTree := (.conflictDup 3 5 5 7)
theorem t59400_ok : checkTreeNode 12 85 10 [1,3,0,7,8,9,6,5,0,0,2] [] [] t59400 = true := by
  decide +kernel
def t59399 : CertTree := (.dual 10001 [(417,p 0x2eb96940b49c99062873103186),(833,p 0x175cb4a04a4e4473143188),(833,p 0xb528318c)] [])
theorem t59399_ok : checkTreeNode 12 85 10 [1,3,9,7,8,0,6,5,0,0,2] [] [] t59399 = true := by
  decide +kernel
def t59398 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t59398_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,6,5,0,0,2] [9] [] t59398 = true := by
  decide +kernel
def t31476 : CertTree := (.dual 3 [(1,p 0xf34b1c318818c2)] [])
theorem t31476_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,5,8,7,2] [] [] t31476 = true := by
  decide +kernel
def t31475 : CertTree := (.advance 9 11 t59445)
theorem t31475_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,6,5,0,7,2] [] [] t31475 = true := by
  dsimp only [t31475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59445_ok]
  decide +kernel
def t31474 : CertTree := (.advance 9 11 t59444)
theorem t31474_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,6,5,0,7,2] [] [] t31474 = true := by
  dsimp only [t31474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59444_ok]
  decide +kernel
def t31473 : CertTree := (.advance 9 11 t59443)
theorem t31473_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,6,5,0,7,2] [] [] t31473 = true := by
  dsimp only [t31473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59443_ok]
  decide +kernel
def t31472 : CertTree := (.conflictDup 1 3 6 8)
theorem t31472_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,6,5,0,7,2] [] [] t31472 = true := by
  decide +kernel
def t31471 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t31471_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,5,0,7,2] [8] [] t31471 = true := by
  decide +kernel
def t31470 : CertTree := (.branch false t59438 [(2,t59439),(3,t59440),(4,t59441),(8,t59442)])
theorem t31470_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,6,5,0,8,2] [] [] t31470 = true := by
  dsimp only [t31470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59438_ok,t59439_ok,t59440_ok,t59441_ok,t59442_ok]
  decide +kernel
def t31469 : CertTree := (.conflictDup 5 7 7 9)
theorem t31469_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,6,5,8,0,2] [] [] t31469 = true := by
  decide +kernel
def t31468 : CertTree := (.branch false t59433 [(2,t59434),(3,t59435),(8,t59436),(9,t59437)])
theorem t31468_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,6,5,0,0,2] [] [] t31468 = true := by
  dsimp only [t31468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59433_ok,t59434_ok,t59435_ok,t59436_ok,t59437_ok]
  decide +kernel
def t31467 : CertTree := (.branch false t59428 [(2,t59429),(4,t59430),(8,t59431),(9,t59432)])
theorem t31467_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,6,5,0,0,2] [] [] t31467 = true := by
  dsimp only [t31467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59428_ok,t59429_ok,t59430_ok,t59431_ok,t59432_ok]
  decide +kernel
def t31466 : CertTree := (.conflictDup 1 3 6 8)
theorem t31466_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,6,5,0,0,2] [] [] t31466 = true := by
  decide +kernel
def t31465 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t31465_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,6,5,0,0,2] [8] [] t31465 = true := by
  decide +kernel
def t31464 : CertTree := (.branch false t59423 [(2,t59424),(3,t59425),(5,t59426),(8,t59427)])
theorem t31464_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,6,5,0,8,2] [] [] t31464 = true := by
  dsimp only [t31464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59423_ok,t59424_ok,t59425_ok,t59426_ok,t59427_ok]
  decide +kernel
def t31463 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c990628d2c518828c2),(1,p 0x172d4916a40b51c990628d2c418820c2)] [])
theorem t31463_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,6,5,8,0,2] [] [] t31463 = true := by
  decide +kernel
def t31462 : CertTree := (.branch false t59418 [(2,t59419),(3,t59420),(8,t59421),(9,t59422)])
theorem t31462_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,6,5,0,0,2] [] [] t31462 = true := by
  dsimp only [t31462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59418_ok,t59419_ok,t59420_ok,t59421_ok,t59422_ok]
  decide +kernel
def t31461 : CertTree := (.branch false t59413 [(2,t59414),(5,t59415),(8,t59416),(9,t59417)])
theorem t31461_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,6,5,0,0,2] [] [] t31461 = true := by
  dsimp only [t31461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59413_ok,t59414_ok,t59415_ok,t59416_ok,t59417_ok]
  decide +kernel
def t31460 : CertTree := (.conflictDup 1 3 6 8)
theorem t31460_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,6,5,0,0,2] [] [] t31460 = true := by
  decide +kernel
def t31459 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t31459_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,6,5,0,0,2] [8] [] t31459 = true := by
  decide +kernel
def t31458 : CertTree := (.branch false t59408 [(2,t59409),(4,t59410),(5,t59411),(8,t59412)])
theorem t31458_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,6,5,0,8,2] [] [] t31458 = true := by
  dsimp only [t31458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59408_ok,t59409_ok,t59410_ok,t59411_ok,t59412_ok]
  decide +kernel
def t31457 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t31457_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,6,5,8,0,2] [] [] t31457 = true := by
  decide +kernel
def t31456 : CertTree := (.branch false t59403 [(2,t59404),(4,t59405),(8,t59406),(9,t59407)])
theorem t31456_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,6,5,0,0,2] [] [] t31456 = true := by
  dsimp only [t31456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59403_ok,t59404_ok,t59405_ok,t59406_ok,t59407_ok]
  decide +kernel
def t31455 : CertTree := (.branch false t59398 [(2,t59399),(5,t59400),(8,t59401),(9,t59402)])
theorem t31455_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,6,5,0,0,2] [] [] t31455 = true := by
  dsimp only [t31455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59398_ok,t59399_ok,t59400_ok,t59401_ok,t59402_ok]
  decide +kernel
def t31454 : CertTree := (.conflictDup 1 3 6 8)
theorem t31454_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,6,5,0,0,2] [] [] t31454 = true := by
  decide +kernel
def t31453 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t31453_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,6,5,0,0,2] [8] [] t31453 = true := by
  decide +kernel
def t15658 : CertTree := (.branch false t31471 [(2,t31472),(3,t31473),(4,t31474),(5,t31475),(8,t31476)])
theorem t15658_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,6,5,0,7,2] [] [] t15658 = true := by
  dsimp only [t15658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31471_ok,t31472_ok,t31473_ok,t31474_ok,t31475_ok,t31476_ok]
  decide +kernel
def t15657 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t15657_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,6,5,7,0,2] [] [] t15657 = true := by
  decide +kernel
def t15656 : CertTree := (.branch false t31465 [(2,t31466),(3,t31467),(4,t31468),(8,t31469),(9,t31470)])
theorem t15656_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,6,5,0,0,2] [] [] t15656 = true := by
  dsimp only [t15656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31465_ok,t31466_ok,t31467_ok,t31468_ok,t31469_ok,t31470_ok]
  decide +kernel
def t15655 : CertTree := (.branch false t31459 [(2,t31460),(3,t31461),(5,t31462),(8,t31463),(9,t31464)])
theorem t15655_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,6,5,0,0,2] [] [] t15655 = true := by
  dsimp only [t15655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31459_ok,t31460_ok,t31461_ok,t31462_ok,t31463_ok,t31464_ok]
  decide +kernel
def t15654 : CertTree := (.branch false t31453 [(2,t31454),(4,t31455),(5,t31456),(8,t31457),(9,t31458)])
theorem t15654_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,6,5,0,0,2] [] [] t15654 = true := by
  dsimp only [t15654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31453_ok,t31454_ok,t31455_ok,t31456_ok,t31457_ok,t31458_ok]
  decide +kernel
def t15653 : CertTree := (.conflictDup 0 3 6 8)
theorem t15653_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,6,5,0,0,2] [] [] t15653 = true := by
  decide +kernel
def t15652 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t15652_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,6,5,0,0,2] [7] [] t15652 = true := by
  decide +kernel
def t7238 : CertTree := (.branch false t15652 [(2,t15653),(3,t15654),(4,t15655),(5,t15656),(8,t15657),(9,t15658)])
theorem t7238_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,6,5,0,0,2] [] [] t7238 = true := by
  dsimp only [t7238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15652_ok,t15653_ok,t15654_ok,t15655_ok,t15656_ok,t15657_ok,t15658_ok]
  decide +kernel
end Pure12L85
