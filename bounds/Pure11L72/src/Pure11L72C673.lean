import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221199 : CertTree := (.conflictDup 3 7 7 10)
theorem t221199_ok : checkTreeNode 11 72 15 [1,4,0,6,7,2,10,14,3,8] [] [] t221199 = true := by
  decide +kernel
def t221198 : CertTree := (.conflictDup 0 3 4 7)
theorem t221198_ok : checkTreeNode 11 72 15 [1,4,14,6,7,2,10,0,3,8] [] [] t221198 = true := by
  decide +kernel
def t221197 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221197_ok : checkTreeNode 11 72 15 [1,4,0,6,7,2,10,0,3,8] [14] [] t221197 = true := by
  decide +kernel
def t209674 : CertTree := (.conflictDup 3 5 7 9)
theorem t209674_ok : checkTreeNode 11 72 14 [1,4,0,6,10,2,7,13,3,8] [] [] t209674 = true := by
  decide +kernel
def t209673 : CertTree := (.conflictDup 2 4 4 7)
theorem t209673_ok : checkTreeNode 11 72 14 [1,4,13,6,10,2,7,0,3,8] [] [] t209673 = true := by
  decide +kernel
def t209672 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209672_ok : checkTreeNode 11 72 14 [1,4,0,6,10,2,7,0,3,8] [13] [] t209672 = true := by
  decide +kernel
def t209671 : CertTree := (.branch false t221197 [(2,t221198),(7,t221199)])
theorem t209671_ok : checkTreeNode 11 72 14 [1,4,0,6,7,2,10,0,3,8] [] [] t209671 = true := by
  dsimp only [t209671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221197_ok,t221198_ok,t221199_ok]
  decide +kernel
def t209629 : CertTree := (.conflictDup 3 5 7 10)
theorem t209629_ok : checkTreeNode 11 72 14 [1,8,7,11,12,2,3,13,6,4] [] [] t209629 = true := by
  decide +kernel
def t209628 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t209628_ok : checkTreeNode 11 72 14 [1,8,7,11,12,2,3,0,6,4] [13] [] t209628 = true := by
  decide +kernel
def t209627 : CertTree := (.conflictDup 3 6 7 10)
theorem t209627_ok : checkTreeNode 11 72 14 [1,7,11,9,12,2,3,13,6,4] [] [] t209627 = true := by
  decide +kernel
def t209626 : CertTree := (.dual 9997 [(833,p 0x54a41c520c),(2500,p 0x4210)] [])
theorem t209626_ok : checkTreeNode 11 72 14 [1,7,11,9,12,2,3,0,6,4] [13] [] t209626 = true := by
  decide +kernel
def t209625 : CertTree := (.conflictDup 3 5 6 8)
theorem t209625_ok : checkTreeNode 11 72 14 [1,8,0,6,10,2,3,13,7,4] [] [] t209625 = true := by
  decide +kernel
def t209624 : CertTree := (.conflictDup 1 3 3 7)
theorem t209624_ok : checkTreeNode 11 72 14 [1,8,13,6,10,2,3,0,7,4] [] [] t209624 = true := by
  decide +kernel
def t209623 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209623_ok : checkTreeNode 11 72 14 [1,8,0,6,10,2,3,0,7,4] [13] [] t209623 = true := by
  decide +kernel
def t187382 : CertTree := (.conflictDup 0 4 6 8)
theorem t187382_ok : checkTreeNode 11 72 13 [1,4,9,6,0,2,12,8,3,7] [] [] t187382 = true := by
  decide +kernel
def t187381 : CertTree := (.conflictDup 3 5 7 10)
theorem t187381_ok : checkTreeNode 11 72 13 [1,4,9,6,12,2,0,8,3,7] [] [] t187381 = true := by
  decide +kernel
def t187380 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t187380_ok : checkTreeNode 11 72 13 [1,4,9,6,0,2,0,8,3,7] [12] [] t187380 = true := by
  decide +kernel
def t187379 : CertTree := (.branch false t209672 [(2,t209673),(7,t209674)])
theorem t187379_ok : checkTreeNode 11 72 13 [1,4,0,6,10,2,7,0,3,8] [] [] t187379 = true := by
  dsimp only [t187379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209672_ok,t209673_ok,t209674_ok]
  decide +kernel
def t187378 : CertTree := (.conflictDup 0 3 7 9)
theorem t187378_ok : checkTreeNode 11 72 13 [1,4,10,6,0,2,7,12,3,8] [] [] t187378 = true := by
  decide +kernel
def t187377 : CertTree := (.conflictDup 0 4 4 7)
theorem t187377_ok : checkTreeNode 11 72 13 [1,4,10,6,12,2,7,0,3,8] [] [] t187377 = true := by
  decide +kernel
def t187376 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t187376_ok : checkTreeNode 11 72 13 [1,4,10,6,0,2,7,0,3,8] [12] [] t187376 = true := by
  decide +kernel
def t187375 : CertTree := (.advance 3 5 t209671)
theorem t187375_ok : checkTreeNode 11 72 13 [1,4,0,6,7,2,10,0,3,8] [] [] t187375 = true := by
  dsimp only [t187375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209671_ok]
  decide +kernel
def t187334 : CertTree := (.conflictDup 3 5 7 9)
theorem t187334_ok : checkTreeNode 11 72 13 [1,8,0,7,11,2,3,12,6,4] [] [] t187334 = true := by
  decide +kernel
def t187333 : CertTree := (.conflictDup 1 3 3 6)
theorem t187333_ok : checkTreeNode 11 72 13 [1,8,12,7,11,2,3,0,6,4] [] [] t187333 = true := by
  decide +kernel
def t187332 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187332_ok : checkTreeNode 11 72 13 [1,8,0,7,11,2,3,0,6,4] [12] [] t187332 = true := by
  decide +kernel
def t187331 : CertTree := (.conflictDup 2 4 7 9)
theorem t187331_ok : checkTreeNode 11 72 13 [1,8,11,7,0,2,3,12,6,4] [] [] t187331 = true := by
  decide +kernel
def t187330 : CertTree := (.conflictDup 1 3 3 5)
theorem t187330_ok : checkTreeNode 11 72 13 [1,8,11,7,12,2,3,0,6,4] [] [] t187330 = true := by
  decide +kernel
def t187329 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187329_ok : checkTreeNode 11 72 13 [1,8,11,7,0,2,3,0,6,4] [12] [] t187329 = true := by
  decide +kernel
def t187328 : CertTree := (.conflictDup 2 4 7 9)
theorem t187328_ok : checkTreeNode 11 72 13 [1,8,7,11,0,2,3,12,6,4] [] [] t187328 = true := by
  decide +kernel
def t187327 : CertTree := (.branch false t209628 [(7,t209629)])
theorem t187327_ok : checkTreeNode 11 72 13 [1,8,7,11,12,2,3,0,6,4] [] [] t187327 = true := by
  dsimp only [t187327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209628_ok,t209629_ok]
  decide +kernel
def t187326 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187326_ok : checkTreeNode 11 72 13 [1,8,7,11,0,2,3,0,6,4] [12] [] t187326 = true := by
  decide +kernel
def t187325 : CertTree := (.conflictDup 3 6 7 10)
theorem t187325_ok : checkTreeNode 11 72 13 [1,7,0,9,11,2,3,12,6,4] [] [] t187325 = true := by
  decide +kernel
def t187324 : CertTree := (.conflictDup 0 3 3 5)
theorem t187324_ok : checkTreeNode 11 72 13 [1,7,12,9,11,2,3,0,6,4] [] [] t187324 = true := by
  decide +kernel
def t187323 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t187323_ok : checkTreeNode 11 72 13 [1,7,0,9,11,2,3,0,6,4] [12] [] t187323 = true := by
  decide +kernel
def t187322 : CertTree := (.conflictDup 1 3 7 9)
theorem t187322_ok : checkTreeNode 11 72 13 [1,7,11,9,0,2,3,12,6,4] [] [] t187322 = true := by
  decide +kernel
def t187321 : CertTree := (.branch false t209626 [(7,t209627)])
theorem t187321_ok : checkTreeNode 11 72 13 [1,7,11,9,12,2,3,0,6,4] [] [] t187321 = true := by
  dsimp only [t187321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209626_ok,t209627_ok]
  decide +kernel
def t187320 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187320_ok : checkTreeNode 11 72 13 [1,7,11,9,0,2,3,0,6,4] [12] [] t187320 = true := by
  decide +kernel
def t187319 : CertTree := (.conflictDup 1 4 5 10)
theorem t187319_ok : checkTreeNode 11 72 13 [1,7,9,11,0,2,3,12,6,4] [] [] t187319 = true := by
  decide +kernel
def t187318 : CertTree := (.conflictDup 0 3 4 7)
theorem t187318_ok : checkTreeNode 11 72 13 [1,7,9,11,12,2,3,0,6,4] [] [] t187318 = true := by
  decide +kernel
def t187317 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t187317_ok : checkTreeNode 11 72 13 [1,7,9,11,0,2,3,0,6,4] [12] [] t187317 = true := by
  decide +kernel
def t187316 : CertTree := (.conflictDup 1 4 7 10)
theorem t187316_ok : checkTreeNode 11 72 13 [1,9,8,6,0,2,3,12,7,4] [] [] t187316 = true := by
  decide +kernel
def t187315 : CertTree := (.conflictDup 1 3 4 7)
theorem t187315_ok : checkTreeNode 11 72 13 [1,9,8,6,12,2,3,0,7,4] [] [] t187315 = true := by
  decide +kernel
def t187314 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187314_ok : checkTreeNode 11 72 13 [1,9,8,6,0,2,3,0,7,4] [12] [] t187314 = true := by
  decide +kernel
def t187313 : CertTree := (.branch false t209623 [(2,t209624),(7,t209625)])
theorem t187313_ok : checkTreeNode 11 72 13 [1,8,0,6,10,2,3,0,7,4] [] [] t187313 = true := by
  dsimp only [t187313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209623_ok,t209624_ok,t209625_ok]
  decide +kernel
def t187312 : CertTree := (.conflictDup 0 3 7 9)
theorem t187312_ok : checkTreeNode 11 72 13 [1,8,10,6,0,2,3,12,7,4] [] [] t187312 = true := by
  decide +kernel
def t187311 : CertTree := (.conflictDup 1 3 3 5)
theorem t187311_ok : checkTreeNode 11 72 13 [1,8,10,6,12,2,3,0,7,4] [] [] t187311 = true := by
  decide +kernel
def t187310 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187310_ok : checkTreeNode 11 72 13 [1,8,10,6,0,2,3,0,7,4] [12] [] t187310 = true := by
  decide +kernel
def t156458 : CertTree := (.branch false t187380 [(4,t187381),(6,t187382)])
theorem t156458_ok : checkTreeNode 11 72 12 [1,4,9,6,0,2,0,8,3,7] [] [] t156458 = true := by
  dsimp only [t156458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187380_ok,t187381_ok,t187382_ok]
  decide +kernel
def t156457 : CertTree := (.advance 4 6 t187379)
theorem t156457_ok : checkTreeNode 11 72 12 [1,4,0,6,10,2,7,0,3,8] [] [] t156457 = true := by
  dsimp only [t156457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187379_ok]
  decide +kernel
def t156456 : CertTree := (.branch false t187376 [(4,t187377),(7,t187378)])
theorem t156456_ok : checkTreeNode 11 72 12 [1,4,10,6,0,2,7,0,3,8] [] [] t156456 = true := by
  dsimp only [t156456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187376_ok,t187377_ok,t187378_ok]
  decide +kernel
def t156455 : CertTree := (.advance 5 7 t187375)
theorem t156455_ok : checkTreeNode 11 72 12 [1,4,0,6,7,2,10,0,3,8] [] [] t156455 = true := by
  dsimp only [t156455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187375_ok]
  decide +kernel
def t156372 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t156372_ok : checkTreeNode 11 72 12 [1,8,0,7,0,2,3,11,6,4] [] [] t156372 = true := by
  decide +kernel
def t156371 : CertTree := (.branch false t187332 [(2,t187333),(7,t187334)])
theorem t156371_ok : checkTreeNode 11 72 12 [1,8,0,7,11,2,3,0,6,4] [] [] t156371 = true := by
  dsimp only [t156371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187332_ok,t187333_ok,t187334_ok]
  decide +kernel
def t156370 : CertTree := (.branch false t187329 [(4,t187330),(7,t187331)])
theorem t156370_ok : checkTreeNode 11 72 12 [1,8,11,7,0,2,3,0,6,4] [] [] t156370 = true := by
  dsimp only [t156370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187329_ok,t187330_ok,t187331_ok]
  decide +kernel
def t156369 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156369_ok : checkTreeNode 11 72 12 [1,8,0,7,0,2,3,0,6,4] [11] [] t156369 = true := by
  decide +kernel
def t156368 : CertTree := (.conflictDup 0 3 5 8)
theorem t156368_ok : checkTreeNode 11 72 12 [1,8,7,0,0,2,3,11,6,4] [] [] t156368 = true := by
  decide +kernel
def t156367 : CertTree := (.conflictDup 0 3 4 7)
theorem t156367_ok : checkTreeNode 11 72 12 [1,8,7,0,11,2,3,0,6,4] [] [] t156367 = true := by
  decide +kernel
def t156366 : CertTree := (.branch false t187326 [(4,t187327),(7,t187328)])
theorem t156366_ok : checkTreeNode 11 72 12 [1,8,7,11,0,2,3,0,6,4] [] [] t156366 = true := by
  dsimp only [t156366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187326_ok,t187327_ok,t187328_ok]
  decide +kernel
def t156365 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t156365_ok : checkTreeNode 11 72 12 [1,8,7,0,0,2,3,0,6,4] [11] [] t156365 = true := by
  decide +kernel
def t156364 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t156364_ok : checkTreeNode 11 72 12 [1,7,0,9,0,2,3,11,6,4] [] [] t156364 = true := by
  decide +kernel
def t156363 : CertTree := (.branch false t187323 [(2,t187324),(7,t187325)])
theorem t156363_ok : checkTreeNode 11 72 12 [1,7,0,9,11,2,3,0,6,4] [] [] t156363 = true := by
  dsimp only [t156363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187323_ok,t187324_ok,t187325_ok]
  decide +kernel
def t156362 : CertTree := (.branch false t187320 [(4,t187321),(7,t187322)])
theorem t156362_ok : checkTreeNode 11 72 12 [1,7,11,9,0,2,3,0,6,4] [] [] t156362 = true := by
  dsimp only [t156362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187320_ok,t187321_ok,t187322_ok]
  decide +kernel
def t156361 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156361_ok : checkTreeNode 11 72 12 [1,7,0,9,0,2,3,0,6,4] [11] [] t156361 = true := by
  decide +kernel
def t156360 : CertTree := (.conflictDup 0 3 7 9)
theorem t156360_ok : checkTreeNode 11 72 12 [1,7,9,0,0,2,3,11,6,4] [] [] t156360 = true := by
  decide +kernel
def t156359 : CertTree := (.conflictDup 1 3 4 7)
theorem t156359_ok : checkTreeNode 11 72 12 [1,7,9,0,11,2,3,0,6,4] [] [] t156359 = true := by
  decide +kernel
def t156358 : CertTree := (.branch false t187317 [(4,t187318),(7,t187319)])
theorem t156358_ok : checkTreeNode 11 72 12 [1,7,9,11,0,2,3,0,6,4] [] [] t156358 = true := by
  dsimp only [t156358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187317_ok,t187318_ok,t187319_ok]
  decide +kernel
def t156357 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t156357_ok : checkTreeNode 11 72 12 [1,7,9,0,0,2,3,0,6,4] [11] [] t156357 = true := by
  decide +kernel
def t156356 : CertTree := (.branch false t187314 [(4,t187315),(7,t187316)])
theorem t156356_ok : checkTreeNode 11 72 12 [1,9,8,6,0,2,3,0,7,4] [] [] t156356 = true := by
  dsimp only [t156356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187314_ok,t187315_ok,t187316_ok]
  decide +kernel
def t156355 : CertTree := (.advance 4 6 t187313)
theorem t156355_ok : checkTreeNode 11 72 12 [1,8,0,6,10,2,3,0,7,4] [] [] t156355 = true := by
  dsimp only [t156355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187313_ok]
  decide +kernel
def t156354 : CertTree := (.branch false t187310 [(4,t187311),(7,t187312)])
theorem t156354_ok : checkTreeNode 11 72 12 [1,8,10,6,0,2,3,0,7,4] [] [] t156354 = true := by
  dsimp only [t156354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187310_ok,t187311_ok,t187312_ok]
  decide +kernel
def t156353 : CertTree := (.conflictDup 0 4 7 10)
theorem t156353_ok : checkTreeNode 11 72 12 [1,9,7,6,0,2,3,11,8,4] [] [] t156353 = true := by
  decide +kernel
def t156352 : CertTree := (.conflictDup 1 3 4 7)
theorem t156352_ok : checkTreeNode 11 72 12 [1,9,7,6,11,2,3,0,8,4] [] [] t156352 = true := by
  decide +kernel
def t156351 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156351_ok : checkTreeNode 11 72 12 [1,9,7,6,0,2,3,0,8,4] [11] [] t156351 = true := by
  decide +kernel
def t156350 : CertTree := (.conflictDup 6 8 8 10)
theorem t156350_ok : checkTreeNode 11 72 12 [1,8,7,6,0,2,3,11,10,4] [] [] t156350 = true := by
  decide +kernel
def t156349 : CertTree := (.conflictDup 0 3 4 7)
theorem t156349_ok : checkTreeNode 11 72 12 [1,8,7,6,11,2,3,0,10,4] [] [] t156349 = true := by
  decide +kernel
def t156348 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156348_ok : checkTreeNode 11 72 12 [1,8,7,6,0,2,3,0,10,4] [11] [] t156348 = true := by
  decide +kernel
def t156347 : CertTree := (.conflictDup 3 5 5 8)
theorem t156347_ok : checkTreeNode 11 72 12 [1,7,0,6,10,2,3,11,9,4] [] [] t156347 = true := by
  decide +kernel
def t156346 : CertTree := (.conflictDup 1 3 3 6)
theorem t156346_ok : checkTreeNode 11 72 12 [1,7,11,6,10,2,3,0,9,4] [] [] t156346 = true := by
  decide +kernel
def t156345 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t156345_ok : checkTreeNode 11 72 12 [1,7,0,6,10,2,3,0,9,4] [11] [] t156345 = true := by
  decide +kernel
def t156344 : CertTree := (.conflictDup 0 4 7 10)
theorem t156344_ok : checkTreeNode 11 72 12 [1,7,10,6,0,2,3,11,9,4] [] [] t156344 = true := by
  decide +kernel
def t156343 : CertTree := (.conflictDup 4 6 8 10)
theorem t156343_ok : checkTreeNode 11 72 12 [1,7,10,6,11,2,3,0,9,4] [] [] t156343 = true := by
  decide +kernel
def t156342 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156342_ok : checkTreeNode 11 72 12 [1,7,10,6,0,2,3,0,9,4] [11] [] t156342 = true := by
  decide +kernel
def t156341 : CertTree := (.conflictDup 6 8 8 10)
theorem t156341_ok : checkTreeNode 11 72 12 [1,7,9,6,0,2,3,11,10,4] [] [] t156341 = true := by
  decide +kernel
def t156340 : CertTree := (.conflictDup 1 3 4 7)
theorem t156340_ok : checkTreeNode 11 72 12 [1,7,9,6,11,2,3,0,10,4] [] [] t156340 = true := by
  decide +kernel
def t156339 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156339_ok : checkTreeNode 11 72 12 [1,7,9,6,0,2,3,0,10,4] [11] [] t156339 = true := by
  decide +kernel
def t119322 : CertTree := (.advance 7 9 t156458)
theorem t119322_ok : checkTreeNode 11 72 11 [1,4,9,6,0,2,0,8,3,7] [] [] t119322 = true := by
  dsimp only [t119322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156458_ok]
  decide +kernel
def t119321 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t119321_ok : checkTreeNode 11 72 11 [1,4,0,6,0,2,7,10,3,8] [] [] t119321 = true := by
  decide +kernel
def t119320 : CertTree := (.advance 8 10 t156457)
theorem t119320_ok : checkTreeNode 11 72 11 [1,4,0,6,10,2,7,0,3,8] [] [] t119320 = true := by
  dsimp only [t119320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156457_ok]
  decide +kernel
def t119319 : CertTree := (.advance 8 10 t156456)
theorem t119319_ok : checkTreeNode 11 72 11 [1,4,10,6,0,2,7,0,3,8] [] [] t119319 = true := by
  dsimp only [t119319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156456_ok]
  decide +kernel
def t119318 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t119318_ok : checkTreeNode 11 72 11 [1,4,0,6,0,2,7,0,3,8] [10] [] t119318 = true := by
  decide +kernel
def t119317 : CertTree := (.conflictDup 3 5 7 9)
theorem t119317_ok : checkTreeNode 11 72 11 [1,4,0,6,7,2,0,10,3,8] [] [] t119317 = true := by
  decide +kernel
def t119316 : CertTree := (.advance 8 10 t156455)
theorem t119316_ok : checkTreeNode 11 72 11 [1,4,0,6,7,2,10,0,3,8] [] [] t119316 = true := by
  dsimp only [t119316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156455_ok]
  decide +kernel
def t119315 : CertTree := (.conflictDup 0 3 3 6)
theorem t119315_ok : checkTreeNode 11 72 11 [1,4,10,6,7,2,0,0,3,8] [] [] t119315 = true := by
  decide +kernel
def t119314 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t119314_ok : checkTreeNode 11 72 11 [1,4,0,6,7,2,0,0,3,8] [10] [] t119314 = true := by
  decide +kernel
def t119174 : CertTree := (.branch false t156369 [(2,t156370),(4,t156371),(7,t156372)])
theorem t119174_ok : checkTreeNode 11 72 11 [1,8,0,7,0,2,3,0,6,4] [] [] t119174 = true := by
  dsimp only [t119174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156369_ok,t156370_ok,t156371_ok,t156372_ok]
  decide +kernel
def t119173 : CertTree := (.branch false t156365 [(3,t156366),(4,t156367),(7,t156368)])
theorem t119173_ok : checkTreeNode 11 72 11 [1,8,7,0,0,2,3,0,6,4] [] [] t119173 = true := by
  dsimp only [t119173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156365_ok,t156366_ok,t156367_ok,t156368_ok]
  decide +kernel
def t119172 : CertTree := (.branch false t156361 [(2,t156362),(4,t156363),(7,t156364)])
theorem t119172_ok : checkTreeNode 11 72 11 [1,7,0,9,0,2,3,0,6,4] [] [] t119172 = true := by
  dsimp only [t119172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156361_ok,t156362_ok,t156363_ok,t156364_ok]
  decide +kernel
def t119171 : CertTree := (.branch false t156357 [(3,t156358),(4,t156359),(7,t156360)])
theorem t119171_ok : checkTreeNode 11 72 11 [1,7,9,0,0,2,3,0,6,4] [] [] t119171 = true := by
  dsimp only [t119171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156357_ok,t156358_ok,t156359_ok,t156360_ok]
  decide +kernel
def t119170 : CertTree := (.advance 8 10 t156356)
theorem t119170_ok : checkTreeNode 11 72 11 [1,9,8,6,0,2,3,0,7,4] [] [] t119170 = true := by
  dsimp only [t119170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156356_ok]
  decide +kernel
def t119169 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t119169_ok : checkTreeNode 11 72 11 [1,8,0,6,0,2,3,10,7,4] [] [] t119169 = true := by
  decide +kernel
def t119168 : CertTree := (.advance 8 10 t156355)
theorem t119168_ok : checkTreeNode 11 72 11 [1,8,0,6,10,2,3,0,7,4] [] [] t119168 = true := by
  dsimp only [t119168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156355_ok]
  decide +kernel
def t119167 : CertTree := (.advance 8 10 t156354)
theorem t119167_ok : checkTreeNode 11 72 11 [1,8,10,6,0,2,3,0,7,4] [] [] t119167 = true := by
  dsimp only [t119167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156354_ok]
  decide +kernel
def t119166 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t119166_ok : checkTreeNode 11 72 11 [1,8,0,6,0,2,3,0,7,4] [10] [] t119166 = true := by
  decide +kernel
def t119165 : CertTree := (.branch false t156351 [(4,t156352),(7,t156353)])
theorem t119165_ok : checkTreeNode 11 72 11 [1,9,7,6,0,2,3,0,8,4] [] [] t119165 = true := by
  dsimp only [t119165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156351_ok,t156352_ok,t156353_ok]
  decide +kernel
def t119164 : CertTree := (.branch false t156348 [(4,t156349),(7,t156350)])
theorem t119164_ok : checkTreeNode 11 72 11 [1,8,7,6,0,2,3,0,10,4] [] [] t119164 = true := by
  dsimp only [t119164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156348_ok,t156349_ok,t156350_ok]
  decide +kernel
def t119163 : CertTree := (.conflictDup 2 4 6 8)
theorem t119163_ok : checkTreeNode 11 72 11 [1,8,7,6,0,2,3,10,0,4] [] [] t119163 = true := by
  decide +kernel
def t119162 : CertTree := (.conflictDup 1 3 4 7)
theorem t119162_ok : checkTreeNode 11 72 11 [1,8,7,6,10,2,3,0,0,4] [] [] t119162 = true := by
  decide +kernel
def t119161 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t119161_ok : checkTreeNode 11 72 11 [1,8,7,6,0,2,3,0,0,4] [10] [] t119161 = true := by
  decide +kernel
def t119160 : CertTree := (.conflictDup 6 8 8 10)
theorem t119160_ok : checkTreeNode 11 72 11 [1,7,0,6,0,2,3,10,9,4] [] [] t119160 = true := by
  decide +kernel
def t119159 : CertTree := (.branch false t156345 [(2,t156346),(7,t156347)])
theorem t119159_ok : checkTreeNode 11 72 11 [1,7,0,6,10,2,3,0,9,4] [] [] t119159 = true := by
  dsimp only [t119159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156345_ok,t156346_ok,t156347_ok]
  decide +kernel
def t119158 : CertTree := (.branch false t156342 [(4,t156343),(7,t156344)])
theorem t119158_ok : checkTreeNode 11 72 11 [1,7,10,6,0,2,3,0,9,4] [] [] t119158 = true := by
  dsimp only [t119158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156342_ok,t156343_ok,t156344_ok]
  decide +kernel
def t119157 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t119157_ok : checkTreeNode 11 72 11 [1,7,0,6,0,2,3,0,9,4] [10] [] t119157 = true := by
  decide +kernel
def t119156 : CertTree := (.branch false t156339 [(4,t156340),(7,t156341)])
theorem t119156_ok : checkTreeNode 11 72 11 [1,7,9,6,0,2,3,0,10,4] [] [] t119156 = true := by
  dsimp only [t119156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156339_ok,t156340_ok,t156341_ok]
  decide +kernel
def t119155 : CertTree := (.conflictDup 2 4 5 8)
theorem t119155_ok : checkTreeNode 11 72 11 [1,7,9,6,0,2,3,10,0,4] [] [] t119155 = true := by
  decide +kernel
def t119154 : CertTree := (.conflictDup 2 4 4 7)
theorem t119154_ok : checkTreeNode 11 72 11 [1,7,9,6,10,2,3,0,0,4] [] [] t119154 = true := by
  decide +kernel
def t119153 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t119153_ok : checkTreeNode 11 72 11 [1,7,9,6,0,2,3,0,0,4] [10] [] t119153 = true := by
  decide +kernel
def t80901 : CertTree := (.conflictDup 5 7 7 9)
theorem t80901_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,9,8,3,7] [] [] t80901 = true := by
  decide +kernel
def t80900 : CertTree := (.conflictDup 4 6 7 9)
theorem t80900_ok : checkTreeNode 11 72 10 [1,4,0,6,9,2,0,8,3,7] [] [] t80900 = true := by
  decide +kernel
def t80899 : CertTree := (.advance 8 10 t119322)
theorem t80899_ok : checkTreeNode 11 72 10 [1,4,9,6,0,2,0,8,3,7] [] [] t80899 = true := by
  dsimp only [t80899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119322_ok]
  decide +kernel
def t80898 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80898_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,0,8,3,7] [9] [] t80898 = true := by
  decide +kernel
def t80897 : CertTree := (.conflictDup 5 7 8 10)
theorem t80897_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,9,7,3,8] [] [] t80897 = true := by
  decide +kernel
def t80896 : CertTree := (.conflictDup 4 6 8 10)
theorem t80896_ok : checkTreeNode 11 72 10 [1,4,0,6,9,2,0,7,3,8] [] [] t80896 = true := by
  decide +kernel
def t80895 : CertTree := (.dual 8 [(1,p 0x1320e61a3148),(1,p 0x111ce61a3148)] [])
theorem t80895_ok : checkTreeNode 11 72 10 [1,4,9,6,0,2,0,7,3,8] [] [] t80895 = true := by
  decide +kernel
def t80894 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80894_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,0,7,3,8] [9] [] t80894 = true := by
  decide +kernel
def t80893 : CertTree := (.branch false t119318 [(2,t119319),(4,t119320),(7,t119321)])
theorem t80893_ok : checkTreeNode 11 72 10 [1,4,0,6,0,2,7,0,3,8] [] [] t80893 = true := by
  dsimp only [t80893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119318_ok,t119319_ok,t119320_ok,t119321_ok]
  decide +kernel
def t80892 : CertTree := (.branch false t119314 [(2,t119315),(6,t119316),(7,t119317)])
theorem t80892_ok : checkTreeNode 11 72 10 [1,4,0,6,7,2,0,0,3,8] [] [] t80892 = true := by
  dsimp only [t80892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119314_ok,t119315_ok,t119316_ok,t119317_ok]
  decide +kernel
def t80708 : CertTree := (.conflictDup 2 4 7 9)
theorem t80708_ok : checkTreeNode 11 72 10 [1,0,8,7,0,2,3,9,6,4] [] [] t80708 = true := by
  decide +kernel
def t80707 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t80707_ok : checkTreeNode 11 72 10 [1,0,8,7,9,2,3,0,6,4] [] [] t80707 = true := by
  decide +kernel
def t80706 : CertTree := (.conflictDup 0 2 8 10)
theorem t80706_ok : checkTreeNode 11 72 10 [1,9,8,7,0,2,3,0,6,4] [] [] t80706 = true := by
  decide +kernel
def t80705 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80705_ok : checkTreeNode 11 72 10 [1,0,8,7,0,2,3,0,6,4] [9] [] t80705 = true := by
  decide +kernel
def t80704 : CertTree := (.advance 8 10 t119174)
theorem t80704_ok : checkTreeNode 11 72 10 [1,8,0,7,0,2,3,0,6,4] [] [] t80704 = true := by
  dsimp only [t80704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119174_ok]
  decide +kernel
def t80703 : CertTree := (.conflictDup 2 4 7 9)
theorem t80703_ok : checkTreeNode 11 72 10 [1,0,7,8,0,2,3,9,6,4] [] [] t80703 = true := by
  decide +kernel
def t80702 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t80702_ok : checkTreeNode 11 72 10 [1,0,7,8,9,2,3,0,6,4] [] [] t80702 = true := by
  decide +kernel
def t80701 : CertTree := (.conflictDup 0 2 8 10)
theorem t80701_ok : checkTreeNode 11 72 10 [1,9,7,8,0,2,3,0,6,4] [] [] t80701 = true := by
  decide +kernel
def t80700 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80700_ok : checkTreeNode 11 72 10 [1,0,7,8,0,2,3,0,6,4] [9] [] t80700 = true := by
  decide +kernel
def t80699 : CertTree := (.advance 8 10 t119173)
theorem t80699_ok : checkTreeNode 11 72 10 [1,8,7,0,0,2,3,0,6,4] [] [] t80699 = true := by
  dsimp only [t80699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119173_ok]
  decide +kernel
def t80698 : CertTree := (.dual 10001 [(909,p 0x44f24418820c2),(455,p 0x3cd24418820c2),(454,p 0x3c924318818c2)] [])
theorem t80698_ok : checkTreeNode 11 72 10 [1,7,0,0,0,2,3,9,6,4] [] [] t80698 = true := by
  decide +kernel
def t80697 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t80697_ok : checkTreeNode 11 72 10 [1,7,0,0,9,2,3,0,6,4] [] [] t80697 = true := by
  decide +kernel
def t80696 : CertTree := (.advance 8 10 t119172)
theorem t80696_ok : checkTreeNode 11 72 10 [1,7,0,9,0,2,3,0,6,4] [] [] t80696 = true := by
  dsimp only [t80696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119172_ok]
  decide +kernel
def t80695 : CertTree := (.advance 8 10 t119171)
theorem t80695_ok : checkTreeNode 11 72 10 [1,7,9,0,0,2,3,0,6,4] [] [] t80695 = true := by
  dsimp only [t80695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119171_ok]
  decide +kernel
def t80694 : CertTree := (.dual 8 [(1,p 0x54a41c420c3cd2c418820c2),(1,p 0x842069218c6)] [])
theorem t80694_ok : checkTreeNode 11 72 10 [1,7,0,0,0,2,3,0,6,4] [9] [] t80694 = true := by
  decide +kernel
def t80693 : CertTree := (.conflictDup 2 4 5 8)
theorem t80693_ok : checkTreeNode 11 72 10 [1,0,8,6,0,2,3,9,7,4] [] [] t80693 = true := by
  decide +kernel
def t80692 : CertTree := (.conflictDup 4 6 8 10)
theorem t80692_ok : checkTreeNode 11 72 10 [1,0,8,6,9,2,3,0,7,4] [] [] t80692 = true := by
  decide +kernel
def t80691 : CertTree := (.advance 0 2 t119170)
theorem t80691_ok : checkTreeNode 11 72 10 [1,9,8,6,0,2,3,0,7,4] [] [] t80691 = true := by
  dsimp only [t80691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119170_ok]
  decide +kernel
def t80690 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80690_ok : checkTreeNode 11 72 10 [1,0,8,6,0,2,3,0,7,4] [9] [] t80690 = true := by
  decide +kernel
def t80689 : CertTree := (.branch false t119166 [(2,t119167),(4,t119168),(7,t119169)])
theorem t80689_ok : checkTreeNode 11 72 10 [1,8,0,6,0,2,3,0,7,4] [] [] t80689 = true := by
  dsimp only [t80689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119166_ok,t119167_ok,t119168_ok,t119169_ok]
  decide +kernel
def t80688 : CertTree := (.conflictDup 6 8 8 10)
theorem t80688_ok : checkTreeNode 11 72 10 [1,0,7,6,0,2,3,9,8,4] [] [] t80688 = true := by
  decide +kernel
def t80687 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t80687_ok : checkTreeNode 11 72 10 [1,0,7,6,9,2,3,0,8,4] [] [] t80687 = true := by
  decide +kernel
def t80686 : CertTree := (.advance 0 2 t119165)
theorem t80686_ok : checkTreeNode 11 72 10 [1,9,7,6,0,2,3,0,8,4] [] [] t80686 = true := by
  dsimp only [t80686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119165_ok]
  decide +kernel
def t80685 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80685_ok : checkTreeNode 11 72 10 [1,0,7,6,0,2,3,0,8,4] [9] [] t80685 = true := by
  decide +kernel
def t80684 : CertTree := (.branch false t119161 [(4,t119162),(7,t119163),(8,t119164)])
theorem t80684_ok : checkTreeNode 11 72 10 [1,8,7,6,0,2,3,0,0,4] [] [] t80684 = true := by
  dsimp only [t80684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119161_ok,t119162_ok,t119163_ok,t119164_ok]
  decide +kernel
def t80683 : CertTree := (.branch false t119157 [(2,t119158),(4,t119159),(7,t119160)])
theorem t80683_ok : checkTreeNode 11 72 10 [1,7,0,6,0,2,3,0,9,4] [] [] t80683 = true := by
  dsimp only [t80683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119157_ok,t119158_ok,t119159_ok,t119160_ok]
  decide +kernel
def t80682 : CertTree := (.dual 10002 [(313,p 0x54a4a0524e29262241483c418820c2),(937,p 0x54a4a0524e292622394824418820c2)] [])
theorem t80682_ok : checkTreeNode 11 72 10 [1,7,0,6,0,2,3,9,0,4] [] [] t80682 = true := by
  decide +kernel
def t80681 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c718838c2),(1,p 0x2a890838841818c6),(4,p 0x4a52)] [])
theorem t80681_ok : checkTreeNode 11 72 10 [1,7,0,6,9,2,3,0,0,4] [] [] t80681 = true := by
  decide +kernel
def t80680 : CertTree := (.branch false t119153 [(4,t119154),(7,t119155),(8,t119156)])
theorem t80680_ok : checkTreeNode 11 72 10 [1,7,9,6,0,2,3,0,0,4] [] [] t80680 = true := by
  dsimp only [t80680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119153_ok,t119154_ok,t119155_ok,t119156_ok]
  decide +kernel
def t80679 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t80679_ok : checkTreeNode 11 72 10 [1,7,0,6,0,2,3,0,0,4] [9] [] t80679 = true := by
  decide +kernel
def t47217 : CertTree := (.branch false t80898 [(2,t80899),(4,t80900),(6,t80901)])
theorem t47217_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,8,3,7] [] [] t47217 = true := by
  dsimp only [t47217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80898_ok,t80899_ok,t80900_ok,t80901_ok]
  decide +kernel
def t47216 : CertTree := (.conflictDup 5 7 8 10)
theorem t47216_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,8,0,3,7] [] [] t47216 = true := by
  decide +kernel
def t47215 : CertTree := (.conflictDup 4 6 8 10)
theorem t47215_ok : checkTreeNode 11 72 9 [1,4,0,6,8,2,0,0,3,7] [] [] t47215 = true := by
  decide +kernel
def t47214 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t47214_ok : checkTreeNode 11 72 9 [1,4,8,6,0,2,0,0,3,7] [] [] t47214 = true := by
  decide +kernel
def t47213 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t47213_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,0,3,7] [8] [] t47213 = true := by
  decide +kernel
def t47212 : CertTree := (.branch false t80894 [(2,t80895),(4,t80896),(6,t80897)])
theorem t47212_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,7,3,8] [] [] t47212 = true := by
  dsimp only [t47212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80894_ok,t80895_ok,t80896_ok,t80897_ok]
  decide +kernel
def t47211 : CertTree := (.conflictDup 5 7 7 9)
theorem t47211_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,8,7,3,0] [] [] t47211 = true := by
  decide +kernel
def t47210 : CertTree := (.conflictDup 4 6 7 9)
theorem t47210_ok : checkTreeNode 11 72 9 [1,4,0,6,8,2,0,7,3,0] [] [] t47210 = true := by
  decide +kernel
def t47209 : CertTree := (.dual 9999 [(833,p 0x15294914a41324e61a2948),(2500,p 0x15294914a40f1ce61a2948)] [])
theorem t47209_ok : checkTreeNode 11 72 9 [1,4,8,6,0,2,0,7,3,0] [] [] t47209 = true := by
  decide +kernel
def t47208 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t47208_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,0,7,3,0] [8] [] t47208 = true := by
  decide +kernel
def t47207 : CertTree := (.advance 5 7 t80893)
theorem t47207_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,7,0,3,8] [] [] t47207 = true := by
  dsimp only [t47207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80893_ok]
  decide +kernel
def t47206 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t47206_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,7,8,3,0] [] [] t47206 = true := by
  decide +kernel
def t47205 : CertTree := (.dual 33 [(1,p 0xa94a495290714830941442083c718838c2),(3,p 0x2a529254941c4a0c24418820c2)] [])
theorem t47205_ok : checkTreeNode 11 72 9 [1,4,0,6,8,2,7,0,3,0] [] [] t47205 = true := by
  decide +kernel
def t47204 : CertTree := (.dual 10003 [(417,p 0xa94a49529071483111ca40e51862883142),(833,p 0x1529492a4a0e25061e3148),(5417,p 0x5294)] [])
theorem t47204_ok : checkTreeNode 11 72 9 [1,4,8,6,0,2,7,0,3,0] [] [] t47204 = true := by
  decide +kernel
def t47203 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t47203_ok : checkTreeNode 11 72 9 [1,4,0,6,0,2,7,0,3,0] [8] [] t47203 = true := by
  decide +kernel
def t47202 : CertTree := (.advance 4 6 t80892)
theorem t47202_ok : checkTreeNode 11 72 9 [1,4,0,6,7,2,0,0,3,8] [] [] t47202 = true := by
  dsimp only [t47202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80892_ok]
  decide +kernel
def t47201 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730939441c834618830c2),(6667,p 0x5294)] [])
theorem t47201_ok : checkTreeNode 11 72 9 [1,4,0,6,7,2,0,8,3,0] [] [] t47201 = true := by
  decide +kernel
def t47200 : CertTree := (.dual 13 [(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t47200_ok : checkTreeNode 11 72 9 [1,4,0,6,7,2,8,0,3,0] [] [] t47200 = true := by
  decide +kernel
def t47199 : CertTree := (.conflictDup 0 3 3 5)
theorem t47199_ok : checkTreeNode 11 72 9 [1,4,8,6,7,2,0,0,3,0] [] [] t47199 = true := by
  decide +kernel
def t47198 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t47198_ok : checkTreeNode 11 72 9 [1,4,0,6,7,2,0,0,3,0] [8] [] t47198 = true := by
  decide +kernel
def t47006 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t47006_ok : checkTreeNode 11 72 9 [1,0,0,7,0,2,3,8,6,4] [] [] t47006 = true := by
  decide +kernel
def t47005 : CertTree := (.conflictDup 4 6 8 10)
theorem t47005_ok : checkTreeNode 11 72 9 [1,0,0,7,8,2,3,0,6,4] [] [] t47005 = true := by
  decide +kernel
def t47004 : CertTree := (.branch false t80705 [(1,t80706),(4,t80707),(7,t80708)])
theorem t47004_ok : checkTreeNode 11 72 9 [1,0,8,7,0,2,3,0,6,4] [] [] t47004 = true := by
  dsimp only [t47004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80705_ok,t80706_ok,t80707_ok,t80708_ok]
  decide +kernel
def t47003 : CertTree := (.advance 0 2 t80704)
theorem t47003_ok : checkTreeNode 11 72 9 [1,8,0,7,0,2,3,0,6,4] [] [] t47003 = true := by
  dsimp only [t47003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80704_ok]
  decide +kernel
def t47002 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t47002_ok : checkTreeNode 11 72 9 [1,0,0,7,0,2,3,0,6,4] [8] [] t47002 = true := by
  decide +kernel
def t47001 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t47001_ok : checkTreeNode 11 72 9 [1,0,7,0,0,2,3,8,6,4] [] [] t47001 = true := by
  decide +kernel
def t47000 : CertTree := (.conflictDup 4 6 8 10)
theorem t47000_ok : checkTreeNode 11 72 9 [1,0,7,0,8,2,3,0,6,4] [] [] t47000 = true := by
  decide +kernel
def t46999 : CertTree := (.branch false t80700 [(1,t80701),(4,t80702),(7,t80703)])
theorem t46999_ok : checkTreeNode 11 72 9 [1,0,7,8,0,2,3,0,6,4] [] [] t46999 = true := by
  dsimp only [t46999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80700_ok,t80701_ok,t80702_ok,t80703_ok]
  decide +kernel
def t46998 : CertTree := (.advance 0 2 t80699)
theorem t46998_ok : checkTreeNode 11 72 9 [1,8,7,0,0,2,3,0,6,4] [] [] t46998 = true := by
  dsimp only [t46998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80699_ok]
  decide +kernel
def t46997 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a103c910830e1882)] [])
theorem t46997_ok : checkTreeNode 11 72 9 [1,0,7,0,0,2,3,0,6,4] [8] [] t46997 = true := by
  decide +kernel
def t46996 : CertTree := (.branch false t80694 [(2,t80695),(3,t80696),(4,t80697),(7,t80698)])
theorem t46996_ok : checkTreeNode 11 72 9 [1,7,0,0,0,2,3,0,6,4] [] [] t46996 = true := by
  dsimp only [t46996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80694_ok,t80695_ok,t80696_ok,t80697_ok,t80698_ok]
  decide +kernel
def t46995 : CertTree := (.conflictDup 6 8 8 10)
theorem t46995_ok : checkTreeNode 11 72 9 [1,0,0,6,0,2,3,8,7,4] [] [] t46995 = true := by
  decide +kernel
def t46994 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t46994_ok : checkTreeNode 11 72 9 [1,0,0,6,8,2,3,0,7,4] [] [] t46994 = true := by
  decide +kernel
def t46993 : CertTree := (.branch false t80690 [(1,t80691),(4,t80692),(7,t80693)])
theorem t46993_ok : checkTreeNode 11 72 9 [1,0,8,6,0,2,3,0,7,4] [] [] t46993 = true := by
  dsimp only [t46993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80690_ok,t80691_ok,t80692_ok,t80693_ok]
  decide +kernel
def t46992 : CertTree := (.advance 0 2 t80689)
theorem t46992_ok : checkTreeNode 11 72 9 [1,8,0,6,0,2,3,0,7,4] [] [] t46992 = true := by
  dsimp only [t46992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80689_ok]
  decide +kernel
def t46991 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t46991_ok : checkTreeNode 11 72 9 [1,0,0,6,0,2,3,0,7,4] [8] [] t46991 = true := by
  decide +kernel
def t46990 : CertTree := (.branch false t80685 [(1,t80686),(4,t80687),(7,t80688)])
theorem t46990_ok : checkTreeNode 11 72 9 [1,0,7,6,0,2,3,0,8,4] [] [] t46990 = true := by
  dsimp only [t46990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80685_ok,t80686_ok,t80687_ok,t80688_ok]
  decide +kernel
def t46989 : CertTree := (.conflictDup 2 4 5 8)
theorem t46989_ok : checkTreeNode 11 72 9 [1,0,7,6,0,2,3,8,0,4] [] [] t46989 = true := by
  decide +kernel
def t46988 : CertTree := (.conflictDup 2 4 4 7)
theorem t46988_ok : checkTreeNode 11 72 9 [1,0,7,6,8,2,3,0,0,4] [] [] t46988 = true := by
  decide +kernel
def t46987 : CertTree := (.advance 0 2 t80684)
theorem t46987_ok : checkTreeNode 11 72 9 [1,8,7,6,0,2,3,0,0,4] [] [] t46987 = true := by
  dsimp only [t46987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80684_ok]
  decide +kernel
def t46986 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t46986_ok : checkTreeNode 11 72 9 [1,0,7,6,0,2,3,0,0,4] [8] [] t46986 = true := by
  decide +kernel
def t46985 : CertTree := (.branch false t80679 [(2,t80680),(4,t80681),(7,t80682),(8,t80683)])
theorem t46985_ok : checkTreeNode 11 72 9 [1,7,0,6,0,2,3,0,0,4] [] [] t46985 = true := by
  dsimp only [t46985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80679_ok,t80680_ok,t80681_ok,t80682_ok,t80683_ok]
  decide +kernel
def t23644 : CertTree := (.branch false t47213 [(2,t47214),(4,t47215),(6,t47216),(7,t47217)])
theorem t23644_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,0,0,3,7] [] [] t23644 = true := by
  dsimp only [t23644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47213_ok,t47214_ok,t47215_ok,t47216_ok,t47217_ok]
  decide +kernel
def t23643 : CertTree := (.branch false t47208 [(2,t47209),(4,t47210),(6,t47211),(9,t47212)])
theorem t23643_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,0,7,3,0] [] [] t23643 = true := by
  dsimp only [t23643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47208_ok,t47209_ok,t47210_ok,t47211_ok,t47212_ok]
  decide +kernel
def t23642 : CertTree := (.branch false t47203 [(2,t47204),(4,t47205),(7,t47206),(9,t47207)])
theorem t23642_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,7,0,3,0] [] [] t23642 = true := by
  dsimp only [t23642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47203_ok,t47204_ok,t47205_ok,t47206_ok,t47207_ok]
  decide +kernel
def t23641 : CertTree := (.branch false t47198 [(2,t47199),(6,t47200),(7,t47201),(9,t47202)])
theorem t23641_ok : checkTreeNode 11 72 8 [1,4,0,6,7,2,0,0,3,0] [] [] t23641 = true := by
  dsimp only [t23641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47198_ok,t47199_ok,t47200_ok,t47201_ok,t47202_ok]
  decide +kernel
def t23640 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t23640_ok : checkTreeNode 11 72 8 [1,4,7,6,0,2,0,0,3,0] [] [] t23640 = true := by
  decide +kernel
def t23639 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t23639_ok : checkTreeNode 11 72 8 [1,4,0,6,0,2,0,0,3,0] [7] [] t23639 = true := by
  decide +kernel
def t23492 : CertTree := (.conflictDup 6 8 8 10)
theorem t23492_ok : checkTreeNode 11 72 8 [1,0,0,0,0,2,3,7,6,4] [] [] t23492 = true := by
  decide +kernel
def t23491 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e7922082),(1667,p 0x1238a1082),(833,p 0x38a1082)] [])
theorem t23491_ok : checkTreeNode 11 72 8 [1,0,0,0,7,2,3,0,6,4] [] [] t23491 = true := by
  decide +kernel
def t23490 : CertTree := (.branch false t47002 [(1,t47003),(2,t47004),(4,t47005),(7,t47006)])
theorem t23490_ok : checkTreeNode 11 72 8 [1,0,0,7,0,2,3,0,6,4] [] [] t23490 = true := by
  dsimp only [t23490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47002_ok,t47003_ok,t47004_ok,t47005_ok,t47006_ok]
  decide +kernel
def t23489 : CertTree := (.branch false t46997 [(1,t46998),(3,t46999),(4,t47000),(7,t47001)])
theorem t23489_ok : checkTreeNode 11 72 8 [1,0,7,0,0,2,3,0,6,4] [] [] t23489 = true := by
  dsimp only [t23489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46997_ok,t46998_ok,t46999_ok,t47000_ok,t47001_ok]
  decide +kernel
def t23488 : CertTree := (.advance 0 2 t46996)
theorem t23488_ok : checkTreeNode 11 72 8 [1,7,0,0,0,2,3,0,6,4] [] [] t23488 = true := by
  dsimp only [t23488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46996_ok]
  decide +kernel
def t23487 : CertTree := (.dual 8 [(1,p 0xa94838841879a5922082),(1,p 0x842069238a1082)] [])
theorem t23487_ok : checkTreeNode 11 72 8 [1,0,0,0,0,2,3,0,6,4] [7] [] t23487 = true := by
  decide +kernel
def t23486 : CertTree := (.branch false t46991 [(1,t46992),(2,t46993),(4,t46994),(7,t46995)])
theorem t23486_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,3,0,7,4] [] [] t23486 = true := by
  dsimp only [t23486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46991_ok,t46992_ok,t46993_ok,t46994_ok,t46995_ok]
  decide +kernel
def t23485 : CertTree := (.dual 5000 [(156,p 0xa94940a49c524c4472906962882),(469,p 0xa94940a49c524c4472904922082)] [])
theorem t23485_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,3,7,0,4] [] [] t23485 = true := by
  decide +kernel
def t23484 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t23484_ok : checkTreeNode 11 72 8 [1,0,0,6,7,2,3,0,0,4] [] [] t23484 = true := by
  decide +kernel
def t23483 : CertTree := (.branch false t46986 [(1,t46987),(4,t46988),(7,t46989),(8,t46990)])
theorem t23483_ok : checkTreeNode 11 72 8 [1,0,7,6,0,2,3,0,0,4] [] [] t23483 = true := by
  dsimp only [t23483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46986_ok,t46987_ok,t46988_ok,t46989_ok,t46990_ok]
  decide +kernel
def t23482 : CertTree := (.advance 0 2 t46985)
theorem t23482_ok : checkTreeNode 11 72 8 [1,7,0,6,0,2,3,0,0,4] [] [] t23482 = true := by
  dsimp only [t23482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46985_ok]
  decide +kernel
def t23481 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t23481_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,3,0,0,4] [7] [] t23481 = true := by
  decide +kernel
def t9245 : CertTree := (.branch false t23639 [(2,t23640),(4,t23641),(6,t23642),(7,t23643),(9,t23644)])
theorem t9245_ok : checkTreeNode 11 72 7 [1,4,0,6,0,2,0,0,3,0] [] [] t9245 = true := by
  dsimp only [t9245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23639_ok,t23640_ok,t23641_ok,t23642_ok,t23643_ok,t23644_ok]
  decide +kernel
def t9244 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t9244_ok : checkTreeNode 11 72 7 [1,4,6,0,0,2,0,0,3,0] [] [] t9244 = true := by
  decide +kernel
def t9243 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t9243_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,0,0,3,0] [6] [] t9243 = true := by
  decide +kernel
def t9156 : CertTree := (.branch false t23487 [(1,t23488),(2,t23489),(3,t23490),(4,t23491),(7,t23492)])
theorem t9156_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,3,0,6,4] [] [] t9156 = true := by
  dsimp only [t9156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23487_ok,t23488_ok,t23489_ok,t23490_ok,t23491_ok,t23492_ok]
  decide +kernel
def t9155 : CertTree := (.dual 5000 [(156,p 0x15292814938a49889e6962882),(469,p 0x15292814938a49889e4922082)] [])
theorem t9155_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,3,6,0,4] [] [] t9155 = true := by
  decide +kernel
def t9154 : CertTree := (.dual 10001 [(304,p 0x1554a41c520c29052279e3882),(237,p 0x1554a41c520c29051e7922082),(168,p 0x1554a41c520c21051e48e1882),(507,p 0xaa2420e21061238e1882),(1115,p 0x29291238a1082)] [])
theorem t9154_ok : checkTreeNode 11 72 7 [1,0,0,0,6,2,3,0,0,4] [] [] t9154 = true := by
  decide +kernel
def t9153 : CertTree := (.branch false t23481 [(1,t23482),(2,t23483),(4,t23484),(7,t23485),(8,t23486)])
theorem t9153_ok : checkTreeNode 11 72 7 [1,0,0,6,0,2,3,0,0,4] [] [] t9153 = true := by
  dsimp only [t9153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23481_ok,t23482_ok,t23483_ok,t23484_ok,t23485_ok,t23486_ok]
  decide +kernel
end Pure11L72
