import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186584 : CertTree := (.conflictDup 6 8 8 11)
theorem t186584_ok : checkTreeNode 12 85 14 [1,2,8,0,4,12,7,13,6,9,5] [] [] t186584 = true := by
  decide +kernel
def t186583 : CertTree := (.conflictDup 1 4 4 7)
theorem t186583_ok : checkTreeNode 12 85 14 [1,2,8,13,4,12,7,0,6,9,5] [] [] t186583 = true := by
  decide +kernel
def t186582 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t186582_ok : checkTreeNode 12 85 14 [1,2,8,0,4,12,7,0,6,9,5] [13] [] t186582 = true := by
  decide +kernel
def t157750 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t157750_ok : checkTreeNode 12 85 13 [1,2,8,0,4,0,7,12,6,9,5] [] [] t157750 = true := by
  decide +kernel
def t157749 : CertTree := (.branch false t186582 [(3,t186583),(7,t186584)])
theorem t157749_ok : checkTreeNode 12 85 13 [1,2,8,0,4,12,7,0,6,9,5] [] [] t157749 = true := by
  dsimp only [t157749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186582_ok,t186583_ok,t186584_ok]
  decide +kernel
def t157748 : CertTree := (.conflictDup 2 4 8 11)
theorem t157748_ok : checkTreeNode 12 85 13 [1,2,8,12,4,0,7,0,6,9,5] [] [] t157748 = true := by
  decide +kernel
def t157747 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t157747_ok : checkTreeNode 12 85 13 [1,2,8,0,4,0,7,0,6,9,5] [12] [] t157747 = true := by
  decide +kernel
def t157746 : CertTree := (.conflictDup 4 7 7 10)
theorem t157746_ok : checkTreeNode 12 85 13 [1,2,0,10,4,7,12,6,9,8,5] [] [] t157746 = true := by
  decide +kernel
def t157745 : CertTree := (.conflictDup 2 4 8 11)
theorem t157745_ok : checkTreeNode 12 85 13 [1,2,12,10,4,7,0,6,9,8,5] [] [] t157745 = true := by
  decide +kernel
def t157744 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157744_ok : checkTreeNode 12 85 13 [1,2,0,10,4,7,0,6,9,8,5] [12] [] t157744 = true := by
  decide +kernel
def t117804 : CertTree := (.branch false t157747 [(3,t157748),(5,t157749),(7,t157750)])
theorem t117804_ok : checkTreeNode 12 85 12 [1,2,8,0,4,0,7,0,6,9,5] [] [] t117804 = true := by
  dsimp only [t117804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157747_ok,t157748_ok,t157749_ok,t157750_ok]
  decide +kernel
def t117803 : CertTree := (.branch false t157744 [(2,t157745),(6,t157746)])
theorem t117803_ok : checkTreeNode 12 85 12 [1,2,0,10,4,7,0,6,9,8,5] [] [] t117803 = true := by
  dsimp only [t117803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157744_ok,t157745_ok,t157746_ok]
  decide +kernel
def t79392 : CertTree := (.conflictDup 4 7 7 10)
theorem t79392_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,10,7,6,9,5] [] [] t79392 = true := by
  decide +kernel
def t79391 : CertTree := (.conflictDup 3 5 9 11)
theorem t79391_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,0,7,6,9,5] [] [] t79391 = true := by
  decide +kernel
def t79390 : CertTree := (.conflictDup 0 3 7 9)
theorem t79390_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,0,7,6,9,5] [] [] t79390 = true := by
  decide +kernel
def t79389 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79389_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,0,7,6,9,5] [10] [] t79389 = true := by
  decide +kernel
def t79388 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t79388_ok : checkTreeNode 12 85 11 [1,2,9,0,4,0,7,10,6,8,5] [] [] t79388 = true := by
  decide +kernel
def t79387 : CertTree := (.conflictDup 4 6 8 10)
theorem t79387_ok : checkTreeNode 12 85 11 [1,2,9,0,4,10,7,0,6,8,5] [] [] t79387 = true := by
  decide +kernel
def t79386 : CertTree := (.conflictDup 2 4 8 11)
theorem t79386_ok : checkTreeNode 12 85 11 [1,2,9,10,4,0,7,0,6,8,5] [] [] t79386 = true := by
  decide +kernel
def t79385 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t79385_ok : checkTreeNode 12 85 11 [1,2,9,0,4,0,7,0,6,8,5] [10] [] t79385 = true := by
  decide +kernel
def t79384 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79384_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,7,10,6,9,5] [] [] t79384 = true := by
  decide +kernel
def t79383 : CertTree := (.conflictDup 4 6 9 11)
theorem t79383_ok : checkTreeNode 12 85 11 [1,2,0,8,4,10,7,0,6,9,5] [] [] t79383 = true := by
  decide +kernel
def t79382 : CertTree := (.conflictDup 1 4 8 11)
theorem t79382_ok : checkTreeNode 12 85 11 [1,2,10,8,4,0,7,0,6,9,5] [] [] t79382 = true := by
  decide +kernel
def t79381 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79381_ok : checkTreeNode 12 85 11 [1,2,0,8,4,0,7,0,6,9,5] [10] [] t79381 = true := by
  decide +kernel
def t79380 : CertTree := (.advance 0 3 t117804)
theorem t79380_ok : checkTreeNode 12 85 11 [1,2,8,0,4,0,7,0,6,9,5] [] [] t79380 = true := by
  dsimp only [t79380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117804_ok]
  decide +kernel
def t79379 : CertTree := (.conflictDup 6 8 8 11)
theorem t79379_ok : checkTreeNode 12 85 11 [1,2,0,0,4,7,10,9,6,8,5] [] [] t79379 = true := by
  decide +kernel
def t79378 : CertTree := (.conflictDup 3 5 8 10)
theorem t79378_ok : checkTreeNode 12 85 11 [1,2,0,10,4,7,0,9,6,8,5] [] [] t79378 = true := by
  decide +kernel
def t79377 : CertTree := (.conflictDup 0 3 9 11)
theorem t79377_ok : checkTreeNode 12 85 11 [1,2,10,0,4,7,0,9,6,8,5] [] [] t79377 = true := by
  decide +kernel
def t79376 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79376_ok : checkTreeNode 12 85 11 [1,2,0,0,4,7,0,9,6,8,5] [10] [] t79376 = true := by
  decide +kernel
def t79375 : CertTree := (.conflictDup 6 8 8 11)
theorem t79375_ok : checkTreeNode 12 85 11 [1,2,0,7,4,0,10,9,6,8,5] [] [] t79375 = true := by
  decide +kernel
def t79374 : CertTree := (.conflictDup 4 6 8 10)
theorem t79374_ok : checkTreeNode 12 85 11 [1,2,0,7,4,10,0,9,6,8,5] [] [] t79374 = true := by
  decide +kernel
def t79373 : CertTree := (.conflictDup 0 3 9 11)
theorem t79373_ok : checkTreeNode 12 85 11 [1,2,10,7,4,0,0,9,6,8,5] [] [] t79373 = true := by
  decide +kernel
def t79372 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79372_ok : checkTreeNode 12 85 11 [1,2,0,7,4,0,0,9,6,8,5] [10] [] t79372 = true := by
  decide +kernel
def t79371 : CertTree := (.conflictDup 6 8 8 11)
theorem t79371_ok : checkTreeNode 12 85 11 [1,2,0,7,4,0,9,10,6,8,5] [] [] t79371 = true := by
  decide +kernel
def t79370 : CertTree := (.conflictDup 5 7 8 11)
theorem t79370_ok : checkTreeNode 12 85 11 [1,2,0,7,4,10,9,0,6,8,5] [] [] t79370 = true := by
  decide +kernel
def t79369 : CertTree := (.conflictDup 0 3 9 11)
theorem t79369_ok : checkTreeNode 12 85 11 [1,2,10,7,4,0,9,0,6,8,5] [] [] t79369 = true := by
  decide +kernel
def t79368 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79368_ok : checkTreeNode 12 85 11 [1,2,0,7,4,0,9,0,6,8,5] [10] [] t79368 = true := by
  decide +kernel
def t79367 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t79367_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,10,6,8,7,5] [] [] t79367 = true := by
  decide +kernel
def t79366 : CertTree := (.conflictDup 3 5 7 9)
theorem t79366_ok : checkTreeNode 12 85 11 [1,2,0,10,4,9,0,6,8,7,5] [] [] t79366 = true := by
  decide +kernel
def t79365 : CertTree := (.conflictDup 1 3 9 11)
theorem t79365_ok : checkTreeNode 12 85 11 [1,2,10,0,4,9,0,6,8,7,5] [] [] t79365 = true := by
  decide +kernel
def t79364 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79364_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,0,6,8,7,5] [10] [] t79364 = true := by
  decide +kernel
def t79363 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79363_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,10,6,8,7,5] [] [] t79363 = true := by
  decide +kernel
def t79362 : CertTree := (.conflictDup 4 6 7 9)
theorem t79362_ok : checkTreeNode 12 85 11 [1,2,0,9,4,10,0,6,8,7,5] [] [] t79362 = true := by
  decide +kernel
def t79361 : CertTree := (.conflictDup 1 3 9 11)
theorem t79361_ok : checkTreeNode 12 85 11 [1,2,10,9,4,0,0,6,8,7,5] [] [] t79361 = true := by
  decide +kernel
def t79360 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79360_ok : checkTreeNode 12 85 11 [1,2,0,9,4,0,0,6,8,7,5] [10] [] t79360 = true := by
  decide +kernel
def t79359 : CertTree := (.conflictDup 5 7 8 10)
theorem t79359_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,8,6,10,7,5] [] [] t79359 = true := by
  decide +kernel
def t79358 : CertTree := (.conflictDup 3 5 6 8)
theorem t79358_ok : checkTreeNode 12 85 11 [1,2,0,10,4,9,8,6,0,7,5] [] [] t79358 = true := by
  decide +kernel
def t79357 : CertTree := (.conflictDup 1 3 9 11)
theorem t79357_ok : checkTreeNode 12 85 11 [1,2,10,0,4,9,8,6,0,7,5] [] [] t79357 = true := by
  decide +kernel
def t79356 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79356_ok : checkTreeNode 12 85 11 [1,2,0,0,4,9,8,6,0,7,5] [10] [] t79356 = true := by
  decide +kernel
def t79355 : CertTree := (.conflictDup 6 8 8 10)
theorem t79355_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,10,6,7,9,5] [] [] t79355 = true := by
  decide +kernel
def t79354 : CertTree := (.conflictDup 3 5 9 11)
theorem t79354_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,0,6,7,9,5] [] [] t79354 = true := by
  decide +kernel
def t79353 : CertTree := (.conflictDup 0 3 7 9)
theorem t79353_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,0,6,7,9,5] [] [] t79353 = true := by
  decide +kernel
def t79352 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79352_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,0,6,7,9,5] [10] [] t79352 = true := by
  decide +kernel
def t79351 : CertTree := (.conflictDup 5 7 8 10)
theorem t79351_ok : checkTreeNode 12 85 11 [1,2,0,0,4,7,10,6,9,8,5] [] [] t79351 = true := by
  decide +kernel
def t79350 : CertTree := (.advance 4 6 t117803)
theorem t79350_ok : checkTreeNode 12 85 11 [1,2,0,10,4,7,0,6,9,8,5] [] [] t79350 = true := by
  dsimp only [t79350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117803_ok]
  decide +kernel
def t79349 : CertTree := (.conflictDup 0 3 9 11)
theorem t79349_ok : checkTreeNode 12 85 11 [1,2,10,0,4,7,0,6,9,8,5] [] [] t79349 = true := by
  decide +kernel
def t79348 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79348_ok : checkTreeNode 12 85 11 [1,2,0,0,4,7,0,6,9,8,5] [10] [] t79348 = true := by
  decide +kernel
def t43525 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t43525_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,9,8,6,7,5] [] [] t43525 = true := by
  decide +kernel
def t43524 : CertTree := (.conflictDup 4 6 8 10)
theorem t43524_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,0,8,6,7,5] [] [] t43524 = true := by
  decide +kernel
def t43523 : CertTree := (.conflictDup 3 5 8 10)
theorem t43523_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,0,8,6,7,5] [] [] t43523 = true := by
  decide +kernel
def t43522 : CertTree := (.conflictDup 0 3 9 11)
theorem t43522_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,0,8,6,7,5] [] [] t43522 = true := by
  decide +kernel
def t43521 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t43521_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,0,8,6,7,5] [9] [] t43521 = true := by
  decide +kernel
def t43520 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t43520_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,9,6,7,5] [] [] t43520 = true := by
  decide +kernel
def t43519 : CertTree := (.conflictDup 4 6 8 10)
theorem t43519_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,8,0,6,7,5] [] [] t43519 = true := by
  decide +kernel
def t43518 : CertTree := (.conflictDup 3 5 8 10)
theorem t43518_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,8,0,6,7,5] [] [] t43518 = true := by
  decide +kernel
def t43517 : CertTree := (.conflictDup 0 3 9 11)
theorem t43517_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,8,0,6,7,5] [] [] t43517 = true := by
  decide +kernel
def t43516 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43516_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,0,6,7,5] [9] [] t43516 = true := by
  decide +kernel
def t43515 : CertTree := (.branch false t79389 [(2,t79390),(3,t79391),(6,t79392)])
theorem t43515_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,7,6,9,5] [] [] t43515 = true := by
  dsimp only [t43515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79389_ok,t79390_ok,t79391_ok,t79392_ok]
  decide +kernel
def t43514 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43514_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,9,7,6,0,5] [] [] t43514 = true := by
  decide +kernel
def t43513 : CertTree := (.conflictDup 3 5 7 9)
theorem t43513_ok : checkTreeNode 12 85 10 [1,2,0,9,4,8,0,7,6,0,5] [] [] t43513 = true := by
  decide +kernel
def t43512 : CertTree := (.conflictDup 0 3 4 6)
theorem t43512_ok : checkTreeNode 12 85 10 [1,2,9,0,4,8,0,7,6,0,5] [] [] t43512 = true := by
  decide +kernel
def t43511 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43511_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,7,6,0,5] [9] [] t43511 = true := by
  decide +kernel
def t43510 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t43510_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,9,6,8,5] [] [] t43510 = true := by
  decide +kernel
def t43509 : CertTree := (.conflictDup 4 6 9 11)
theorem t43509_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,7,0,6,8,5] [] [] t43509 = true := by
  decide +kernel
def t43508 : CertTree := (.conflictDup 3 5 9 11)
theorem t43508_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,7,0,6,8,5] [] [] t43508 = true := by
  decide +kernel
def t43507 : CertTree := (.branch false t79385 [(3,t79386),(5,t79387),(7,t79388)])
theorem t43507_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,7,0,6,8,5] [] [] t43507 = true := by
  dsimp only [t43507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79385_ok,t79386_ok,t79387_ok,t79388_ok]
  decide +kernel
def t43506 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43506_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,7,0,6,8,5] [9] [] t43506 = true := by
  decide +kernel
def t43505 : CertTree := (.conflictDup 5 7 8 10)
theorem t43505_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,7,0,6,9,5] [] [] t43505 = true := by
  decide +kernel
def t43504 : CertTree := (.conflictDup 5 7 7 9)
theorem t43504_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,7,9,6,0,5] [] [] t43504 = true := by
  decide +kernel
def t43503 : CertTree := (.dual 20 [(1,p 0x5cb524b9683894184a0a34618828c2),(1,p 0x5cb524b928388418420a2c518828c2),(6,p 0x5294)] [])
theorem t43503_ok : checkTreeNode 12 85 10 [1,2,0,9,4,8,7,0,6,0,5] [] [] t43503 = true := by
  decide +kernel
def t43502 : CertTree := (.conflictDup 0 3 4 6)
theorem t43502_ok : checkTreeNode 12 85 10 [1,2,9,0,4,8,7,0,6,0,5] [] [] t43502 = true := by
  decide +kernel
def t43501 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t43501_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,7,0,6,0,5] [9] [] t43501 = true := by
  decide +kernel
def t43500 : CertTree := (.branch false t79381 [(2,t79382),(5,t79383),(7,t79384)])
theorem t43500_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,7,0,6,9,5] [] [] t43500 = true := by
  dsimp only [t43500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79381_ok,t79382_ok,t79383_ok,t79384_ok]
  decide +kernel
def t43499 : CertTree := (.dual 20 [(1,p 0xb96a48b5205a8e4c9314398834618828c2),(1,p 0x5cb5245a9044831439882c518828c2),(6,p 0x5294)] [])
theorem t43499_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,7,9,6,0,5] [] [] t43499 = true := by
  decide +kernel
def t43498 : CertTree := (.dual 20 [(1,p 0x5cb524b9683894184a0a34618828c2),(1,p 0x5cb524b928388418420a2c518828c2),(6,p 0x5294)] [])
theorem t43498_ok : checkTreeNode 12 85 10 [1,2,0,8,4,9,7,0,6,0,5] [] [] t43498 = true := by
  decide +kernel
def t43497 : CertTree := (.conflictDup 0 3 3 5)
theorem t43497_ok : checkTreeNode 12 85 10 [1,2,9,8,4,0,7,0,6,0,5] [] [] t43497 = true := by
  decide +kernel
def t43496 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t43496_ok : checkTreeNode 12 85 10 [1,2,0,8,4,0,7,0,6,0,5] [9] [] t43496 = true := by
  decide +kernel
def t43495 : CertTree := (.advance 1 3 t79380)
theorem t43495_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,7,0,6,9,5] [] [] t43495 = true := by
  dsimp only [t43495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79380_ok]
  decide +kernel
def t43494 : CertTree := (.dual 20 [(2,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0x2e5a923c63142908)] [])
theorem t43494_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,7,9,6,0,5] [] [] t43494 = true := by
  decide +kernel
def t43493 : CertTree := (.dual 9998 [(769,p 0xb96a4972d0712830941478c41862083102),(769,p 0xa5284210),(3077,p 0x5294)] [])
theorem t43493_ok : checkTreeNode 12 85 10 [1,2,8,0,4,9,7,0,6,0,5] [] [] t43493 = true := by
  decide +kernel
def t43492 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t43492_ok : checkTreeNode 12 85 10 [1,2,8,9,4,0,7,0,6,0,5] [] [] t43492 = true := by
  decide +kernel
def t43491 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t43491_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,7,0,6,0,5] [9] [] t43491 = true := by
  decide +kernel
def t43490 : CertTree := (.branch false t79376 [(2,t79377),(3,t79378),(6,t79379)])
theorem t43490_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,0,9,6,8,5] [] [] t43490 = true := by
  dsimp only [t43490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79376_ok,t79377_ok,t79378_ok,t79379_ok]
  decide +kernel
def t43489 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t43489_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,9,0,6,8,5] [] [] t43489 = true := by
  decide +kernel
def t43488 : CertTree := (.conflictDup 3 5 9 11)
theorem t43488_ok : checkTreeNode 12 85 10 [1,2,0,9,4,7,0,0,6,8,5] [] [] t43488 = true := by
  decide +kernel
def t43487 : CertTree := (.conflictDup 1 3 4 6)
theorem t43487_ok : checkTreeNode 12 85 10 [1,2,9,0,4,7,0,0,6,8,5] [] [] t43487 = true := by
  decide +kernel
def t43486 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t43486_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,0,0,6,8,5] [9] [] t43486 = true := by
  decide +kernel
def t43485 : CertTree := (.conflictDup 7 9 9 11)
theorem t43485_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,0,8,6,9,5] [] [] t43485 = true := by
  decide +kernel
def t43484 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43484_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,9,8,6,0,5] [] [] t43484 = true := by
  decide +kernel
def t43483 : CertTree := (.dual 9997 [(833,p 0xb96a48b520a92730939439c834618830c2),(834,p 0xb52839ce)] [])
theorem t43483_ok : checkTreeNode 12 85 10 [1,2,0,9,4,7,0,8,6,0,5] [] [] t43483 = true := by
  decide +kernel
def t43482 : CertTree := (.conflictDup 1 3 4 6)
theorem t43482_ok : checkTreeNode 12 85 10 [1,2,9,0,4,7,0,8,6,0,5] [] [] t43482 = true := by
  decide +kernel
def t43481 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43481_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,0,8,6,0,5] [9] [] t43481 = true := by
  decide +kernel
def t43480 : CertTree := (.branch false t79372 [(2,t79373),(5,t79374),(6,t79375)])
theorem t43480_ok : checkTreeNode 12 85 10 [1,2,0,7,4,0,0,9,6,8,5] [] [] t43480 = true := by
  dsimp only [t43480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79372_ok,t79373_ok,t79374_ok,t79375_ok]
  decide +kernel
def t43479 : CertTree := (.branch false t79368 [(2,t79369),(5,t79370),(7,t79371)])
theorem t43479_ok : checkTreeNode 12 85 10 [1,2,0,7,4,0,9,0,6,8,5] [] [] t43479 = true := by
  dsimp only [t43479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79368_ok,t79369_ok,t79370_ok,t79371_ok]
  decide +kernel
def t43478 : CertTree := (.conflictDup 4 6 9 11)
theorem t43478_ok : checkTreeNode 12 85 10 [1,2,0,7,4,9,0,0,6,8,5] [] [] t43478 = true := by
  decide +kernel
def t43477 : CertTree := (.conflictDup 0 4 8 11)
theorem t43477_ok : checkTreeNode 12 85 10 [1,2,9,7,4,0,0,0,6,8,5] [] [] t43477 = true := by
  decide +kernel
def t43476 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t43476_ok : checkTreeNode 12 85 10 [1,2,0,7,4,0,0,0,6,8,5] [9] [] t43476 = true := by
  decide +kernel
def t43475 : CertTree := (.conflictDup 6 8 8 10)
theorem t43475_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,9,6,8,7,5] [] [] t43475 = true := by
  decide +kernel
def t43474 : CertTree := (.branch false t79364 [(2,t79365),(3,t79366),(6,t79367)])
theorem t43474_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,0,6,8,7,5] [] [] t43474 = true := by
  dsimp only [t43474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79364_ok,t79365_ok,t79366_ok,t79367_ok]
  decide +kernel
def t43473 : CertTree := (.branch false t79360 [(2,t79361),(5,t79362),(6,t79363)])
theorem t43473_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,0,6,8,7,5] [] [] t43473 = true := by
  dsimp only [t43473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79360_ok,t79361_ok,t79362_ok,t79363_ok]
  decide +kernel
def t43472 : CertTree := (.conflictDup 0 3 9 11)
theorem t43472_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,0,6,8,7,5] [] [] t43472 = true := by
  decide +kernel
def t43471 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t43471_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,0,6,8,7,5] [9] [] t43471 = true := by
  decide +kernel
def t43470 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t43470_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,6,9,7,5] [] [] t43470 = true := by
  decide +kernel
def t43469 : CertTree := (.branch false t79356 [(2,t79357),(3,t79358),(8,t79359)])
theorem t43469_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,8,6,0,7,5] [] [] t43469 = true := by
  dsimp only [t43469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79356_ok,t79357_ok,t79358_ok,t79359_ok]
  decide +kernel
def t43468 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43468_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,8,6,0,7,5] [] [] t43468 = true := by
  decide +kernel
def t43467 : CertTree := (.conflictDup 0 3 9 11)
theorem t43467_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,8,6,0,7,5] [] [] t43467 = true := by
  decide +kernel
def t43466 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t43466_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,8,6,0,7,5] [9] [] t43466 = true := by
  decide +kernel
def t43465 : CertTree := (.branch false t79352 [(2,t79353),(3,t79354),(6,t79355)])
theorem t43465_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,6,7,9,5] [] [] t43465 = true := by
  dsimp only [t43465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79352_ok,t79353_ok,t79354_ok,t79355_ok]
  decide +kernel
def t43464 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43464_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,9,6,7,0,5] [] [] t43464 = true := by
  decide +kernel
def t43463 : CertTree := (.conflictDup 3 5 7 9)
theorem t43463_ok : checkTreeNode 12 85 10 [1,2,0,9,4,8,0,6,7,0,5] [] [] t43463 = true := by
  decide +kernel
def t43462 : CertTree := (.conflictDup 0 3 4 6)
theorem t43462_ok : checkTreeNode 12 85 10 [1,2,9,0,4,8,0,6,7,0,5] [] [] t43462 = true := by
  decide +kernel
def t43461 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43461_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,6,7,0,5] [9] [] t43461 = true := by
  decide +kernel
def t43460 : CertTree := (.branch false t79348 [(2,t79349),(3,t79350),(6,t79351)])
theorem t43460_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,0,6,9,8,5] [] [] t43460 = true := by
  dsimp only [t43460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79348_ok,t79349_ok,t79350_ok,t79351_ok]
  decide +kernel
def t43459 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t43459_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,9,6,0,8,5] [] [] t43459 = true := by
  decide +kernel
def t43458 : CertTree := (.conflictDup 3 5 9 11)
theorem t43458_ok : checkTreeNode 12 85 10 [1,2,0,9,4,7,0,6,0,8,5] [] [] t43458 = true := by
  decide +kernel
def t43457 : CertTree := (.conflictDup 1 3 4 6)
theorem t43457_ok : checkTreeNode 12 85 10 [1,2,9,0,4,7,0,6,0,8,5] [] [] t43457 = true := by
  decide +kernel
def t43456 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43456_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,0,6,0,8,5] [9] [] t43456 = true := by
  decide +kernel
def t43455 : CertTree := (.conflictDup 7 9 9 11)
theorem t43455_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,0,6,8,9,5] [] [] t43455 = true := by
  decide +kernel
def t43454 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43454_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,9,6,8,0,5] [] [] t43454 = true := by
  decide +kernel
def t43453 : CertTree := (.dual 42 [(1,p 0xb96a48b520b92730839439c834618830c2),(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0xb96a48b520992730839439c834518828c2)] [])
theorem t43453_ok : checkTreeNode 12 85 10 [1,2,0,9,4,7,0,6,8,0,5] [] [] t43453 = true := by
  decide +kernel
def t43452 : CertTree := (.conflictDup 1 3 4 6)
theorem t43452_ok : checkTreeNode 12 85 10 [1,2,9,0,4,7,0,6,8,0,5] [] [] t43452 = true := by
  decide +kernel
def t43451 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43451_ok : checkTreeNode 12 85 10 [1,2,0,0,4,7,0,6,8,0,5] [9] [] t43451 = true := by
  decide +kernel
def t21932 : CertTree := (.branch false t43521 [(2,t43522),(3,t43523),(5,t43524),(6,t43525)])
theorem t21932_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,8,6,7,5] [] [] t21932 = true := by
  dsimp only [t21932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43521_ok,t43522_ok,t43523_ok,t43524_ok,t43525_ok]
  decide +kernel
def t21931 : CertTree := (.branch false t43516 [(2,t43517),(3,t43518),(5,t43519),(7,t43520)])
theorem t21931_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,0,6,7,5] [] [] t21931 = true := by
  dsimp only [t21931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43516_ok,t43517_ok,t43518_ok,t43519_ok,t43520_ok]
  decide +kernel
def t21930 : CertTree := (.conflictDup 4 6 9 11)
theorem t21930_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,0,6,7,5] [] [] t21930 = true := by
  decide +kernel
def t21929 : CertTree := (.conflictDup 3 5 9 11)
theorem t21929_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,0,6,7,5] [] [] t21929 = true := by
  decide +kernel
def t21928 : CertTree := (.dual 4 [(1,p 0x4d13463142908),(1,p 0x44f3463142908),(1,p 0x39ce)] [])
theorem t21928_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,0,6,7,5] [] [] t21928 = true := by
  decide +kernel
def t21927 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21927_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,0,6,7,5] [8] [] t21927 = true := by
  decide +kernel
def t21926 : CertTree := (.conflictDup 7 9 9 11)
theorem t21926_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,7,6,8,5] [] [] t21926 = true := by
  decide +kernel
def t21925 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t21925_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,7,6,0,5] [] [] t21925 = true := by
  decide +kernel
def t21924 : CertTree := (.branch false t43511 [(2,t43512),(3,t43513),(6,t43514),(9,t43515)])
theorem t21924_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,7,6,0,5] [] [] t21924 = true := by
  dsimp only [t21924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43511_ok,t43512_ok,t43513_ok,t43514_ok,t43515_ok]
  decide +kernel
def t21923 : CertTree := (.dual 9999 [(833,p 0x172d4916a4154c831439882c518828c2),(278,p 0x172d4916a41344731431882c518828c2),(833,p 0xa528318c)] [])
theorem t21923_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,7,6,0,5] [] [] t21923 = true := by
  decide +kernel
def t21922 : CertTree := (.dual 10002 [(313,p 0x172d4916a4154c831468a41852082902),(937,p 0x172d4916a41344731468a41842082102),(625,p 0xb94a4913463142108),(313,p 0xa52879a318a)] [])
theorem t21922_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,7,6,0,5] [] [] t21922 = true := by
  decide +kernel
def t21921 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t21921_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,7,6,0,5] [8] [] t21921 = true := by
  decide +kernel
def t21920 : CertTree := (.branch false t43506 [(2,t43507),(3,t43508),(5,t43509),(7,t43510)])
theorem t21920_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,0,6,8,5] [] [] t21920 = true := by
  dsimp only [t21920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43506_ok,t43507_ok,t43508_ok,t43509_ok,t43510_ok]
  decide +kernel
def t21919 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t21919_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,8,6,0,5] [] [] t21919 = true := by
  decide +kernel
def t21918 : CertTree := (.branch false t43501 [(2,t43502),(3,t43503),(7,t43504),(9,t43505)])
theorem t21918_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,7,0,6,0,5] [] [] t21918 = true := by
  dsimp only [t21918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43501_ok,t43502_ok,t43503_ok,t43504_ok,t43505_ok]
  decide +kernel
def t21917 : CertTree := (.branch false t43496 [(2,t43497),(5,t43498),(7,t43499),(9,t43500)])
theorem t21917_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,7,0,6,0,5] [] [] t21917 = true := by
  dsimp only [t21917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43496_ok,t43497_ok,t43498_ok,t43499_ok,t43500_ok]
  decide +kernel
def t21916 : CertTree := (.branch false t43491 [(3,t43492),(5,t43493),(7,t43494),(9,t43495)])
theorem t21916_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,7,0,6,0,5] [] [] t21916 = true := by
  dsimp only [t21916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43491_ok,t43492_ok,t43493_ok,t43494_ok,t43495_ok]
  decide +kernel
def t21915 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21915_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,0,6,0,5] [8] [] t21915 = true := by
  decide +kernel
def t21914 : CertTree := (.branch false t43486 [(2,t43487),(3,t43488),(6,t43489),(7,t43490)])
theorem t21914_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,0,0,6,8,5] [] [] t21914 = true := by
  dsimp only [t21914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43486_ok,t43487_ok,t43488_ok,t43489_ok,t43490_ok]
  decide +kernel
def t21913 : CertTree := (.branch false t43481 [(2,t43482),(3,t43483),(6,t43484),(9,t43485)])
theorem t21913_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,0,8,6,0,5] [] [] t21913 = true := by
  dsimp only [t21913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43481_ok,t43482_ok,t43483_ok,t43484_ok,t43485_ok]
  decide +kernel
def t21912 : CertTree := (.dual 10003 [(208,p 0x172d492e5a0e290612828f34618830c2),(209,p 0x172d492e520e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t21912_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,8,0,6,0,5] [] [] t21912 = true := by
  decide +kernel
def t21911 : CertTree := (.dual 9997 [(833,p 0x172d492ea92730939439c834618830c2),(834,p 0x2d4a2239ce)] [])
theorem t21911_ok : checkTreeNode 12 85 9 [1,2,0,8,4,7,0,0,6,0,5] [] [] t21911 = true := by
  decide +kernel
def t21910 : CertTree := (.conflictDup 0 3 4 6)
theorem t21910_ok : checkTreeNode 12 85 9 [1,2,8,0,4,7,0,0,6,0,5] [] [] t21910 = true := by
  decide +kernel
def t21909 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t21909_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,0,0,6,0,5] [8] [] t21909 = true := by
  decide +kernel
def t21908 : CertTree := (.branch false t43476 [(2,t43477),(5,t43478),(6,t43479),(7,t43480)])
theorem t21908_ok : checkTreeNode 12 85 9 [1,2,0,7,4,0,0,0,6,8,5] [] [] t21908 = true := by
  dsimp only [t21908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43476_ok,t43477_ok,t43478_ok,t43479_ok,t43480_ok]
  decide +kernel
def t21907 : CertTree := (.dual 10 [(1,p 0x172d4916a4154c8314398834518828c2)] [])
theorem t21907_ok : checkTreeNode 12 85 9 [1,2,0,7,4,0,0,8,6,0,5] [] [] t21907 = true := by
  decide +kernel
def t21906 : CertTree := (.dual 9999 [(833,p 0x172d492e520e4c831439882c518828c2),(278,p 0x172d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] [])
theorem t21906_ok : checkTreeNode 12 85 9 [1,2,0,7,4,0,8,0,6,0,5] [] [] t21906 = true := by
  decide +kernel
def t21905 : CertTree := (.dual 21 [(1,p 0x172d492eb94730939441c834618830c2),(1,p 0x172d492e990730739439c82c518828c2)] [])
theorem t21905_ok : checkTreeNode 12 85 9 [1,2,0,7,4,8,0,0,6,0,5] [] [] t21905 = true := by
  decide +kernel
def t21904 : CertTree := (.conflictDup 0 3 3 5)
theorem t21904_ok : checkTreeNode 12 85 9 [1,2,8,7,4,0,0,0,6,0,5] [] [] t21904 = true := by
  decide +kernel
def t21903 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t21903_ok : checkTreeNode 12 85 9 [1,2,0,7,4,0,0,0,6,0,5] [8] [] t21903 = true := by
  decide +kernel
def t21902 : CertTree := (.branch false t43471 [(2,t43472),(3,t43473),(5,t43474),(6,t43475)])
theorem t21902_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,6,8,7,5] [] [] t21902 = true := by
  dsimp only [t21902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43471_ok,t43472_ok,t43473_ok,t43474_ok,t43475_ok]
  decide +kernel
def t21901 : CertTree := (.branch false t43466 [(2,t43467),(3,t43468),(5,t43469),(8,t43470)])
theorem t21901_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,6,0,7,5] [] [] t21901 = true := by
  dsimp only [t21901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43466_ok,t43467_ok,t43468_ok,t43469_ok,t43470_ok]
  decide +kernel
def t21900 : CertTree := (.conflictDup 4 6 9 11)
theorem t21900_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,6,0,7,5] [] [] t21900 = true := by
  decide +kernel
def t21899 : CertTree := (.conflictDup 3 5 9 11)
theorem t21899_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,6,0,7,5] [] [] t21899 = true := by
  decide +kernel
def t21898 : CertTree := (.dual 9 [(1,p 0xb96941344831468a41852082902),(2,p 0x25291e318c)] [])
theorem t21898_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,6,0,7,5] [] [] t21898 = true := by
  decide +kernel
def t21897 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t21897_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,6,0,7,5] [8] [] t21897 = true := by
  decide +kernel
def t21896 : CertTree := (.conflictDup 7 9 9 11)
theorem t21896_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,6,7,8,5] [] [] t21896 = true := by
  decide +kernel
def t21895 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t21895_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,6,7,0,5] [] [] t21895 = true := by
  decide +kernel
def t21894 : CertTree := (.branch false t43461 [(2,t43462),(3,t43463),(6,t43464),(9,t43465)])
theorem t21894_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,6,7,0,5] [] [] t21894 = true := by
  dsimp only [t21894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43461_ok,t43462_ok,t43463_ok,t43464_ok,t43465_ok]
  decide +kernel
def t21893 : CertTree := (.dual 10 [(1,p 0x172d4916a4154c8314398834518828c2)] [])
theorem t21893_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,6,7,0,5] [] [] t21893 = true := by
  decide +kernel
def t21892 : CertTree := (.dual 10002 [(313,p 0x172d4916a4154c831468a41852082902),(937,p 0x172d4916a41344731468a41842082102),(625,p 0xb94a4913463142108),(313,p 0xa52879a318a)] [])
theorem t21892_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,6,7,0,5] [] [] t21892 = true := by
  decide +kernel
def t21891 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t21891_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,6,7,0,5] [8] [] t21891 = true := by
  decide +kernel
def t21890 : CertTree := (.conflictDup 6 8 9 11)
theorem t21890_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,6,0,8,5] [] [] t21890 = true := by
  decide +kernel
def t21889 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t21889_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,6,8,0,5] [] [] t21889 = true := by
  decide +kernel
def t21888 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t21888_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,7,6,0,0,5] [] [] t21888 = true := by
  decide +kernel
def t21887 : CertTree := (.dual 42 [(3,p 0x175cb4a05a4e4c9314398834518828c2),(1,p 0x175cb4a0524e44831431882c518828c2),(1,p 0x1725291a318a1c318818c2)] [])
theorem t21887_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,7,6,0,0,5] [] [] t21887 = true := by
  decide +kernel
def t21886 : CertTree := (.dual 9999 [(435,p 0x175cb4a05a4e4c831478c41852082902),(543,p 0x175cb4a05a4e44831468a41852082902),(326,p 0x2e4a523463142108),(435,p 0x1725291a318a),(326,p 0xb528318c)] [])
theorem t21886_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,7,6,0,0,5] [] [] t21886 = true := by
  decide +kernel
def t21885 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t21885_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,7,6,0,0,5] [8] [] t21885 = true := by
  decide +kernel
def t21884 : CertTree := (.branch false t43456 [(2,t43457),(3,t43458),(6,t43459),(8,t43460)])
theorem t21884_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,0,6,0,8,5] [] [] t21884 = true := by
  dsimp only [t21884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43456_ok,t43457_ok,t43458_ok,t43459_ok,t43460_ok]
  decide +kernel
def t21883 : CertTree := (.branch false t43451 [(2,t43452),(3,t43453),(6,t43454),(9,t43455)])
theorem t21883_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,0,6,8,0,5] [] [] t21883 = true := by
  dsimp only [t21883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43451_ok,t43452_ok,t43453_ok,t43454_ok,t43455_ok]
  decide +kernel
def t21882 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t21882_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,8,6,0,0,5] [] [] t21882 = true := by
  decide +kernel
def t21881 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(2500,p 0x2a4a52)] [])
theorem t21881_ok : checkTreeNode 12 85 9 [1,2,0,8,4,7,0,6,0,0,5] [] [] t21881 = true := by
  decide +kernel
def t21880 : CertTree := (.conflictDup 0 3 4 6)
theorem t21880_ok : checkTreeNode 12 85 9 [1,2,8,0,4,7,0,6,0,0,5] [] [] t21880 = true := by
  decide +kernel
def t21879 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t21879_ok : checkTreeNode 12 85 9 [1,2,0,0,4,7,0,6,0,0,5] [8] [] t21879 = true := by
  decide +kernel
def t10594 : CertTree := (.branch false t21927 [(2,t21928),(3,t21929),(5,t21930),(6,t21931),(7,t21932)])
theorem t10594_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,6,7,5] [] [] t10594 = true := by
  dsimp only [t10594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21927_ok,t21928_ok,t21929_ok,t21930_ok,t21931_ok,t21932_ok]
  decide +kernel
def t10593 : CertTree := (.branch false t21921 [(2,t21922),(3,t21923),(5,t21924),(6,t21925),(9,t21926)])
theorem t10593_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,7,6,0,5] [] [] t10593 = true := by
  dsimp only [t10593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21921_ok,t21922_ok,t21923_ok,t21924_ok,t21925_ok,t21926_ok]
  decide +kernel
def t10592 : CertTree := (.branch false t21915 [(2,t21916),(3,t21917),(5,t21918),(7,t21919),(9,t21920)])
theorem t10592_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,7,0,6,0,5] [] [] t10592 = true := by
  dsimp only [t10592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21915_ok,t21916_ok,t21917_ok,t21918_ok,t21919_ok,t21920_ok]
  decide +kernel
def t10591 : CertTree := (.branch false t21909 [(2,t21910),(3,t21911),(6,t21912),(7,t21913),(9,t21914)])
theorem t10591_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,0,0,6,0,5] [] [] t10591 = true := by
  dsimp only [t10591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21909_ok,t21910_ok,t21911_ok,t21912_ok,t21913_ok,t21914_ok]
  decide +kernel
def t10590 : CertTree := (.branch false t21903 [(2,t21904),(5,t21905),(6,t21906),(7,t21907),(9,t21908)])
theorem t10590_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,0,0,6,0,5] [] [] t10590 = true := by
  dsimp only [t10590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21903_ok,t21904_ok,t21905_ok,t21906_ok,t21907_ok,t21908_ok]
  decide +kernel
def t10589 : CertTree := (.dual 10000 [(1111,p 0x2e5a925533c731468a41852082902),(4445,p 0xa52889e318c)] [])
theorem t10589_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,0,0,6,0,5] [] [] t10589 = true := by
  decide +kernel
def t10588 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t10588_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,0,6,0,5] [7] [] t10588 = true := by
  decide +kernel
def t10587 : CertTree := (.branch false t21897 [(2,t21898),(3,t21899),(5,t21900),(6,t21901),(8,t21902)])
theorem t10587_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,6,0,7,5] [] [] t10587 = true := by
  dsimp only [t10587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21897_ok,t21898_ok,t21899_ok,t21900_ok,t21901_ok,t21902_ok]
  decide +kernel
def t10586 : CertTree := (.branch false t21891 [(2,t21892),(3,t21893),(5,t21894),(6,t21895),(9,t21896)])
theorem t10586_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,6,7,0,5] [] [] t10586 = true := by
  dsimp only [t10586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21891_ok,t21892_ok,t21893_ok,t21894_ok,t21895_ok,t21896_ok]
  decide +kernel
def t10585 : CertTree := (.branch false t21885 [(2,t21886),(3,t21887),(5,t21888),(8,t21889),(9,t21890)])
theorem t10585_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,7,6,0,0,5] [] [] t10585 = true := by
  dsimp only [t10585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21885_ok,t21886_ok,t21887_ok,t21888_ok,t21889_ok,t21890_ok]
  decide +kernel
def t10584 : CertTree := (.branch false t21879 [(2,t21880),(3,t21881),(6,t21882),(8,t21883),(9,t21884)])
theorem t10584_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,0,6,0,0,5] [] [] t10584 = true := by
  dsimp only [t10584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21879_ok,t21880_ok,t21881_ok,t21882_ok,t21883_ok,t21884_ok]
  decide +kernel
def t10583 : CertTree := (.dual 9 [(1,p 0x2eb96941544831439882c518828c2),(1,p 0x5494a4318c)] [])
theorem t10583_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,0,6,0,0,5] [] [] t10583 = true := by
  decide +kernel
def t10582 : CertTree := (.dual 9 [(1,p 0x2eb96941544831468a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t10582_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,0,6,0,0,5] [] [] t10582 = true := by
  decide +kernel
def t10581 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t10581_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,6,0,0,5] [7] [] t10581 = true := by
  decide +kernel
def t4322 : CertTree := (.branch false t10588 [(2,t10589),(3,t10590),(5,t10591),(6,t10592),(7,t10593),(9,t10594)])
theorem t4322_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,0,6,0,5] [] [] t4322 = true := by
  dsimp only [t4322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10588_ok,t10589_ok,t10590_ok,t10591_ok,t10592_ok,t10593_ok,t10594_ok]
  decide +kernel
def t4321 : CertTree := (.branch false t10581 [(2,t10582),(3,t10583),(5,t10584),(6,t10585),(8,t10586),(9,t10587)])
theorem t4321_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,6,0,0,5] [] [] t4321 = true := by
  dsimp only [t4321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10581_ok,t10582_ok,t10583_ok,t10584_ok,t10585_ok,t10586_ok,t10587_ok]
  decide +kernel
end Pure12L85
