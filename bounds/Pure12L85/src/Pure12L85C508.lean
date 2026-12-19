import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188971 : CertTree := (.conflictDup 6 8 8 10)
theorem t188971_ok : checkTreeNode 12 85 14 [1,3,0,6,10,9,2,13,8,7,5] [] [] t188971 = true := by
  decide +kernel
def t188970 : CertTree := (.conflictDup 2 4 4 6)
theorem t188970_ok : checkTreeNode 12 85 14 [1,3,13,6,10,9,2,0,8,7,5] [] [] t188970 = true := by
  decide +kernel
def t188969 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188969_ok : checkTreeNode 12 85 14 [1,3,0,6,10,9,2,0,8,7,5] [13] [] t188969 = true := by
  decide +kernel
def t162328 : CertTree := (.branch false t188969 [(2,t188970),(7,t188971)])
theorem t162328_ok : checkTreeNode 12 85 13 [1,3,0,6,10,9,2,0,8,7,5] [] [] t162328 = true := by
  dsimp only [t162328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188969_ok,t188970_ok,t188971_ok]
  decide +kernel
def t162327 : CertTree := (.conflictDup 3 7 7 10)
theorem t162327_ok : checkTreeNode 12 85 13 [1,3,0,6,10,9,2,12,7,8,5] [] [] t162327 = true := by
  decide +kernel
def t162326 : CertTree := (.conflictDup 1 3 8 10)
theorem t162326_ok : checkTreeNode 12 85 13 [1,3,12,6,10,9,2,0,7,8,5] [] [] t162326 = true := by
  decide +kernel
def t162325 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t162325_ok : checkTreeNode 12 85 13 [1,3,0,6,10,9,2,0,7,8,5] [12] [] t162325 = true := by
  decide +kernel
def t124383 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t124383_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,2,11,9,7,5] [] [] t124383 = true := by
  decide +kernel
def t124382 : CertTree := (.conflictDup 3 5 8 11)
theorem t124382_ok : checkTreeNode 12 85 12 [1,3,0,10,11,6,2,0,9,7,5] [] [] t124382 = true := by
  decide +kernel
def t124381 : CertTree := (.conflictDup 2 4 8 11)
theorem t124381_ok : checkTreeNode 12 85 12 [1,3,11,10,0,6,2,0,9,7,5] [] [] t124381 = true := by
  decide +kernel
def t124380 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124380_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,2,0,9,7,5] [11] [] t124380 = true := by
  decide +kernel
def t124379 : CertTree := (.dual 9 [(1,p 0x22394824418820c2),(1,p 0x314a1c318818c2)] [])
theorem t124379_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,2,11,10,7,5] [] [] t124379 = true := by
  decide +kernel
def t124378 : CertTree := (.conflictDup 4 6 8 10)
theorem t124378_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,2,0,10,7,5] [] [] t124378 = true := by
  decide +kernel
def t124377 : CertTree := (.dual 8 [(1,p 0x264a0e21061e2948),(1,p 0x22420e21061e2948)] [])
theorem t124377_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,2,0,10,7,5] [] [] t124377 = true := by
  decide +kernel
def t124376 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124376_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,2,0,10,7,5] [11] [] t124376 = true := by
  decide +kernel
def t124375 : CertTree := (.advance 9 11 t162328)
theorem t124375_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,2,0,8,7,5] [] [] t124375 = true := by
  dsimp only [t124375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162328_ok]
  decide +kernel
def t124374 : CertTree := (.conflictDup 5 8 8 11)
theorem t124374_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,2,11,9,7,5] [] [] t124374 = true := by
  decide +kernel
def t124373 : CertTree := (.conflictDup 4 7 8 11)
theorem t124373_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,2,0,9,7,5] [] [] t124373 = true := by
  decide +kernel
def t124372 : CertTree := (.conflictDup 0 4 8 11)
theorem t124372_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,2,0,9,7,5] [] [] t124372 = true := by
  decide +kernel
def t124371 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124371_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,2,0,9,7,5] [11] [] t124371 = true := by
  decide +kernel
def t124370 : CertTree := (.branch false t162325 [(2,t162326),(7,t162327)])
theorem t124370_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,2,0,7,8,5] [] [] t124370 = true := by
  dsimp only [t124370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162325_ok,t162326_ok,t162327_ok]
  decide +kernel
def t87333 : CertTree := (.conflictDup 6 8 9 11)
theorem t87333_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,2,10,9,7,5] [] [] t87333 = true := by
  decide +kernel
def t87332 : CertTree := (.conflictDup 4 6 8 10)
theorem t87332_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,2,0,9,7,5] [] [] t87332 = true := by
  decide +kernel
def t87331 : CertTree := (.branch false t124380 [(2,t124381),(4,t124382),(7,t124383)])
theorem t87331_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,2,0,9,7,5] [] [] t87331 = true := by
  dsimp only [t87331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124380_ok,t124381_ok,t124382_ok,t124383_ok]
  decide +kernel
def t87330 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t87330_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,2,0,9,7,5] [] [] t87330 = true := by
  decide +kernel
def t87329 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t87329_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,2,0,9,7,5] [10] [] t87329 = true := by
  decide +kernel
def t87328 : CertTree := (.branch false t124376 [(2,t124377),(4,t124378),(7,t124379)])
theorem t87328_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,2,0,10,7,5] [] [] t87328 = true := by
  dsimp only [t87328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124376_ok,t124377_ok,t124378_ok,t124379_ok]
  decide +kernel
def t87327 : CertTree := (.conflictDup 6 8 9 11)
theorem t87327_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,2,10,0,7,5] [] [] t87327 = true := by
  decide +kernel
def t87326 : CertTree := (.dual 15 [(1,p 0x5d72d0716830941442083c718838c2)] [])
theorem t87326_ok : checkTreeNode 12 85 11 [1,3,0,9,10,6,2,0,0,7,5] [] [] t87326 = true := by
  decide +kernel
def t87325 : CertTree := (.dual 9998 [(227,p 0x5d72d0716831320a40e51872883942),(1137,p 0xba64a0e21061e2948),(454,p 0x5d121071a2948)] [])
theorem t87325_ok : checkTreeNode 12 85 11 [1,3,10,9,0,6,2,0,0,7,5] [] [] t87325 = true := by
  decide +kernel
def t87324 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87324_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,2,0,0,7,5] [10] [] t87324 = true := by
  decide +kernel
def t87323 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t87323_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,2,10,7,9,5] [] [] t87323 = true := by
  decide +kernel
def t87322 : CertTree := (.conflictDup 4 6 8 10)
theorem t87322_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,2,0,7,9,5] [] [] t87322 = true := by
  decide +kernel
def t87321 : CertTree := (.dual 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] [])
theorem t87321_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,2,0,7,9,5] [] [] t87321 = true := by
  decide +kernel
def t87320 : CertTree := (.conflictDup 0 3 9 11)
theorem t87320_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,2,0,7,9,5] [] [] t87320 = true := by
  decide +kernel
def t87319 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t87319_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,2,0,7,9,5] [10] [] t87319 = true := by
  decide +kernel
def t87318 : CertTree := (.conflictDup 6 8 9 11)
theorem t87318_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,2,10,9,7,5] [] [] t87318 = true := by
  decide +kernel
def t87317 : CertTree := (.conflictDup 5 7 9 11)
theorem t87317_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,2,0,9,7,5] [] [] t87317 = true := by
  decide +kernel
def t87316 : CertTree := (.conflictDup 1 4 8 11)
theorem t87316_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,2,0,9,7,5] [] [] t87316 = true := by
  decide +kernel
def t87315 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87315_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,2,0,9,7,5] [10] [] t87315 = true := by
  decide +kernel
def t87314 : CertTree := (.conflictDup 6 8 9 11)
theorem t87314_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,2,10,8,7,5] [] [] t87314 = true := by
  decide +kernel
def t87313 : CertTree := (.advance 5 7 t124375)
theorem t87313_ok : checkTreeNode 12 85 11 [1,3,0,6,10,9,2,0,8,7,5] [] [] t87313 = true := by
  dsimp only [t87313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124375_ok]
  decide +kernel
def t87312 : CertTree := (.conflictDup 0 4 8 11)
theorem t87312_ok : checkTreeNode 12 85 11 [1,3,10,6,0,9,2,0,8,7,5] [] [] t87312 = true := by
  decide +kernel
def t87311 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87311_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,2,0,8,7,5] [10] [] t87311 = true := by
  decide +kernel
def t87310 : CertTree := (.branch false t124371 [(2,t124372),(4,t124373),(7,t124374)])
theorem t87310_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,2,0,9,7,5] [] [] t87310 = true := by
  dsimp only [t87310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124371_ok,t124372_ok,t124373_ok,t124374_ok]
  decide +kernel
def t87309 : CertTree := (.conflictDup 6 8 9 11)
theorem t87309_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,2,10,9,7,5] [] [] t87309 = true := by
  decide +kernel
def t87308 : CertTree := (.conflictDup 5 7 9 11)
theorem t87308_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,2,0,9,7,5] [] [] t87308 = true := by
  decide +kernel
def t87307 : CertTree := (.conflictDup 2 4 8 10)
theorem t87307_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,2,0,9,7,5] [] [] t87307 = true := by
  decide +kernel
def t87306 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87306_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,2,0,9,7,5] [10] [] t87306 = true := by
  decide +kernel
def t87305 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t87305_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,2,10,7,8,5] [] [] t87305 = true := by
  decide +kernel
def t87304 : CertTree := (.advance 5 7 t124370)
theorem t87304_ok : checkTreeNode 12 85 11 [1,3,0,6,10,9,2,0,7,8,5] [] [] t87304 = true := by
  dsimp only [t87304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124370_ok]
  decide +kernel
def t87303 : CertTree := (.conflictDup 1 3 9 11)
theorem t87303_ok : checkTreeNode 12 85 11 [1,3,10,6,0,9,2,0,7,8,5] [] [] t87303 = true := by
  decide +kernel
def t87302 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87302_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,2,0,7,8,5] [10] [] t87302 = true := by
  decide +kernel
def t51427 : CertTree := (.branch false t87329 [(2,t87330),(3,t87331),(4,t87332),(7,t87333)])
theorem t51427_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,2,0,9,7,5] [] [] t51427 = true := by
  dsimp only [t51427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87329_ok,t87330_ok,t87331_ok,t87332_ok,t87333_ok]
  decide +kernel
def t51426 : CertTree := (.dual 9999 [(1000,p 0xb94940949c4a4c44f24418820c2),(333,p 0xb94940949c4a4c3cd24418820c2),(667,p 0x4a523491c318818c2)] [])
theorem t51426_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,2,9,0,7,5] [] [] t51426 = true := by
  decide +kernel
def t51425 : CertTree := (.dual 9999 [(476,p 0xbae5a0e2d061482913c718838c2),(476,p 0x5d1210710830b1c318818c2),(477,p 0x2e890838b1c318818c2)] [])
theorem t51425_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,2,0,0,7,5] [] [] t51425 = true := by
  decide +kernel
def t51424 : CertTree := (.branch false t87324 [(2,t87325),(4,t87326),(7,t87327),(8,t87328)])
theorem t51424_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,2,0,0,7,5] [] [] t51424 = true := by
  dsimp only [t51424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87324_ok,t87325_ok,t87326_ok,t87327_ok,t87328_ok]
  decide +kernel
def t51423 : CertTree := (.conflictDup 1 3 9 11)
theorem t51423_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,2,0,0,7,5] [] [] t51423 = true := by
  decide +kernel
def t51422 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t51422_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,2,0,0,7,5] [9] [] t51422 = true := by
  decide +kernel
def t51421 : CertTree := (.branch false t87319 [(2,t87320),(3,t87321),(4,t87322),(7,t87323)])
theorem t51421_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,2,0,7,9,5] [] [] t51421 = true := by
  dsimp only [t51421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87319_ok,t87320_ok,t87321_ok,t87322_ok,t87323_ok]
  decide +kernel
def t51420 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t51420_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,2,9,7,0,5] [] [] t51420 = true := by
  decide +kernel
def t51419 : CertTree := (.dual 10003 [(513,p 0x172d492e5a0e2d061282913c718838c2),(256,p 0xb96a493250710830b1c318818c2),(257,p 0x5cb524890838b1c318818c2),(256,p 0x5cb52489083891c318818c2)] [])
theorem t51419_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,2,0,7,0,5] [] [] t51419 = true := by
  decide +kernel
def t51418 : CertTree := (.dual 10002 [(278,p 0x172d492e5a0e2d062641483c718838c2),(833,p 0x172d492a4a0e25061e394824418820c2),(833,p 0xa52818c6)] [])
theorem t51418_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,2,0,7,0,5] [] [] t51418 = true := by
  decide +kernel
def t51417 : CertTree := (.dual 5 [(1,p 0x172d49264a0e21061e58841842082102)] [])
theorem t51417_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,2,0,7,0,5] [] [] t51417 = true := by
  decide +kernel
def t51416 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t51416_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,2,0,7,0,5] [9] [] t51416 = true := by
  decide +kernel
def t51415 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t51415_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,2,9,8,7,5] [] [] t51415 = true := by
  decide +kernel
def t51414 : CertTree := (.conflictDup 4 6 8 10)
theorem t51414_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,2,0,8,7,5] [] [] t51414 = true := by
  decide +kernel
def t51413 : CertTree := (.conflictDup 3 5 8 10)
theorem t51413_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,2,0,8,7,5] [] [] t51413 = true := by
  decide +kernel
def t51412 : CertTree := (.conflictDup 1 3 9 11)
theorem t51412_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,2,0,8,7,5] [] [] t51412 = true := by
  decide +kernel
def t51411 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51411_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,2,0,8,7,5] [9] [] t51411 = true := by
  decide +kernel
def t51410 : CertTree := (.branch false t87315 [(2,t87316),(5,t87317),(7,t87318)])
theorem t51410_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,2,0,9,7,5] [] [] t51410 = true := by
  dsimp only [t51410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87315_ok,t87316_ok,t87317_ok,t87318_ok]
  decide +kernel
def t51409 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t51409_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,2,9,0,7,5] [] [] t51409 = true := by
  decide +kernel
def t51408 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2),(1111,p 0x4a52)] [])
theorem t51408_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,2,0,0,7,5] [] [] t51408 = true := by
  decide +kernel
def t51407 : CertTree := (.conflictDup 1 3 9 11)
theorem t51407_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,2,0,0,7,5] [] [] t51407 = true := by
  decide +kernel
def t51406 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t51406_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,2,0,0,7,5] [9] [] t51406 = true := by
  decide +kernel
def t51405 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t51405_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,2,9,7,8,5] [] [] t51405 = true := by
  decide +kernel
def t51404 : CertTree := (.conflictDup 4 6 8 10)
theorem t51404_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,2,0,7,8,5] [] [] t51404 = true := by
  decide +kernel
def t51403 : CertTree := (.conflictDup 3 5 8 10)
theorem t51403_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,2,0,7,8,5] [] [] t51403 = true := by
  decide +kernel
def t51402 : CertTree := (.conflictDup 0 3 9 11)
theorem t51402_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,2,0,7,8,5] [] [] t51402 = true := by
  decide +kernel
def t51401 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51401_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,2,0,7,8,5] [9] [] t51401 = true := by
  decide +kernel
def t51400 : CertTree := (.dual 8 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x89083873182108)] [])
theorem t51400_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,2,0,9,8,5] [] [] t51400 = true := by
  decide +kernel
def t51399 : CertTree := (.conflictDup 0 3 6 8)
theorem t51399_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,2,9,0,8,5] [] [] t51399 = true := by
  decide +kernel
def t51398 : CertTree := (.conflictDup 0 3 5 7)
theorem t51398_ok : checkTreeNode 12 85 10 [1,3,7,0,6,9,2,0,0,8,5] [] [] t51398 = true := by
  decide +kernel
def t51397 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t51397_ok : checkTreeNode 12 85 10 [1,3,7,9,6,0,2,0,0,8,5] [] [] t51397 = true := by
  decide +kernel
def t51396 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t51396_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,2,0,0,8,5] [9] [] t51396 = true := by
  decide +kernel
def t51395 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t51395_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,2,9,8,7,5] [] [] t51395 = true := by
  decide +kernel
def t51394 : CertTree := (.branch false t87311 [(2,t87312),(4,t87313),(7,t87314)])
theorem t51394_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,2,0,8,7,5] [] [] t51394 = true := by
  dsimp only [t51394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87311_ok,t87312_ok,t87313_ok,t87314_ok]
  decide +kernel
def t51393 : CertTree := (.conflictDup 3 5 8 10)
theorem t51393_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,2,0,8,7,5] [] [] t51393 = true := by
  decide +kernel
def t51392 : CertTree := (.conflictDup 1 3 9 11)
theorem t51392_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,2,0,8,7,5] [] [] t51392 = true := by
  decide +kernel
def t51391 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51391_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,2,0,8,7,5] [9] [] t51391 = true := by
  decide +kernel
def t51390 : CertTree := (.advance 5 7 t87310)
theorem t51390_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,2,0,9,7,5] [] [] t51390 = true := by
  dsimp only [t51390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87310_ok]
  decide +kernel
def t51389 : CertTree := (.dual 10000 [(667,p 0x5cb4a05a4e25262239482c518828c2),(666,p 0x2e4a5025271e314824418820c2)] [])
theorem t51389_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,2,9,0,7,5] [] [] t51389 = true := by
  decide +kernel
def t51388 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2),(1111,p 0x4a52)] [])
theorem t51388_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,2,0,0,7,5] [] [] t51388 = true := by
  decide +kernel
def t51387 : CertTree := (.conflictDup 1 3 9 11)
theorem t51387_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,2,0,0,7,5] [] [] t51387 = true := by
  decide +kernel
def t51386 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t51386_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,2,0,0,7,5] [9] [] t51386 = true := by
  decide +kernel
def t51385 : CertTree := (.branch false t87306 [(2,t87307),(5,t87308),(7,t87309)])
theorem t51385_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,2,0,9,7,5] [] [] t51385 = true := by
  dsimp only [t51385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87306_ok,t87307_ok,t87308_ok,t87309_ok]
  decide +kernel
def t51384 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t51384_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,2,9,0,7,5] [] [] t51384 = true := by
  decide +kernel
def t51383 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2),(1111,p 0x4a52)] [])
theorem t51383_ok : checkTreeNode 12 85 10 [1,3,0,6,8,9,2,0,0,7,5] [] [] t51383 = true := by
  decide +kernel
def t51382 : CertTree := (.conflictDup 1 3 9 11)
theorem t51382_ok : checkTreeNode 12 85 10 [1,3,9,6,8,0,2,0,0,7,5] [] [] t51382 = true := by
  decide +kernel
def t51381 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t51381_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,2,0,0,7,5] [9] [] t51381 = true := by
  decide +kernel
def t51380 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t51380_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,2,9,7,8,5] [] [] t51380 = true := by
  decide +kernel
def t51379 : CertTree := (.branch false t87302 [(2,t87303),(4,t87304),(7,t87305)])
theorem t51379_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,2,0,7,8,5] [] [] t51379 = true := by
  dsimp only [t51379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87302_ok,t87303_ok,t87304_ok,t87305_ok]
  decide +kernel
def t51378 : CertTree := (.conflictDup 3 5 8 10)
theorem t51378_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,2,0,7,8,5] [] [] t51378 = true := by
  decide +kernel
def t51377 : CertTree := (.conflictDup 0 3 9 11)
theorem t51377_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,2,0,7,8,5] [] [] t51377 = true := by
  decide +kernel
def t51376 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51376_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,2,0,7,8,5] [9] [] t51376 = true := by
  decide +kernel
def t26955 : CertTree := (.branch false t51422 [(2,t51423),(3,t51424),(4,t51425),(7,t51426),(8,t51427)])
theorem t26955_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,2,0,0,7,5] [] [] t26955 = true := by
  dsimp only [t26955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51422_ok,t51423_ok,t51424_ok,t51425_ok,t51426_ok,t51427_ok]
  decide +kernel
def t26954 : CertTree := (.branch false t51416 [(2,t51417),(3,t51418),(4,t51419),(7,t51420),(9,t51421)])
theorem t26954_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,2,0,7,0,5] [] [] t26954 = true := by
  dsimp only [t26954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51416_ok,t51417_ok,t51418_ok,t51419_ok,t51420_ok,t51421_ok]
  decide +kernel
def t26953 : CertTree := (.branch false t51411 [(2,t51412),(3,t51413),(5,t51414),(7,t51415)])
theorem t26953_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,2,0,8,7,5] [] [] t26953 = true := by
  dsimp only [t26953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51411_ok,t51412_ok,t51413_ok,t51414_ok,t51415_ok]
  decide +kernel
def t26952 : CertTree := (.dual 10000 [(34,p 0xb96940b49cb9462913c718838c2),(894,p 0xb96940b49c990628f2c518828c2),(103,p 0xa4a488e62891c318818c2),(378,p 0x25290e63091c318818c2)] [])
theorem t26952_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,2,8,0,7,5] [] [] t26952 = true := by
  decide +kernel
def t26951 : CertTree := (.dual 10006 [(196,p 0xbae5a0e2d0616829344718838c2),(196,p 0xbae5a0e2d061482913c718838c2),(66,p 0xbae5a0e29061282912c518828c2),(1111,p 0x2e890838b1c318818c2)] [])
theorem t26951_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,2,0,0,7,5] [] [] t26951 = true := by
  decide +kernel
def t26950 : CertTree := (.branch false t51406 [(2,t51407),(5,t51408),(7,t51409),(8,t51410)])
theorem t26950_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,2,0,0,7,5] [] [] t26950 = true := by
  dsimp only [t26950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51406_ok,t51407_ok,t51408_ok,t51409_ok,t51410_ok]
  decide +kernel
def t26949 : CertTree := (.conflictDup 0 3 9 11)
theorem t26949_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,2,0,0,7,5] [] [] t26949 = true := by
  decide +kernel
def t26948 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t26948_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,2,0,0,7,5] [8] [] t26948 = true := by
  decide +kernel
def t26947 : CertTree := (.branch false t51401 [(2,t51402),(3,t51403),(5,t51404),(7,t51405)])
theorem t26947_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,2,0,7,8,5] [] [] t26947 = true := by
  dsimp only [t26947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51401_ok,t51402_ok,t51403_ok,t51404_ok,t51405_ok]
  decide +kernel
def t26946 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t26946_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,2,8,7,0,5] [] [] t26946 = true := by
  decide +kernel
def t26945 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061482933c718838c2),(1250,p 0x5cb524890838b1c318818c2)] [])
theorem t26945_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,2,0,7,0,5] [] [] t26945 = true := by
  decide +kernel
def t26944 : CertTree := (.dual 5000 [(51,p 0x172d492e5a0e54931441883c718838c2),(355,p 0x172d492e5a0e4c8314398834518828c2),(76,p 0x172d49264a0e44731439882c518828c2)] [])
theorem t26944_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,2,0,7,0,5] [] [] t26944 = true := by
  decide +kernel
def t26943 : CertTree := (.dual 10000 [(833,p 0x172d49264a0e3c731458a41842082102),(1667,p 0x5cb524992838f1cc5162106)] [])
theorem t26943_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,2,0,7,0,5] [] [] t26943 = true := by
  decide +kernel
def t26942 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t26942_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,2,0,7,0,5] [8] [] t26942 = true := by
  decide +kernel
def t26941 : CertTree := (.branch false t51396 [(3,t51397),(5,t51398),(7,t51399),(8,t51400)])
theorem t26941_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,2,0,0,8,5] [] [] t26941 = true := by
  dsimp only [t26941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51396_ok,t51397_ok,t51398_ok,t51399_ok,t51400_ok]
  decide +kernel
def t26940 : CertTree := (.dual 10000 [(833,p 0x172d49264a0e3c731458a41842082102),(1667,p 0x5cb524992838f1cc5162106)] [])
theorem t26940_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,2,0,8,0,5] [] [] t26940 = true := by
  decide +kernel
def t26939 : CertTree := (.conflictDup 1 3 6 8)
theorem t26939_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,2,8,0,0,5] [] [] t26939 = true := by
  decide +kernel
def t26938 : CertTree := (.conflictDup 1 3 5 7)
theorem t26938_ok : checkTreeNode 12 85 9 [1,3,7,0,6,8,2,0,0,0,5] [] [] t26938 = true := by
  decide +kernel
def t26937 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t26937_ok : checkTreeNode 12 85 9 [1,3,7,8,6,0,2,0,0,0,5] [] [] t26937 = true := by
  decide +kernel
def t26936 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t26936_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,2,0,0,0,5] [8] [] t26936 = true := by
  decide +kernel
def t26935 : CertTree := (.branch false t51391 [(2,t51392),(4,t51393),(5,t51394),(7,t51395)])
theorem t26935_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,2,0,8,7,5] [] [] t26935 = true := by
  dsimp only [t26935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51391_ok,t51392_ok,t51393_ok,t51394_ok,t51395_ok]
  decide +kernel
def t26934 : CertTree := (.dual 9998 [(980,p 0xb96940b49c9a239482c518828c2),(196,p 0x25291e294a24318818c2),(393,p 0x731818c6)] [])
theorem t26934_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,2,8,0,7,5] [] [] t26934 = true := by
  decide +kernel
def t26933 : CertTree := (.branch false t51386 [(2,t51387),(4,t51388),(7,t51389),(8,t51390)])
theorem t26933_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,2,0,0,7,5] [] [] t26933 = true := by
  dsimp only [t26933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51386_ok,t51387_ok,t51388_ok,t51389_ok,t51390_ok]
  decide +kernel
def t26932 : CertTree := (.branch false t51381 [(2,t51382),(5,t51383),(7,t51384),(8,t51385)])
theorem t26932_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,2,0,0,7,5] [] [] t26932 = true := by
  dsimp only [t26932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51381_ok,t51382_ok,t51383_ok,t51384_ok,t51385_ok]
  decide +kernel
def t26931 : CertTree := (.conflictDup 0 3 9 11)
theorem t26931_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,2,0,0,7,5] [] [] t26931 = true := by
  decide +kernel
def t26930 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t26930_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,2,0,0,7,5] [8] [] t26930 = true := by
  decide +kernel
def t26929 : CertTree := (.branch false t51376 [(2,t51377),(4,t51378),(5,t51379),(7,t51380)])
theorem t26929_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,2,0,7,8,5] [] [] t26929 = true := by
  dsimp only [t26929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51376_ok,t51377_ok,t51378_ok,t51379_ok,t51380_ok]
  decide +kernel
def t26928 : CertTree := (.dual 9999 [(109,p 0x172d4916a40b51caa2394834518828c2),(656,p 0x172d4916a40b51c9a2394834518828c2),(109,p 0x172d4916a40b51c9a231482c418820c2),(55,p 0xb96a48b52089e31482c418820c2),(109,p 0x2e5a922d4822394a24418820c2),(164,p 0x2d4a22294a1c318818c2)] [])
theorem t26928_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,2,8,7,0,5] [] [] t26928 = true := by
  decide +kernel
def t26927 : CertTree := (.dual 10003 [(556,p 0x172d492e4a0e25061e394824418820c2),(1111,p 0x172d49264a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t26927_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,2,0,7,0,5] [] [] t26927 = true := by
  decide +kernel
def t26926 : CertTree := (.dual 5000 [(51,p 0x172d492e5a0e54931441883c718838c2),(355,p 0x172d492e5a0e4c8314398834518828c2),(76,p 0x172d49264a0e44731439882c518828c2)] [])
theorem t26926_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,2,0,7,0,5] [] [] t26926 = true := by
  decide +kernel
def t26925 : CertTree := (.dual 10003 [(105,p 0x172d492e5a0e5d31ca40e51872883942),(93,p 0x172d492e5a0e54f1ca40a51852882942),(513,p 0x172d492e5a0e4cf1ca40a51852882942),(93,p 0x2e5a925cb41c99e3948),(24,p 0x2e5a924c941c99e3948),(652,p 0x2e5a9244841c79a2948),(105,p 0x172d491e294a),(35,p 0x5cb524398c)] [])
theorem t26925_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,2,0,7,0,5] [] [] t26925 = true := by
  decide +kernel
def t26924 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t26924_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,2,0,7,0,5] [8] [] t26924 = true := by
  decide +kernel
def t13412 : CertTree := (.advance 5 7 t26955)
theorem t13412_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,2,0,0,7,5] [] [] t13412 = true := by
  dsimp only [t13412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26955_ok]
  decide +kernel
def t13411 : CertTree := (.advance 5 7 t26954)
theorem t13411_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,2,0,7,0,5] [] [] t13411 = true := by
  dsimp only [t13411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26954_ok]
  decide +kernel
def t13410 : CertTree := (.dual 9 [(1,p 0x2eb96940949c4a4c44f24418820c2),(1,p 0x2e4a523491c318818c2),(1,p 0xa5282108)] [])
theorem t13410_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,2,7,0,0,5] [] [] t13410 = true := by
  decide +kernel
def t13409 : CertTree := (.dual 9997 [(370,p 0x2ebae5a0e2d061682913c718838c2),(371,p 0x175d3210710830d1c318818c2),(370,p 0xbae890838d1c318818c2),(370,p 0xbae890838b1c318818c2),(371,p 0xbaa890838b1c318818c2)] [])
theorem t13409_ok : checkTreeNode 12 85 8 [1,3,0,0,7,6,2,0,0,0,5] [] [] t13409 = true := by
  decide +kernel
def t13408 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t13408_ok : checkTreeNode 12 85 8 [1,3,0,7,0,6,2,0,0,0,5] [] [] t13408 = true := by
  decide +kernel
def t13407 : CertTree := (.dual 10002 [(230,p 0x2ebae5a0e2d062278e41872083902),(575,p 0x2eba6420e21061e58841842082102),(344,p 0x2eba6420e21061e48841842082102),(575,p 0xbae99083884187922106),(345,p 0xbae89083884187922106),(115,p 0x5ca4a46922106)] [])
theorem t13407_ok : checkTreeNode 12 85 8 [1,3,7,0,0,6,2,0,0,0,5] [] [] t13407 = true := by
  decide +kernel
def t13406 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t13406_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,2,0,0,0,5] [7] [] t13406 = true := by
  decide +kernel
def t13405 : CertTree := (.branch false t26948 [(2,t26949),(3,t26950),(5,t26951),(7,t26952),(8,t26953)])
theorem t13405_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,2,0,0,7,5] [] [] t13405 = true := by
  dsimp only [t13405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26948_ok,t26949_ok,t26950_ok,t26951_ok,t26952_ok,t26953_ok]
  decide +kernel
def t13404 : CertTree := (.branch false t26942 [(2,t26943),(3,t26944),(5,t26945),(7,t26946),(9,t26947)])
theorem t13404_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,2,0,7,0,5] [] [] t13404 = true := by
  dsimp only [t13404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26942_ok,t26943_ok,t26944_ok,t26945_ok,t26946_ok,t26947_ok]
  decide +kernel
def t13403 : CertTree := (.dual 10002 [(93,p 0x2eb96940b49cb9462913c718838c2),(842,p 0x2eb96940b49c990628f2c518828c2),(280,p 0x5c94a4398c1c318818c2),(187,p 0xa52818c6)] [])
theorem t13403_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,2,7,0,0,5] [] [] t13403 = true := by
  decide +kernel
def t13402 : CertTree := (.dual 9997 [(370,p 0x2ebae5a0e2d061682913c718838c2),(371,p 0x175d3210710830d1c318818c2),(370,p 0xbae890838d1c318818c2),(370,p 0xbae890838b1c318818c2),(371,p 0xbaa890838b1c318818c2)] [])
theorem t13402_ok : checkTreeNode 12 85 8 [1,3,0,0,6,7,2,0,0,0,5] [] [] t13402 = true := by
  decide +kernel
def t13401 : CertTree := (.dual 10005 [(323,p 0x2ebae5a0e4c931441883c618830c2),(645,p 0x2ebae520e44831439882c518828c2),(1290,p 0x2a4a52)] [])
theorem t13401_ok : checkTreeNode 12 85 8 [1,3,0,7,6,0,2,0,0,0,5] [] [] t13401 = true := by
  decide +kernel
def t13400 : CertTree := (.branch false t26936 [(3,t26937),(5,t26938),(7,t26939),(8,t26940),(9,t26941)])
theorem t13400_ok : checkTreeNode 12 85 8 [1,3,7,0,6,0,2,0,0,0,5] [] [] t13400 = true := by
  dsimp only [t13400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26936_ok,t26937_ok,t26938_ok,t26939_ok,t26940_ok,t26941_ok]
  decide +kernel
def t13399 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t13399_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,2,0,0,0,5] [7] [] t13399 = true := by
  decide +kernel
def t13398 : CertTree := (.branch false t26930 [(2,t26931),(4,t26932),(5,t26933),(7,t26934),(8,t26935)])
theorem t13398_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,2,0,0,7,5] [] [] t13398 = true := by
  dsimp only [t13398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26930_ok,t26931_ok,t26932_ok,t26933_ok,t26934_ok,t26935_ok]
  decide +kernel
def t13397 : CertTree := (.branch false t26924 [(2,t26925),(4,t26926),(5,t26927),(7,t26928),(9,t26929)])
theorem t13397_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,2,0,7,0,5] [] [] t13397 = true := by
  dsimp only [t13397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26924_ok,t26925_ok,t26926_ok,t26927_ok,t26928_ok,t26929_ok]
  decide +kernel
def t13396 : CertTree := (.dual 51 [(5,p 0x2eb96940b49c9a239482c518828c2),(1,p 0x17252922294a24418820c2)] [])
theorem t13396_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,2,7,0,0,5] [] [] t13396 = true := by
  decide +kernel
def t13395 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t13395_ok : checkTreeNode 12 85 8 [1,3,0,6,0,7,2,0,0,0,5] [] [] t13395 = true := by
  decide +kernel
def t13394 : CertTree := (.dual 10005 [(323,p 0x2ebae5a0e4c931441883c618830c2),(645,p 0x2ebae520e44831439882c518828c2),(1290,p 0x2a4a52)] [])
theorem t13394_ok : checkTreeNode 12 85 8 [1,3,0,6,7,0,2,0,0,0,5] [] [] t13394 = true := by
  decide +kernel
def t13393 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e4d11ca40e51852882942),(430,p 0x2ebae5a0e4d11ca40c51852882942),(117,p 0x2ebae5a0e4511ca40c51852882942),(78,p 0xbaeb9683913c52902946),(860,p 0x175d121071e314a),(195,p 0x174d121071e294a),(234,p 0x5294)] [])
theorem t13393_ok : checkTreeNode 12 85 8 [1,3,7,6,0,0,2,0,0,0,5] [] [] t13393 = true := by
  decide +kernel
def t13392 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t13392_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,2,0,0,0,5] [7] [] t13392 = true := by
  decide +kernel
def t5968 : CertTree := (.dual 9999 [(952,p 0x5d72d2816939344f2c518828c2),(477,p 0xb9294912c91c318818c2)] [])
theorem t5968_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,6,0,0,5] [] [] t5968 = true := by
  decide +kernel
def t5967 : CertTree := (.branch false t13406 [(2,t13407),(3,t13408),(4,t13409),(7,t13410),(8,t13411),(9,t13412)])
theorem t5967_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,2,0,0,0,5] [] [] t5967 = true := by
  dsimp only [t5967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13406_ok,t13407_ok,t13408_ok,t13409_ok,t13410_ok,t13411_ok,t13412_ok]
  decide +kernel
def t5966 : CertTree := (.branch false t13399 [(2,t13400),(3,t13401),(5,t13402),(7,t13403),(8,t13404),(9,t13405)])
theorem t5966_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,2,0,0,0,5] [] [] t5966 = true := by
  dsimp only [t5966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13399_ok,t13400_ok,t13401_ok,t13402_ok,t13403_ok,t13404_ok,t13405_ok]
  decide +kernel
def t5965 : CertTree := (.branch false t13392 [(2,t13393),(4,t13394),(5,t13395),(7,t13396),(8,t13397),(9,t13398)])
theorem t5965_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,2,0,0,0,5] [] [] t5965 = true := by
  dsimp only [t5965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13392_ok,t13393_ok,t13394_ok,t13395_ok,t13396_ok,t13397_ok,t13398_ok]
  decide +kernel
end Pure12L85
