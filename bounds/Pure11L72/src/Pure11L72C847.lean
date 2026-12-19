import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229485 : CertTree := (.conflictDup 0 4 7 10)
theorem t229485_ok : checkTreeNode 11 72 17 [3,1,13,9,6,5,7,16,2,8] [] [] t229485 = true := by
  decide +kernel
def t229484 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229484_ok : checkTreeNode 11 72 17 [3,1,13,9,6,5,7,0,2,8] [16] [] t229484 = true := by
  decide +kernel
def t227689 : CertTree := (.conflictDup 0 3 7 9)
theorem t227689_ok : checkTreeNode 11 72 16 [3,1,13,9,7,5,6,15,2,8] [] [] t227689 = true := by
  decide +kernel
def t227688 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227688_ok : checkTreeNode 11 72 16 [3,1,13,9,7,5,6,0,2,8] [15] [] t227688 = true := by
  decide +kernel
def t227687 : CertTree := (.branch false t229484 [(7,t229485)])
theorem t227687_ok : checkTreeNode 11 72 16 [3,1,13,9,6,5,7,0,2,8] [] [] t227687 = true := by
  dsimp only [t227687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229484_ok,t229485_ok]
  decide +kernel
def t224313 : CertTree := (.branch false t227688 [(7,t227689)])
theorem t224313_ok : checkTreeNode 11 72 15 [3,1,13,9,7,5,6,0,2,8] [] [] t224313 = true := by
  dsimp only [t224313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227688_ok,t227689_ok]
  decide +kernel
def t224312 : CertTree := (.advance 3 5 t227687)
theorem t224312_ok : checkTreeNode 11 72 15 [3,1,13,9,6,5,7,0,2,8] [] [] t224312 = true := by
  dsimp only [t224312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227687_ok]
  decide +kernel
def t224311 : CertTree := (.conflictDup 2 4 6 9)
theorem t224311_ok : checkTreeNode 11 72 15 [3,1,14,6,11,5,8,10,2,7] [] [] t224311 = true := by
  decide +kernel
def t224310 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224310_ok : checkTreeNode 11 72 15 [3,1,0,6,11,5,8,10,2,7] [14] [] t224310 = true := by
  decide +kernel
def t224309 : CertTree := (.conflictDup 5 7 7 10)
theorem t224309_ok : checkTreeNode 11 72 15 [3,1,0,6,7,5,14,9,2,8] [] [] t224309 = true := by
  decide +kernel
def t224308 : CertTree := (.conflictDup 0 3 3 6)
theorem t224308_ok : checkTreeNode 11 72 15 [3,1,14,6,7,5,0,9,2,8] [] [] t224308 = true := by
  decide +kernel
def t224307 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224307_ok : checkTreeNode 11 72 15 [3,1,0,6,7,5,0,9,2,8] [14] [] t224307 = true := by
  decide +kernel
def t224306 : CertTree := (.conflictDup 5 7 7 10)
theorem t224306_ok : checkTreeNode 11 72 15 [3,1,0,6,7,5,14,8,2,9] [] [] t224306 = true := by
  decide +kernel
def t224305 : CertTree := (.conflictDup 0 3 3 6)
theorem t224305_ok : checkTreeNode 11 72 15 [3,1,14,6,7,5,0,8,2,9] [] [] t224305 = true := by
  decide +kernel
def t224304 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224304_ok : checkTreeNode 11 72 15 [3,1,0,6,7,5,0,8,2,9] [14] [] t224304 = true := by
  decide +kernel
def t216512 : CertTree := (.conflictDup 3 6 6 9)
theorem t216512_ok : checkTreeNode 11 72 14 [3,1,0,9,7,5,6,13,2,8] [] [] t216512 = true := by
  decide +kernel
def t216511 : CertTree := (.advance 1 3 t224313)
theorem t216511_ok : checkTreeNode 11 72 14 [3,1,13,9,7,5,6,0,2,8] [] [] t216511 = true := by
  dsimp only [t216511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224313_ok]
  decide +kernel
def t216510 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216510_ok : checkTreeNode 11 72 14 [3,1,0,9,7,5,6,0,2,8] [13] [] t216510 = true := by
  decide +kernel
def t216509 : CertTree := (.conflictDup 3 6 6 9)
theorem t216509_ok : checkTreeNode 11 72 14 [3,1,0,12,6,5,13,8,2,7] [] [] t216509 = true := by
  decide +kernel
def t216508 : CertTree := (.conflictDup 0 3 7 10)
theorem t216508_ok : checkTreeNode 11 72 14 [3,1,13,12,6,5,0,8,2,7] [] [] t216508 = true := by
  decide +kernel
def t216507 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216507_ok : checkTreeNode 11 72 14 [3,1,0,12,6,5,0,8,2,7] [13] [] t216507 = true := by
  decide +kernel
def t216506 : CertTree := (.conflictDup 3 5 5 7)
theorem t216506_ok : checkTreeNode 11 72 14 [3,1,0,12,6,5,13,7,2,8] [] [] t216506 = true := by
  decide +kernel
def t216505 : CertTree := (.conflictDup 0 3 7 10)
theorem t216505_ok : checkTreeNode 11 72 14 [3,1,13,12,6,5,0,7,2,8] [] [] t216505 = true := by
  decide +kernel
def t216504 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216504_ok : checkTreeNode 11 72 14 [3,1,0,12,6,5,0,7,2,8] [13] [] t216504 = true := by
  decide +kernel
def t216503 : CertTree := (.conflictDup 3 5 7 9)
theorem t216503_ok : checkTreeNode 11 72 14 [3,1,0,9,6,5,7,13,2,8] [] [] t216503 = true := by
  decide +kernel
def t216502 : CertTree := (.advance 1 3 t224312)
theorem t216502_ok : checkTreeNode 11 72 14 [3,1,13,9,6,5,7,0,2,8] [] [] t216502 = true := by
  dsimp only [t216502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224312_ok]
  decide +kernel
def t216501 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216501_ok : checkTreeNode 11 72 14 [3,1,0,9,6,5,7,0,2,8] [13] [] t216501 = true := by
  decide +kernel
def t216500 : CertTree := (.branch false t224310 [(2,t224311)])
theorem t216500_ok : checkTreeNode 11 72 14 [3,1,0,6,11,5,8,10,2,7] [] [] t216500 = true := by
  dsimp only [t216500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224310_ok,t224311_ok]
  decide +kernel
def t216499 : CertTree := (.branch false t224307 [(2,t224308),(6,t224309)])
theorem t216499_ok : checkTreeNode 11 72 14 [3,1,0,6,7,5,0,9,2,8] [] [] t216499 = true := by
  dsimp only [t216499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224307_ok,t224308_ok,t224309_ok]
  decide +kernel
def t216498 : CertTree := (.branch false t224304 [(2,t224305),(6,t224306)])
theorem t216498_ok : checkTreeNode 11 72 14 [3,1,0,6,7,5,0,8,2,9] [] [] t216498 = true := by
  dsimp only [t216498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224304_ok,t224305_ok,t224306_ok]
  decide +kernel
def t200372 : CertTree := (.conflictDup 3 5 6 8)
theorem t200372_ok : checkTreeNode 11 72 13 [3,1,0,10,8,5,6,12,2,7] [] [] t200372 = true := by
  decide +kernel
def t200371 : CertTree := (.conflictDup 1 3 4 6)
theorem t200371_ok : checkTreeNode 11 72 13 [3,1,12,10,8,5,6,0,2,7] [] [] t200371 = true := by
  decide +kernel
def t200370 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200370_ok : checkTreeNode 11 72 13 [3,1,0,10,8,5,6,0,2,7] [12] [] t200370 = true := by
  decide +kernel
def t200369 : CertTree := (.conflictDup 4 7 7 10)
theorem t200369_ok : checkTreeNode 11 72 13 [3,1,0,8,10,5,6,12,2,7] [] [] t200369 = true := by
  decide +kernel
def t200368 : CertTree := (.conflictDup 1 4 4 7)
theorem t200368_ok : checkTreeNode 11 72 13 [3,1,12,8,10,5,6,0,2,7] [] [] t200368 = true := by
  decide +kernel
def t200367 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200367_ok : checkTreeNode 11 72 13 [3,1,0,8,10,5,6,0,2,7] [12] [] t200367 = true := by
  decide +kernel
def t200366 : CertTree := (.branch false t216510 [(2,t216511),(7,t216512)])
theorem t200366_ok : checkTreeNode 11 72 13 [3,1,0,9,7,5,6,0,2,8] [] [] t200366 = true := by
  dsimp only [t200366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216510_ok,t216511_ok,t216512_ok]
  decide +kernel
def t200365 : CertTree := (.conflictDup 4 6 7 9)
theorem t200365_ok : checkTreeNode 11 72 13 [3,1,0,7,9,5,6,12,2,8] [] [] t200365 = true := by
  decide +kernel
def t200364 : CertTree := (.conflictDup 1 4 4 7)
theorem t200364_ok : checkTreeNode 11 72 13 [3,1,12,7,9,5,6,0,2,8] [] [] t200364 = true := by
  decide +kernel
def t200363 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200363_ok : checkTreeNode 11 72 13 [3,1,0,7,9,5,6,0,2,8] [12] [] t200363 = true := by
  decide +kernel
def t200362 : CertTree := (.conflictDup 5 7 7 10)
theorem t200362_ok : checkTreeNode 11 72 13 [3,1,0,0,6,5,12,8,2,7] [] [] t200362 = true := by
  decide +kernel
def t200361 : CertTree := (.branch false t216507 [(2,t216508),(6,t216509)])
theorem t200361_ok : checkTreeNode 11 72 13 [3,1,0,12,6,5,0,8,2,7] [] [] t200361 = true := by
  dsimp only [t200361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216507_ok,t216508_ok,t216509_ok]
  decide +kernel
def t200360 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t200360_ok : checkTreeNode 11 72 13 [3,1,12,0,6,5,0,8,2,7] [] [] t200360 = true := by
  decide +kernel
def t200359 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t200359_ok : checkTreeNode 11 72 13 [3,1,0,0,6,5,0,8,2,7] [12] [] t200359 = true := by
  decide +kernel
def t200358 : CertTree := (.conflictDup 3 6 7 10)
theorem t200358_ok : checkTreeNode 11 72 13 [3,1,0,10,6,5,8,12,2,7] [] [] t200358 = true := by
  decide +kernel
def t200357 : CertTree := (.conflictDup 1 3 5 7)
theorem t200357_ok : checkTreeNode 11 72 13 [3,1,12,10,6,5,8,0,2,7] [] [] t200357 = true := by
  decide +kernel
def t200356 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200356_ok : checkTreeNode 11 72 13 [3,1,0,10,6,5,8,0,2,7] [12] [] t200356 = true := by
  decide +kernel
def t200355 : CertTree := (.conflictDup 4 7 7 10)
theorem t200355_ok : checkTreeNode 11 72 13 [3,1,0,8,6,5,10,12,2,7] [] [] t200355 = true := by
  decide +kernel
def t200354 : CertTree := (.conflictDup 1 4 4 7)
theorem t200354_ok : checkTreeNode 11 72 13 [3,1,12,8,6,5,10,0,2,7] [] [] t200354 = true := by
  decide +kernel
def t200353 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200353_ok : checkTreeNode 11 72 13 [3,1,0,8,6,5,10,0,2,7] [12] [] t200353 = true := by
  decide +kernel
def t200352 : CertTree := (.conflictDup 5 7 7 10)
theorem t200352_ok : checkTreeNode 11 72 13 [3,1,0,0,6,5,12,7,2,8] [] [] t200352 = true := by
  decide +kernel
def t200351 : CertTree := (.branch false t216504 [(2,t216505),(6,t216506)])
theorem t200351_ok : checkTreeNode 11 72 13 [3,1,0,12,6,5,0,7,2,8] [] [] t200351 = true := by
  dsimp only [t200351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216504_ok,t216505_ok,t216506_ok]
  decide +kernel
def t200350 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t200350_ok : checkTreeNode 11 72 13 [3,1,12,0,6,5,0,7,2,8] [] [] t200350 = true := by
  decide +kernel
def t200349 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t200349_ok : checkTreeNode 11 72 13 [3,1,0,0,6,5,0,7,2,8] [12] [] t200349 = true := by
  decide +kernel
def t200348 : CertTree := (.branch false t216501 [(2,t216502),(7,t216503)])
theorem t200348_ok : checkTreeNode 11 72 13 [3,1,0,9,6,5,7,0,2,8] [] [] t200348 = true := by
  dsimp only [t200348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216501_ok,t216502_ok,t216503_ok]
  decide +kernel
def t200347 : CertTree := (.conflictDup 5 7 7 9)
theorem t200347_ok : checkTreeNode 11 72 13 [3,1,0,7,6,5,9,12,2,8] [] [] t200347 = true := by
  decide +kernel
def t200346 : CertTree := (.conflictDup 1 4 4 7)
theorem t200346_ok : checkTreeNode 11 72 13 [3,1,12,7,6,5,9,0,2,8] [] [] t200346 = true := by
  decide +kernel
def t200345 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200345_ok : checkTreeNode 11 72 13 [3,1,0,7,6,5,9,0,2,8] [12] [] t200345 = true := by
  decide +kernel
def t200344 : CertTree := (.conflictDup 4 6 7 10)
theorem t200344_ok : checkTreeNode 11 72 13 [3,1,0,6,12,5,11,8,2,7] [] [] t200344 = true := by
  decide +kernel
def t200343 : CertTree := (.conflictDup 1 4 6 8)
theorem t200343_ok : checkTreeNode 11 72 13 [3,1,12,6,0,5,11,8,2,7] [] [] t200343 = true := by
  decide +kernel
def t200342 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200342_ok : checkTreeNode 11 72 13 [3,1,0,6,0,5,11,8,2,7] [12] [] t200342 = true := by
  decide +kernel
def t200341 : CertTree := (.advance 5 7 t216500)
theorem t200341_ok : checkTreeNode 11 72 13 [3,1,0,6,11,5,8,10,2,7] [] [] t200341 = true := by
  dsimp only [t200341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216500_ok]
  decide +kernel
def t200340 : CertTree := (.conflictDup 0 3 7 9)
theorem t200340_ok : checkTreeNode 11 72 13 [3,1,10,6,0,5,8,12,2,7] [] [] t200340 = true := by
  decide +kernel
def t200339 : CertTree := (.conflictDup 1 4 4 6)
theorem t200339_ok : checkTreeNode 11 72 13 [3,1,10,6,12,5,8,0,2,7] [] [] t200339 = true := by
  decide +kernel
def t200338 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200338_ok : checkTreeNode 11 72 13 [3,1,10,6,0,5,8,0,2,7] [12] [] t200338 = true := by
  decide +kernel
def t200337 : CertTree := (.conflictDup 4 6 7 10)
theorem t200337_ok : checkTreeNode 11 72 13 [3,1,0,6,12,5,11,7,2,8] [] [] t200337 = true := by
  decide +kernel
def t200336 : CertTree := (.conflictDup 2 4 6 8)
theorem t200336_ok : checkTreeNode 11 72 13 [3,1,12,6,0,5,11,7,2,8] [] [] t200336 = true := by
  decide +kernel
def t200335 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200335_ok : checkTreeNode 11 72 13 [3,1,0,6,0,5,11,7,2,8] [12] [] t200335 = true := by
  decide +kernel
def t200334 : CertTree := (.advance 3 5 t216499)
theorem t200334_ok : checkTreeNode 11 72 13 [3,1,0,6,7,5,0,9,2,8] [] [] t200334 = true := by
  dsimp only [t200334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216499_ok]
  decide +kernel
def t200333 : CertTree := (.advance 3 5 t216498)
theorem t200333_ok : checkTreeNode 11 72 13 [3,1,0,6,7,5,0,8,2,9] [] [] t200333 = true := by
  dsimp only [t200333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216498_ok]
  decide +kernel
def t173398 : CertTree := (.branch false t200370 [(2,t200371),(7,t200372)])
theorem t173398_ok : checkTreeNode 11 72 12 [3,1,0,10,8,5,6,0,2,7] [] [] t173398 = true := by
  dsimp only [t173398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200370_ok,t200371_ok,t200372_ok]
  decide +kernel
def t173397 : CertTree := (.branch false t200367 [(2,t200368),(7,t200369)])
theorem t173397_ok : checkTreeNode 11 72 12 [3,1,0,8,10,5,6,0,2,7] [] [] t173397 = true := by
  dsimp only [t173397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200367_ok,t200368_ok,t200369_ok]
  decide +kernel
def t173396 : CertTree := (.advance 4 6 t200366)
theorem t173396_ok : checkTreeNode 11 72 12 [3,1,0,9,7,5,6,0,2,8] [] [] t173396 = true := by
  dsimp only [t173396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200366_ok]
  decide +kernel
def t173395 : CertTree := (.branch false t200363 [(2,t200364),(7,t200365)])
theorem t173395_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,6,0,2,8] [] [] t173395 = true := by
  dsimp only [t173395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200363_ok,t200364_ok,t200365_ok]
  decide +kernel
def t173394 : CertTree := (.branch false t200359 [(2,t200360),(3,t200361),(6,t200362)])
theorem t173394_ok : checkTreeNode 11 72 12 [3,1,0,0,6,5,0,8,2,7] [] [] t173394 = true := by
  dsimp only [t173394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200359_ok,t200360_ok,t200361_ok,t200362_ok]
  decide +kernel
def t173393 : CertTree := (.branch false t200356 [(2,t200357),(7,t200358)])
theorem t173393_ok : checkTreeNode 11 72 12 [3,1,0,10,6,5,8,0,2,7] [] [] t173393 = true := by
  dsimp only [t173393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200356_ok,t200357_ok,t200358_ok]
  decide +kernel
def t173392 : CertTree := (.branch false t200353 [(2,t200354),(7,t200355)])
theorem t173392_ok : checkTreeNode 11 72 12 [3,1,0,8,6,5,10,0,2,7] [] [] t173392 = true := by
  dsimp only [t173392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200353_ok,t200354_ok,t200355_ok]
  decide +kernel
def t173391 : CertTree := (.branch false t200349 [(2,t200350),(3,t200351),(6,t200352)])
theorem t173391_ok : checkTreeNode 11 72 12 [3,1,0,0,6,5,0,7,2,8] [] [] t173391 = true := by
  dsimp only [t173391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200349_ok,t200350_ok,t200351_ok,t200352_ok]
  decide +kernel
def t173390 : CertTree := (.advance 5 7 t200348)
theorem t173390_ok : checkTreeNode 11 72 12 [3,1,0,9,6,5,7,0,2,8] [] [] t173390 = true := by
  dsimp only [t173390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200348_ok]
  decide +kernel
def t173389 : CertTree := (.branch false t200345 [(2,t200346),(7,t200347)])
theorem t173389_ok : checkTreeNode 11 72 12 [3,1,0,7,6,5,9,0,2,8] [] [] t173389 = true := by
  dsimp only [t173389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200345_ok,t200346_ok,t200347_ok]
  decide +kernel
def t173388 : CertTree := (.branch false t200342 [(2,t200343),(4,t200344)])
theorem t173388_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,11,8,2,7] [] [] t173388 = true := by
  dsimp only [t173388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200342_ok,t200343_ok,t200344_ok]
  decide +kernel
def t173387 : CertTree := (.conflictDup 3 5 7 10)
theorem t173387_ok : checkTreeNode 11 72 12 [3,1,0,6,11,5,0,8,2,7] [] [] t173387 = true := by
  decide +kernel
def t173386 : CertTree := (.conflictDup 2 4 7 10)
theorem t173386_ok : checkTreeNode 11 72 12 [3,1,11,6,0,5,0,8,2,7] [] [] t173386 = true := by
  decide +kernel
def t173385 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173385_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,0,8,2,7] [11] [] t173385 = true := by
  decide +kernel
def t173384 : CertTree := (.advance 7 9 t200341)
theorem t173384_ok : checkTreeNode 11 72 12 [3,1,0,6,11,5,8,10,2,7] [] [] t173384 = true := by
  dsimp only [t173384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200341_ok]
  decide +kernel
def t173383 : CertTree := (.conflictDup 1 3 7 9)
theorem t173383_ok : checkTreeNode 11 72 12 [3,1,11,6,0,5,8,10,2,7] [] [] t173383 = true := by
  decide +kernel
def t173382 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173382_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,8,10,2,7] [11] [] t173382 = true := by
  decide +kernel
def t173381 : CertTree := (.conflictDup 5 7 7 9)
theorem t173381_ok : checkTreeNode 11 72 12 [3,1,0,6,10,5,8,11,2,7] [] [] t173381 = true := by
  decide +kernel
def t173380 : CertTree := (.conflictDup 0 3 4 6)
theorem t173380_ok : checkTreeNode 11 72 12 [3,1,11,6,10,5,8,0,2,7] [] [] t173380 = true := by
  decide +kernel
def t173379 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173379_ok : checkTreeNode 11 72 12 [3,1,0,6,10,5,8,0,2,7] [11] [] t173379 = true := by
  decide +kernel
def t173378 : CertTree := (.branch false t200338 [(4,t200339),(7,t200340)])
theorem t173378_ok : checkTreeNode 11 72 12 [3,1,10,6,0,5,8,0,2,7] [] [] t173378 = true := by
  dsimp only [t173378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200338_ok,t200339_ok,t200340_ok]
  decide +kernel
def t173377 : CertTree := (.conflictDup 4 6 7 9)
theorem t173377_ok : checkTreeNode 11 72 12 [3,1,0,6,8,5,10,11,2,7] [] [] t173377 = true := by
  decide +kernel
def t173376 : CertTree := (.conflictDup 0 3 5 7)
theorem t173376_ok : checkTreeNode 11 72 12 [3,1,11,6,8,5,10,0,2,7] [] [] t173376 = true := by
  decide +kernel
def t173375 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173375_ok : checkTreeNode 11 72 12 [3,1,0,6,8,5,10,0,2,7] [11] [] t173375 = true := by
  decide +kernel
def t173374 : CertTree := (.branch false t200335 [(2,t200336),(4,t200337)])
theorem t173374_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,11,7,2,8] [] [] t173374 = true := by
  dsimp only [t173374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200335_ok,t200336_ok,t200337_ok]
  decide +kernel
def t173373 : CertTree := (.conflictDup 3 5 7 10)
theorem t173373_ok : checkTreeNode 11 72 12 [3,1,0,6,11,5,0,7,2,8] [] [] t173373 = true := by
  decide +kernel
def t173372 : CertTree := (.conflictDup 2 4 7 10)
theorem t173372_ok : checkTreeNode 11 72 12 [3,1,11,6,0,5,0,7,2,8] [] [] t173372 = true := by
  decide +kernel
def t173371 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173371_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,0,7,2,8] [11] [] t173371 = true := by
  decide +kernel
def t173370 : CertTree := (.conflictDup 4 7 7 10)
theorem t173370_ok : checkTreeNode 11 72 12 [3,1,0,6,9,5,7,11,2,8] [] [] t173370 = true := by
  decide +kernel
def t173369 : CertTree := (.conflictDup 1 3 5 7)
theorem t173369_ok : checkTreeNode 11 72 12 [3,1,11,6,9,5,7,0,2,8] [] [] t173369 = true := by
  decide +kernel
def t173368 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173368_ok : checkTreeNode 11 72 12 [3,1,0,6,9,5,7,0,2,8] [11] [] t173368 = true := by
  decide +kernel
def t173367 : CertTree := (.advance 4 6 t200334)
theorem t173367_ok : checkTreeNode 11 72 12 [3,1,0,6,7,5,0,9,2,8] [] [] t173367 = true := by
  dsimp only [t173367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200334_ok]
  decide +kernel
def t173366 : CertTree := (.conflictDup 4 7 7 10)
theorem t173366_ok : checkTreeNode 11 72 12 [3,1,0,6,7,5,9,11,2,8] [] [] t173366 = true := by
  decide +kernel
def t173365 : CertTree := (.conflictDup 0 4 4 7)
theorem t173365_ok : checkTreeNode 11 72 12 [3,1,11,6,7,5,9,0,2,8] [] [] t173365 = true := by
  decide +kernel
def t173364 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173364_ok : checkTreeNode 11 72 12 [3,1,0,6,7,5,9,0,2,8] [11] [] t173364 = true := by
  decide +kernel
def t173363 : CertTree := (.advance 4 6 t200333)
theorem t173363_ok : checkTreeNode 11 72 12 [3,1,0,6,7,5,0,8,2,9] [] [] t173363 = true := by
  dsimp only [t173363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200333_ok]
  decide +kernel
def t138681 : CertTree := (.conflictDup 4 7 7 10)
theorem t138681_ok : checkTreeNode 11 72 11 [3,1,0,0,8,5,6,10,2,7] [] [] t138681 = true := by
  decide +kernel
def t138680 : CertTree := (.advance 5 7 t173398)
theorem t138680_ok : checkTreeNode 11 72 11 [3,1,0,10,8,5,6,0,2,7] [] [] t138680 = true := by
  dsimp only [t138680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173398_ok]
  decide +kernel
def t138679 : CertTree := (.conflictDup 1 3 5 7)
theorem t138679_ok : checkTreeNode 11 72 11 [3,1,10,0,8,5,6,0,2,7] [] [] t138679 = true := by
  decide +kernel
def t138678 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138678_ok : checkTreeNode 11 72 11 [3,1,0,0,8,5,6,0,2,7] [10] [] t138678 = true := by
  decide +kernel
def t138677 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t138677_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,6,10,2,7] [] [] t138677 = true := by
  decide +kernel
def t138676 : CertTree := (.advance 5 7 t173397)
theorem t138676_ok : checkTreeNode 11 72 11 [3,1,0,8,10,5,6,0,2,7] [] [] t138676 = true := by
  dsimp only [t138676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173397_ok]
  decide +kernel
def t138675 : CertTree := (.conflictDup 1 3 5 7)
theorem t138675_ok : checkTreeNode 11 72 11 [3,1,10,8,0,5,6,0,2,7] [] [] t138675 = true := by
  decide +kernel
def t138674 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138674_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,6,0,2,7] [10] [] t138674 = true := by
  decide +kernel
def t138673 : CertTree := (.advance 5 7 t173396)
theorem t138673_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,6,0,2,8] [] [] t138673 = true := by
  dsimp only [t138673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173396_ok]
  decide +kernel
def t138672 : CertTree := (.advance 5 7 t173395)
theorem t138672_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,6,0,2,8] [] [] t138672 = true := by
  dsimp only [t138672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173395_ok]
  decide +kernel
def t138671 : CertTree := (.advance 4 6 t173394)
theorem t138671_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,0,8,2,7] [] [] t138671 = true := by
  dsimp only [t138671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173394_ok]
  decide +kernel
def t138670 : CertTree := (.conflictDup 4 7 7 10)
theorem t138670_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,8,10,2,7] [] [] t138670 = true := by
  decide +kernel
def t138669 : CertTree := (.advance 4 6 t173393)
theorem t138669_ok : checkTreeNode 11 72 11 [3,1,0,10,6,5,8,0,2,7] [] [] t138669 = true := by
  dsimp only [t138669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173393_ok]
  decide +kernel
def t138668 : CertTree := (.conflictDup 1 3 4 6)
theorem t138668_ok : checkTreeNode 11 72 11 [3,1,10,0,6,5,8,0,2,7] [] [] t138668 = true := by
  decide +kernel
def t138667 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138667_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,8,0,2,7] [10] [] t138667 = true := by
  decide +kernel
def t138666 : CertTree := (.conflictDup 3 6 7 10)
theorem t138666_ok : checkTreeNode 11 72 11 [3,1,0,8,6,5,0,10,2,7] [] [] t138666 = true := by
  decide +kernel
def t138665 : CertTree := (.advance 4 6 t173392)
theorem t138665_ok : checkTreeNode 11 72 11 [3,1,0,8,6,5,10,0,2,7] [] [] t138665 = true := by
  dsimp only [t138665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173392_ok]
  decide +kernel
def t138664 : CertTree := (.conflictDup 1 3 4 6)
theorem t138664_ok : checkTreeNode 11 72 11 [3,1,10,8,6,5,0,0,2,7] [] [] t138664 = true := by
  decide +kernel
def t138663 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138663_ok : checkTreeNode 11 72 11 [3,1,0,8,6,5,0,0,2,7] [10] [] t138663 = true := by
  decide +kernel
def t138662 : CertTree := (.advance 4 6 t173391)
theorem t138662_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,0,7,2,8] [] [] t138662 = true := by
  dsimp only [t138662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173391_ok]
  decide +kernel
def t138661 : CertTree := (.advance 4 6 t173390)
theorem t138661_ok : checkTreeNode 11 72 11 [3,1,0,9,6,5,7,0,2,8] [] [] t138661 = true := by
  dsimp only [t138661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173390_ok]
  decide +kernel
def t138660 : CertTree := (.advance 4 6 t173389)
theorem t138660_ok : checkTreeNode 11 72 11 [3,1,0,7,6,5,9,0,2,8] [] [] t138660 = true := by
  dsimp only [t138660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173389_ok]
  decide +kernel
def t138659 : CertTree := (.branch false t173385 [(2,t173386),(4,t173387),(6,t173388)])
theorem t138659_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,0,8,2,7] [] [] t138659 = true := by
  dsimp only [t138659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173385_ok,t173386_ok,t173387_ok,t173388_ok]
  decide +kernel
def t138658 : CertTree := (.branch false t173382 [(2,t173383),(4,t173384)])
theorem t138658_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,8,10,2,7] [] [] t138658 = true := by
  dsimp only [t138658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173382_ok,t173383_ok,t173384_ok]
  decide +kernel
def t138657 : CertTree := (.branch false t173379 [(2,t173380),(7,t173381)])
theorem t138657_ok : checkTreeNode 11 72 11 [3,1,0,6,10,5,8,0,2,7] [] [] t138657 = true := by
  dsimp only [t138657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173379_ok,t173380_ok,t173381_ok]
  decide +kernel
def t138656 : CertTree := (.advance 1 3 t173378)
theorem t138656_ok : checkTreeNode 11 72 11 [3,1,10,6,0,5,8,0,2,7] [] [] t138656 = true := by
  dsimp only [t138656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173378_ok]
  decide +kernel
def t138655 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138655_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,8,0,2,7] [10] [] t138655 = true := by
  decide +kernel
def t138654 : CertTree := (.conflictDup 3 6 7 10)
theorem t138654_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,0,10,2,7] [] [] t138654 = true := by
  decide +kernel
def t138653 : CertTree := (.branch false t173375 [(2,t173376),(7,t173377)])
theorem t138653_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,10,0,2,7] [] [] t138653 = true := by
  dsimp only [t138653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173375_ok,t173376_ok,t173377_ok]
  decide +kernel
def t138652 : CertTree := (.conflictDup 0 3 3 5)
theorem t138652_ok : checkTreeNode 11 72 11 [3,1,10,6,8,5,0,0,2,7] [] [] t138652 = true := by
  decide +kernel
def t138651 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138651_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,0,0,2,7] [10] [] t138651 = true := by
  decide +kernel
def t138650 : CertTree := (.branch false t173371 [(2,t173372),(4,t173373),(6,t173374)])
theorem t138650_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,0,7,2,8] [] [] t138650 = true := by
  dsimp only [t138650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173371_ok,t173372_ok,t173373_ok,t173374_ok]
  decide +kernel
def t138649 : CertTree := (.conflictDup 3 6 7 10)
theorem t138649_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,0,7,2,10] [] [] t138649 = true := by
  decide +kernel
def t138648 : CertTree := (.conflictDup 3 6 6 9)
theorem t138648_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,10,7,2,0] [] [] t138648 = true := by
  decide +kernel
def t138647 : CertTree := (.conflictDup 0 3 3 5)
theorem t138647_ok : checkTreeNode 11 72 11 [3,1,10,6,8,5,0,7,2,0] [] [] t138647 = true := by
  decide +kernel
def t138646 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138646_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,0,7,2,0] [10] [] t138646 = true := by
  decide +kernel
def t138645 : CertTree := (.branch false t173368 [(2,t173369),(7,t173370)])
theorem t138645_ok : checkTreeNode 11 72 11 [3,1,0,6,9,5,7,0,2,8] [] [] t138645 = true := by
  dsimp only [t138645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173368_ok,t173369_ok,t173370_ok]
  decide +kernel
def t138644 : CertTree := (.conflictDup 5 7 7 9)
theorem t138644_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,7,10,2,9] [] [] t138644 = true := by
  decide +kernel
def t138643 : CertTree := (.conflictDup 1 3 8 10)
theorem t138643_ok : checkTreeNode 11 72 11 [3,1,10,6,8,5,7,0,2,9] [] [] t138643 = true := by
  decide +kernel
def t138642 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t138642_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,7,0,2,9] [10] [] t138642 = true := by
  decide +kernel
def t138641 : CertTree := (.advance 7 9 t173367)
theorem t138641_ok : checkTreeNode 11 72 11 [3,1,0,6,7,5,0,9,2,8] [] [] t138641 = true := by
  dsimp only [t138641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173367_ok]
  decide +kernel
def t138640 : CertTree := (.branch false t173364 [(2,t173365),(7,t173366)])
theorem t138640_ok : checkTreeNode 11 72 11 [3,1,0,6,7,5,9,0,2,8] [] [] t138640 = true := by
  dsimp only [t138640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173364_ok,t173365_ok,t173366_ok]
  decide +kernel
def t138639 : CertTree := (.advance 8 10 t173363)
theorem t138639_ok : checkTreeNode 11 72 11 [3,1,0,6,7,5,0,8,2,9] [] [] t138639 = true := by
  dsimp only [t138639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173363_ok]
  decide +kernel
def t99900 : CertTree := (.branch false t138678 [(2,t138679),(3,t138680),(7,t138681)])
theorem t99900_ok : checkTreeNode 11 72 10 [3,1,0,0,8,5,6,0,2,7] [] [] t99900 = true := by
  dsimp only [t99900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138678_ok,t138679_ok,t138680_ok,t138681_ok]
  decide +kernel
def t99899 : CertTree := (.branch false t138674 [(2,t138675),(4,t138676),(7,t138677)])
theorem t99899_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,6,0,2,7] [] [] t99899 = true := by
  dsimp only [t99899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138674_ok,t138675_ok,t138676_ok,t138677_ok]
  decide +kernel
def t99898 : CertTree := (.conflictDup 5 7 7 9)
theorem t99898_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,6,9,2,8] [] [] t99898 = true := by
  decide +kernel
def t99897 : CertTree := (.advance 8 10 t138673)
theorem t99897_ok : checkTreeNode 11 72 10 [3,1,0,9,7,5,6,0,2,8] [] [] t99897 = true := by
  dsimp only [t99897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138673_ok]
  decide +kernel
def t99896 : CertTree := (.conflictDup 1 3 8 10)
theorem t99896_ok : checkTreeNode 11 72 10 [3,1,9,0,7,5,6,0,2,8] [] [] t99896 = true := by
  decide +kernel
def t99895 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t99895_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,6,0,2,8] [9] [] t99895 = true := by
  decide +kernel
def t99894 : CertTree := (.conflictDup 5 7 8 10)
theorem t99894_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,6,0,2,9] [] [] t99894 = true := by
  decide +kernel
def t99893 : CertTree := (.conflictDup 5 7 7 9)
theorem t99893_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,6,9,2,0] [] [] t99893 = true := by
  decide +kernel
def t99892 : CertTree := (.conflictDup 1 4 4 7)
theorem t99892_ok : checkTreeNode 11 72 10 [3,1,9,8,7,5,6,0,2,0] [] [] t99892 = true := by
  decide +kernel
def t99891 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99891_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,6,0,2,0] [9] [] t99891 = true := by
  decide +kernel
def t99890 : CertTree := (.conflictDup 5 7 7 9)
theorem t99890_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,6,9,2,8] [] [] t99890 = true := by
  decide +kernel
def t99889 : CertTree := (.advance 8 10 t138672)
theorem t99889_ok : checkTreeNode 11 72 10 [3,1,0,7,9,5,6,0,2,8] [] [] t99889 = true := by
  dsimp only [t99889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138672_ok]
  decide +kernel
def t99888 : CertTree := (.conflictDup 1 3 8 10)
theorem t99888_ok : checkTreeNode 11 72 10 [3,1,9,7,0,5,6,0,2,8] [] [] t99888 = true := by
  decide +kernel
def t99887 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t99887_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,6,0,2,8] [9] [] t99887 = true := by
  decide +kernel
def t99886 : CertTree := (.conflictDup 5 7 8 10)
theorem t99886_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,6,0,2,9] [] [] t99886 = true := by
  decide +kernel
def t99885 : CertTree := (.conflictDup 5 7 7 9)
theorem t99885_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,6,9,2,0] [] [] t99885 = true := by
  decide +kernel
def t99884 : CertTree := (.conflictDup 0 3 4 6)
theorem t99884_ok : checkTreeNode 11 72 10 [3,1,9,7,8,5,6,0,2,0] [] [] t99884 = true := by
  decide +kernel
def t99883 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99883_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,6,0,2,0] [9] [] t99883 = true := by
  decide +kernel
def t99882 : CertTree := (.advance 7 9 t138671)
theorem t99882_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,0,8,2,7] [] [] t99882 = true := by
  dsimp only [t99882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138671_ok]
  decide +kernel
def t99881 : CertTree := (.branch false t138667 [(2,t138668),(3,t138669),(7,t138670)])
theorem t99881_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,8,0,2,7] [] [] t99881 = true := by
  dsimp only [t99881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138667_ok,t138668_ok,t138669_ok,t138670_ok]
  decide +kernel
def t99880 : CertTree := (.branch false t138663 [(2,t138664),(6,t138665),(7,t138666)])
theorem t99880_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,0,0,2,7] [] [] t99880 = true := by
  dsimp only [t99880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138663_ok,t138664_ok,t138665_ok,t138666_ok]
  decide +kernel
def t99879 : CertTree := (.advance 8 10 t138662)
theorem t99879_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,0,7,2,8] [] [] t99879 = true := by
  dsimp only [t99879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138662_ok]
  decide +kernel
def t99878 : CertTree := (.conflictDup 4 6 7 9)
theorem t99878_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,7,9,2,8] [] [] t99878 = true := by
  decide +kernel
def t99877 : CertTree := (.advance 8 10 t138661)
theorem t99877_ok : checkTreeNode 11 72 10 [3,1,0,9,6,5,7,0,2,8] [] [] t99877 = true := by
  dsimp only [t99877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138661_ok]
  decide +kernel
def t99876 : CertTree := (.conflictDup 1 3 8 10)
theorem t99876_ok : checkTreeNode 11 72 10 [3,1,9,0,6,5,7,0,2,8] [] [] t99876 = true := by
  decide +kernel
def t99875 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t99875_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,7,0,2,8] [9] [] t99875 = true := by
  decide +kernel
def t99874 : CertTree := (.conflictDup 4 6 7 9)
theorem t99874_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,0,9,2,8] [] [] t99874 = true := by
  decide +kernel
def t99873 : CertTree := (.advance 8 10 t138660)
theorem t99873_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,9,0,2,8] [] [] t99873 = true := by
  dsimp only [t99873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138660_ok]
  decide +kernel
def t99872 : CertTree := (.conflictDup 1 3 8 10)
theorem t99872_ok : checkTreeNode 11 72 10 [3,1,9,7,6,5,0,0,2,8] [] [] t99872 = true := by
  decide +kernel
def t99871 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t99871_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,0,0,2,8] [9] [] t99871 = true := by
  decide +kernel
def t99870 : CertTree := (.conflictDup 4 6 8 10)
theorem t99870_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,0,8,2,9] [] [] t99870 = true := by
  decide +kernel
def t99869 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99869_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,9,8,2,0] [] [] t99869 = true := by
  decide +kernel
def t99868 : CertTree := (.conflictDup 1 3 7 9)
theorem t99868_ok : checkTreeNode 11 72 10 [3,1,9,7,6,5,0,8,2,0] [] [] t99868 = true := by
  decide +kernel
def t99867 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t99867_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,0,8,2,0] [9] [] t99867 = true := by
  decide +kernel
def t99866 : CertTree := (.advance 7 9 t138659)
theorem t99866_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,0,8,2,7] [] [] t99866 = true := by
  dsimp only [t99866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138659_ok]
  decide +kernel
def t99865 : CertTree := (.branch false t138655 [(2,t138656),(4,t138657),(7,t138658)])
theorem t99865_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,8,0,2,7] [] [] t99865 = true := by
  dsimp only [t99865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138655_ok,t138656_ok,t138657_ok,t138658_ok]
  decide +kernel
def t99864 : CertTree := (.branch false t138651 [(2,t138652),(6,t138653),(7,t138654)])
theorem t99864_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,0,0,2,7] [] [] t99864 = true := by
  dsimp only [t99864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138651_ok,t138652_ok,t138653_ok,t138654_ok]
  decide +kernel
def t99863 : CertTree := (.advance 8 10 t138650)
theorem t99863_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,0,7,2,8] [] [] t99863 = true := by
  dsimp only [t99863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138650_ok]
  decide +kernel
def t99862 : CertTree := (.branch false t138646 [(2,t138647),(6,t138648),(9,t138649)])
theorem t99862_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,0,7,2,0] [] [] t99862 = true := by
  dsimp only [t99862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138646_ok,t138647_ok,t138648_ok,t138649_ok]
  decide +kernel
def t99861 : CertTree := (.dual 10001 [(263,p 0x2239482c518820c2),(790,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t99861_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,7,9,2,8] [] [] t99861 = true := by
  decide +kernel
def t99860 : CertTree := (.advance 8 10 t138645)
theorem t99860_ok : checkTreeNode 11 72 10 [3,1,0,6,9,5,7,0,2,8] [] [] t99860 = true := by
  dsimp only [t99860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138645_ok]
  decide +kernel
def t99859 : CertTree := (.conflictDup 1 3 8 10)
theorem t99859_ok : checkTreeNode 11 72 10 [3,1,9,6,0,5,7,0,2,8] [] [] t99859 = true := by
  decide +kernel
def t99858 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t99858_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,7,0,2,8] [9] [] t99858 = true := by
  decide +kernel
def t99857 : CertTree := (.branch false t138642 [(2,t138643),(7,t138644)])
theorem t99857_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,7,0,2,9] [] [] t99857 = true := by
  dsimp only [t99857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138642_ok,t138643_ok,t138644_ok]
  decide +kernel
def t99856 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99856_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,7,9,2,0] [] [] t99856 = true := by
  decide +kernel
def t99855 : CertTree := (.conflictDup 0 3 4 6)
theorem t99855_ok : checkTreeNode 11 72 10 [3,1,9,6,8,5,7,0,2,0] [] [] t99855 = true := by
  decide +kernel
def t99854 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99854_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,7,0,2,0] [9] [] t99854 = true := by
  decide +kernel
def t99853 : CertTree := (.advance 8 10 t138641)
theorem t99853_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,0,9,2,8] [] [] t99853 = true := by
  dsimp only [t99853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138641_ok]
  decide +kernel
def t99852 : CertTree := (.advance 8 10 t138640)
theorem t99852_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,9,0,2,8] [] [] t99852 = true := by
  dsimp only [t99852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138640_ok]
  decide +kernel
def t99851 : CertTree := (.conflictDup 1 3 8 10)
theorem t99851_ok : checkTreeNode 11 72 10 [3,1,9,6,7,5,0,0,2,8] [] [] t99851 = true := by
  decide +kernel
def t99850 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t99850_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,0,0,2,8] [9] [] t99850 = true := by
  decide +kernel
def t99849 : CertTree := (.advance 7 9 t138639)
theorem t99849_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,0,8,2,9] [] [] t99849 = true := by
  dsimp only [t99849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138639_ok]
  decide +kernel
def t99848 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99848_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,9,8,2,0] [] [] t99848 = true := by
  decide +kernel
def t99847 : CertTree := (.conflictDup 1 3 7 9)
theorem t99847_ok : checkTreeNode 11 72 10 [3,1,9,6,7,5,0,8,2,0] [] [] t99847 = true := by
  decide +kernel
def t99846 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t99846_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,0,8,2,0] [9] [] t99846 = true := by
  decide +kernel
def t61637 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t61637_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,6,8,2,7] [] [] t61637 = true := by
  decide +kernel
def t61636 : CertTree := (.advance 8 10 t99900)
theorem t61636_ok : checkTreeNode 11 72 9 [3,1,0,0,8,5,6,0,2,7] [] [] t61636 = true := by
  dsimp only [t61636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99900_ok]
  decide +kernel
def t61635 : CertTree := (.advance 8 10 t99899)
theorem t61635_ok : checkTreeNode 11 72 9 [3,1,0,8,0,5,6,0,2,7] [] [] t61635 = true := by
  dsimp only [t61635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99899_ok]
  decide +kernel
def t61634 : CertTree := (.conflictDup 1 3 8 10)
theorem t61634_ok : checkTreeNode 11 72 9 [3,1,8,0,0,5,6,0,2,7] [] [] t61634 = true := by
  decide +kernel
def t61633 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t61633_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,6,0,2,7] [8] [] t61633 = true := by
  decide +kernel
def t61632 : CertTree := (.branch false t99895 [(2,t99896),(3,t99897),(7,t99898)])
theorem t61632_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,6,0,2,8] [] [] t61632 = true := by
  dsimp only [t61632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99895_ok,t99896_ok,t99897_ok,t99898_ok]
  decide +kernel
def t61631 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61631_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,6,8,2,0] [] [] t61631 = true := by
  decide +kernel
def t61630 : CertTree := (.branch false t99891 [(2,t99892),(7,t99893),(9,t99894)])
theorem t61630_ok : checkTreeNode 11 72 9 [3,1,0,8,7,5,6,0,2,0] [] [] t61630 = true := by
  dsimp only [t61630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99891_ok,t99892_ok,t99893_ok,t99894_ok]
  decide +kernel
def t61629 : CertTree := (.conflictDup 0 3 4 6)
theorem t61629_ok : checkTreeNode 11 72 9 [3,1,8,0,7,5,6,0,2,0] [] [] t61629 = true := by
  decide +kernel
def t61628 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61628_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,6,0,2,0] [8] [] t61628 = true := by
  decide +kernel
def t61627 : CertTree := (.branch false t99887 [(2,t99888),(4,t99889),(7,t99890)])
theorem t61627_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,6,0,2,8] [] [] t61627 = true := by
  dsimp only [t61627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99887_ok,t99888_ok,t99889_ok,t99890_ok]
  decide +kernel
def t61626 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61626_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,6,8,2,0] [] [] t61626 = true := by
  decide +kernel
def t61625 : CertTree := (.branch false t99883 [(2,t99884),(7,t99885),(9,t99886)])
theorem t61625_ok : checkTreeNode 11 72 9 [3,1,0,7,8,5,6,0,2,0] [] [] t61625 = true := by
  dsimp only [t61625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99883_ok,t99884_ok,t99885_ok,t99886_ok]
  decide +kernel
def t61624 : CertTree := (.dual 10000 [(294,p 0x2a529254a41c78a520528c2944),(1471,p 0xa94a49521071e2948),(588,p 0xa94a48a420314a),(294,p 0xa94a489420294a),(882,p 0x54a524294a)] [])
theorem t61624_ok : checkTreeNode 11 72 9 [3,1,8,7,0,5,6,0,2,0] [] [] t61624 = true := by
  decide +kernel
def t61623 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61623_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,6,0,2,0] [8] [] t61623 = true := by
  decide +kernel
def t61622 : CertTree := (.advance 8 10 t99882)
theorem t61622_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,8,2,7] [] [] t61622 = true := by
  dsimp only [t61622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99882_ok]
  decide +kernel
def t61621 : CertTree := (.advance 8 10 t99881)
theorem t61621_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,8,0,2,7] [] [] t61621 = true := by
  dsimp only [t61621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99881_ok]
  decide +kernel
def t61620 : CertTree := (.advance 8 10 t99880)
theorem t61620_ok : checkTreeNode 11 72 9 [3,1,0,8,6,5,0,0,2,7] [] [] t61620 = true := by
  dsimp only [t61620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99880_ok]
  decide +kernel
def t61619 : CertTree := (.conflictDup 1 3 8 10)
theorem t61619_ok : checkTreeNode 11 72 9 [3,1,8,0,6,5,0,0,2,7] [] [] t61619 = true := by
  decide +kernel
def t61618 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t61618_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,0,2,7] [8] [] t61618 = true := by
  decide +kernel
def t61617 : CertTree := (.advance 7 9 t99879)
theorem t61617_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,7,2,8] [] [] t61617 = true := by
  dsimp only [t61617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99879_ok]
  decide +kernel
def t61616 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61616_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,8,7,2,0] [] [] t61616 = true := by
  decide +kernel
def t61615 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a94730939439c834618830c2),(5834,p 0x5294)] [])
theorem t61615_ok : checkTreeNode 11 72 9 [3,1,0,8,6,5,0,7,2,0] [] [] t61615 = true := by
  decide +kernel
def t61614 : CertTree := (.conflictDup 1 3 7 9)
theorem t61614_ok : checkTreeNode 11 72 9 [3,1,8,0,6,5,0,7,2,0] [] [] t61614 = true := by
  decide +kernel
def t61613 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t61613_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,7,2,0] [8] [] t61613 = true := by
  decide +kernel
def t61612 : CertTree := (.branch false t99875 [(2,t99876),(3,t99877),(7,t99878)])
theorem t61612_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,7,0,2,8] [] [] t61612 = true := by
  dsimp only [t61612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99875_ok,t99876_ok,t99877_ok,t99878_ok]
  decide +kernel
def t61611 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61611_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,7,8,2,0] [] [] t61611 = true := by
  decide +kernel
def t61610 : CertTree := (.dual 23 [(1,p 0xa94a4952907148309414420834618830c2),(1,p 0x54a524a94838a4184a0a34618828c2)] [])
theorem t61610_ok : checkTreeNode 11 72 9 [3,1,0,8,6,5,7,0,2,0] [] [] t61610 = true := by
  decide +kernel
def t61609 : CertTree := (.conflictDup 0 3 5 7)
theorem t61609_ok : checkTreeNode 11 72 9 [3,1,8,0,6,5,7,0,2,0] [] [] t61609 = true := by
  decide +kernel
def t61608 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61608_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,7,0,2,0] [8] [] t61608 = true := by
  decide +kernel
def t61607 : CertTree := (.branch false t99871 [(2,t99872),(6,t99873),(7,t99874)])
theorem t61607_ok : checkTreeNode 11 72 9 [3,1,0,7,6,5,0,0,2,8] [] [] t61607 = true := by
  dsimp only [t61607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99871_ok,t99872_ok,t99873_ok,t99874_ok]
  decide +kernel
def t61606 : CertTree := (.branch false t99867 [(2,t99868),(6,t99869),(9,t99870)])
theorem t61606_ok : checkTreeNode 11 72 9 [3,1,0,7,6,5,0,8,2,0] [] [] t61606 = true := by
  dsimp only [t61606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99867_ok,t99868_ok,t99869_ok,t99870_ok]
  decide +kernel
def t61605 : CertTree := (.conflictDup 3 5 5 7)
theorem t61605_ok : checkTreeNode 11 72 9 [3,1,0,7,6,5,8,0,2,0] [] [] t61605 = true := by
  decide +kernel
def t61604 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c8),(2,p 0xa94a49554839839ca),(2,p 0x54a524a9e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t61604_ok : checkTreeNode 11 72 9 [3,1,8,7,6,5,0,0,2,0] [] [] t61604 = true := by
  decide +kernel
def t61603 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t61603_ok : checkTreeNode 11 72 9 [3,1,0,7,6,5,0,0,2,0] [8] [] t61603 = true := by
  decide +kernel
def t61602 : CertTree := (.advance 8 10 t99866)
theorem t61602_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,8,2,7] [] [] t61602 = true := by
  dsimp only [t61602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99866_ok]
  decide +kernel
def t61601 : CertTree := (.advance 8 10 t99865)
theorem t61601_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,8,0,2,7] [] [] t61601 = true := by
  dsimp only [t61601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99865_ok]
  decide +kernel
def t61600 : CertTree := (.advance 8 10 t99864)
theorem t61600_ok : checkTreeNode 11 72 9 [3,1,0,6,8,5,0,0,2,7] [] [] t61600 = true := by
  dsimp only [t61600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99864_ok]
  decide +kernel
def t61599 : CertTree := (.conflictDup 1 3 8 10)
theorem t61599_ok : checkTreeNode 11 72 9 [3,1,8,6,0,5,0,0,2,7] [] [] t61599 = true := by
  decide +kernel
def t61598 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t61598_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,0,2,7] [8] [] t61598 = true := by
  decide +kernel
def t61597 : CertTree := (.advance 7 9 t99863)
theorem t61597_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,7,2,8] [] [] t61597 = true := by
  dsimp only [t61597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99863_ok]
  decide +kernel
def t61596 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61596_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,8,7,2,0] [] [] t61596 = true := by
  decide +kernel
def t61595 : CertTree := (.advance 7 9 t99862)
theorem t61595_ok : checkTreeNode 11 72 9 [3,1,0,6,8,5,0,7,2,0] [] [] t61595 = true := by
  dsimp only [t61595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99862_ok]
  decide +kernel
def t61594 : CertTree := (.conflictDup 1 3 7 9)
theorem t61594_ok : checkTreeNode 11 72 9 [3,1,8,6,0,5,0,7,2,0] [] [] t61594 = true := by
  decide +kernel
def t61593 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t61593_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,7,2,0] [8] [] t61593 = true := by
  decide +kernel
def t61592 : CertTree := (.branch false t99858 [(2,t99859),(4,t99860),(7,t99861)])
theorem t61592_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,7,0,2,8] [] [] t61592 = true := by
  dsimp only [t61592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99858_ok,t99859_ok,t99860_ok,t99861_ok]
  decide +kernel
def t61591 : CertTree := (.dual 10002 [(417,p 0x54a5245290294722314824418820c2),(1250,p 0x2a529229481a314824418820c2),(2500,p 0xa528294a)] [])
theorem t61591_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,7,8,2,0] [] [] t61591 = true := by
  decide +kernel
def t61590 : CertTree := (.branch false t99854 [(2,t99855),(7,t99856),(9,t99857)])
theorem t61590_ok : checkTreeNode 11 72 9 [3,1,0,6,8,5,7,0,2,0] [] [] t61590 = true := by
  dsimp only [t61590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99854_ok,t99855_ok,t99856_ok,t99857_ok]
  decide +kernel
def t61589 : CertTree := (.conflictDup 0 3 5 7)
theorem t61589_ok : checkTreeNode 11 72 9 [3,1,8,6,0,5,7,0,2,0] [] [] t61589 = true := by
  decide +kernel
def t61588 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61588_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,7,0,2,0] [8] [] t61588 = true := by
  decide +kernel
def t61587 : CertTree := (.branch false t99850 [(2,t99851),(6,t99852),(7,t99853)])
theorem t61587_ok : checkTreeNode 11 72 9 [3,1,0,6,7,5,0,0,2,8] [] [] t61587 = true := by
  dsimp only [t61587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99850_ok,t99851_ok,t99852_ok,t99853_ok]
  decide +kernel
def t61586 : CertTree := (.branch false t99846 [(2,t99847),(6,t99848),(9,t99849)])
theorem t61586_ok : checkTreeNode 11 72 9 [3,1,0,6,7,5,0,8,2,0] [] [] t61586 = true := by
  dsimp only [t61586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99846_ok,t99847_ok,t99848_ok,t99849_ok]
  decide +kernel
def t61585 : CertTree := (.conflictDup 3 5 5 7)
theorem t61585_ok : checkTreeNode 11 72 9 [3,1,0,6,7,5,8,0,2,0] [] [] t61585 = true := by
  decide +kernel
def t61584 : CertTree := (.conflictDup 0 3 4 6)
theorem t61584_ok : checkTreeNode 11 72 9 [3,1,8,6,7,5,0,0,2,0] [] [] t61584 = true := by
  decide +kernel
def t61583 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t61583_ok : checkTreeNode 11 72 9 [3,1,0,6,7,5,0,0,2,0] [8] [] t61583 = true := by
  decide +kernel
def t31427 : CertTree := (.branch false t61633 [(2,t61634),(3,t61635),(4,t61636),(7,t61637)])
theorem t31427_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,6,0,2,7] [] [] t31427 = true := by
  dsimp only [t31427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61633_ok,t61634_ok,t61635_ok,t61636_ok,t61637_ok]
  decide +kernel
def t31426 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31426_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,6,7,2,0] [] [] t31426 = true := by
  decide +kernel
def t31425 : CertTree := (.branch false t61628 [(2,t61629),(3,t61630),(7,t61631),(9,t61632)])
theorem t31425_ok : checkTreeNode 11 72 8 [3,1,0,0,7,5,6,0,2,0] [] [] t31425 = true := by
  dsimp only [t31425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61628_ok,t61629_ok,t61630_ok,t61631_ok,t61632_ok]
  decide +kernel
def t31424 : CertTree := (.branch false t61623 [(2,t61624),(4,t61625),(7,t61626),(9,t61627)])
theorem t31424_ok : checkTreeNode 11 72 8 [3,1,0,7,0,5,6,0,2,0] [] [] t31424 = true := by
  dsimp only [t31424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61623_ok,t61624_ok,t61625_ok,t61626_ok,t61627_ok]
  decide +kernel
def t31423 : CertTree := (.conflictDup 0 3 5 7)
theorem t31423_ok : checkTreeNode 11 72 8 [3,1,7,0,0,5,6,0,2,0] [] [] t31423 = true := by
  decide +kernel
def t31422 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31422_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,6,0,2,0] [7] [] t31422 = true := by
  decide +kernel
def t31421 : CertTree := (.branch false t61618 [(2,t61619),(3,t61620),(6,t61621),(7,t61622)])
theorem t31421_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,0,0,2,7] [] [] t31421 = true := by
  dsimp only [t31421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61618_ok,t61619_ok,t61620_ok,t61621_ok,t61622_ok]
  decide +kernel
def t31420 : CertTree := (.branch false t61613 [(2,t61614),(3,t61615),(6,t61616),(9,t61617)])
theorem t31420_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,0,7,2,0] [] [] t31420 = true := by
  dsimp only [t31420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61613_ok,t61614_ok,t61615_ok,t61616_ok,t61617_ok]
  decide +kernel
def t31419 : CertTree := (.branch false t61608 [(2,t61609),(3,t61610),(7,t61611),(9,t61612)])
theorem t31419_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,7,0,2,0] [] [] t31419 = true := by
  dsimp only [t31419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61608_ok,t61609_ok,t61610_ok,t61611_ok,t61612_ok]
  decide +kernel
def t31418 : CertTree := (.branch false t61603 [(2,t61604),(6,t61605),(7,t61606),(9,t61607)])
theorem t31418_ok : checkTreeNode 11 72 8 [3,1,0,7,6,5,0,0,2,0] [] [] t31418 = true := by
  dsimp only [t31418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61603_ok,t61604_ok,t61605_ok,t61606_ok,t61607_ok]
  decide +kernel
def t31417 : CertTree := (.conflictDup 0 3 4 6)
theorem t31417_ok : checkTreeNode 11 72 8 [3,1,7,0,6,5,0,0,2,0] [] [] t31417 = true := by
  decide +kernel
def t31416 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t31416_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,0,0,2,0] [7] [] t31416 = true := by
  decide +kernel
def t31415 : CertTree := (.branch false t61598 [(2,t61599),(4,t61600),(6,t61601),(7,t61602)])
theorem t31415_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,0,0,2,7] [] [] t31415 = true := by
  dsimp only [t31415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61598_ok,t61599_ok,t61600_ok,t61601_ok,t61602_ok]
  decide +kernel
def t31414 : CertTree := (.branch false t61593 [(2,t61594),(4,t61595),(6,t61596),(9,t61597)])
theorem t31414_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,0,7,2,0] [] [] t31414 = true := by
  dsimp only [t31414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61593_ok,t61594_ok,t61595_ok,t61596_ok,t61597_ok]
  decide +kernel
def t31413 : CertTree := (.branch false t61588 [(2,t61589),(4,t61590),(7,t61591),(9,t61592)])
theorem t31413_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,7,0,2,0] [] [] t31413 = true := by
  dsimp only [t31413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61588_ok,t61589_ok,t61590_ok,t61591_ok,t61592_ok]
  decide +kernel
def t31412 : CertTree := (.branch false t61583 [(2,t61584),(6,t61585),(7,t61586),(9,t61587)])
theorem t31412_ok : checkTreeNode 11 72 8 [3,1,0,6,7,5,0,0,2,0] [] [] t31412 = true := by
  dsimp only [t31412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61583_ok,t61584_ok,t61585_ok,t61586_ok,t61587_ok]
  decide +kernel
def t31411 : CertTree := (.dual 10000 [(385,p 0x1529492aa92730f1ca40e51852882942),(1153,p 0x54a524aa641cc3462902946),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t31411_ok : checkTreeNode 11 72 8 [3,1,7,6,0,5,0,0,2,0] [] [] t31411 = true := by
  decide +kernel
def t31410 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31410_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,0,0,2,0] [7] [] t31410 = true := by
  decide +kernel
def t13197 : CertTree := (.branch false t31422 [(2,t31423),(3,t31424),(4,t31425),(7,t31426),(9,t31427)])
theorem t13197_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,6,0,2,0] [] [] t13197 = true := by
  dsimp only [t13197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31422_ok,t31423_ok,t31424_ok,t31425_ok,t31426_ok,t31427_ok]
  decide +kernel
def t13196 : CertTree := (.branch false t31416 [(2,t31417),(3,t31418),(6,t31419),(7,t31420),(9,t31421)])
theorem t13196_ok : checkTreeNode 11 72 7 [3,1,0,0,6,5,0,0,2,0] [] [] t13196 = true := by
  dsimp only [t13196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31416_ok,t31417_ok,t31418_ok,t31419_ok,t31420_ok,t31421_ok]
  decide +kernel
def t13195 : CertTree := (.branch false t31410 [(2,t31411),(4,t31412),(6,t31413),(7,t31414),(9,t31415)])
theorem t13195_ok : checkTreeNode 11 72 7 [3,1,0,6,0,5,0,0,2,0] [] [] t13195 = true := by
  dsimp only [t13195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31410_ok,t31411_ok,t31412_ok,t31413_ok,t31414_ok,t31415_ok]
  decide +kernel
end Pure11L72
