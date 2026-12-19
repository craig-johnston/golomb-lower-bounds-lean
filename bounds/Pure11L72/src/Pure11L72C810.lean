import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230157 : CertTree := (.conflictDup 2 5 7 10)
theorem t230157_ok : checkTreeNode 11 72 18 [2,1,11,8,7,6,10,17,4,5] [] [] t230157 = true := by
  decide +kernel
def t230156 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230156_ok : checkTreeNode 11 72 18 [2,1,11,8,7,6,10,0,4,5] [17] [] t230156 = true := by
  decide +kernel
def t229419 : CertTree := (.conflictDup 3 6 7 10)
theorem t229419_ok : checkTreeNode 11 72 17 [2,1,11,8,10,7,6,16,4,5] [15] [] t229419 = true := by
  decide +kernel
def t229418 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229418_ok : checkTreeNode 11 72 17 [2,1,11,8,10,7,6,0,4,5] [16,15] [] t229418 = true := by
  decide +kernel
def t229417 : CertTree := (.conflictDup 0 4 7 10)
theorem t229417_ok : checkTreeNode 11 72 17 [2,1,10,12,7,8,6,16,4,5] [] [] t229417 = true := by
  decide +kernel
def t229416 : CertTree := (.dual 1 [] [])
theorem t229416_ok : checkTreeNode 11 72 17 [2,1,10,12,7,8,6,0,4,5] [16] [] t229416 = true := by
  decide +kernel
def t229415 : CertTree := (.branch false t230156 [(7,t230157)])
theorem t229415_ok : checkTreeNode 11 72 17 [2,1,11,8,7,6,10,0,4,5] [] [] t229415 = true := by
  dsimp only [t229415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230156_ok,t230157_ok]
  decide +kernel
def t227526 : CertTree := (.conflictDup 2 4 7 9)
theorem t227526_ok : checkTreeNode 11 72 16 [2,1,11,8,10,7,6,15,4,5] [] [] t227526 = true := by
  decide +kernel
def t227525 : CertTree := (.branch false t229418 [(7,t229419)])
theorem t227525_ok : checkTreeNode 11 72 16 [2,1,11,8,10,7,6,0,4,5] [15] [] t227525 = true := by
  dsimp only [t227525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229418_ok,t229419_ok]
  decide +kernel
def t227524 : CertTree := (.branch false t229416 [(7,t229417)])
theorem t227524_ok : checkTreeNode 11 72 16 [2,1,10,12,7,8,6,0,4,5] [] [] t227524 = true := by
  dsimp only [t227524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229416_ok,t229417_ok]
  decide +kernel
def t227523 : CertTree := (.conflictDup 3 6 7 10)
theorem t227523_ok : checkTreeNode 11 72 16 [2,1,11,8,10,6,7,15,4,5] [] [] t227523 = true := by
  decide +kernel
def t227522 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t227522_ok : checkTreeNode 11 72 16 [2,1,11,8,10,6,7,0,4,5] [15] [] t227522 = true := by
  decide +kernel
def t227521 : CertTree := (.advance 5 7 t229415)
theorem t227521_ok : checkTreeNode 11 72 16 [2,1,11,8,7,6,10,0,4,5] [] [] t227521 = true := by
  dsimp only [t227521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229415_ok]
  decide +kernel
def t223958 : CertTree := (.branch false t227525 [(7,t227526)])
theorem t223958_ok : checkTreeNode 11 72 15 [2,1,11,8,10,7,6,0,4,5] [] [] t223958 = true := by
  dsimp only [t223958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227525_ok,t227526_ok]
  decide +kernel
def t223957 : CertTree := (.advance 4 6 t227524)
theorem t223957_ok : checkTreeNode 11 72 15 [2,1,10,12,7,8,6,0,4,5] [] [] t223957 = true := by
  dsimp only [t223957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227524_ok]
  decide +kernel
def t223956 : CertTree := (.branch false t227522 [(7,t227523)])
theorem t223956_ok : checkTreeNode 11 72 15 [2,1,11,8,10,6,7,0,4,5] [] [] t223956 = true := by
  dsimp only [t223956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227522_ok,t227523_ok]
  decide +kernel
def t223955 : CertTree := (.advance 3 5 t227521)
theorem t223955_ok : checkTreeNode 11 72 15 [2,1,11,8,7,6,10,0,4,5] [] [] t223955 = true := by
  dsimp only [t223955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227521_ok]
  decide +kernel
def t215532 : CertTree := (.advance 0 3 t223958)
theorem t215532_ok : checkTreeNode 11 72 14 [2,1,11,8,10,7,6,0,4,5] [] [] t215532 = true := by
  dsimp only [t215532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223958_ok]
  decide +kernel
def t215531 : CertTree := (.advance 5 7 t223957)
theorem t215531_ok : checkTreeNode 11 72 14 [2,1,10,12,7,8,6,0,4,5] [] [] t215531 = true := by
  dsimp only [t215531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223957_ok]
  decide +kernel
def t215530 : CertTree := (.conflictDup 0 4 7 10)
theorem t215530_ok : checkTreeNode 11 72 14 [2,1,11,8,7,10,6,13,4,5] [] [] t215530 = true := by
  decide +kernel
def t215529 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215529_ok : checkTreeNode 11 72 14 [2,1,11,8,7,10,6,0,4,5] [13] [] t215529 = true := by
  decide +kernel
def t215528 : CertTree := (.conflictDup 0 3 7 10)
theorem t215528_ok : checkTreeNode 11 72 14 [2,1,13,10,12,6,8,7,4,5] [] [] t215528 = true := by
  decide +kernel
def t215527 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215527_ok : checkTreeNode 11 72 14 [2,1,0,10,12,6,8,7,4,5] [13] [] t215527 = true := by
  decide +kernel
def t215526 : CertTree := (.advance 0 3 t223956)
theorem t215526_ok : checkTreeNode 11 72 14 [2,1,11,8,10,6,7,0,4,5] [] [] t215526 = true := by
  dsimp only [t215526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223956_ok]
  decide +kernel
def t215525 : CertTree := (.advance 0 3 t223955)
theorem t215525_ok : checkTreeNode 11 72 14 [2,1,11,8,7,6,10,0,4,5] [] [] t215525 = true := by
  dsimp only [t215525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223955_ok]
  decide +kernel
def t198403 : CertTree := (.conflictDup 3 5 5 7)
theorem t198403_ok : checkTreeNode 11 72 13 [2,1,0,10,8,12,6,7,4,5] [] [] t198403 = true := by
  decide +kernel
def t198402 : CertTree := (.conflictDup 2 4 6 10)
theorem t198402_ok : checkTreeNode 11 72 13 [2,1,12,10,8,0,6,7,4,5] [] [] t198402 = true := by
  decide +kernel
def t198401 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198401_ok : checkTreeNode 11 72 13 [2,1,0,10,8,0,6,7,4,5] [12] [] t198401 = true := by
  decide +kernel
def t198400 : CertTree := (.conflictDup 4 6 6 10)
theorem t198400_ok : checkTreeNode 11 72 13 [2,1,0,8,10,12,6,7,4,5] [] [] t198400 = true := by
  decide +kernel
def t198399 : CertTree := (.conflictDup 1 3 6 8)
theorem t198399_ok : checkTreeNode 11 72 13 [2,1,12,8,10,0,6,7,4,5] [] [] t198399 = true := by
  decide +kernel
def t198398 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198398_ok : checkTreeNode 11 72 13 [2,1,0,8,10,0,6,7,4,5] [12] [] t198398 = true := by
  decide +kernel
def t198397 : CertTree := (.conflictDup 4 7 7 10)
theorem t198397_ok : checkTreeNode 11 72 13 [2,1,0,10,8,7,6,12,4,5] [11] [] t198397 = true := by
  decide +kernel
def t198396 : CertTree := (.conflictDup 1 3 5 7)
theorem t198396_ok : checkTreeNode 11 72 13 [2,1,12,10,8,7,6,0,4,5] [11] [] t198396 = true := by
  decide +kernel
def t198395 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198395_ok : checkTreeNode 11 72 13 [2,1,0,10,8,7,6,0,4,5] [12,11] [] t198395 = true := by
  decide +kernel
def t198394 : CertTree := (.advance 5 7 t215532)
theorem t198394_ok : checkTreeNode 11 72 13 [2,1,11,8,10,7,6,0,4,5] [] [] t198394 = true := by
  dsimp only [t198394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215532_ok]
  decide +kernel
def t198393 : CertTree := (.conflictDup 4 7 7 10)
theorem t198393_ok : checkTreeNode 11 72 13 [2,1,0,10,7,8,6,12,4,5] [11] [] t198393 = true := by
  decide +kernel
def t198392 : CertTree := (.conflictDup 0 3 4 6)
theorem t198392_ok : checkTreeNode 11 72 13 [2,1,12,10,7,8,6,0,4,5] [11] [] t198392 = true := by
  decide +kernel
def t198391 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198391_ok : checkTreeNode 11 72 13 [2,1,0,10,7,8,6,0,4,5] [12,11] [] t198391 = true := by
  decide +kernel
def t198390 : CertTree := (.conflictDup 4 7 7 10)
theorem t198390_ok : checkTreeNode 11 72 13 [2,1,10,0,7,8,6,12,4,5] [] [] t198390 = true := by
  decide +kernel
def t198389 : CertTree := (.advance 0 3 t215531)
theorem t198389_ok : checkTreeNode 11 72 13 [2,1,10,12,7,8,6,0,4,5] [] [] t198389 = true := by
  dsimp only [t198389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215531_ok]
  decide +kernel
def t198388 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t198388_ok : checkTreeNode 11 72 13 [2,1,10,0,7,8,6,0,4,5] [12] [] t198388 = true := by
  decide +kernel
def t198387 : CertTree := (.conflictDup 2 4 6 9)
theorem t198387_ok : checkTreeNode 11 72 13 [2,1,12,8,7,11,6,10,4,5] [] [] t198387 = true := by
  decide +kernel
def t198386 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t198386_ok : checkTreeNode 11 72 13 [2,1,0,8,7,11,6,10,4,5] [12] [] t198386 = true := by
  decide +kernel
def t198385 : CertTree := (.branch false t215529 [(7,t215530)])
theorem t198385_ok : checkTreeNode 11 72 13 [2,1,11,8,7,10,6,0,4,5] [] [] t198385 = true := by
  dsimp only [t198385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215529_ok,t215530_ok]
  decide +kernel
def t198384 : CertTree := (.conflictDup 0 4 7 10)
theorem t198384_ok : checkTreeNode 11 72 13 [2,1,10,8,7,0,6,12,4,5] [] [] t198384 = true := by
  decide +kernel
def t198383 : CertTree := (.conflictDup 2 4 5 7)
theorem t198383_ok : checkTreeNode 11 72 13 [2,1,10,8,7,12,6,0,4,5] [] [] t198383 = true := by
  decide +kernel
def t198382 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198382_ok : checkTreeNode 11 72 13 [2,1,10,8,7,0,6,0,4,5] [12] [] t198382 = true := by
  decide +kernel
def t198381 : CertTree := (.conflictDup 1 4 6 8)
theorem t198381_ok : checkTreeNode 11 72 13 [2,1,10,7,0,8,6,12,4,5] [] [] t198381 = true := by
  decide +kernel
def t198380 : CertTree := (.conflictDup 0 4 4 6)
theorem t198380_ok : checkTreeNode 11 72 13 [2,1,10,7,12,8,6,0,4,5] [] [] t198380 = true := by
  decide +kernel
def t198379 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t198379_ok : checkTreeNode 11 72 13 [2,1,10,7,0,8,6,0,4,5] [12] [] t198379 = true := by
  decide +kernel
def t198378 : CertTree := (.conflictDup 1 4 6 8)
theorem t198378_ok : checkTreeNode 11 72 13 [2,1,10,7,8,0,6,12,4,5] [] [] t198378 = true := by
  decide +kernel
def t198377 : CertTree := (.conflictDup 1 4 5 7)
theorem t198377_ok : checkTreeNode 11 72 13 [2,1,10,7,8,12,6,0,4,5] [] [] t198377 = true := by
  decide +kernel
def t198376 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198376_ok : checkTreeNode 11 72 13 [2,1,10,7,8,0,6,0,4,5] [12] [] t198376 = true := by
  decide +kernel
def t198375 : CertTree := (.branch false t215527 [(2,t215528)])
theorem t198375_ok : checkTreeNode 11 72 13 [2,1,0,10,12,6,8,7,4,5] [] [] t198375 = true := by
  dsimp only [t198375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215527_ok,t215528_ok]
  decide +kernel
def t198374 : CertTree := (.conflictDup 0 3 6 8)
theorem t198374_ok : checkTreeNode 11 72 13 [2,1,12,10,0,6,8,7,4,5] [] [] t198374 = true := by
  decide +kernel
def t198373 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198373_ok : checkTreeNode 11 72 13 [2,1,0,10,0,6,8,7,4,5] [12] [] t198373 = true := by
  decide +kernel
def t198372 : CertTree := (.conflictDup 3 5 5 7)
theorem t198372_ok : checkTreeNode 11 72 13 [2,1,0,10,8,6,12,7,4,5] [] [] t198372 = true := by
  decide +kernel
def t198371 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t198371_ok : checkTreeNode 11 72 13 [2,1,12,10,8,6,0,7,4,5] [] [] t198371 = true := by
  decide +kernel
def t198370 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t198370_ok : checkTreeNode 11 72 13 [2,1,0,10,8,6,0,7,4,5] [12] [] t198370 = true := by
  decide +kernel
def t198369 : CertTree := (.conflictDup 4 7 7 10)
theorem t198369_ok : checkTreeNode 11 72 13 [2,1,0,10,8,6,7,12,4,5] [11] [] t198369 = true := by
  decide +kernel
def t198368 : CertTree := (.conflictDup 1 3 5 7)
theorem t198368_ok : checkTreeNode 11 72 13 [2,1,12,10,8,6,7,0,4,5] [11] [] t198368 = true := by
  decide +kernel
def t198367 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198367_ok : checkTreeNode 11 72 13 [2,1,0,10,8,6,7,0,4,5] [12,11] [] t198367 = true := by
  decide +kernel
def t198366 : CertTree := (.advance 5 7 t215526)
theorem t198366_ok : checkTreeNode 11 72 13 [2,1,11,8,10,6,7,0,4,5] [] [] t198366 = true := by
  dsimp only [t198366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215526_ok]
  decide +kernel
def t198365 : CertTree := (.advance 4 6 t215525)
theorem t198365_ok : checkTreeNode 11 72 13 [2,1,11,8,7,6,10,0,4,5] [] [] t198365 = true := by
  dsimp only [t198365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215525_ok]
  decide +kernel
def t198364 : CertTree := (.conflictDup 3 6 7 10)
theorem t198364_ok : checkTreeNode 11 72 13 [2,1,0,8,7,6,10,12,4,5] [11] [] t198364 = true := by
  decide +kernel
def t198363 : CertTree := (.conflictDup 0 4 4 7)
theorem t198363_ok : checkTreeNode 11 72 13 [2,1,12,8,7,6,10,0,4,5] [11] [] t198363 = true := by
  decide +kernel
def t198362 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198362_ok : checkTreeNode 11 72 13 [2,1,0,8,7,6,10,0,4,5] [12,11] [] t198362 = true := by
  decide +kernel
def t198361 : CertTree := (.conflictDup 0 4 6 8)
theorem t198361_ok : checkTreeNode 11 72 13 [2,1,10,7,0,6,8,12,4,5] [] [] t198361 = true := by
  decide +kernel
def t198360 : CertTree := (.conflictDup 1 4 4 6)
theorem t198360_ok : checkTreeNode 11 72 13 [2,1,10,7,12,6,8,0,4,5] [] [] t198360 = true := by
  decide +kernel
def t198359 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t198359_ok : checkTreeNode 11 72 13 [2,1,10,7,0,6,8,0,4,5] [12] [] t198359 = true := by
  decide +kernel
def t198358 : CertTree := (.conflictDup 3 6 7 10)
theorem t198358_ok : checkTreeNode 11 72 13 [2,1,0,7,8,6,10,12,4,5] [11] [] t198358 = true := by
  decide +kernel
def t198357 : CertTree := (.conflictDup 0 3 3 5)
theorem t198357_ok : checkTreeNode 11 72 13 [2,1,12,7,8,6,10,0,4,5] [11] [] t198357 = true := by
  decide +kernel
def t198356 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198356_ok : checkTreeNode 11 72 13 [2,1,0,7,8,6,10,0,4,5] [12,11] [] t198356 = true := by
  decide +kernel
def t170839 : CertTree := (.branch false t198401 [(2,t198402),(5,t198403)])
theorem t170839_ok : checkTreeNode 11 72 12 [2,1,0,10,8,0,6,7,4,5] [] [] t170839 = true := by
  dsimp only [t170839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198401_ok,t198402_ok,t198403_ok]
  decide +kernel
def t170838 : CertTree := (.branch false t198398 [(2,t198399),(5,t198400)])
theorem t170838_ok : checkTreeNode 11 72 12 [2,1,0,8,10,0,6,7,4,5] [] [] t170838 = true := by
  dsimp only [t170838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198398_ok,t198399_ok,t198400_ok]
  decide +kernel
def t170837 : CertTree := (.conflictDup 4 6 6 9)
theorem t170837_ok : checkTreeNode 11 72 12 [2,1,0,10,11,7,6,8,4,5] [] [] t170837 = true := by
  decide +kernel
def t170836 : CertTree := (.conflictDup 1 3 7 9)
theorem t170836_ok : checkTreeNode 11 72 12 [2,1,11,10,0,7,6,8,4,5] [] [] t170836 = true := by
  decide +kernel
def t170835 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170835_ok : checkTreeNode 11 72 12 [2,1,0,10,0,7,6,8,4,5] [11] [] t170835 = true := by
  decide +kernel
def t170834 : CertTree := (.conflictDup 3 5 7 10)
theorem t170834_ok : checkTreeNode 11 72 12 [2,1,0,11,8,7,6,10,4,5] [] [] t170834 = true := by
  decide +kernel
def t170833 : CertTree := (.conflictDup 0 3 7 9)
theorem t170833_ok : checkTreeNode 11 72 12 [2,1,11,0,8,7,6,10,4,5] [] [] t170833 = true := by
  decide +kernel
def t170832 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170832_ok : checkTreeNode 11 72 12 [2,1,0,0,8,7,6,10,4,5] [11] [] t170832 = true := by
  decide +kernel
def t170831 : CertTree := (.conflictDup 4 6 7 9)
theorem t170831_ok : checkTreeNode 11 72 12 [2,1,0,10,8,7,6,11,4,5] [] [] t170831 = true := by
  decide +kernel
def t170830 : CertTree := (.conflictDup 2 4 4 7)
theorem t170830_ok : checkTreeNode 11 72 12 [2,1,11,10,8,7,6,0,4,5] [] [] t170830 = true := by
  decide +kernel
def t170829 : CertTree := (.branch false t198395 [(2,t198396),(7,t198397)])
theorem t170829_ok : checkTreeNode 11 72 12 [2,1,0,10,8,7,6,0,4,5] [11] [] t170829 = true := by
  dsimp only [t170829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198395_ok,t198396_ok,t198397_ok]
  decide +kernel
def t170828 : CertTree := (.conflictDup 3 5 7 10)
theorem t170828_ok : checkTreeNode 11 72 12 [2,1,0,8,11,7,6,10,4,5] [] [] t170828 = true := by
  decide +kernel
def t170827 : CertTree := (.conflictDup 2 4 7 10)
theorem t170827_ok : checkTreeNode 11 72 12 [2,1,11,8,0,7,6,10,4,5] [] [] t170827 = true := by
  decide +kernel
def t170826 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170826_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,6,10,4,5] [11] [] t170826 = true := by
  decide +kernel
def t170825 : CertTree := (.conflictDup 4 6 6 8)
theorem t170825_ok : checkTreeNode 11 72 12 [2,1,0,8,10,7,6,11,4,5] [] [] t170825 = true := by
  decide +kernel
def t170824 : CertTree := (.advance 1 3 t198394)
theorem t170824_ok : checkTreeNode 11 72 12 [2,1,11,8,10,7,6,0,4,5] [] [] t170824 = true := by
  dsimp only [t170824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198394_ok]
  decide +kernel
def t170823 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t170823_ok : checkTreeNode 11 72 12 [2,1,0,8,10,7,6,0,4,5] [11] [] t170823 = true := by
  decide +kernel
def t170822 : CertTree := (.conflictDup 4 6 7 9)
theorem t170822_ok : checkTreeNode 11 72 12 [2,1,0,10,7,8,6,11,4,5] [] [] t170822 = true := by
  decide +kernel
def t170821 : CertTree := (.conflictDup 0 3 5 7)
theorem t170821_ok : checkTreeNode 11 72 12 [2,1,11,10,7,8,6,0,4,5] [] [] t170821 = true := by
  decide +kernel
def t170820 : CertTree := (.branch false t198391 [(2,t198392),(7,t198393)])
theorem t170820_ok : checkTreeNode 11 72 12 [2,1,0,10,7,8,6,0,4,5] [11] [] t170820 = true := by
  dsimp only [t170820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198391_ok,t198392_ok,t198393_ok]
  decide +kernel
def t170819 : CertTree := (.branch false t198388 [(3,t198389),(7,t198390)])
theorem t170819_ok : checkTreeNode 11 72 12 [2,1,10,0,7,8,6,0,4,5] [] [] t170819 = true := by
  dsimp only [t170819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198388_ok,t198389_ok,t198390_ok]
  decide +kernel
def t170818 : CertTree := (.branch false t198386 [(2,t198387)])
theorem t170818_ok : checkTreeNode 11 72 12 [2,1,0,8,7,11,6,10,4,5] [] [] t170818 = true := by
  dsimp only [t170818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198386_ok,t198387_ok]
  decide +kernel
def t170817 : CertTree := (.conflictDup 2 4 7 10)
theorem t170817_ok : checkTreeNode 11 72 12 [2,1,11,8,7,0,6,10,4,5] [] [] t170817 = true := by
  decide +kernel
def t170816 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170816_ok : checkTreeNode 11 72 12 [2,1,0,8,7,0,6,10,4,5] [11] [] t170816 = true := by
  decide +kernel
def t170815 : CertTree := (.conflictDup 3 5 7 9)
theorem t170815_ok : checkTreeNode 11 72 12 [2,1,0,8,7,10,6,11,4,5] [] [] t170815 = true := by
  decide +kernel
def t170814 : CertTree := (.advance 1 3 t198385)
theorem t170814_ok : checkTreeNode 11 72 12 [2,1,11,8,7,10,6,0,4,5] [] [] t170814 = true := by
  dsimp only [t170814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198385_ok]
  decide +kernel
def t170813 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t170813_ok : checkTreeNode 11 72 12 [2,1,0,8,7,10,6,0,4,5] [11] [] t170813 = true := by
  decide +kernel
def t170812 : CertTree := (.branch false t198382 [(5,t198383),(7,t198384)])
theorem t170812_ok : checkTreeNode 11 72 12 [2,1,10,8,7,0,6,0,4,5] [] [] t170812 = true := by
  dsimp only [t170812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198382_ok,t198383_ok,t198384_ok]
  decide +kernel
def t170811 : CertTree := (.conflictDup 3 5 6 9)
theorem t170811_ok : checkTreeNode 11 72 12 [2,1,0,7,11,10,6,8,4,5] [] [] t170811 = true := by
  decide +kernel
def t170810 : CertTree := (.conflictDup 1 3 7 9)
theorem t170810_ok : checkTreeNode 11 72 12 [2,1,11,7,0,10,6,8,4,5] [] [] t170810 = true := by
  decide +kernel
def t170809 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170809_ok : checkTreeNode 11 72 12 [2,1,0,7,0,10,6,8,4,5] [11] [] t170809 = true := by
  decide +kernel
def t170808 : CertTree := (.conflictDup 3 5 6 8)
theorem t170808_ok : checkTreeNode 11 72 12 [2,1,0,7,10,8,6,11,4,5] [] [] t170808 = true := by
  decide +kernel
def t170807 : CertTree := (.conflictDup 0 3 5 7)
theorem t170807_ok : checkTreeNode 11 72 12 [2,1,11,7,10,8,6,0,4,5] [] [] t170807 = true := by
  decide +kernel
def t170806 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t170806_ok : checkTreeNode 11 72 12 [2,1,0,7,10,8,6,0,4,5] [11] [] t170806 = true := by
  decide +kernel
def t170805 : CertTree := (.branch false t198379 [(4,t198380),(7,t198381)])
theorem t170805_ok : checkTreeNode 11 72 12 [2,1,10,7,0,8,6,0,4,5] [] [] t170805 = true := by
  dsimp only [t170805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198379_ok,t198380_ok,t198381_ok]
  decide +kernel
def t170804 : CertTree := (.conflictDup 4 6 7 10)
theorem t170804_ok : checkTreeNode 11 72 12 [2,1,0,7,8,11,6,10,4,5] [] [] t170804 = true := by
  decide +kernel
def t170803 : CertTree := (.conflictDup 1 4 7 10)
theorem t170803_ok : checkTreeNode 11 72 12 [2,1,11,7,8,0,6,10,4,5] [] [] t170803 = true := by
  decide +kernel
def t170802 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170802_ok : checkTreeNode 11 72 12 [2,1,0,7,8,0,6,10,4,5] [11] [] t170802 = true := by
  decide +kernel
def t170801 : CertTree := (.conflictDup 3 5 7 9)
theorem t170801_ok : checkTreeNode 11 72 12 [2,1,0,7,8,10,6,11,4,5] [] [] t170801 = true := by
  decide +kernel
def t170800 : CertTree := (.conflictDup 2 4 4 6)
theorem t170800_ok : checkTreeNode 11 72 12 [2,1,11,7,8,10,6,0,4,5] [] [] t170800 = true := by
  decide +kernel
def t170799 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t170799_ok : checkTreeNode 11 72 12 [2,1,0,7,8,10,6,0,4,5] [11] [] t170799 = true := by
  decide +kernel
def t170798 : CertTree := (.branch false t198376 [(5,t198377),(7,t198378)])
theorem t170798_ok : checkTreeNode 11 72 12 [2,1,10,7,8,0,6,0,4,5] [] [] t170798 = true := by
  dsimp only [t170798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198376_ok,t198377_ok,t198378_ok]
  decide +kernel
def t170797 : CertTree := (.branch false t198373 [(2,t198374),(4,t198375)])
theorem t170797_ok : checkTreeNode 11 72 12 [2,1,0,10,0,6,8,7,4,5] [] [] t170797 = true := by
  dsimp only [t170797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198373_ok,t198374_ok,t198375_ok]
  decide +kernel
def t170796 : CertTree := (.branch false t198370 [(2,t198371),(6,t198372)])
theorem t170796_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,0,7,4,5] [] [] t170796 = true := by
  dsimp only [t170796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198370_ok,t198371_ok,t198372_ok]
  decide +kernel
def t170795 : CertTree := (.conflictDup 3 5 5 8)
theorem t170795_ok : checkTreeNode 11 72 12 [2,1,0,11,10,6,7,8,4,5] [] [] t170795 = true := by
  decide +kernel
def t170794 : CertTree := (.conflictDup 1 3 7 9)
theorem t170794_ok : checkTreeNode 11 72 12 [2,1,11,0,10,6,7,8,4,5] [] [] t170794 = true := by
  decide +kernel
def t170793 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170793_ok : checkTreeNode 11 72 12 [2,1,0,0,10,6,7,8,4,5] [11] [] t170793 = true := by
  decide +kernel
def t170792 : CertTree := (.conflictDup 4 6 7 10)
theorem t170792_ok : checkTreeNode 11 72 12 [2,1,0,10,11,6,7,8,4,5] [] [] t170792 = true := by
  decide +kernel
def t170791 : CertTree := (.conflictDup 1 3 7 9)
theorem t170791_ok : checkTreeNode 11 72 12 [2,1,11,10,0,6,7,8,4,5] [] [] t170791 = true := by
  decide +kernel
def t170790 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170790_ok : checkTreeNode 11 72 12 [2,1,0,10,0,6,7,8,4,5] [11] [] t170790 = true := by
  decide +kernel
def t170789 : CertTree := (.conflictDup 3 5 6 8)
theorem t170789_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,7,11,4,5] [] [] t170789 = true := by
  decide +kernel
def t170788 : CertTree := (.conflictDup 2 4 4 7)
theorem t170788_ok : checkTreeNode 11 72 12 [2,1,11,10,8,6,7,0,4,5] [] [] t170788 = true := by
  decide +kernel
def t170787 : CertTree := (.branch false t198367 [(2,t198368),(7,t198369)])
theorem t170787_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,7,0,4,5] [11] [] t170787 = true := by
  dsimp only [t170787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198367_ok,t198368_ok,t198369_ok]
  decide +kernel
def t170786 : CertTree := (.conflictDup 3 5 7 10)
theorem t170786_ok : checkTreeNode 11 72 12 [2,1,0,8,11,6,7,10,4,5] [] [] t170786 = true := by
  decide +kernel
def t170785 : CertTree := (.conflictDup 2 4 7 10)
theorem t170785_ok : checkTreeNode 11 72 12 [2,1,11,8,0,6,7,10,4,5] [] [] t170785 = true := by
  decide +kernel
def t170784 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170784_ok : checkTreeNode 11 72 12 [2,1,0,8,0,6,7,10,4,5] [11] [] t170784 = true := by
  decide +kernel
def t170783 : CertTree := (.conflictDup 3 5 6 8)
theorem t170783_ok : checkTreeNode 11 72 12 [2,1,0,8,10,6,7,11,4,5] [] [] t170783 = true := by
  decide +kernel
def t170782 : CertTree := (.advance 1 3 t198366)
theorem t170782_ok : checkTreeNode 11 72 12 [2,1,11,8,10,6,7,0,4,5] [] [] t170782 = true := by
  dsimp only [t170782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198366_ok]
  decide +kernel
def t170781 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t170781_ok : checkTreeNode 11 72 12 [2,1,0,8,10,6,7,0,4,5] [11] [] t170781 = true := by
  decide +kernel
def t170780 : CertTree := (.conflictDup 3 5 6 8)
theorem t170780_ok : checkTreeNode 11 72 12 [2,1,0,11,7,6,10,8,4,5] [] [] t170780 = true := by
  decide +kernel
def t170779 : CertTree := (.conflictDup 1 3 7 9)
theorem t170779_ok : checkTreeNode 11 72 12 [2,1,11,0,7,6,10,8,4,5] [] [] t170779 = true := by
  decide +kernel
def t170778 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170778_ok : checkTreeNode 11 72 12 [2,1,0,0,7,6,10,8,4,5] [11] [] t170778 = true := by
  decide +kernel
def t170777 : CertTree := (.conflictDup 3 6 6 9)
theorem t170777_ok : checkTreeNode 11 72 12 [2,1,0,10,7,6,8,11,4,5] [] [] t170777 = true := by
  decide +kernel
def t170776 : CertTree := (.conflictDup 0 3 5 7)
theorem t170776_ok : checkTreeNode 11 72 12 [2,1,11,10,7,6,8,0,4,5] [] [] t170776 = true := by
  decide +kernel
def t170775 : CertTree := (.dual 10000 [(1667,p 0x2a420e1c318818c2),(1666,p 0x4a101c318818c2)] [])
theorem t170775_ok : checkTreeNode 11 72 12 [2,1,0,10,7,6,8,0,4,5] [11] [] t170775 = true := by
  decide +kernel
def t170774 : CertTree := (.conflictDup 3 6 6 8)
theorem t170774_ok : checkTreeNode 11 72 12 [2,1,0,8,7,6,11,10,4,5] [] [] t170774 = true := by
  decide +kernel
def t170773 : CertTree := (.conflictDup 2 4 7 10)
theorem t170773_ok : checkTreeNode 11 72 12 [2,1,11,8,7,6,0,10,4,5] [] [] t170773 = true := by
  decide +kernel
def t170772 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t170772_ok : checkTreeNode 11 72 12 [2,1,0,8,7,6,0,10,4,5] [11] [] t170772 = true := by
  decide +kernel
def t170771 : CertTree := (.conflictDup 3 5 7 9)
theorem t170771_ok : checkTreeNode 11 72 12 [2,1,0,8,7,6,10,11,4,5] [] [] t170771 = true := by
  decide +kernel
def t170770 : CertTree := (.advance 1 3 t198365)
theorem t170770_ok : checkTreeNode 11 72 12 [2,1,11,8,7,6,10,0,4,5] [] [] t170770 = true := by
  dsimp only [t170770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198365_ok]
  decide +kernel
def t170769 : CertTree := (.branch false t198362 [(2,t198363),(7,t198364)])
theorem t170769_ok : checkTreeNode 11 72 12 [2,1,0,8,7,6,10,0,4,5] [11] [] t170769 = true := by
  dsimp only [t170769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198362_ok,t198363_ok,t198364_ok]
  decide +kernel
def t170768 : CertTree := (.conflictDup 4 6 7 10)
theorem t170768_ok : checkTreeNode 11 72 12 [2,1,0,7,11,6,10,8,4,5] [] [] t170768 = true := by
  decide +kernel
def t170767 : CertTree := (.conflictDup 1 3 7 9)
theorem t170767_ok : checkTreeNode 11 72 12 [2,1,11,7,0,6,10,8,4,5] [] [] t170767 = true := by
  decide +kernel
def t170766 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170766_ok : checkTreeNode 11 72 12 [2,1,0,7,0,6,10,8,4,5] [11] [] t170766 = true := by
  decide +kernel
def t170765 : CertTree := (.conflictDup 3 6 6 9)
theorem t170765_ok : checkTreeNode 11 72 12 [2,1,0,7,10,6,8,11,4,5] [] [] t170765 = true := by
  decide +kernel
def t170764 : CertTree := (.conflictDup 0 3 5 7)
theorem t170764_ok : checkTreeNode 11 72 12 [2,1,11,7,10,6,8,0,4,5] [] [] t170764 = true := by
  decide +kernel
def t170763 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t170763_ok : checkTreeNode 11 72 12 [2,1,0,7,10,6,8,0,4,5] [11] [] t170763 = true := by
  decide +kernel
def t170762 : CertTree := (.branch false t198359 [(4,t198360),(7,t198361)])
theorem t170762_ok : checkTreeNode 11 72 12 [2,1,10,7,0,6,8,0,4,5] [] [] t170762 = true := by
  dsimp only [t170762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198359_ok,t198360_ok,t198361_ok]
  decide +kernel
def t170761 : CertTree := (.conflictDup 3 5 7 9)
theorem t170761_ok : checkTreeNode 11 72 12 [2,1,0,7,8,6,10,11,4,5] [] [] t170761 = true := by
  decide +kernel
def t170760 : CertTree := (.conflictDup 0 3 4 6)
theorem t170760_ok : checkTreeNode 11 72 12 [2,1,11,7,8,6,10,0,4,5] [] [] t170760 = true := by
  decide +kernel
def t170759 : CertTree := (.branch false t198356 [(2,t198357),(7,t198358)])
theorem t170759_ok : checkTreeNode 11 72 12 [2,1,0,7,8,6,10,0,4,5] [11] [] t170759 = true := by
  dsimp only [t170759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198356_ok,t198357_ok,t198358_ok]
  decide +kernel
def t134885 : CertTree := (.conflictDup 5 7 7 10)
theorem t134885_ok : checkTreeNode 11 72 11 [2,1,0,0,8,10,6,7,4,5] [] [] t134885 = true := by
  decide +kernel
def t134884 : CertTree := (.advance 7 9 t170839)
theorem t134884_ok : checkTreeNode 11 72 11 [2,1,0,10,8,0,6,7,4,5] [] [] t134884 = true := by
  dsimp only [t134884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170839_ok]
  decide +kernel
def t134883 : CertTree := (.conflictDup 1 3 7 9)
theorem t134883_ok : checkTreeNode 11 72 11 [2,1,10,0,8,0,6,7,4,5] [] [] t134883 = true := by
  decide +kernel
def t134882 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134882_ok : checkTreeNode 11 72 11 [2,1,0,0,8,0,6,7,4,5] [10] [] t134882 = true := by
  decide +kernel
def t134881 : CertTree := (.conflictDup 5 7 7 10)
theorem t134881_ok : checkTreeNode 11 72 11 [2,1,0,8,0,10,6,7,4,5] [] [] t134881 = true := by
  decide +kernel
def t134880 : CertTree := (.advance 7 9 t170838)
theorem t134880_ok : checkTreeNode 11 72 11 [2,1,0,8,10,0,6,7,4,5] [] [] t134880 = true := by
  dsimp only [t134880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170838_ok]
  decide +kernel
def t134879 : CertTree := (.conflictDup 1 3 7 9)
theorem t134879_ok : checkTreeNode 11 72 11 [2,1,10,8,0,0,6,7,4,5] [] [] t134879 = true := by
  decide +kernel
def t134878 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134878_ok : checkTreeNode 11 72 11 [2,1,0,8,0,0,6,7,4,5] [10] [] t134878 = true := by
  decide +kernel
def t134877 : CertTree := (.conflictDup 4 6 7 10)
theorem t134877_ok : checkTreeNode 11 72 11 [2,1,0,0,10,7,6,8,4,5] [] [] t134877 = true := by
  decide +kernel
def t134876 : CertTree := (.branch false t170835 [(2,t170836),(4,t170837)])
theorem t134876_ok : checkTreeNode 11 72 11 [2,1,0,10,0,7,6,8,4,5] [] [] t134876 = true := by
  dsimp only [t134876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170835_ok,t170836_ok,t170837_ok]
  decide +kernel
def t134875 : CertTree := (.conflictDup 0 3 5 7)
theorem t134875_ok : checkTreeNode 11 72 11 [2,1,10,0,0,7,6,8,4,5] [] [] t134875 = true := by
  decide +kernel
def t134874 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t134874_ok : checkTreeNode 11 72 11 [2,1,0,0,0,7,6,8,4,5] [10] [] t134874 = true := by
  decide +kernel
def t134873 : CertTree := (.branch false t170832 [(2,t170833),(3,t170834)])
theorem t134873_ok : checkTreeNode 11 72 11 [2,1,0,0,8,7,6,10,4,5] [] [] t134873 = true := by
  dsimp only [t134873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170832_ok,t170833_ok,t170834_ok]
  decide +kernel
def t134872 : CertTree := (.branch false t170829 [(2,t170830),(7,t170831)])
theorem t134872_ok : checkTreeNode 11 72 11 [2,1,0,10,8,7,6,0,4,5] [] [] t134872 = true := by
  dsimp only [t134872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170829_ok,t170830_ok,t170831_ok]
  decide +kernel
def t134871 : CertTree := (.conflictDup 0 3 5 7)
theorem t134871_ok : checkTreeNode 11 72 11 [2,1,10,0,8,7,6,0,4,5] [] [] t134871 = true := by
  decide +kernel
def t134870 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x1284091c318818c2)] [])
theorem t134870_ok : checkTreeNode 11 72 11 [2,1,0,0,8,7,6,0,4,5] [10] [] t134870 = true := by
  decide +kernel
def t134869 : CertTree := (.branch false t170826 [(2,t170827),(4,t170828)])
theorem t134869_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,6,10,4,5] [] [] t134869 = true := by
  dsimp only [t134869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170826_ok,t170827_ok,t170828_ok]
  decide +kernel
def t134868 : CertTree := (.branch false t170823 [(2,t170824),(7,t170825)])
theorem t134868_ok : checkTreeNode 11 72 11 [2,1,0,8,10,7,6,0,4,5] [] [] t134868 = true := by
  dsimp only [t134868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170823_ok,t170824_ok,t170825_ok]
  decide +kernel
def t134867 : CertTree := (.conflictDup 0 3 5 7)
theorem t134867_ok : checkTreeNode 11 72 11 [2,1,10,8,0,7,6,0,4,5] [] [] t134867 = true := by
  decide +kernel
def t134866 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t134866_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,6,0,4,5] [10] [] t134866 = true := by
  decide +kernel
def t134865 : CertTree := (.conflictDup 4 6 7 10)
theorem t134865_ok : checkTreeNode 11 72 11 [2,1,0,0,7,10,6,8,4,5] [] [] t134865 = true := by
  decide +kernel
def t134864 : CertTree := (.conflictDup 3 5 7 10)
theorem t134864_ok : checkTreeNode 11 72 11 [2,1,0,10,7,0,6,8,4,5] [] [] t134864 = true := by
  decide +kernel
def t134863 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t134863_ok : checkTreeNode 11 72 11 [2,1,10,0,7,0,6,8,4,5] [] [] t134863 = true := by
  decide +kernel
def t134862 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134862_ok : checkTreeNode 11 72 11 [2,1,0,0,7,0,6,8,4,5] [10] [] t134862 = true := by
  decide +kernel
def t134861 : CertTree := (.conflictDup 5 7 7 9)
theorem t134861_ok : checkTreeNode 11 72 11 [2,1,0,0,7,8,6,10,4,5] [] [] t134861 = true := by
  decide +kernel
def t134860 : CertTree := (.branch false t170820 [(2,t170821),(7,t170822)])
theorem t134860_ok : checkTreeNode 11 72 11 [2,1,0,10,7,8,6,0,4,5] [] [] t134860 = true := by
  dsimp only [t134860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170820_ok,t170821_ok,t170822_ok]
  decide +kernel
def t134859 : CertTree := (.advance 1 3 t170819)
theorem t134859_ok : checkTreeNode 11 72 11 [2,1,10,0,7,8,6,0,4,5] [] [] t134859 = true := by
  dsimp only [t134859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170819_ok]
  decide +kernel
def t134858 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x1284091c318818c2)] [])
theorem t134858_ok : checkTreeNode 11 72 11 [2,1,0,0,7,8,6,0,4,5] [10] [] t134858 = true := by
  decide +kernel
def t134857 : CertTree := (.branch false t170816 [(2,t170817),(5,t170818)])
theorem t134857_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,6,10,4,5] [] [] t134857 = true := by
  dsimp only [t134857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170816_ok,t170817_ok,t170818_ok]
  decide +kernel
def t134856 : CertTree := (.branch false t170813 [(2,t170814),(7,t170815)])
theorem t134856_ok : checkTreeNode 11 72 11 [2,1,0,8,7,10,6,0,4,5] [] [] t134856 = true := by
  dsimp only [t134856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170813_ok,t170814_ok,t170815_ok]
  decide +kernel
def t134855 : CertTree := (.advance 1 3 t170812)
theorem t134855_ok : checkTreeNode 11 72 11 [2,1,10,8,7,0,6,0,4,5] [] [] t134855 = true := by
  dsimp only [t134855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170812_ok]
  decide +kernel
def t134854 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t134854_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,6,0,4,5] [10] [] t134854 = true := by
  decide +kernel
def t134853 : CertTree := (.branch false t170809 [(2,t170810),(4,t170811)])
theorem t134853_ok : checkTreeNode 11 72 11 [2,1,0,7,0,10,6,8,4,5] [] [] t134853 = true := by
  dsimp only [t134853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170809_ok,t170810_ok,t170811_ok]
  decide +kernel
def t134852 : CertTree := (.conflictDup 3 5 7 10)
theorem t134852_ok : checkTreeNode 11 72 11 [2,1,0,7,10,0,6,8,4,5] [] [] t134852 = true := by
  decide +kernel
def t134851 : CertTree := (.conflictDup 2 4 7 10)
theorem t134851_ok : checkTreeNode 11 72 11 [2,1,10,7,0,0,6,8,4,5] [] [] t134851 = true := by
  decide +kernel
def t134850 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134850_ok : checkTreeNode 11 72 11 [2,1,0,7,0,0,6,8,4,5] [10] [] t134850 = true := by
  decide +kernel
def t134849 : CertTree := (.conflictDup 5 7 7 9)
theorem t134849_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,6,10,4,5] [] [] t134849 = true := by
  decide +kernel
def t134848 : CertTree := (.branch false t170806 [(2,t170807),(7,t170808)])
theorem t134848_ok : checkTreeNode 11 72 11 [2,1,0,7,10,8,6,0,4,5] [] [] t134848 = true := by
  dsimp only [t134848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170806_ok,t170807_ok,t170808_ok]
  decide +kernel
def t134847 : CertTree := (.advance 1 3 t170805)
theorem t134847_ok : checkTreeNode 11 72 11 [2,1,10,7,0,8,6,0,4,5] [] [] t134847 = true := by
  dsimp only [t134847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170805_ok]
  decide +kernel
def t134846 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t134846_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,6,0,4,5] [10] [] t134846 = true := by
  decide +kernel
def t134845 : CertTree := (.branch false t170802 [(2,t170803),(5,t170804)])
theorem t134845_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,6,10,4,5] [] [] t134845 = true := by
  dsimp only [t134845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170802_ok,t170803_ok,t170804_ok]
  decide +kernel
def t134844 : CertTree := (.branch false t170799 [(2,t170800),(7,t170801)])
theorem t134844_ok : checkTreeNode 11 72 11 [2,1,0,7,8,10,6,0,4,5] [] [] t134844 = true := by
  dsimp only [t134844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170799_ok,t170800_ok,t170801_ok]
  decide +kernel
def t134843 : CertTree := (.advance 1 3 t170798)
theorem t134843_ok : checkTreeNode 11 72 11 [2,1,10,7,8,0,6,0,4,5] [] [] t134843 = true := by
  dsimp only [t134843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170798_ok]
  decide +kernel
def t134842 : CertTree := (.dual 10003 [(714,p 0x2a520e4c731439882c418820c2),(715,p 0x2a520e3c731439882c418820c2)] [])
theorem t134842_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,6,0,4,5] [10] [] t134842 = true := by
  decide +kernel
def t134841 : CertTree := (.conflictDup 4 6 7 10)
theorem t134841_ok : checkTreeNode 11 72 11 [2,1,0,0,10,6,8,7,4,5] [] [] t134841 = true := by
  decide +kernel
def t134840 : CertTree := (.advance 7 9 t170797)
theorem t134840_ok : checkTreeNode 11 72 11 [2,1,0,10,0,6,8,7,4,5] [] [] t134840 = true := by
  dsimp only [t134840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170797_ok]
  decide +kernel
def t134839 : CertTree := (.conflictDup 1 3 7 9)
theorem t134839_ok : checkTreeNode 11 72 11 [2,1,10,0,0,6,8,7,4,5] [] [] t134839 = true := by
  decide +kernel
def t134838 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t134838_ok : checkTreeNode 11 72 11 [2,1,0,0,0,6,8,7,4,5] [10] [] t134838 = true := by
  decide +kernel
def t134837 : CertTree := (.conflictDup 5 7 7 10)
theorem t134837_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,10,7,4,5] [] [] t134837 = true := by
  decide +kernel
def t134836 : CertTree := (.advance 7 9 t170796)
theorem t134836_ok : checkTreeNode 11 72 11 [2,1,0,10,8,6,0,7,4,5] [] [] t134836 = true := by
  dsimp only [t134836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170796_ok]
  decide +kernel
def t134835 : CertTree := (.conflictDup 1 3 7 9)
theorem t134835_ok : checkTreeNode 11 72 11 [2,1,10,0,8,6,0,7,4,5] [] [] t134835 = true := by
  decide +kernel
def t134834 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t134834_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,0,7,4,5] [10] [] t134834 = true := by
  decide +kernel
def t134833 : CertTree := (.conflictDup 5 7 7 10)
theorem t134833_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,10,7,4,5] [] [] t134833 = true := by
  decide +kernel
def t134832 : CertTree := (.conflictDup 4 6 7 10)
theorem t134832_ok : checkTreeNode 11 72 11 [2,1,0,8,10,6,0,7,4,5] [] [] t134832 = true := by
  decide +kernel
def t134831 : CertTree := (.conflictDup 1 3 7 9)
theorem t134831_ok : checkTreeNode 11 72 11 [2,1,10,8,0,6,0,7,4,5] [] [] t134831 = true := by
  decide +kernel
def t134830 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t134830_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,0,7,4,5] [10] [] t134830 = true := by
  decide +kernel
def t134829 : CertTree := (.branch false t170793 [(2,t170794),(3,t170795)])
theorem t134829_ok : checkTreeNode 11 72 11 [2,1,0,0,10,6,7,8,4,5] [] [] t134829 = true := by
  dsimp only [t134829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170793_ok,t170794_ok,t170795_ok]
  decide +kernel
def t134828 : CertTree := (.branch false t170790 [(2,t170791),(4,t170792)])
theorem t134828_ok : checkTreeNode 11 72 11 [2,1,0,10,0,6,7,8,4,5] [] [] t134828 = true := by
  dsimp only [t134828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170790_ok,t170791_ok,t170792_ok]
  decide +kernel
def t134827 : CertTree := (.conflictDup 0 3 5 7)
theorem t134827_ok : checkTreeNode 11 72 11 [2,1,10,0,0,6,7,8,4,5] [] [] t134827 = true := by
  decide +kernel
def t134826 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t134826_ok : checkTreeNode 11 72 11 [2,1,0,0,0,6,7,8,4,5] [10] [] t134826 = true := by
  decide +kernel
def t134825 : CertTree := (.conflictDup 4 6 7 9)
theorem t134825_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,7,10,4,5] [] [] t134825 = true := by
  decide +kernel
def t134824 : CertTree := (.branch false t170787 [(2,t170788),(7,t170789)])
theorem t134824_ok : checkTreeNode 11 72 11 [2,1,0,10,8,6,7,0,4,5] [] [] t134824 = true := by
  dsimp only [t134824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170787_ok,t170788_ok,t170789_ok]
  decide +kernel
def t134823 : CertTree := (.conflictDup 0 3 5 7)
theorem t134823_ok : checkTreeNode 11 72 11 [2,1,10,0,8,6,7,0,4,5] [] [] t134823 = true := by
  decide +kernel
def t134822 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x1284091c318818c2)] [])
theorem t134822_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,7,0,4,5] [10] [] t134822 = true := by
  decide +kernel
def t134821 : CertTree := (.branch false t170784 [(2,t170785),(4,t170786)])
theorem t134821_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,7,10,4,5] [] [] t134821 = true := by
  dsimp only [t134821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170784_ok,t170785_ok,t170786_ok]
  decide +kernel
def t134820 : CertTree := (.branch false t170781 [(2,t170782),(7,t170783)])
theorem t134820_ok : checkTreeNode 11 72 11 [2,1,0,8,10,6,7,0,4,5] [] [] t134820 = true := by
  dsimp only [t134820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170781_ok,t170782_ok,t170783_ok]
  decide +kernel
def t134819 : CertTree := (.conflictDup 0 3 5 7)
theorem t134819_ok : checkTreeNode 11 72 11 [2,1,10,8,0,6,7,0,4,5] [] [] t134819 = true := by
  decide +kernel
def t134818 : CertTree := (.dual 9999 [(833,p 0x2a520e25061e314824418820c2),(1667,p 0x9420314a1c318818c2)] [])
theorem t134818_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,7,0,4,5] [10] [] t134818 = true := by
  decide +kernel
def t134817 : CertTree := (.branch false t170778 [(2,t170779),(3,t170780)])
theorem t134817_ok : checkTreeNode 11 72 11 [2,1,0,0,7,6,10,8,4,5] [] [] t134817 = true := by
  dsimp only [t134817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170778_ok,t170779_ok,t170780_ok]
  decide +kernel
def t134816 : CertTree := (.conflictDup 3 5 7 10)
theorem t134816_ok : checkTreeNode 11 72 11 [2,1,0,10,7,6,0,8,4,5] [] [] t134816 = true := by
  decide +kernel
def t134815 : CertTree := (.conflictDup 0 3 4 6)
theorem t134815_ok : checkTreeNode 11 72 11 [2,1,10,0,7,6,0,8,4,5] [] [] t134815 = true := by
  decide +kernel
def t134814 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t134814_ok : checkTreeNode 11 72 11 [2,1,0,0,7,6,0,8,4,5] [10] [] t134814 = true := by
  decide +kernel
def t134813 : CertTree := (.conflictDup 5 7 7 9)
theorem t134813_ok : checkTreeNode 11 72 11 [2,1,0,0,7,6,8,10,4,5] [] [] t134813 = true := by
  decide +kernel
def t134812 : CertTree := (.branch false t170775 [(2,t170776),(7,t170777)])
theorem t134812_ok : checkTreeNode 11 72 11 [2,1,0,10,7,6,8,0,4,5] [] [] t134812 = true := by
  dsimp only [t134812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170775_ok,t170776_ok,t170777_ok]
  decide +kernel
def t134811 : CertTree := (.conflictDup 0 3 4 6)
theorem t134811_ok : checkTreeNode 11 72 11 [2,1,10,0,7,6,8,0,4,5] [] [] t134811 = true := by
  decide +kernel
def t134810 : CertTree := (.dual 3 [(1,p 0x14840b1c318818c2)] [])
theorem t134810_ok : checkTreeNode 11 72 11 [2,1,0,0,7,6,8,0,4,5] [10] [] t134810 = true := by
  decide +kernel
def t134809 : CertTree := (.branch false t170772 [(2,t170773),(6,t170774)])
theorem t134809_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,0,10,4,5] [] [] t134809 = true := by
  dsimp only [t134809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170772_ok,t170773_ok,t170774_ok]
  decide +kernel
def t134808 : CertTree := (.branch false t170769 [(2,t170770),(7,t170771)])
theorem t134808_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,10,0,4,5] [] [] t134808 = true := by
  dsimp only [t134808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170769_ok,t170770_ok,t170771_ok]
  decide +kernel
def t134807 : CertTree := (.conflictDup 0 3 4 6)
theorem t134807_ok : checkTreeNode 11 72 11 [2,1,10,8,7,6,0,0,4,5] [] [] t134807 = true := by
  decide +kernel
def t134806 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t134806_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,0,0,4,5] [10] [] t134806 = true := by
  decide +kernel
def t134805 : CertTree := (.branch false t170766 [(2,t170767),(4,t170768)])
theorem t134805_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,10,8,4,5] [] [] t134805 = true := by
  dsimp only [t134805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170766_ok,t170767_ok,t170768_ok]
  decide +kernel
def t134804 : CertTree := (.conflictDup 3 5 7 10)
theorem t134804_ok : checkTreeNode 11 72 11 [2,1,0,7,10,6,0,8,4,5] [] [] t134804 = true := by
  decide +kernel
def t134803 : CertTree := (.conflictDup 2 4 7 10)
theorem t134803_ok : checkTreeNode 11 72 11 [2,1,10,7,0,6,0,8,4,5] [] [] t134803 = true := by
  decide +kernel
def t134802 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t134802_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,0,8,4,5] [10] [] t134802 = true := by
  decide +kernel
def t134801 : CertTree := (.conflictDup 5 7 7 9)
theorem t134801_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,8,10,4,5] [] [] t134801 = true := by
  decide +kernel
def t134800 : CertTree := (.branch false t170763 [(2,t170764),(7,t170765)])
theorem t134800_ok : checkTreeNode 11 72 11 [2,1,0,7,10,6,8,0,4,5] [] [] t134800 = true := by
  dsimp only [t134800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170763_ok,t170764_ok,t170765_ok]
  decide +kernel
def t134799 : CertTree := (.advance 1 3 t170762)
theorem t134799_ok : checkTreeNode 11 72 11 [2,1,10,7,0,6,8,0,4,5] [] [] t134799 = true := by
  dsimp only [t134799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170762_ok]
  decide +kernel
def t134798 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t134798_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,8,0,4,5] [10] [] t134798 = true := by
  decide +kernel
def t134797 : CertTree := (.conflictDup 4 6 7 9)
theorem t134797_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,0,10,4,5] [] [] t134797 = true := by
  decide +kernel
def t134796 : CertTree := (.branch false t170759 [(2,t170760),(7,t170761)])
theorem t134796_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,10,0,4,5] [] [] t134796 = true := by
  dsimp only [t134796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170759_ok,t170760_ok,t170761_ok]
  decide +kernel
def t134795 : CertTree := (.dual 10000 [(3333,p 0xa9e39cc),(3334,p 0x39ce)] [])
theorem t134795_ok : checkTreeNode 11 72 11 [2,1,10,7,8,6,0,0,4,5] [] [] t134795 = true := by
  decide +kernel
def t134794 : CertTree := (.dual 6 [(1,p 0x154c839839ca24418820c2)] [])
theorem t134794_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,0,0,4,5] [10] [] t134794 = true := by
  decide +kernel
def t95835 : CertTree := (.branch false t134882 [(2,t134883),(3,t134884),(5,t134885)])
theorem t95835_ok : checkTreeNode 11 72 10 [2,1,0,0,8,0,6,7,4,5] [] [] t95835 = true := by
  dsimp only [t95835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134882_ok,t134883_ok,t134884_ok,t134885_ok]
  decide +kernel
def t95834 : CertTree := (.branch false t134878 [(2,t134879),(4,t134880),(5,t134881)])
theorem t95834_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,6,7,4,5] [] [] t95834 = true := by
  dsimp only [t95834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134878_ok,t134879_ok,t134880_ok,t134881_ok]
  decide +kernel
def t95833 : CertTree := (.branch false t134874 [(2,t134875),(3,t134876),(4,t134877)])
theorem t95833_ok : checkTreeNode 11 72 10 [2,1,0,0,0,7,6,8,4,5] [] [] t95833 = true := by
  dsimp only [t95833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134874_ok,t134875_ok,t134876_ok,t134877_ok]
  decide +kernel
def t95832 : CertTree := (.branch false t134870 [(2,t134871),(3,t134872),(7,t134873)])
theorem t95832_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,6,0,4,5] [] [] t95832 = true := by
  dsimp only [t95832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134870_ok,t134871_ok,t134872_ok,t134873_ok]
  decide +kernel
def t95831 : CertTree := (.branch false t134866 [(2,t134867),(4,t134868),(7,t134869)])
theorem t95831_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,6,0,4,5] [] [] t95831 = true := by
  dsimp only [t95831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134866_ok,t134867_ok,t134868_ok,t134869_ok]
  decide +kernel
def t95830 : CertTree := (.branch false t134862 [(2,t134863),(3,t134864),(5,t134865)])
theorem t95830_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,6,8,4,5] [] [] t95830 = true := by
  dsimp only [t95830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134862_ok,t134863_ok,t134864_ok,t134865_ok]
  decide +kernel
def t95829 : CertTree := (.branch false t134858 [(2,t134859),(3,t134860),(7,t134861)])
theorem t95829_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,6,0,4,5] [] [] t95829 = true := by
  dsimp only [t95829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134858_ok,t134859_ok,t134860_ok,t134861_ok]
  decide +kernel
def t95828 : CertTree := (.branch false t134854 [(2,t134855),(5,t134856),(7,t134857)])
theorem t95828_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,6,0,4,5] [] [] t95828 = true := by
  dsimp only [t95828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134854_ok,t134855_ok,t134856_ok,t134857_ok]
  decide +kernel
def t95827 : CertTree := (.branch false t134850 [(2,t134851),(4,t134852),(5,t134853)])
theorem t95827_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,6,8,4,5] [] [] t95827 = true := by
  dsimp only [t95827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134850_ok,t134851_ok,t134852_ok,t134853_ok]
  decide +kernel
def t95826 : CertTree := (.branch false t134846 [(2,t134847),(4,t134848),(7,t134849)])
theorem t95826_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,6,0,4,5] [] [] t95826 = true := by
  dsimp only [t95826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134846_ok,t134847_ok,t134848_ok,t134849_ok]
  decide +kernel
def t95825 : CertTree := (.branch false t134842 [(2,t134843),(5,t134844),(7,t134845)])
theorem t95825_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,6,0,4,5] [] [] t95825 = true := by
  dsimp only [t95825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134842_ok,t134843_ok,t134844_ok,t134845_ok]
  decide +kernel
def t95824 : CertTree := (.branch false t134838 [(2,t134839),(3,t134840),(4,t134841)])
theorem t95824_ok : checkTreeNode 11 72 10 [2,1,0,0,0,6,8,7,4,5] [] [] t95824 = true := by
  dsimp only [t95824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134838_ok,t134839_ok,t134840_ok,t134841_ok]
  decide +kernel
def t95823 : CertTree := (.branch false t134834 [(2,t134835),(3,t134836),(6,t134837)])
theorem t95823_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,0,7,4,5] [] [] t95823 = true := by
  dsimp only [t95823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134834_ok,t134835_ok,t134836_ok,t134837_ok]
  decide +kernel
def t95822 : CertTree := (.branch false t134830 [(2,t134831),(4,t134832),(6,t134833)])
theorem t95822_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,0,7,4,5] [] [] t95822 = true := by
  dsimp only [t95822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134830_ok,t134831_ok,t134832_ok,t134833_ok]
  decide +kernel
def t95821 : CertTree := (.branch false t134826 [(2,t134827),(3,t134828),(4,t134829)])
theorem t95821_ok : checkTreeNode 11 72 10 [2,1,0,0,0,6,7,8,4,5] [] [] t95821 = true := by
  dsimp only [t95821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134826_ok,t134827_ok,t134828_ok,t134829_ok]
  decide +kernel
def t95820 : CertTree := (.branch false t134822 [(2,t134823),(3,t134824),(7,t134825)])
theorem t95820_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,7,0,4,5] [] [] t95820 = true := by
  dsimp only [t95820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134822_ok,t134823_ok,t134824_ok,t134825_ok]
  decide +kernel
def t95819 : CertTree := (.branch false t134818 [(2,t134819),(4,t134820),(7,t134821)])
theorem t95819_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,7,0,4,5] [] [] t95819 = true := by
  dsimp only [t95819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134818_ok,t134819_ok,t134820_ok,t134821_ok]
  decide +kernel
def t95818 : CertTree := (.branch false t134814 [(2,t134815),(3,t134816),(6,t134817)])
theorem t95818_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,0,8,4,5] [] [] t95818 = true := by
  dsimp only [t95818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134814_ok,t134815_ok,t134816_ok,t134817_ok]
  decide +kernel
def t95817 : CertTree := (.branch false t134810 [(2,t134811),(3,t134812),(7,t134813)])
theorem t95817_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,8,0,4,5] [] [] t95817 = true := by
  dsimp only [t95817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134810_ok,t134811_ok,t134812_ok,t134813_ok]
  decide +kernel
def t95816 : CertTree := (.branch false t134806 [(2,t134807),(6,t134808),(7,t134809)])
theorem t95816_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,0,0,4,5] [] [] t95816 = true := by
  dsimp only [t95816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134806_ok,t134807_ok,t134808_ok,t134809_ok]
  decide +kernel
def t95815 : CertTree := (.branch false t134802 [(2,t134803),(4,t134804),(6,t134805)])
theorem t95815_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,0,8,4,5] [] [] t95815 = true := by
  dsimp only [t95815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134802_ok,t134803_ok,t134804_ok,t134805_ok]
  decide +kernel
def t95814 : CertTree := (.branch false t134798 [(2,t134799),(4,t134800),(7,t134801)])
theorem t95814_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,8,0,4,5] [] [] t95814 = true := by
  dsimp only [t95814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134798_ok,t134799_ok,t134800_ok,t134801_ok]
  decide +kernel
def t95813 : CertTree := (.branch false t134794 [(2,t134795),(6,t134796),(7,t134797)])
theorem t95813_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,0,0,4,5] [] [] t95813 = true := by
  dsimp only [t95813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134794_ok,t134795_ok,t134796_ok,t134797_ok]
  decide +kernel
def t58566 : CertTree := (.dual 10000 [(3333,p 0x34b1c318818c2),(3334,p 0x2108)] [])
theorem t58566_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,6,7,4,5] [] [] t58566 = true := by
  decide +kernel
def t58565 : CertTree := (.advance 8 10 t95835)
theorem t58565_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,6,7,4,5] [] [] t58565 = true := by
  dsimp only [t58565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95835_ok]
  decide +kernel
def t58564 : CertTree := (.advance 8 10 t95834)
theorem t58564_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,6,7,4,5] [] [] t58564 = true := by
  dsimp only [t58564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95834_ok]
  decide +kernel
def t58563 : CertTree := (.conflictDup 1 3 8 10)
theorem t58563_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,6,7,4,5] [] [] t58563 = true := by
  decide +kernel
def t58562 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t58562_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,6,7,4,5] [8] [] t58562 = true := by
  decide +kernel
def t58561 : CertTree := (.advance 8 10 t95833)
theorem t58561_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,6,8,4,5] [] [] t58561 = true := by
  dsimp only [t58561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95833_ok]
  decide +kernel
def t58560 : CertTree := (.advance 8 10 t95832)
theorem t58560_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,6,0,4,5] [] [] t58560 = true := by
  dsimp only [t58560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95832_ok]
  decide +kernel
def t58559 : CertTree := (.advance 8 10 t95831)
theorem t58559_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,6,0,4,5] [] [] t58559 = true := by
  dsimp only [t58559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95831_ok]
  decide +kernel
def t58558 : CertTree := (.conflictDup 1 3 8 10)
theorem t58558_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,6,0,4,5] [] [] t58558 = true := by
  decide +kernel
def t58557 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t58557_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,6,0,4,5] [8] [] t58557 = true := by
  decide +kernel
def t58556 : CertTree := (.advance 8 10 t95830)
theorem t58556_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,6,8,4,5] [] [] t58556 = true := by
  dsimp only [t58556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95830_ok]
  decide +kernel
def t58555 : CertTree := (.advance 8 10 t95829)
theorem t58555_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,6,0,4,5] [] [] t58555 = true := by
  dsimp only [t58555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95829_ok]
  decide +kernel
def t58554 : CertTree := (.advance 8 10 t95828)
theorem t58554_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,6,0,4,5] [] [] t58554 = true := by
  dsimp only [t58554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95828_ok]
  decide +kernel
def t58553 : CertTree := (.conflictDup 1 3 8 10)
theorem t58553_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,6,0,4,5] [] [] t58553 = true := by
  decide +kernel
def t58552 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t58552_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,6,0,4,5] [8] [] t58552 = true := by
  decide +kernel
def t58551 : CertTree := (.advance 8 10 t95827)
theorem t58551_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,6,8,4,5] [] [] t58551 = true := by
  dsimp only [t58551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95827_ok]
  decide +kernel
def t58550 : CertTree := (.advance 8 10 t95826)
theorem t58550_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,6,0,4,5] [] [] t58550 = true := by
  dsimp only [t58550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95826_ok]
  decide +kernel
def t58549 : CertTree := (.advance 8 10 t95825)
theorem t58549_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,6,0,4,5] [] [] t58549 = true := by
  dsimp only [t58549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95825_ok]
  decide +kernel
def t58548 : CertTree := (.conflictDup 1 3 8 10)
theorem t58548_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,6,0,4,5] [] [] t58548 = true := by
  decide +kernel
def t58547 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t58547_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,6,0,4,5] [8] [] t58547 = true := by
  decide +kernel
def t58546 : CertTree := (.advance 8 10 t95824)
theorem t58546_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,8,7,4,5] [] [] t58546 = true := by
  dsimp only [t58546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95824_ok]
  decide +kernel
def t58545 : CertTree := (.advance 8 10 t95823)
theorem t58545_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,0,7,4,5] [] [] t58545 = true := by
  dsimp only [t58545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95823_ok]
  decide +kernel
def t58544 : CertTree := (.advance 8 10 t95822)
theorem t58544_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,0,7,4,5] [] [] t58544 = true := by
  dsimp only [t58544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95822_ok]
  decide +kernel
def t58543 : CertTree := (.conflictDup 1 3 8 10)
theorem t58543_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,0,7,4,5] [] [] t58543 = true := by
  decide +kernel
def t58542 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58542_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,0,7,4,5] [8] [] t58542 = true := by
  decide +kernel
def t58541 : CertTree := (.advance 8 10 t95821)
theorem t58541_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,7,8,4,5] [] [] t58541 = true := by
  dsimp only [t58541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95821_ok]
  decide +kernel
def t58540 : CertTree := (.advance 8 10 t95820)
theorem t58540_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,7,0,4,5] [] [] t58540 = true := by
  dsimp only [t58540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95820_ok]
  decide +kernel
def t58539 : CertTree := (.advance 8 10 t95819)
theorem t58539_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,7,0,4,5] [] [] t58539 = true := by
  dsimp only [t58539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95819_ok]
  decide +kernel
def t58538 : CertTree := (.conflictDup 1 3 8 10)
theorem t58538_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,7,0,4,5] [] [] t58538 = true := by
  decide +kernel
def t58537 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t58537_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,7,0,4,5] [8] [] t58537 = true := by
  decide +kernel
def t58536 : CertTree := (.advance 8 10 t95818)
theorem t58536_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,8,4,5] [] [] t58536 = true := by
  dsimp only [t58536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95818_ok]
  decide +kernel
def t58535 : CertTree := (.advance 8 10 t95817)
theorem t58535_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,8,0,4,5] [] [] t58535 = true := by
  dsimp only [t58535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95817_ok]
  decide +kernel
def t58534 : CertTree := (.advance 8 10 t95816)
theorem t58534_ok : checkTreeNode 11 72 9 [2,1,0,8,7,6,0,0,4,5] [] [] t58534 = true := by
  dsimp only [t58534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95816_ok]
  decide +kernel
def t58533 : CertTree := (.conflictDup 1 3 8 10)
theorem t58533_ok : checkTreeNode 11 72 9 [2,1,8,0,7,6,0,0,4,5] [] [] t58533 = true := by
  decide +kernel
def t58532 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t58532_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,0,4,5] [8] [] t58532 = true := by
  decide +kernel
def t58531 : CertTree := (.advance 8 10 t95815)
theorem t58531_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,8,4,5] [] [] t58531 = true := by
  dsimp only [t58531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95815_ok]
  decide +kernel
def t58530 : CertTree := (.advance 8 10 t95814)
theorem t58530_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,8,0,4,5] [] [] t58530 = true := by
  dsimp only [t58530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95814_ok]
  decide +kernel
def t58529 : CertTree := (.advance 8 10 t95813)
theorem t58529_ok : checkTreeNode 11 72 9 [2,1,0,7,8,6,0,0,4,5] [] [] t58529 = true := by
  dsimp only [t58529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95813_ok]
  decide +kernel
def t58528 : CertTree := (.conflictDup 1 3 8 10)
theorem t58528_ok : checkTreeNode 11 72 9 [2,1,8,7,0,6,0,0,4,5] [] [] t58528 = true := by
  decide +kernel
def t58527 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t58527_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,0,4,5] [8] [] t58527 = true := by
  decide +kernel
def t29909 : CertTree := (.branch false t58562 [(2,t58563),(3,t58564),(4,t58565),(5,t58566)])
theorem t29909_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,6,7,4,5] [] [] t29909 = true := by
  dsimp only [t29909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58562_ok,t58563_ok,t58564_ok,t58565_ok,t58566_ok]
  decide +kernel
def t29908 : CertTree := (.branch false t58557 [(2,t58558),(3,t58559),(4,t58560),(7,t58561)])
theorem t29908_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,6,0,4,5] [] [] t29908 = true := by
  dsimp only [t29908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58557_ok,t58558_ok,t58559_ok,t58560_ok,t58561_ok]
  decide +kernel
def t29907 : CertTree := (.branch false t58552 [(2,t58553),(3,t58554),(5,t58555),(7,t58556)])
theorem t29907_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,6,0,4,5] [] [] t29907 = true := by
  dsimp only [t29907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58552_ok,t58553_ok,t58554_ok,t58555_ok,t58556_ok]
  decide +kernel
def t29906 : CertTree := (.branch false t58547 [(2,t58548),(4,t58549),(5,t58550),(7,t58551)])
theorem t29906_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,6,0,4,5] [] [] t29906 = true := by
  dsimp only [t29906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58547_ok,t58548_ok,t58549_ok,t58550_ok,t58551_ok]
  decide +kernel
def t29905 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t29905_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,6,0,4,5] [] [] t29905 = true := by
  decide +kernel
def t29904 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t29904_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,6,0,4,5] [7] [] t29904 = true := by
  decide +kernel
def t29903 : CertTree := (.branch false t58542 [(2,t58543),(3,t58544),(4,t58545),(6,t58546)])
theorem t29903_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,7,4,5] [] [] t29903 = true := by
  dsimp only [t29903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58542_ok,t58543_ok,t58544_ok,t58545_ok,t58546_ok]
  decide +kernel
def t29902 : CertTree := (.branch false t58537 [(2,t58538),(3,t58539),(4,t58540),(7,t58541)])
theorem t29902_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,7,0,4,5] [] [] t29902 = true := by
  dsimp only [t29902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58537_ok,t58538_ok,t58539_ok,t58540_ok,t58541_ok]
  decide +kernel
def t29901 : CertTree := (.branch false t58532 [(2,t58533),(3,t58534),(6,t58535),(7,t58536)])
theorem t29901_ok : checkTreeNode 11 72 8 [2,1,0,0,7,6,0,0,4,5] [] [] t29901 = true := by
  dsimp only [t29901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58532_ok,t58533_ok,t58534_ok,t58535_ok,t58536_ok]
  decide +kernel
def t29900 : CertTree := (.branch false t58527 [(2,t58528),(4,t58529),(6,t58530),(7,t58531)])
theorem t29900_ok : checkTreeNode 11 72 8 [2,1,0,7,0,6,0,0,4,5] [] [] t29900 = true := by
  dsimp only [t29900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58527_ok,t58528_ok,t58529_ok,t58530_ok,t58531_ok]
  decide +kernel
def t29899 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t29899_ok : checkTreeNode 11 72 8 [2,1,7,0,0,6,0,0,4,5] [] [] t29899 = true := by
  decide +kernel
def t29898 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t29898_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,0,4,5] [7] [] t29898 = true := by
  decide +kernel
def t12338 : CertTree := (.branch false t29904 [(2,t29905),(3,t29906),(4,t29907),(5,t29908),(7,t29909)])
theorem t12338_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,6,0,4,5] [] [] t12338 = true := by
  dsimp only [t12338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29904_ok,t29905_ok,t29906_ok,t29907_ok,t29908_ok,t29909_ok]
  decide +kernel
def t12337 : CertTree := (.branch false t29898 [(2,t29899),(3,t29900),(4,t29901),(6,t29902),(7,t29903)])
theorem t12337_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,0,0,4,5] [] [] t12337 = true := by
  dsimp only [t12337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29898_ok,t29899_ok,t29900_ok,t29901_ok,t29902_ok,t29903_ok]
  decide +kernel
end Pure11L72
