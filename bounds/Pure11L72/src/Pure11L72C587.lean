import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229664 : CertTree := (.conflictDup 1 3 6 10)
theorem t229664_ok : checkTreeNode 11 72 17 [2,6,16,1,13,11,10,5,4,3] [] [] t229664 = true := by
  decide +kernel
def t229663 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229663_ok : checkTreeNode 11 72 17 [2,6,0,1,13,11,10,5,4,3] [16] [] t229663 = true := by
  decide +kernel
def t228155 : CertTree := (.conflictDup 0 3 7 10)
theorem t228155_ok : checkTreeNode 11 72 16 [4,2,15,1,8,5,12,11,7,3] [] [] t228155 = true := by
  decide +kernel
def t228154 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228154_ok : checkTreeNode 11 72 16 [4,2,0,1,8,5,12,11,7,3] [15] [] t228154 = true := by
  decide +kernel
def t228153 : CertTree := (.conflictDup 0 4 7 10)
theorem t228153_ok : checkTreeNode 11 72 16 [4,2,15,1,8,5,11,12,7,3] [] [] t228153 = true := by
  decide +kernel
def t228152 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228152_ok : checkTreeNode 11 72 16 [4,2,0,1,8,5,11,12,7,3] [15] [] t228152 = true := by
  decide +kernel
def t228138 : CertTree := (.branch false t229663 [(2,t229664)])
theorem t228138_ok : checkTreeNode 11 72 16 [2,6,0,1,13,11,10,5,4,3] [] [] t228138 = true := by
  dsimp only [t228138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229663_ok,t229664_ok]
  decide +kernel
def t225149 : CertTree := (.branch false t228154 [(2,t228155)])
theorem t225149_ok : checkTreeNode 11 72 15 [4,2,0,1,8,5,12,11,7,3] [] [] t225149 = true := by
  dsimp only [t225149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228154_ok,t228155_ok]
  decide +kernel
def t225148 : CertTree := (.branch false t228152 [(2,t228153)])
theorem t225148_ok : checkTreeNode 11 72 15 [4,2,0,1,8,5,11,12,7,3] [] [] t225148 = true := by
  dsimp only [t225148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228152_ok,t228153_ok]
  decide +kernel
def t225127 : CertTree := (.advance 6 8 t228138)
theorem t225127_ok : checkTreeNode 11 72 15 [2,6,0,1,13,11,10,5,4,3] [] [] t225127 = true := by
  dsimp only [t225127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228138_ok]
  decide +kernel
def t218664 : CertTree := (.conflictDup 5 7 7 10)
theorem t218664_ok : checkTreeNode 11 72 14 [4,2,0,1,9,13,5,7,8,3] [] [] t218664 = true := by
  decide +kernel
def t218663 : CertTree := (.conflictDup 1 3 7 9)
theorem t218663_ok : checkTreeNode 11 72 14 [4,2,13,1,9,0,5,7,8,3] [] [] t218663 = true := by
  decide +kernel
def t218662 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218662_ok : checkTreeNode 11 72 14 [4,2,0,1,9,0,5,7,8,3] [13] [] t218662 = true := by
  decide +kernel
def t218661 : CertTree := (.conflictDup 4 7 7 9)
theorem t218661_ok : checkTreeNode 11 72 14 [4,2,0,1,9,7,5,13,8,3] [] [] t218661 = true := by
  decide +kernel
def t218660 : CertTree := (.conflictDup 1 4 4 6)
theorem t218660_ok : checkTreeNode 11 72 14 [4,2,13,1,9,7,5,0,8,3] [] [] t218660 = true := by
  decide +kernel
def t218659 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218659_ok : checkTreeNode 11 72 14 [4,2,0,1,9,7,5,0,8,3] [13] [] t218659 = true := by
  decide +kernel
def t218658 : CertTree := (.advance 3 6 t225149)
theorem t218658_ok : checkTreeNode 11 72 14 [4,2,0,1,8,5,12,11,7,3] [] [] t218658 = true := by
  dsimp only [t218658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225149_ok]
  decide +kernel
def t218657 : CertTree := (.advance 3 6 t225148)
theorem t218657_ok : checkTreeNode 11 72 14 [4,2,0,1,8,5,11,12,7,3] [] [] t218657 = true := by
  dsimp only [t218657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225148_ok]
  decide +kernel
def t218656 : CertTree := (.conflictDup 4 7 7 9)
theorem t218656_ok : checkTreeNode 11 72 14 [4,2,0,1,9,5,7,13,8,3] [] [] t218656 = true := by
  decide +kernel
def t218655 : CertTree := (.conflictDup 2 4 4 6)
theorem t218655_ok : checkTreeNode 11 72 14 [4,2,13,1,9,5,7,0,8,3] [] [] t218655 = true := by
  decide +kernel
def t218654 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218654_ok : checkTreeNode 11 72 14 [4,2,0,1,9,5,7,0,8,3] [13] [] t218654 = true := by
  decide +kernel
def t218597 : CertTree := (.conflictDup 3 6 6 9)
theorem t218597_ok : checkTreeNode 11 72 14 [2,8,0,1,13,6,11,5,4,3] [] [] t218597 = true := by
  decide +kernel
def t218596 : CertTree := (.conflictDup 0 3 6 10)
theorem t218596_ok : checkTreeNode 11 72 14 [2,8,13,1,0,6,11,5,4,3] [] [] t218596 = true := by
  decide +kernel
def t218595 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t218595_ok : checkTreeNode 11 72 14 [2,8,0,1,0,6,11,5,4,3] [13] [] t218595 = true := by
  decide +kernel
def t218594 : CertTree := (.advance 3 5 t225127)
theorem t218594_ok : checkTreeNode 11 72 14 [2,6,0,1,13,11,10,5,4,3] [] [] t218594 = true := by
  dsimp only [t218594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225127_ok]
  decide +kernel
def t218593 : CertTree := (.conflictDup 0 4 6 10)
theorem t218593_ok : checkTreeNode 11 72 14 [2,6,13,1,0,11,10,5,4,3] [] [] t218593 = true := by
  decide +kernel
def t218592 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t218592_ok : checkTreeNode 11 72 14 [2,6,0,1,0,11,10,5,4,3] [13] [] t218592 = true := by
  decide +kernel
def t218591 : CertTree := (.conflictDup 4 6 6 10)
theorem t218591_ok : checkTreeNode 11 72 14 [2,6,0,1,13,10,11,5,4,3] [] [] t218591 = true := by
  decide +kernel
def t218590 : CertTree := (.conflictDup 1 4 6 9)
theorem t218590_ok : checkTreeNode 11 72 14 [2,6,13,1,0,10,11,5,4,3] [] [] t218590 = true := by
  decide +kernel
def t218589 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t218589_ok : checkTreeNode 11 72 14 [2,6,0,1,0,10,11,5,4,3] [13] [] t218589 = true := by
  decide +kernel
def t204681 : CertTree := (.conflictDup 3 6 7 10)
theorem t204681_ok : checkTreeNode 11 72 13 [4,2,0,1,8,12,5,11,7,3] [] [] t204681 = true := by
  decide +kernel
def t204680 : CertTree := (.conflictDup 2 5 7 10)
theorem t204680_ok : checkTreeNode 11 72 13 [4,2,12,1,8,0,5,11,7,3] [] [] t204680 = true := by
  decide +kernel
def t204679 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204679_ok : checkTreeNode 11 72 13 [4,2,0,1,8,0,5,11,7,3] [12] [] t204679 = true := by
  decide +kernel
def t204678 : CertTree := (.conflictDup 4 6 7 9)
theorem t204678_ok : checkTreeNode 11 72 13 [4,2,0,1,8,11,5,12,7,3] [] [] t204678 = true := by
  decide +kernel
def t204677 : CertTree := (.conflictDup 0 4 4 6)
theorem t204677_ok : checkTreeNode 11 72 13 [4,2,12,1,8,11,5,0,7,3] [] [] t204677 = true := by
  decide +kernel
def t204676 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204676_ok : checkTreeNode 11 72 13 [4,2,0,1,8,11,5,0,7,3] [12] [] t204676 = true := by
  decide +kernel
def t204675 : CertTree := (.branch false t218662 [(2,t218663),(5,t218664)])
theorem t204675_ok : checkTreeNode 11 72 13 [4,2,0,1,9,0,5,7,8,3] [] [] t204675 = true := by
  dsimp only [t204675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218662_ok,t218663_ok,t218664_ok]
  decide +kernel
def t204674 : CertTree := (.branch false t218659 [(2,t218660),(7,t218661)])
theorem t204674_ok : checkTreeNode 11 72 13 [4,2,0,1,9,7,5,0,8,3] [] [] t204674 = true := by
  dsimp only [t204674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218659_ok,t218660_ok,t218661_ok]
  decide +kernel
def t204673 : CertTree := (.advance 4 6 t218658)
theorem t204673_ok : checkTreeNode 11 72 13 [4,2,0,1,8,5,12,11,7,3] [] [] t204673 = true := by
  dsimp only [t204673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218658_ok]
  decide +kernel
def t204672 : CertTree := (.conflictDup 2 5 7 10)
theorem t204672_ok : checkTreeNode 11 72 13 [4,2,12,1,8,5,0,11,7,3] [] [] t204672 = true := by
  decide +kernel
def t204671 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t204671_ok : checkTreeNode 11 72 13 [4,2,0,1,8,5,0,11,7,3] [12] [] t204671 = true := by
  decide +kernel
def t204670 : CertTree := (.advance 4 6 t218657)
theorem t204670_ok : checkTreeNode 11 72 13 [4,2,0,1,8,5,11,12,7,3] [] [] t204670 = true := by
  dsimp only [t204670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218657_ok]
  decide +kernel
def t204669 : CertTree := (.conflictDup 2 4 4 6)
theorem t204669_ok : checkTreeNode 11 72 13 [4,2,12,1,8,5,11,0,7,3] [] [] t204669 = true := by
  decide +kernel
def t204668 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204668_ok : checkTreeNode 11 72 13 [4,2,0,1,8,5,11,0,7,3] [12] [] t204668 = true := by
  decide +kernel
def t204667 : CertTree := (.branch false t218654 [(2,t218655),(7,t218656)])
theorem t204667_ok : checkTreeNode 11 72 13 [4,2,0,1,9,5,7,0,8,3] [] [] t204667 = true := by
  dsimp only [t204667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218654_ok,t218655_ok,t218656_ok]
  decide +kernel
def t204493 : CertTree := (.branch false t218595 [(2,t218596),(4,t218597)])
theorem t204493_ok : checkTreeNode 11 72 13 [2,8,0,1,0,6,11,5,4,3] [] [] t204493 = true := by
  dsimp only [t204493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218595_ok,t218596_ok,t218597_ok]
  decide +kernel
def t204492 : CertTree := (.branch false t218592 [(2,t218593),(4,t218594)])
theorem t204492_ok : checkTreeNode 11 72 13 [2,6,0,1,0,11,10,5,4,3] [] [] t204492 = true := by
  dsimp only [t204492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218592_ok,t218593_ok,t218594_ok]
  decide +kernel
def t204491 : CertTree := (.branch false t218589 [(2,t218590),(4,t218591)])
theorem t204491_ok : checkTreeNode 11 72 13 [2,6,0,1,0,10,11,5,4,3] [] [] t204491 = true := by
  dsimp only [t204491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218589_ok,t218590_ok,t218591_ok]
  decide +kernel
def t179408 : CertTree := (.conflictDup 4 6 6 9)
theorem t179408_ok : checkTreeNode 11 72 12 [4,2,0,1,11,9,5,8,7,3] [] [] t179408 = true := by
  decide +kernel
def t179407 : CertTree := (.conflictDup 0 4 7 10)
theorem t179407_ok : checkTreeNode 11 72 12 [4,2,11,1,0,9,5,8,7,3] [] [] t179407 = true := by
  decide +kernel
def t179406 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179406_ok : checkTreeNode 11 72 12 [4,2,0,1,0,9,5,8,7,3] [11] [] t179406 = true := by
  decide +kernel
def t179405 : CertTree := (.conflictDup 4 6 7 10)
theorem t179405_ok : checkTreeNode 11 72 12 [4,2,0,1,11,8,5,9,7,3] [] [] t179405 = true := by
  decide +kernel
def t179404 : CertTree := (.conflictDup 1 4 6 8)
theorem t179404_ok : checkTreeNode 11 72 12 [4,2,11,1,0,8,5,9,7,3] [] [] t179404 = true := by
  decide +kernel
def t179403 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179403_ok : checkTreeNode 11 72 12 [4,2,0,1,0,8,5,9,7,3] [11] [] t179403 = true := by
  decide +kernel
def t179402 : CertTree := (.branch false t204679 [(2,t204680),(5,t204681)])
theorem t179402_ok : checkTreeNode 11 72 12 [4,2,0,1,8,0,5,11,7,3] [] [] t179402 = true := by
  dsimp only [t179402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204679_ok,t204680_ok,t204681_ok]
  decide +kernel
def t179401 : CertTree := (.branch false t204676 [(2,t204677),(7,t204678)])
theorem t179401_ok : checkTreeNode 11 72 12 [4,2,0,1,8,11,5,0,7,3] [] [] t179401 = true := by
  dsimp only [t179401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204676_ok,t204677_ok,t204678_ok]
  decide +kernel
def t179400 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t179400_ok : checkTreeNode 11 72 12 [4,2,11,1,8,0,5,0,7,3] [] [] t179400 = true := by
  decide +kernel
def t179399 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t179399_ok : checkTreeNode 11 72 12 [4,2,0,1,8,0,5,0,7,3] [11] [] t179399 = true := by
  decide +kernel
def t179398 : CertTree := (.advance 6 8 t204675)
theorem t179398_ok : checkTreeNode 11 72 12 [4,2,0,1,9,0,5,7,8,3] [] [] t179398 = true := by
  dsimp only [t179398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204675_ok]
  decide +kernel
def t179397 : CertTree := (.conflictDup 3 6 7 10)
theorem t179397_ok : checkTreeNode 11 72 12 [4,2,0,1,8,11,5,7,10,3] [] [] t179397 = true := by
  decide +kernel
def t179396 : CertTree := (.conflictDup 1 3 8 10)
theorem t179396_ok : checkTreeNode 11 72 12 [4,2,11,1,8,0,5,7,10,3] [] [] t179396 = true := by
  decide +kernel
def t179395 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179395_ok : checkTreeNode 11 72 12 [4,2,0,1,8,0,5,7,10,3] [11] [] t179395 = true := by
  decide +kernel
def t179394 : CertTree := (.advance 5 7 t204674)
theorem t179394_ok : checkTreeNode 11 72 12 [4,2,0,1,9,7,5,0,8,3] [] [] t179394 = true := by
  dsimp only [t179394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204674_ok]
  decide +kernel
def t179393 : CertTree := (.conflictDup 3 7 7 9)
theorem t179393_ok : checkTreeNode 11 72 12 [4,2,0,1,8,7,5,11,10,3] [] [] t179393 = true := by
  decide +kernel
def t179392 : CertTree := (.conflictDup 1 3 8 10)
theorem t179392_ok : checkTreeNode 11 72 12 [4,2,11,1,8,7,5,0,10,3] [] [] t179392 = true := by
  decide +kernel
def t179391 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179391_ok : checkTreeNode 11 72 12 [4,2,0,1,8,7,5,0,10,3] [11] [] t179391 = true := by
  decide +kernel
def t179390 : CertTree := (.conflictDup 3 6 7 9)
theorem t179390_ok : checkTreeNode 11 72 12 [4,2,0,1,7,11,5,10,9,3] [] [] t179390 = true := by
  decide +kernel
def t179389 : CertTree := (.conflictDup 2 4 8 10)
theorem t179389_ok : checkTreeNode 11 72 12 [4,2,11,1,7,0,5,10,9,3] [] [] t179389 = true := by
  decide +kernel
def t179388 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179388_ok : checkTreeNode 11 72 12 [4,2,0,1,7,0,5,10,9,3] [11] [] t179388 = true := by
  decide +kernel
def t179387 : CertTree := (.conflictDup 3 7 7 10)
theorem t179387_ok : checkTreeNode 11 72 12 [4,2,0,1,7,10,5,11,9,3] [] [] t179387 = true := by
  decide +kernel
def t179386 : CertTree := (.conflictDup 2 4 8 10)
theorem t179386_ok : checkTreeNode 11 72 12 [4,2,11,1,7,10,5,0,9,3] [] [] t179386 = true := by
  decide +kernel
def t179385 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179385_ok : checkTreeNode 11 72 12 [4,2,0,1,7,10,5,0,9,3] [11] [] t179385 = true := by
  decide +kernel
def t179384 : CertTree := (.conflictDup 3 6 7 9)
theorem t179384_ok : checkTreeNode 11 72 12 [4,2,0,1,7,11,5,9,10,3] [] [] t179384 = true := by
  decide +kernel
def t179383 : CertTree := (.conflictDup 1 3 8 10)
theorem t179383_ok : checkTreeNode 11 72 12 [4,2,11,1,7,0,5,9,10,3] [] [] t179383 = true := by
  decide +kernel
def t179382 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179382_ok : checkTreeNode 11 72 12 [4,2,0,1,7,0,5,9,10,3] [11] [] t179382 = true := by
  decide +kernel
def t179381 : CertTree := (.conflictDup 4 7 7 9)
theorem t179381_ok : checkTreeNode 11 72 12 [4,2,0,1,7,9,5,11,10,3] [] [] t179381 = true := by
  decide +kernel
def t179380 : CertTree := (.conflictDup 1 3 8 10)
theorem t179380_ok : checkTreeNode 11 72 12 [4,2,11,1,7,9,5,0,10,3] [] [] t179380 = true := by
  decide +kernel
def t179379 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179379_ok : checkTreeNode 11 72 12 [4,2,0,1,7,9,5,0,10,3] [11] [] t179379 = true := by
  decide +kernel
def t179378 : CertTree := (.conflictDup 3 6 6 8)
theorem t179378_ok : checkTreeNode 11 72 12 [4,2,0,1,11,5,9,8,7,3] [] [] t179378 = true := by
  decide +kernel
def t179377 : CertTree := (.conflictDup 0 4 7 10)
theorem t179377_ok : checkTreeNode 11 72 12 [4,2,11,1,0,5,9,8,7,3] [] [] t179377 = true := by
  decide +kernel
def t179376 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179376_ok : checkTreeNode 11 72 12 [4,2,0,1,0,5,9,8,7,3] [11] [] t179376 = true := by
  decide +kernel
def t179375 : CertTree := (.conflictDup 4 6 7 9)
theorem t179375_ok : checkTreeNode 11 72 12 [4,2,0,1,11,5,8,9,7,3] [] [] t179375 = true := by
  decide +kernel
def t179374 : CertTree := (.conflictDup 0 3 6 8)
theorem t179374_ok : checkTreeNode 11 72 12 [4,2,11,1,0,5,8,9,7,3] [] [] t179374 = true := by
  decide +kernel
def t179373 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179373_ok : checkTreeNode 11 72 12 [4,2,0,1,0,5,8,9,7,3] [11] [] t179373 = true := by
  decide +kernel
def t179372 : CertTree := (.branch false t204671 [(2,t204672),(6,t204673)])
theorem t179372_ok : checkTreeNode 11 72 12 [4,2,0,1,8,5,0,11,7,3] [] [] t179372 = true := by
  dsimp only [t179372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204671_ok,t204672_ok,t204673_ok]
  decide +kernel
def t179371 : CertTree := (.branch false t204668 [(2,t204669),(7,t204670)])
theorem t179371_ok : checkTreeNode 11 72 12 [4,2,0,1,8,5,11,0,7,3] [] [] t179371 = true := by
  dsimp only [t179371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204668_ok,t204669_ok,t204670_ok]
  decide +kernel
def t179370 : CertTree := (.conflictDup 1 3 4 6)
theorem t179370_ok : checkTreeNode 11 72 12 [4,2,11,1,8,5,0,0,7,3] [] [] t179370 = true := by
  decide +kernel
def t179369 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179369_ok : checkTreeNode 11 72 12 [4,2,0,1,8,5,0,0,7,3] [11] [] t179369 = true := by
  decide +kernel
def t179368 : CertTree := (.advance 5 7 t204667)
theorem t179368_ok : checkTreeNode 11 72 12 [4,2,0,1,9,5,7,0,8,3] [] [] t179368 = true := by
  dsimp only [t179368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204667_ok]
  decide +kernel
def t179096 : CertTree := (.advance 7 10 t204493)
theorem t179096_ok : checkTreeNode 11 72 12 [2,8,0,1,0,6,11,5,4,3] [] [] t179096 = true := by
  dsimp only [t179096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204493_ok]
  decide +kernel
def t179095 : CertTree := (.conflictDup 3 5 7 10)
theorem t179095_ok : checkTreeNode 11 72 12 [2,8,0,1,11,6,0,5,4,3] [] [] t179095 = true := by
  decide +kernel
def t179094 : CertTree := (.conflictDup 2 4 7 10)
theorem t179094_ok : checkTreeNode 11 72 12 [2,8,11,1,0,6,0,5,4,3] [] [] t179094 = true := by
  decide +kernel
def t179093 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t179093_ok : checkTreeNode 11 72 12 [2,8,0,1,0,6,0,5,4,3] [11] [] t179093 = true := by
  decide +kernel
def t179092 : CertTree := (.advance 7 10 t204492)
theorem t179092_ok : checkTreeNode 11 72 12 [2,6,0,1,0,11,10,5,4,3] [] [] t179092 = true := by
  dsimp only [t179092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204492_ok]
  decide +kernel
def t179091 : CertTree := (.conflictDup 3 5 7 10)
theorem t179091_ok : checkTreeNode 11 72 12 [2,6,0,1,11,0,10,5,4,3] [] [] t179091 = true := by
  decide +kernel
def t179090 : CertTree := (.conflictDup 2 4 7 10)
theorem t179090_ok : checkTreeNode 11 72 12 [2,6,11,1,0,0,10,5,4,3] [] [] t179090 = true := by
  decide +kernel
def t179089 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t179089_ok : checkTreeNode 11 72 12 [2,6,0,1,0,0,10,5,4,3] [11] [] t179089 = true := by
  decide +kernel
def t179088 : CertTree := (.advance 7 10 t204491)
theorem t179088_ok : checkTreeNode 11 72 12 [2,6,0,1,0,10,11,5,4,3] [] [] t179088 = true := by
  dsimp only [t179088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204491_ok]
  decide +kernel
def t179087 : CertTree := (.conflictDup 3 5 7 10)
theorem t179087_ok : checkTreeNode 11 72 12 [2,6,0,1,11,10,0,5,4,3] [] [] t179087 = true := by
  decide +kernel
def t179086 : CertTree := (.conflictDup 2 4 7 10)
theorem t179086_ok : checkTreeNode 11 72 12 [2,6,11,1,0,10,0,5,4,3] [] [] t179086 = true := by
  decide +kernel
def t179085 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t179085_ok : checkTreeNode 11 72 12 [2,6,0,1,0,10,0,5,4,3] [11] [] t179085 = true := by
  decide +kernel
def t145595 : CertTree := (.branch false t179406 [(2,t179407),(4,t179408)])
theorem t145595_ok : checkTreeNode 11 72 11 [4,2,0,1,0,9,5,8,7,3] [] [] t145595 = true := by
  dsimp only [t145595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179406_ok,t179407_ok,t179408_ok]
  decide +kernel
def t145594 : CertTree := (.branch false t179403 [(2,t179404),(4,t179405)])
theorem t145594_ok : checkTreeNode 11 72 11 [4,2,0,1,0,8,5,9,7,3] [] [] t145594 = true := by
  dsimp only [t145594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179403_ok,t179404_ok,t179405_ok]
  decide +kernel
def t145593 : CertTree := (.branch false t179399 [(2,t179400),(5,t179401),(7,t179402)])
theorem t145593_ok : checkTreeNode 11 72 11 [4,2,0,1,8,0,5,0,7,3] [] [] t145593 = true := by
  dsimp only [t145593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179399_ok,t179400_ok,t179401_ok,t179402_ok]
  decide +kernel
def t145592 : CertTree := (.conflictDup 3 5 8 10)
theorem t145592_ok : checkTreeNode 11 72 11 [4,2,0,1,10,9,5,7,8,3] [] [] t145592 = true := by
  decide +kernel
def t145591 : CertTree := (.conflictDup 2 4 8 10)
theorem t145591_ok : checkTreeNode 11 72 11 [4,2,10,1,0,9,5,7,8,3] [] [] t145591 = true := by
  decide +kernel
def t145590 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145590_ok : checkTreeNode 11 72 11 [4,2,0,1,0,9,5,7,8,3] [10] [] t145590 = true := by
  decide +kernel
def t145589 : CertTree := (.advance 8 10 t179398)
theorem t145589_ok : checkTreeNode 11 72 11 [4,2,0,1,9,0,5,7,8,3] [] [] t145589 = true := by
  dsimp only [t145589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179398_ok]
  decide +kernel
def t145588 : CertTree := (.branch false t179395 [(2,t179396),(5,t179397)])
theorem t145588_ok : checkTreeNode 11 72 11 [4,2,0,1,8,0,5,7,10,3] [] [] t145588 = true := by
  dsimp only [t145588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179395_ok,t179396_ok,t179397_ok]
  decide +kernel
def t145587 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t145587_ok : checkTreeNode 11 72 11 [4,2,0,1,8,10,5,7,0,3] [] [] t145587 = true := by
  decide +kernel
def t145586 : CertTree := (.conflictDup 1 3 6 8)
theorem t145586_ok : checkTreeNode 11 72 11 [4,2,10,1,8,0,5,7,0,3] [] [] t145586 = true := by
  decide +kernel
def t145585 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145585_ok : checkTreeNode 11 72 11 [4,2,0,1,8,0,5,7,0,3] [10] [] t145585 = true := by
  decide +kernel
def t145584 : CertTree := (.conflictDup 3 5 8 10)
theorem t145584_ok : checkTreeNode 11 72 11 [4,2,0,1,10,7,5,9,8,3] [] [] t145584 = true := by
  decide +kernel
def t145583 : CertTree := (.conflictDup 2 4 8 10)
theorem t145583_ok : checkTreeNode 11 72 11 [4,2,10,1,0,7,5,9,8,3] [] [] t145583 = true := by
  decide +kernel
def t145582 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145582_ok : checkTreeNode 11 72 11 [4,2,0,1,0,7,5,9,8,3] [10] [] t145582 = true := by
  decide +kernel
def t145581 : CertTree := (.advance 8 10 t179394)
theorem t145581_ok : checkTreeNode 11 72 11 [4,2,0,1,9,7,5,0,8,3] [] [] t145581 = true := by
  dsimp only [t145581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179394_ok]
  decide +kernel
def t145580 : CertTree := (.branch false t179391 [(2,t179392),(7,t179393)])
theorem t145580_ok : checkTreeNode 11 72 11 [4,2,0,1,8,7,5,0,10,3] [] [] t145580 = true := by
  dsimp only [t145580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179391_ok,t179392_ok,t179393_ok]
  decide +kernel
def t145579 : CertTree := (.conflictDup 4 6 6 8)
theorem t145579_ok : checkTreeNode 11 72 11 [4,2,0,1,8,7,5,10,0,3] [] [] t145579 = true := by
  decide +kernel
def t145578 : CertTree := (.conflictDup 1 3 5 7)
theorem t145578_ok : checkTreeNode 11 72 11 [4,2,10,1,8,7,5,0,0,3] [] [] t145578 = true := by
  decide +kernel
def t145577 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t145577_ok : checkTreeNode 11 72 11 [4,2,0,1,8,7,5,0,0,3] [10] [] t145577 = true := by
  decide +kernel
def t145576 : CertTree := (.branch false t179388 [(2,t179389),(5,t179390)])
theorem t145576_ok : checkTreeNode 11 72 11 [4,2,0,1,7,0,5,10,9,3] [] [] t145576 = true := by
  dsimp only [t145576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179388_ok,t179389_ok,t179390_ok]
  decide +kernel
def t145575 : CertTree := (.branch false t179385 [(2,t179386),(7,t179387)])
theorem t145575_ok : checkTreeNode 11 72 11 [4,2,0,1,7,10,5,0,9,3] [] [] t145575 = true := by
  dsimp only [t145575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179385_ok,t179386_ok,t179387_ok]
  decide +kernel
def t145574 : CertTree := (.conflictDup 1 3 8 10)
theorem t145574_ok : checkTreeNode 11 72 11 [4,2,10,1,7,0,5,0,9,3] [] [] t145574 = true := by
  decide +kernel
def t145573 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t145573_ok : checkTreeNode 11 72 11 [4,2,0,1,7,0,5,0,9,3] [10] [] t145573 = true := by
  decide +kernel
def t145572 : CertTree := (.branch false t179382 [(2,t179383),(5,t179384)])
theorem t145572_ok : checkTreeNode 11 72 11 [4,2,0,1,7,0,5,9,10,3] [] [] t145572 = true := by
  dsimp only [t145572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179382_ok,t179383_ok,t179384_ok]
  decide +kernel
def t145571 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t145571_ok : checkTreeNode 11 72 11 [4,2,0,1,7,10,5,9,0,3] [] [] t145571 = true := by
  decide +kernel
def t145570 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t145570_ok : checkTreeNode 11 72 11 [4,2,10,1,7,0,5,9,0,3] [] [] t145570 = true := by
  decide +kernel
def t145569 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145569_ok : checkTreeNode 11 72 11 [4,2,0,1,7,0,5,9,0,3] [10] [] t145569 = true := by
  decide +kernel
def t145568 : CertTree := (.branch false t179379 [(2,t179380),(7,t179381)])
theorem t145568_ok : checkTreeNode 11 72 11 [4,2,0,1,7,9,5,0,10,3] [] [] t145568 = true := by
  dsimp only [t145568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179379_ok,t179380_ok,t179381_ok]
  decide +kernel
def t145567 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t145567_ok : checkTreeNode 11 72 11 [4,2,0,1,7,9,5,10,0,3] [] [] t145567 = true := by
  decide +kernel
def t145566 : CertTree := (.conflictDup 0 3 4 6)
theorem t145566_ok : checkTreeNode 11 72 11 [4,2,10,1,7,9,5,0,0,3] [] [] t145566 = true := by
  decide +kernel
def t145565 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t145565_ok : checkTreeNode 11 72 11 [4,2,0,1,7,9,5,0,0,3] [10] [] t145565 = true := by
  decide +kernel
def t145564 : CertTree := (.branch false t179376 [(2,t179377),(4,t179378)])
theorem t145564_ok : checkTreeNode 11 72 11 [4,2,0,1,0,5,9,8,7,3] [] [] t145564 = true := by
  dsimp only [t145564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179376_ok,t179377_ok,t179378_ok]
  decide +kernel
def t145563 : CertTree := (.branch false t179373 [(2,t179374),(4,t179375)])
theorem t145563_ok : checkTreeNode 11 72 11 [4,2,0,1,0,5,8,9,7,3] [] [] t145563 = true := by
  dsimp only [t145563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179373_ok,t179374_ok,t179375_ok]
  decide +kernel
def t145562 : CertTree := (.branch false t179369 [(2,t179370),(6,t179371),(7,t179372)])
theorem t145562_ok : checkTreeNode 11 72 11 [4,2,0,1,8,5,0,0,7,3] [] [] t145562 = true := by
  dsimp only [t145562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179369_ok,t179370_ok,t179371_ok,t179372_ok]
  decide +kernel
def t145561 : CertTree := (.conflictDup 3 5 8 10)
theorem t145561_ok : checkTreeNode 11 72 11 [4,2,0,1,10,5,9,7,8,3] [] [] t145561 = true := by
  decide +kernel
def t145560 : CertTree := (.conflictDup 2 4 8 10)
theorem t145560_ok : checkTreeNode 11 72 11 [4,2,10,1,0,5,9,7,8,3] [] [] t145560 = true := by
  decide +kernel
def t145559 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145559_ok : checkTreeNode 11 72 11 [4,2,0,1,0,5,9,7,8,3] [10] [] t145559 = true := by
  decide +kernel
def t145558 : CertTree := (.conflictDup 3 6 7 9)
theorem t145558_ok : checkTreeNode 11 72 11 [4,2,0,1,10,5,8,7,9,3] [] [] t145558 = true := by
  decide +kernel
def t145557 : CertTree := (.conflictDup 1 3 8 10)
theorem t145557_ok : checkTreeNode 11 72 11 [4,2,10,1,0,5,8,7,9,3] [] [] t145557 = true := by
  decide +kernel
def t145556 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145556_ok : checkTreeNode 11 72 11 [4,2,0,1,0,5,8,7,9,3] [10] [] t145556 = true := by
  decide +kernel
def t145555 : CertTree := (.conflictDup 4 6 8 10)
theorem t145555_ok : checkTreeNode 11 72 11 [4,2,0,1,8,5,0,7,10,3] [] [] t145555 = true := by
  decide +kernel
def t145554 : CertTree := (.dual 11 [(1,p 0xa94940a49c524c34618828c2)] [])
theorem t145554_ok : checkTreeNode 11 72 11 [4,2,0,1,8,5,10,7,0,3] [] [] t145554 = true := by
  decide +kernel
def t145553 : CertTree := (.conflictDup 1 4 4 6)
theorem t145553_ok : checkTreeNode 11 72 11 [4,2,10,1,8,5,0,7,0,3] [] [] t145553 = true := by
  decide +kernel
def t145552 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145552_ok : checkTreeNode 11 72 11 [4,2,0,1,8,5,0,7,0,3] [10] [] t145552 = true := by
  decide +kernel
def t145551 : CertTree := (.conflictDup 3 5 8 10)
theorem t145551_ok : checkTreeNode 11 72 11 [4,2,0,1,10,5,7,9,8,3] [] [] t145551 = true := by
  decide +kernel
def t145550 : CertTree := (.conflictDup 2 4 8 10)
theorem t145550_ok : checkTreeNode 11 72 11 [4,2,10,1,0,5,7,9,8,3] [] [] t145550 = true := by
  decide +kernel
def t145549 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145549_ok : checkTreeNode 11 72 11 [4,2,0,1,0,5,7,9,8,3] [10] [] t145549 = true := by
  decide +kernel
def t145548 : CertTree := (.advance 8 10 t179368)
theorem t145548_ok : checkTreeNode 11 72 11 [4,2,0,1,9,5,7,0,8,3] [] [] t145548 = true := by
  dsimp only [t145548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179368_ok]
  decide +kernel
def t145547 : CertTree := (.conflictDup 3 6 8 10)
theorem t145547_ok : checkTreeNode 11 72 11 [4,2,0,1,7,5,0,9,10,3] [] [] t145547 = true := by
  decide +kernel
def t145546 : CertTree := (.dual 10000 [(909,p 0x54a4a0524e34618828c2),(4546,p 0x4a52)] [])
theorem t145546_ok : checkTreeNode 11 72 11 [4,2,0,1,7,5,10,9,0,3] [] [] t145546 = true := by
  decide +kernel
def t145545 : CertTree := (.conflictDup 1 3 4 6)
theorem t145545_ok : checkTreeNode 11 72 11 [4,2,10,1,7,5,0,9,0,3] [] [] t145545 = true := by
  decide +kernel
def t145544 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145544_ok : checkTreeNode 11 72 11 [4,2,0,1,7,5,0,9,0,3] [10] [] t145544 = true := by
  decide +kernel
def t145280 : CertTree := (.branch false t179093 [(2,t179094),(4,t179095),(6,t179096)])
theorem t145280_ok : checkTreeNode 11 72 11 [2,8,0,1,0,6,0,5,4,3] [] [] t145280 = true := by
  dsimp only [t145280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179093_ok,t179094_ok,t179095_ok,t179096_ok]
  decide +kernel
def t145279 : CertTree := (.branch false t179089 [(2,t179090),(4,t179091),(5,t179092)])
theorem t145279_ok : checkTreeNode 11 72 11 [2,6,0,1,0,0,10,5,4,3] [] [] t145279 = true := by
  dsimp only [t145279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179089_ok,t179090_ok,t179091_ok,t179092_ok]
  decide +kernel
def t145278 : CertTree := (.branch false t179085 [(2,t179086),(4,t179087),(6,t179088)])
theorem t145278_ok : checkTreeNode 11 72 11 [2,6,0,1,0,10,0,5,4,3] [] [] t145278 = true := by
  dsimp only [t145278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179085_ok,t179086_ok,t179087_ok,t179088_ok]
  decide +kernel
def t145277 : CertTree := (.dual 2 [(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t145277_ok : checkTreeNode 11 72 11 [2,6,0,1,10,0,0,5,4,3] [] [] t145277 = true := by
  decide +kernel
def t145276 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t145276_ok : checkTreeNode 11 72 11 [2,6,10,1,0,0,0,5,4,3] [] [] t145276 = true := by
  decide +kernel
def t145275 : CertTree := (.dual 10004 [(78,p 0x2aaa6494834618828c2),(310,p 0x2a99e31482c418820c2),(620,p 0x2a99a31482c418820c2),(310,p 0x2a89a31482c418820c2),(232,p 0x3cd34629020c6),(698,p 0x6962948)] [])
theorem t145275_ok : checkTreeNode 11 72 11 [2,6,0,1,0,0,0,5,4,3] [10] [] t145275 = true := by
  decide +kernel
def t106445 : CertTree := (.advance 8 10 t145595)
theorem t106445_ok : checkTreeNode 11 72 10 [4,2,0,1,0,9,5,8,7,3] [] [] t106445 = true := by
  dsimp only [t106445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145595_ok]
  decide +kernel
def t106444 : CertTree := (.conflictDup 3 5 8 10)
theorem t106444_ok : checkTreeNode 11 72 10 [4,2,0,1,9,0,5,8,7,3] [] [] t106444 = true := by
  decide +kernel
def t106443 : CertTree := (.conflictDup 2 4 8 10)
theorem t106443_ok : checkTreeNode 11 72 10 [4,2,9,1,0,0,5,8,7,3] [] [] t106443 = true := by
  decide +kernel
def t106442 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106442_ok : checkTreeNode 11 72 10 [4,2,0,1,0,0,5,8,7,3] [9] [] t106442 = true := by
  decide +kernel
def t106441 : CertTree := (.advance 8 10 t145594)
theorem t106441_ok : checkTreeNode 11 72 10 [4,2,0,1,0,8,5,9,7,3] [] [] t106441 = true := by
  dsimp only [t106441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145594_ok]
  decide +kernel
def t106440 : CertTree := (.conflictDup 3 5 8 10)
theorem t106440_ok : checkTreeNode 11 72 10 [4,2,0,1,9,8,5,0,7,3] [] [] t106440 = true := by
  decide +kernel
def t106439 : CertTree := (.conflictDup 2 4 8 10)
theorem t106439_ok : checkTreeNode 11 72 10 [4,2,9,1,0,8,5,0,7,3] [] [] t106439 = true := by
  decide +kernel
def t106438 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106438_ok : checkTreeNode 11 72 10 [4,2,0,1,0,8,5,0,7,3] [9] [] t106438 = true := by
  decide +kernel
def t106437 : CertTree := (.advance 8 10 t145593)
theorem t106437_ok : checkTreeNode 11 72 10 [4,2,0,1,8,0,5,0,7,3] [] [] t106437 = true := by
  dsimp only [t106437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145593_ok]
  decide +kernel
def t106436 : CertTree := (.branch false t145590 [(2,t145591),(4,t145592)])
theorem t106436_ok : checkTreeNode 11 72 10 [4,2,0,1,0,9,5,7,8,3] [] [] t106436 = true := by
  dsimp only [t106436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145590_ok,t145591_ok,t145592_ok]
  decide +kernel
def t106435 : CertTree := (.advance 3 5 t145589)
theorem t106435_ok : checkTreeNode 11 72 10 [4,2,0,1,9,0,5,7,8,3] [] [] t106435 = true := by
  dsimp only [t106435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145589_ok]
  decide +kernel
def t106434 : CertTree := (.conflictDup 1 3 8 10)
theorem t106434_ok : checkTreeNode 11 72 10 [4,2,9,1,0,0,5,7,8,3] [] [] t106434 = true := by
  decide +kernel
def t106433 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106433_ok : checkTreeNode 11 72 10 [4,2,0,1,0,0,5,7,8,3] [9] [] t106433 = true := by
  decide +kernel
def t106432 : CertTree := (.conflictDup 6 8 8 10)
theorem t106432_ok : checkTreeNode 11 72 10 [4,2,0,1,0,8,5,7,9,3] [] [] t106432 = true := by
  decide +kernel
def t106431 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t106431_ok : checkTreeNode 11 72 10 [4,2,0,1,9,8,5,7,0,3] [] [] t106431 = true := by
  decide +kernel
def t106430 : CertTree := (.conflictDup 1 4 6 8)
theorem t106430_ok : checkTreeNode 11 72 10 [4,2,9,1,0,8,5,7,0,3] [] [] t106430 = true := by
  decide +kernel
def t106429 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106429_ok : checkTreeNode 11 72 10 [4,2,0,1,0,8,5,7,0,3] [9] [] t106429 = true := by
  decide +kernel
def t106428 : CertTree := (.branch false t145585 [(2,t145586),(5,t145587),(8,t145588)])
theorem t106428_ok : checkTreeNode 11 72 10 [4,2,0,1,8,0,5,7,0,3] [] [] t106428 = true := by
  dsimp only [t106428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145585_ok,t145586_ok,t145587_ok,t145588_ok]
  decide +kernel
def t106427 : CertTree := (.branch false t145582 [(2,t145583),(4,t145584)])
theorem t106427_ok : checkTreeNode 11 72 10 [4,2,0,1,0,7,5,9,8,3] [] [] t106427 = true := by
  dsimp only [t106427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145582_ok,t145583_ok,t145584_ok]
  decide +kernel
def t106426 : CertTree := (.advance 3 5 t145581)
theorem t106426_ok : checkTreeNode 11 72 10 [4,2,0,1,9,7,5,0,8,3] [] [] t106426 = true := by
  dsimp only [t106426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145581_ok]
  decide +kernel
def t106425 : CertTree := (.conflictDup 1 3 8 10)
theorem t106425_ok : checkTreeNode 11 72 10 [4,2,9,1,0,7,5,0,8,3] [] [] t106425 = true := by
  decide +kernel
def t106424 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106424_ok : checkTreeNode 11 72 10 [4,2,0,1,0,7,5,0,8,3] [9] [] t106424 = true := by
  decide +kernel
def t106423 : CertTree := (.conflictDup 5 7 8 10)
theorem t106423_ok : checkTreeNode 11 72 10 [4,2,0,1,0,7,5,8,9,3] [] [] t106423 = true := by
  decide +kernel
def t106422 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t106422_ok : checkTreeNode 11 72 10 [4,2,0,1,9,7,5,8,0,3] [] [] t106422 = true := by
  decide +kernel
def t106421 : CertTree := (.conflictDup 1 4 5 7)
theorem t106421_ok : checkTreeNode 11 72 10 [4,2,9,1,0,7,5,8,0,3] [] [] t106421 = true := by
  decide +kernel
def t106420 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106420_ok : checkTreeNode 11 72 10 [4,2,0,1,0,7,5,8,0,3] [9] [] t106420 = true := by
  decide +kernel
def t106419 : CertTree := (.branch false t145577 [(2,t145578),(7,t145579),(8,t145580)])
theorem t106419_ok : checkTreeNode 11 72 10 [4,2,0,1,8,7,5,0,0,3] [] [] t106419 = true := by
  dsimp only [t106419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145577_ok,t145578_ok,t145579_ok,t145580_ok]
  decide +kernel
def t106418 : CertTree := (.branch false t145573 [(2,t145574),(5,t145575),(7,t145576)])
theorem t106418_ok : checkTreeNode 11 72 10 [4,2,0,1,7,0,5,0,9,3] [] [] t106418 = true := by
  dsimp only [t106418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145573_ok,t145574_ok,t145575_ok,t145576_ok]
  decide +kernel
def t106417 : CertTree := (.branch false t145569 [(2,t145570),(5,t145571),(8,t145572)])
theorem t106417_ok : checkTreeNode 11 72 10 [4,2,0,1,7,0,5,9,0,3] [] [] t106417 = true := by
  dsimp only [t106417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145569_ok,t145570_ok,t145571_ok,t145572_ok]
  decide +kernel
def t106416 : CertTree := (.branch false t145565 [(2,t145566),(7,t145567),(8,t145568)])
theorem t106416_ok : checkTreeNode 11 72 10 [4,2,0,1,7,9,5,0,0,3] [] [] t106416 = true := by
  dsimp only [t106416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145565_ok,t145566_ok,t145567_ok,t145568_ok]
  decide +kernel
def t106415 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t106415_ok : checkTreeNode 11 72 10 [4,2,9,1,7,0,5,0,0,3] [] [] t106415 = true := by
  decide +kernel
def t106414 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t106414_ok : checkTreeNode 11 72 10 [4,2,0,1,7,0,5,0,0,3] [9] [] t106414 = true := by
  decide +kernel
def t106413 : CertTree := (.advance 8 10 t145564)
theorem t106413_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,9,8,7,3] [] [] t106413 = true := by
  dsimp only [t106413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145564_ok]
  decide +kernel
def t106412 : CertTree := (.conflictDup 3 5 8 10)
theorem t106412_ok : checkTreeNode 11 72 10 [4,2,0,1,9,5,0,8,7,3] [] [] t106412 = true := by
  decide +kernel
def t106411 : CertTree := (.conflictDup 2 4 8 10)
theorem t106411_ok : checkTreeNode 11 72 10 [4,2,9,1,0,5,0,8,7,3] [] [] t106411 = true := by
  decide +kernel
def t106410 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106410_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,0,8,7,3] [9] [] t106410 = true := by
  decide +kernel
def t106409 : CertTree := (.advance 8 10 t145563)
theorem t106409_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,8,9,7,3] [] [] t106409 = true := by
  dsimp only [t106409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145563_ok]
  decide +kernel
def t106408 : CertTree := (.conflictDup 3 5 8 10)
theorem t106408_ok : checkTreeNode 11 72 10 [4,2,0,1,9,5,8,0,7,3] [] [] t106408 = true := by
  decide +kernel
def t106407 : CertTree := (.conflictDup 2 4 8 10)
theorem t106407_ok : checkTreeNode 11 72 10 [4,2,9,1,0,5,8,0,7,3] [] [] t106407 = true := by
  decide +kernel
def t106406 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106406_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,8,0,7,3] [9] [] t106406 = true := by
  decide +kernel
def t106405 : CertTree := (.advance 8 10 t145562)
theorem t106405_ok : checkTreeNode 11 72 10 [4,2,0,1,8,5,0,0,7,3] [] [] t106405 = true := by
  dsimp only [t106405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145562_ok]
  decide +kernel
def t106404 : CertTree := (.branch false t145559 [(2,t145560),(4,t145561)])
theorem t106404_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,9,7,8,3] [] [] t106404 = true := by
  dsimp only [t106404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145559_ok,t145560_ok,t145561_ok]
  decide +kernel
def t106403 : CertTree := (.conflictDup 3 6 7 9)
theorem t106403_ok : checkTreeNode 11 72 10 [4,2,0,1,9,5,0,7,8,3] [] [] t106403 = true := by
  decide +kernel
def t106402 : CertTree := (.conflictDup 1 3 8 10)
theorem t106402_ok : checkTreeNode 11 72 10 [4,2,9,1,0,5,0,7,8,3] [] [] t106402 = true := by
  decide +kernel
def t106401 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106401_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,0,7,8,3] [9] [] t106401 = true := by
  decide +kernel
def t106400 : CertTree := (.branch false t145556 [(2,t145557),(4,t145558)])
theorem t106400_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,8,7,9,3] [] [] t106400 = true := by
  dsimp only [t106400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145556_ok,t145557_ok,t145558_ok]
  decide +kernel
def t106399 : CertTree := (.conflictDup 3 6 6 8)
theorem t106399_ok : checkTreeNode 11 72 10 [4,2,0,1,9,5,8,7,0,3] [] [] t106399 = true := by
  decide +kernel
def t106398 : CertTree := (.conflictDup 0 3 6 8)
theorem t106398_ok : checkTreeNode 11 72 10 [4,2,9,1,0,5,8,7,0,3] [] [] t106398 = true := by
  decide +kernel
def t106397 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106397_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,8,7,0,3] [9] [] t106397 = true := by
  decide +kernel
def t106396 : CertTree := (.branch false t145552 [(2,t145553),(6,t145554),(8,t145555)])
theorem t106396_ok : checkTreeNode 11 72 10 [4,2,0,1,8,5,0,7,0,3] [] [] t106396 = true := by
  dsimp only [t106396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145552_ok,t145553_ok,t145554_ok,t145555_ok]
  decide +kernel
def t106395 : CertTree := (.branch false t145549 [(2,t145550),(4,t145551)])
theorem t106395_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,7,9,8,3] [] [] t106395 = true := by
  dsimp only [t106395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145549_ok,t145550_ok,t145551_ok]
  decide +kernel
def t106394 : CertTree := (.advance 3 5 t145548)
theorem t106394_ok : checkTreeNode 11 72 10 [4,2,0,1,9,5,7,0,8,3] [] [] t106394 = true := by
  dsimp only [t106394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145548_ok]
  decide +kernel
def t106393 : CertTree := (.conflictDup 1 3 8 10)
theorem t106393_ok : checkTreeNode 11 72 10 [4,2,9,1,0,5,7,0,8,3] [] [] t106393 = true := by
  decide +kernel
def t106392 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106392_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,7,0,8,3] [9] [] t106392 = true := by
  decide +kernel
def t106391 : CertTree := (.conflictDup 5 7 8 10)
theorem t106391_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,7,8,9,3] [] [] t106391 = true := by
  decide +kernel
def t106390 : CertTree := (.conflictDup 3 6 6 8)
theorem t106390_ok : checkTreeNode 11 72 10 [4,2,0,1,9,5,7,8,0,3] [] [] t106390 = true := by
  decide +kernel
def t106389 : CertTree := (.conflictDup 0 3 6 8)
theorem t106389_ok : checkTreeNode 11 72 10 [4,2,9,1,0,5,7,8,0,3] [] [] t106389 = true := by
  decide +kernel
def t106388 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106388_ok : checkTreeNode 11 72 10 [4,2,0,1,0,5,7,8,0,3] [9] [] t106388 = true := by
  decide +kernel
def t106387 : CertTree := (.conflictDup 4 6 8 10)
theorem t106387_ok : checkTreeNode 11 72 10 [4,2,0,1,7,5,0,0,9,3] [] [] t106387 = true := by
  decide +kernel
def t106386 : CertTree := (.branch false t145544 [(2,t145545),(6,t145546),(8,t145547)])
theorem t106386_ok : checkTreeNode 11 72 10 [4,2,0,1,7,5,0,9,0,3] [] [] t106386 = true := by
  dsimp only [t106386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145544_ok,t145545_ok,t145546_ok,t145547_ok]
  decide +kernel
def t106385 : CertTree := (.dual 9998 [(833,p 0x5552907108308414420834618830c2),(2500,p 0x2a4210)] [])
theorem t106385_ok : checkTreeNode 11 72 10 [4,2,0,1,7,5,9,0,0,3] [] [] t106385 = true := by
  decide +kernel
def t106384 : CertTree := (.conflictDup 1 4 4 6)
theorem t106384_ok : checkTreeNode 11 72 10 [4,2,9,1,7,5,0,0,0,3] [] [] t106384 = true := by
  decide +kernel
def t106383 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t106383_ok : checkTreeNode 11 72 10 [4,2,0,1,7,5,0,0,0,3] [9] [] t106383 = true := by
  decide +kernel
def t105987 : CertTree := (.advance 0 2 t145280)
theorem t105987_ok : checkTreeNode 11 72 10 [2,8,0,1,0,6,0,5,4,3] [] [] t105987 = true := by
  dsimp only [t105987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145280_ok]
  decide +kernel
def t105986 : CertTree := (.branch false t145275 [(2,t145276),(4,t145277),(5,t145278),(6,t145279)])
theorem t105986_ok : checkTreeNode 11 72 10 [2,6,0,1,0,0,0,5,4,3] [] [] t105986 = true := by
  dsimp only [t105986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145275_ok,t145276_ok,t145277_ok,t145278_ok,t145279_ok]
  decide +kernel
def t67128 : CertTree := (.branch false t106442 [(2,t106443),(4,t106444),(5,t106445)])
theorem t67128_ok : checkTreeNode 11 72 9 [4,2,0,1,0,0,5,8,7,3] [] [] t67128 = true := by
  dsimp only [t67128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106442_ok,t106443_ok,t106444_ok,t106445_ok]
  decide +kernel
def t67127 : CertTree := (.branch false t106438 [(2,t106439),(4,t106440),(7,t106441)])
theorem t67127_ok : checkTreeNode 11 72 9 [4,2,0,1,0,8,5,0,7,3] [] [] t67127 = true := by
  dsimp only [t67127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106438_ok,t106439_ok,t106440_ok,t106441_ok]
  decide +kernel
def t67126 : CertTree := (.advance 3 5 t106437)
theorem t67126_ok : checkTreeNode 11 72 9 [4,2,0,1,8,0,5,0,7,3] [] [] t67126 = true := by
  dsimp only [t67126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106437_ok]
  decide +kernel
def t67125 : CertTree := (.conflictDup 1 3 8 10)
theorem t67125_ok : checkTreeNode 11 72 9 [4,2,8,1,0,0,5,0,7,3] [] [] t67125 = true := by
  decide +kernel
def t67124 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67124_ok : checkTreeNode 11 72 9 [4,2,0,1,0,0,5,0,7,3] [8] [] t67124 = true := by
  decide +kernel
def t67123 : CertTree := (.branch false t106433 [(2,t106434),(4,t106435),(5,t106436)])
theorem t67123_ok : checkTreeNode 11 72 9 [4,2,0,1,0,0,5,7,8,3] [] [] t67123 = true := by
  dsimp only [t67123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106433_ok,t106434_ok,t106435_ok,t106436_ok]
  decide +kernel
def t67122 : CertTree := (.branch false t106429 [(2,t106430),(4,t106431),(8,t106432)])
theorem t67122_ok : checkTreeNode 11 72 9 [4,2,0,1,0,8,5,7,0,3] [] [] t67122 = true := by
  dsimp only [t67122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106429_ok,t106430_ok,t106431_ok,t106432_ok]
  decide +kernel
def t67121 : CertTree := (.advance 3 5 t106428)
theorem t67121_ok : checkTreeNode 11 72 9 [4,2,0,1,8,0,5,7,0,3] [] [] t67121 = true := by
  dsimp only [t67121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106428_ok]
  decide +kernel
def t67120 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t67120_ok : checkTreeNode 11 72 9 [4,2,8,1,0,0,5,7,0,3] [] [] t67120 = true := by
  decide +kernel
def t67119 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t67119_ok : checkTreeNode 11 72 9 [4,2,0,1,0,0,5,7,0,3] [8] [] t67119 = true := by
  decide +kernel
def t67118 : CertTree := (.branch false t106424 [(2,t106425),(4,t106426),(7,t106427)])
theorem t67118_ok : checkTreeNode 11 72 9 [4,2,0,1,0,7,5,0,8,3] [] [] t67118 = true := by
  dsimp only [t67118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106424_ok,t106425_ok,t106426_ok,t106427_ok]
  decide +kernel
def t67117 : CertTree := (.branch false t106420 [(2,t106421),(4,t106422),(8,t106423)])
theorem t67117_ok : checkTreeNode 11 72 9 [4,2,0,1,0,7,5,8,0,3] [] [] t67117 = true := by
  dsimp only [t67117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106420_ok,t106421_ok,t106422_ok,t106423_ok]
  decide +kernel
def t67116 : CertTree := (.advance 3 5 t106419)
theorem t67116_ok : checkTreeNode 11 72 9 [4,2,0,1,8,7,5,0,0,3] [] [] t67116 = true := by
  dsimp only [t67116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106419_ok]
  decide +kernel
def t67115 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t67115_ok : checkTreeNode 11 72 9 [4,2,8,1,0,7,5,0,0,3] [] [] t67115 = true := by
  decide +kernel
def t67114 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67114_ok : checkTreeNode 11 72 9 [4,2,0,1,0,7,5,0,0,3] [8] [] t67114 = true := by
  decide +kernel
def t67113 : CertTree := (.branch false t106414 [(2,t106415),(5,t106416),(7,t106417),(8,t106418)])
theorem t67113_ok : checkTreeNode 11 72 9 [4,2,0,1,7,0,5,0,0,3] [] [] t67113 = true := by
  dsimp only [t67113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106414_ok,t106415_ok,t106416_ok,t106417_ok,t106418_ok]
  decide +kernel
def t67112 : CertTree := (.branch false t106410 [(2,t106411),(4,t106412),(6,t106413)])
theorem t67112_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,0,8,7,3] [] [] t67112 = true := by
  dsimp only [t67112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106410_ok,t106411_ok,t106412_ok,t106413_ok]
  decide +kernel
def t67111 : CertTree := (.branch false t106406 [(2,t106407),(4,t106408),(7,t106409)])
theorem t67111_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,8,0,7,3] [] [] t67111 = true := by
  dsimp only [t67111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106406_ok,t106407_ok,t106408_ok,t106409_ok]
  decide +kernel
def t67110 : CertTree := (.advance 3 5 t106405)
theorem t67110_ok : checkTreeNode 11 72 9 [4,2,0,1,8,5,0,0,7,3] [] [] t67110 = true := by
  dsimp only [t67110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106405_ok]
  decide +kernel
def t67109 : CertTree := (.conflictDup 1 3 8 10)
theorem t67109_ok : checkTreeNode 11 72 9 [4,2,8,1,0,5,0,0,7,3] [] [] t67109 = true := by
  decide +kernel
def t67108 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67108_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,0,0,7,3] [8] [] t67108 = true := by
  decide +kernel
def t67107 : CertTree := (.branch false t106401 [(2,t106402),(4,t106403),(6,t106404)])
theorem t67107_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,0,7,8,3] [] [] t67107 = true := by
  dsimp only [t67107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106401_ok,t106402_ok,t106403_ok,t106404_ok]
  decide +kernel
def t67106 : CertTree := (.branch false t106397 [(2,t106398),(4,t106399),(8,t106400)])
theorem t67106_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,8,7,0,3] [] [] t67106 = true := by
  dsimp only [t67106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106397_ok,t106398_ok,t106399_ok,t106400_ok]
  decide +kernel
def t67105 : CertTree := (.advance 3 5 t106396)
theorem t67105_ok : checkTreeNode 11 72 9 [4,2,0,1,8,5,0,7,0,3] [] [] t67105 = true := by
  dsimp only [t67105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106396_ok]
  decide +kernel
def t67104 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t67104_ok : checkTreeNode 11 72 9 [4,2,8,1,0,5,0,7,0,3] [] [] t67104 = true := by
  decide +kernel
def t67103 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67103_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,0,7,0,3] [8] [] t67103 = true := by
  decide +kernel
def t67102 : CertTree := (.branch false t106392 [(2,t106393),(4,t106394),(7,t106395)])
theorem t67102_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,7,0,8,3] [] [] t67102 = true := by
  dsimp only [t67102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106392_ok,t106393_ok,t106394_ok,t106395_ok]
  decide +kernel
def t67101 : CertTree := (.branch false t106388 [(2,t106389),(4,t106390),(8,t106391)])
theorem t67101_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,7,8,0,3] [] [] t67101 = true := by
  dsimp only [t67101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106388_ok,t106389_ok,t106390_ok,t106391_ok]
  decide +kernel
def t67100 : CertTree := (.dual 9998 [(714,p 0x555290714830841442083c718830c2),(2143,p 0x2a4210)] [])
theorem t67100_ok : checkTreeNode 11 72 9 [4,2,0,1,8,5,7,0,0,3] [] [] t67100 = true := by
  decide +kernel
def t67099 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t67099_ok : checkTreeNode 11 72 9 [4,2,8,1,0,5,7,0,0,3] [] [] t67099 = true := by
  decide +kernel
def t67098 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67098_ok : checkTreeNode 11 72 9 [4,2,0,1,0,5,7,0,0,3] [8] [] t67098 = true := by
  decide +kernel
def t67097 : CertTree := (.branch false t106383 [(2,t106384),(6,t106385),(7,t106386),(8,t106387)])
theorem t67097_ok : checkTreeNode 11 72 9 [4,2,0,1,7,5,0,0,0,3] [] [] t67097 = true := by
  dsimp only [t67097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106383_ok,t106384_ok,t106385_ok,t106386_ok,t106387_ok]
  decide +kernel
def t66833 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t66833_ok : checkTreeNode 11 72 9 [2,0,0,1,0,6,8,5,4,3] [] [] t66833 = true := by
  decide +kernel
def t66832 : CertTree := (.conflictDup 3 5 7 9)
theorem t66832_ok : checkTreeNode 11 72 9 [2,0,0,1,8,6,0,5,4,3] [] [] t66832 = true := by
  decide +kernel
def t66831 : CertTree := (.conflictDup 2 4 7 9)
theorem t66831_ok : checkTreeNode 11 72 9 [2,0,8,1,0,6,0,5,4,3] [] [] t66831 = true := by
  decide +kernel
def t66830 : CertTree := (.advance 7 9 t105987)
theorem t66830_ok : checkTreeNode 11 72 9 [2,8,0,1,0,6,0,5,4,3] [] [] t66830 = true := by
  dsimp only [t66830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105987_ok]
  decide +kernel
def t66829 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t66829_ok : checkTreeNode 11 72 9 [2,0,0,1,0,6,0,5,4,3] [8] [] t66829 = true := by
  decide +kernel
def t66828 : CertTree := (.advance 7 9 t105986)
theorem t66828_ok : checkTreeNode 11 72 9 [2,6,0,1,0,0,0,5,4,3] [] [] t66828 = true := by
  dsimp only [t66828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105986_ok]
  decide +kernel
def t35601 : CertTree := (.branch false t67124 [(2,t67125),(4,t67126),(5,t67127),(7,t67128)])
theorem t35601_ok : checkTreeNode 11 72 8 [4,2,0,1,0,0,5,0,7,3] [] [] t35601 = true := by
  dsimp only [t35601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67124_ok,t67125_ok,t67126_ok,t67127_ok,t67128_ok]
  decide +kernel
def t35600 : CertTree := (.branch false t67119 [(2,t67120),(4,t67121),(5,t67122),(8,t67123)])
theorem t35600_ok : checkTreeNode 11 72 8 [4,2,0,1,0,0,5,7,0,3] [] [] t35600 = true := by
  dsimp only [t35600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67119_ok,t67120_ok,t67121_ok,t67122_ok,t67123_ok]
  decide +kernel
def t35599 : CertTree := (.branch false t67114 [(2,t67115),(4,t67116),(7,t67117),(8,t67118)])
theorem t35599_ok : checkTreeNode 11 72 8 [4,2,0,1,0,7,5,0,0,3] [] [] t35599 = true := by
  dsimp only [t35599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67114_ok,t67115_ok,t67116_ok,t67117_ok,t67118_ok]
  decide +kernel
def t35598 : CertTree := (.advance 3 5 t67113)
theorem t35598_ok : checkTreeNode 11 72 8 [4,2,0,1,7,0,5,0,0,3] [] [] t35598 = true := by
  dsimp only [t35598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67113_ok]
  decide +kernel
def t35597 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t35597_ok : checkTreeNode 11 72 8 [4,2,7,1,0,0,5,0,0,3] [] [] t35597 = true := by
  decide +kernel
def t35596 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t35596_ok : checkTreeNode 11 72 8 [4,2,0,1,0,0,5,0,0,3] [7] [] t35596 = true := by
  decide +kernel
def t35595 : CertTree := (.branch false t67108 [(2,t67109),(4,t67110),(6,t67111),(7,t67112)])
theorem t35595_ok : checkTreeNode 11 72 8 [4,2,0,1,0,5,0,0,7,3] [] [] t35595 = true := by
  dsimp only [t35595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67108_ok,t67109_ok,t67110_ok,t67111_ok,t67112_ok]
  decide +kernel
def t35594 : CertTree := (.branch false t67103 [(2,t67104),(4,t67105),(6,t67106),(8,t67107)])
theorem t35594_ok : checkTreeNode 11 72 8 [4,2,0,1,0,5,0,7,0,3] [] [] t35594 = true := by
  dsimp only [t35594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67103_ok,t67104_ok,t67105_ok,t67106_ok,t67107_ok]
  decide +kernel
def t35593 : CertTree := (.branch false t67098 [(2,t67099),(4,t67100),(7,t67101),(8,t67102)])
theorem t35593_ok : checkTreeNode 11 72 8 [4,2,0,1,0,5,7,0,0,3] [] [] t35593 = true := by
  dsimp only [t35593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67098_ok,t67099_ok,t67100_ok,t67101_ok,t67102_ok]
  decide +kernel
def t35592 : CertTree := (.advance 3 5 t67097)
theorem t35592_ok : checkTreeNode 11 72 8 [4,2,0,1,7,5,0,0,0,3] [] [] t35592 = true := by
  dsimp only [t35592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67097_ok]
  decide +kernel
def t35591 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t35591_ok : checkTreeNode 11 72 8 [4,2,7,1,0,5,0,0,0,3] [] [] t35591 = true := by
  decide +kernel
def t35590 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35590_ok : checkTreeNode 11 72 8 [4,2,0,1,0,5,0,0,0,3] [7] [] t35590 = true := by
  decide +kernel
def t35439 : CertTree := (.branch false t66829 [(1,t66830),(2,t66831),(4,t66832),(6,t66833)])
theorem t35439_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,0,5,4,3] [] [] t35439 = true := by
  dsimp only [t35439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66829_ok,t66830_ok,t66831_ok,t66832_ok,t66833_ok]
  decide +kernel
def t35438 : CertTree := (.advance 0 2 t66828)
theorem t35438_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,0,5,4,3] [] [] t35438 = true := by
  dsimp only [t35438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66828_ok]
  decide +kernel
def t16061 : CertTree := (.branch false t35596 [(2,t35597),(4,t35598),(5,t35599),(7,t35600),(8,t35601)])
theorem t16061_ok : checkTreeNode 11 72 7 [4,2,0,1,0,0,5,0,0,3] [] [] t16061 = true := by
  dsimp only [t16061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35596_ok,t35597_ok,t35598_ok,t35599_ok,t35600_ok,t35601_ok]
  decide +kernel
def t16060 : CertTree := (.branch false t35590 [(2,t35591),(4,t35592),(6,t35593),(7,t35594),(8,t35595)])
theorem t16060_ok : checkTreeNode 11 72 7 [4,2,0,1,0,5,0,0,0,3] [] [] t16060 = true := by
  dsimp only [t16060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35590_ok,t35591_ok,t35592_ok,t35593_ok,t35594_ok,t35595_ok]
  decide +kernel
def t15947 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t15947_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,6,5,4,3] [] [] t15947 = true := by
  decide +kernel
def t15946 : CertTree := (.advance 8 10 t35439)
theorem t15946_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,0,5,4,3] [] [] t15946 = true := by
  dsimp only [t15946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35439_ok]
  decide +kernel
def t15945 : CertTree := (.conflictDup 3 5 8 10)
theorem t15945_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,0,5,4,3] [] [] t15945 = true := by
  decide +kernel
def t15944 : CertTree := (.conflictDup 2 4 8 10)
theorem t15944_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,0,5,4,3] [] [] t15944 = true := by
  decide +kernel
def t15943 : CertTree := (.advance 8 10 t35438)
theorem t15943_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,0,5,4,3] [] [] t15943 = true := by
  dsimp only [t15943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35438_ok]
  decide +kernel
def t15942 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t15942_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,0,5,4,3] [6] [] t15942 = true := by
  decide +kernel
def t5556 : CertTree := (.advance 0 2 t16061)
theorem t5556_ok : checkTreeNode 11 72 6 [4,2,0,1,0,0,5,0,0,3] [] [] t5556 = true := by
  dsimp only [t5556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16061_ok]
  decide +kernel
def t5555 : CertTree := (.advance 0 2 t16060)
theorem t5555_ok : checkTreeNode 11 72 6 [4,2,0,1,0,5,0,0,0,3] [] [] t5555 = true := by
  dsimp only [t5555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16060_ok]
  decide +kernel
def t5554 : CertTree := (.conflictDup 0 2 3 5)
theorem t5554_ok : checkTreeNode 11 72 6 [4,2,0,1,5,0,0,0,0,3] [] [] t5554 = true := by
  decide +kernel
def t5553 : CertTree := (.conflictDup 0 2 2 4)
theorem t5553_ok : checkTreeNode 11 72 6 [4,2,5,1,0,0,0,0,0,3] [] [] t5553 = true := by
  decide +kernel
def t5552 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t5552_ok : checkTreeNode 11 72 6 [4,2,0,1,0,0,0,0,0,3] [5] [] t5552 = true := by
  decide +kernel
def t5483 : CertTree := (.branch false t15942 [(1,t15943),(2,t15944),(4,t15945),(5,t15946),(6,t15947)])
theorem t5483_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,5,4,3] [] [] t5483 = true := by
  dsimp only [t5483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15942_ok,t15943_ok,t15944_ok,t15945_ok,t15946_ok,t15947_ok]
  decide +kernel
end Pure11L72
