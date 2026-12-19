import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230599 : CertTree := (.conflictDup 4 7 7 9)
theorem t230599_ok : checkTreeNode 11 72 20 [2,5,10,1,13,8,4,19,6,3] [] [] t230599 = true := by
  decide +kernel
def t230598 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230598_ok : checkTreeNode 11 72 20 [2,5,10,1,13,8,4,0,6,3] [19] [] t230598 = true := by
  decide +kernel
def t230539 : CertTree := (.conflictDup 0 4 5 8)
theorem t230539_ok : checkTreeNode 11 72 19 [2,10,14,1,6,18,4,5,8,3] [] [] t230539 = true := by
  decide +kernel
def t230538 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t230538_ok : checkTreeNode 11 72 19 [2,10,14,1,6,0,4,5,8,3] [18] [] t230538 = true := by
  decide +kernel
def t230537 : CertTree := (.branch false t230598 [(7,t230599)])
theorem t230537_ok : checkTreeNode 11 72 19 [2,5,10,1,13,8,4,0,6,3] [] [] t230537 = true := by
  dsimp only [t230537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230598_ok,t230599_ok]
  decide +kernel
def t230258 : CertTree := (.branch false t230538 [(5,t230539)])
theorem t230258_ok : checkTreeNode 11 72 18 [2,10,14,1,6,0,4,5,8,3] [] [] t230258 = true := by
  dsimp only [t230258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230538_ok,t230539_ok]
  decide +kernel
def t230257 : CertTree := (.advance 0 4 t230537)
theorem t230257_ok : checkTreeNode 11 72 18 [2,5,10,1,13,8,4,0,6,3] [] [] t230257 = true := by
  dsimp only [t230257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230537_ok]
  decide +kernel
def t229653 : CertTree := (.advance 6 9 t230258)
theorem t229653_ok : checkTreeNode 11 72 17 [2,10,14,1,6,0,4,5,8,3] [] [] t229653 = true := by
  dsimp only [t229653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230258_ok]
  decide +kernel
def t229652 : CertTree := (.advance 0 3 t230257)
theorem t229652_ok : checkTreeNode 11 72 17 [2,5,10,1,13,8,4,0,6,3] [] [] t229652 = true := by
  dsimp only [t229652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230257_ok]
  decide +kernel
def t228121 : CertTree := (.advance 7 10 t229653)
theorem t228121_ok : checkTreeNode 11 72 16 [2,10,14,1,6,0,4,5,8,3] [] [] t228121 = true := by
  dsimp only [t228121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229653_ok]
  decide +kernel
def t228120 : CertTree := (.advance 1 4 t229652)
theorem t228120_ok : checkTreeNode 11 72 16 [2,5,10,1,13,8,4,0,6,3] [] [] t228120 = true := by
  dsimp only [t228120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229652_ok]
  decide +kernel
def t225099 : CertTree := (.conflictDup 4 6 6 10)
theorem t225099_ok : checkTreeNode 11 72 15 [2,10,0,1,6,14,4,5,8,3] [] [] t225099 = true := by
  decide +kernel
def t225098 : CertTree := (.advance 2 4 t228121)
theorem t225098_ok : checkTreeNode 11 72 15 [2,10,14,1,6,0,4,5,8,3] [] [] t225098 = true := by
  dsimp only [t225098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228121_ok]
  decide +kernel
def t225097 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225097_ok : checkTreeNode 11 72 15 [2,10,0,1,6,0,4,5,8,3] [14] [] t225097 = true := by
  decide +kernel
def t225096 : CertTree := (.advance 1 3 t228120)
theorem t225096_ok : checkTreeNode 11 72 15 [2,5,10,1,13,8,4,0,6,3] [] [] t225096 = true := by
  dsimp only [t225096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228120_ok]
  decide +kernel
def t218538 : CertTree := (.branch false t225097 [(2,t225098),(5,t225099)])
theorem t218538_ok : checkTreeNode 11 72 14 [2,10,0,1,6,0,4,5,8,3] [] [] t218538 = true := by
  dsimp only [t218538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225097_ok,t225098_ok,t225099_ok]
  decide +kernel
def t218537 : CertTree := (.conflictDup 1 4 6 8)
theorem t218537_ok : checkTreeNode 11 72 14 [2,10,6,1,0,5,4,13,8,3] [] [] t218537 = true := by
  decide +kernel
def t218536 : CertTree := (.conflictDup 0 3 4 6)
theorem t218536_ok : checkTreeNode 11 72 14 [2,10,6,1,13,5,4,0,8,3] [] [] t218536 = true := by
  decide +kernel
def t218535 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218535_ok : checkTreeNode 11 72 14 [2,10,6,1,0,5,4,0,8,3] [13] [] t218535 = true := by
  decide +kernel
def t218534 : CertTree := (.conflictDup 4 7 7 9)
theorem t218534_ok : checkTreeNode 11 72 14 [2,6,0,1,11,5,4,13,7,3] [] [] t218534 = true := by
  decide +kernel
def t218533 : CertTree := (.conflictDup 1 4 4 7)
theorem t218533_ok : checkTreeNode 11 72 14 [2,6,13,1,11,5,4,0,7,3] [] [] t218533 = true := by
  decide +kernel
def t218532 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218532_ok : checkTreeNode 11 72 14 [2,6,0,1,11,5,4,0,7,3] [13] [] t218532 = true := by
  decide +kernel
def t218531 : CertTree := (.conflictDup 0 4 7 9)
theorem t218531_ok : checkTreeNode 11 72 14 [2,6,11,1,0,5,4,13,7,3] [] [] t218531 = true := by
  decide +kernel
def t218530 : CertTree := (.conflictDup 1 4 4 6)
theorem t218530_ok : checkTreeNode 11 72 14 [2,6,11,1,13,5,4,0,7,3] [] [] t218530 = true := by
  decide +kernel
def t218529 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t218529_ok : checkTreeNode 11 72 14 [2,6,11,1,0,5,4,0,7,3] [13] [] t218529 = true := by
  decide +kernel
def t218528 : CertTree := (.conflictDup 4 6 7 10)
theorem t218528_ok : checkTreeNode 11 72 14 [2,9,0,1,5,13,4,8,7,3] [] [] t218528 = true := by
  decide +kernel
def t218527 : CertTree := (.conflictDup 1 3 6 10)
theorem t218527_ok : checkTreeNode 11 72 14 [2,9,13,1,5,0,4,8,7,3] [] [] t218527 = true := by
  decide +kernel
def t218526 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218526_ok : checkTreeNode 11 72 14 [2,9,0,1,5,0,4,8,7,3] [13] [] t218526 = true := by
  decide +kernel
def t218525 : CertTree := (.conflictDup 3 6 7 10)
theorem t218525_ok : checkTreeNode 11 72 14 [2,8,0,1,5,13,4,7,9,3] [] [] t218525 = true := by
  decide +kernel
def t218524 : CertTree := (.conflictDup 2 5 7 10)
theorem t218524_ok : checkTreeNode 11 72 14 [2,8,13,1,5,0,4,7,9,3] [] [] t218524 = true := by
  decide +kernel
def t218523 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218523_ok : checkTreeNode 11 72 14 [2,8,0,1,5,0,4,7,9,3] [13] [] t218523 = true := by
  decide +kernel
def t218522 : CertTree := (.conflictDup 5 7 7 10)
theorem t218522_ok : checkTreeNode 11 72 14 [2,5,0,1,10,13,4,8,6,3] [] [] t218522 = true := by
  decide +kernel
def t218521 : CertTree := (.conflictDup 2 4 7 9)
theorem t218521_ok : checkTreeNode 11 72 14 [2,5,13,1,10,0,4,8,6,3] [] [] t218521 = true := by
  decide +kernel
def t218520 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t218520_ok : checkTreeNode 11 72 14 [2,5,0,1,10,0,4,8,6,3] [13] [] t218520 = true := by
  decide +kernel
def t218519 : CertTree := (.conflictDup 4 7 7 10)
theorem t218519_ok : checkTreeNode 11 72 14 [2,5,0,1,10,8,4,13,6,3] [] [] t218519 = true := by
  decide +kernel
def t218518 : CertTree := (.conflictDup 1 3 4 6)
theorem t218518_ok : checkTreeNode 11 72 14 [2,5,13,1,10,8,4,0,6,3] [] [] t218518 = true := by
  decide +kernel
def t218517 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t218517_ok : checkTreeNode 11 72 14 [2,5,0,1,10,8,4,0,6,3] [13] [] t218517 = true := by
  decide +kernel
def t218516 : CertTree := (.conflictDup 0 3 6 8)
theorem t218516_ok : checkTreeNode 11 72 14 [2,5,10,1,0,8,4,13,6,3] [] [] t218516 = true := by
  decide +kernel
def t218515 : CertTree := (.advance 3 5 t225096)
theorem t218515_ok : checkTreeNode 11 72 14 [2,5,10,1,13,8,4,0,6,3] [] [] t218515 = true := by
  dsimp only [t218515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225096_ok]
  decide +kernel
def t218514 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218514_ok : checkTreeNode 11 72 14 [2,5,10,1,0,8,4,0,6,3] [13] [] t218514 = true := by
  decide +kernel
def t204397 : CertTree := (.advance 7 9 t218538)
theorem t204397_ok : checkTreeNode 11 72 13 [2,10,0,1,6,0,4,5,8,3] [] [] t204397 = true := by
  dsimp only [t204397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218538_ok]
  decide +kernel
def t204396 : CertTree := (.branch false t218535 [(4,t218536),(7,t218537)])
theorem t204396_ok : checkTreeNode 11 72 13 [2,10,6,1,0,5,4,0,8,3] [] [] t204396 = true := by
  dsimp only [t204396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218535_ok,t218536_ok,t218537_ok]
  decide +kernel
def t204395 : CertTree := (.conflictDup 4 7 7 10)
theorem t204395_ok : checkTreeNode 11 72 13 [2,6,0,1,12,5,4,11,7,3] [] [] t204395 = true := by
  decide +kernel
def t204394 : CertTree := (.conflictDup 0 4 7 10)
theorem t204394_ok : checkTreeNode 11 72 13 [2,6,12,1,0,5,4,11,7,3] [] [] t204394 = true := by
  decide +kernel
def t204393 : CertTree := (.dual 10004 [(78,p 0x26494834618828c2),(310,p 0x1e31482c418820c2),(930,p 0x1a31482c418820c2),(232,p 0x34629020c6),(698,p 0x162948)] [])
theorem t204393_ok : checkTreeNode 11 72 13 [2,6,0,1,0,5,4,11,7,3] [12] [] t204393 = true := by
  decide +kernel
def t204392 : CertTree := (.branch false t218532 [(2,t218533),(7,t218534)])
theorem t204392_ok : checkTreeNode 11 72 13 [2,6,0,1,11,5,4,0,7,3] [] [] t204392 = true := by
  dsimp only [t204392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218532_ok,t218533_ok,t218534_ok]
  decide +kernel
def t204391 : CertTree := (.branch false t218529 [(4,t218530),(7,t218531)])
theorem t204391_ok : checkTreeNode 11 72 13 [2,6,11,1,0,5,4,0,7,3] [] [] t204391 = true := by
  dsimp only [t204391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218529_ok,t218530_ok,t218531_ok]
  decide +kernel
def t204390 : CertTree := (.branch false t218526 [(2,t218527),(5,t218528)])
theorem t204390_ok : checkTreeNode 11 72 13 [2,9,0,1,5,0,4,8,7,3] [] [] t204390 = true := by
  dsimp only [t204390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218526_ok,t218527_ok,t218528_ok]
  decide +kernel
def t204389 : CertTree := (.branch false t218523 [(2,t218524),(5,t218525)])
theorem t204389_ok : checkTreeNode 11 72 13 [2,8,0,1,5,0,4,7,9,3] [] [] t204389 = true := by
  dsimp only [t204389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218523_ok,t218524_ok,t218525_ok]
  decide +kernel
def t204388 : CertTree := (.conflictDup 4 7 7 10)
theorem t204388_ok : checkTreeNode 11 72 13 [2,7,0,1,5,12,4,10,8,3] [] [] t204388 = true := by
  decide +kernel
def t204387 : CertTree := (.conflictDup 0 3 7 10)
theorem t204387_ok : checkTreeNode 11 72 13 [2,7,12,1,5,0,4,10,8,3] [] [] t204387 = true := by
  decide +kernel
def t204386 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204386_ok : checkTreeNode 11 72 13 [2,7,0,1,5,0,4,10,8,3] [12] [] t204386 = true := by
  decide +kernel
def t204385 : CertTree := (.conflictDup 3 7 7 9)
theorem t204385_ok : checkTreeNode 11 72 13 [2,7,0,1,5,10,4,12,8,3] [] [] t204385 = true := by
  decide +kernel
def t204384 : CertTree := (.conflictDup 1 3 4 7)
theorem t204384_ok : checkTreeNode 11 72 13 [2,7,12,1,5,10,4,0,8,3] [] [] t204384 = true := by
  decide +kernel
def t204383 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204383_ok : checkTreeNode 11 72 13 [2,7,0,1,5,10,4,0,8,3] [12] [] t204383 = true := by
  decide +kernel
def t204382 : CertTree := (.branch false t218520 [(2,t218521),(5,t218522)])
theorem t204382_ok : checkTreeNode 11 72 13 [2,5,0,1,10,0,4,8,6,3] [] [] t204382 = true := by
  dsimp only [t204382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218520_ok,t218521_ok,t218522_ok]
  decide +kernel
def t204381 : CertTree := (.branch false t218517 [(2,t218518),(7,t218519)])
theorem t204381_ok : checkTreeNode 11 72 13 [2,5,0,1,10,8,4,0,6,3] [] [] t204381 = true := by
  dsimp only [t204381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218517_ok,t218518_ok,t218519_ok]
  decide +kernel
def t204380 : CertTree := (.branch false t218514 [(4,t218515),(7,t218516)])
theorem t204380_ok : checkTreeNode 11 72 13 [2,5,10,1,0,8,4,0,6,3] [] [] t204380 = true := by
  dsimp only [t204380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218514_ok,t218515_ok,t218516_ok]
  decide +kernel
def t204379 : CertTree := (.conflictDup 4 6 6 10)
theorem t204379_ok : checkTreeNode 11 72 13 [2,5,0,1,12,9,4,6,8,3] [] [] t204379 = true := by
  decide +kernel
def t204378 : CertTree := (.conflictDup 1 3 7 10)
theorem t204378_ok : checkTreeNode 11 72 13 [2,5,12,1,0,9,4,6,8,3] [] [] t204378 = true := by
  decide +kernel
def t204377 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204377_ok : checkTreeNode 11 72 13 [2,5,0,1,0,9,4,6,8,3] [12] [] t204377 = true := by
  decide +kernel
def t204376 : CertTree := (.conflictDup 4 6 7 10)
theorem t204376_ok : checkTreeNode 11 72 13 [2,5,0,1,8,12,4,6,11,3] [] [] t204376 = true := by
  decide +kernel
def t204375 : CertTree := (.conflictDup 0 4 7 10)
theorem t204375_ok : checkTreeNode 11 72 13 [2,5,12,1,8,0,4,6,11,3] [] [] t204375 = true := by
  decide +kernel
def t204374 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204374_ok : checkTreeNode 11 72 13 [2,5,0,1,8,0,4,6,11,3] [12] [] t204374 = true := by
  decide +kernel
def t204373 : CertTree := (.conflictDup 5 7 8 10)
theorem t204373_ok : checkTreeNode 11 72 13 [2,5,0,1,8,11,4,6,12,3] [] [] t204373 = true := by
  decide +kernel
def t204372 : CertTree := (.conflictDup 2 5 5 8)
theorem t204372_ok : checkTreeNode 11 72 13 [2,5,12,1,8,11,4,6,0,3] [] [] t204372 = true := by
  decide +kernel
def t204371 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t204371_ok : checkTreeNode 11 72 13 [2,5,0,1,8,11,4,6,0,3] [12] [] t204371 = true := by
  decide +kernel
def t204370 : CertTree := (.conflictDup 3 5 6 8)
theorem t204370_ok : checkTreeNode 11 72 13 [2,5,0,1,12,6,4,9,8,3] [] [] t204370 = true := by
  decide +kernel
def t204369 : CertTree := (.conflictDup 0 4 7 10)
theorem t204369_ok : checkTreeNode 11 72 13 [2,5,12,1,0,6,4,9,8,3] [] [] t204369 = true := by
  decide +kernel
def t204368 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204368_ok : checkTreeNode 11 72 13 [2,5,0,1,0,6,4,9,8,3] [12] [] t204368 = true := by
  decide +kernel
def t178950 : CertTree := (.advance 0 2 t204397)
theorem t178950_ok : checkTreeNode 11 72 12 [2,10,0,1,6,0,4,5,8,3] [] [] t178950 = true := by
  dsimp only [t178950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204397_ok]
  decide +kernel
def t178949 : CertTree := (.advance 0 2 t204396)
theorem t178949_ok : checkTreeNode 11 72 12 [2,10,6,1,0,5,4,0,8,3] [] [] t178949 = true := by
  dsimp only [t178949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204396_ok]
  decide +kernel
def t178948 : CertTree := (.branch false t204393 [(2,t204394),(4,t204395)])
theorem t178948_ok : checkTreeNode 11 72 12 [2,6,0,1,0,5,4,11,7,3] [] [] t178948 = true := by
  dsimp only [t178948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204393_ok,t204394_ok,t204395_ok]
  decide +kernel
def t178947 : CertTree := (.advance 3 5 t204392)
theorem t178947_ok : checkTreeNode 11 72 12 [2,6,0,1,11,5,4,0,7,3] [] [] t178947 = true := by
  dsimp only [t178947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204392_ok]
  decide +kernel
def t178946 : CertTree := (.advance 2 4 t204391)
theorem t178946_ok : checkTreeNode 11 72 12 [2,6,11,1,0,5,4,0,7,3] [] [] t178946 = true := by
  dsimp only [t178946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204391_ok]
  decide +kernel
def t178945 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178945_ok : checkTreeNode 11 72 12 [2,6,0,1,0,5,4,0,7,3] [11] [] t178945 = true := by
  decide +kernel
def t178944 : CertTree := (.advance 6 8 t204390)
theorem t178944_ok : checkTreeNode 11 72 12 [2,9,0,1,5,0,4,8,7,3] [] [] t178944 = true := by
  dsimp only [t178944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204390_ok]
  decide +kernel
def t178943 : CertTree := (.advance 8 10 t204389)
theorem t178943_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,4,7,9,3] [] [] t178943 = true := by
  dsimp only [t178943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204389_ok]
  decide +kernel
def t178942 : CertTree := (.branch false t204386 [(2,t204387),(5,t204388)])
theorem t178942_ok : checkTreeNode 11 72 12 [2,7,0,1,5,0,4,10,8,3] [] [] t178942 = true := by
  dsimp only [t178942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204386_ok,t204387_ok,t204388_ok]
  decide +kernel
def t178941 : CertTree := (.branch false t204383 [(2,t204384),(7,t204385)])
theorem t178941_ok : checkTreeNode 11 72 12 [2,7,0,1,5,10,4,0,8,3] [] [] t178941 = true := by
  dsimp only [t178941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204383_ok,t204384_ok,t204385_ok]
  decide +kernel
def t178940 : CertTree := (.conflictDup 3 7 7 10)
theorem t178940_ok : checkTreeNode 11 72 12 [2,7,0,1,5,11,4,8,10,3] [] [] t178940 = true := by
  decide +kernel
def t178939 : CertTree := (.conflictDup 0 4 7 10)
theorem t178939_ok : checkTreeNode 11 72 12 [2,7,11,1,5,0,4,8,10,3] [] [] t178939 = true := by
  decide +kernel
def t178938 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178938_ok : checkTreeNode 11 72 12 [2,7,0,1,5,0,4,8,10,3] [11] [] t178938 = true := by
  decide +kernel
def t178937 : CertTree := (.advance 6 8 t204382)
theorem t178937_ok : checkTreeNode 11 72 12 [2,5,0,1,10,0,4,8,6,3] [] [] t178937 = true := by
  dsimp only [t178937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204382_ok]
  decide +kernel
def t178936 : CertTree := (.conflictDup 4 6 7 10)
theorem t178936_ok : checkTreeNode 11 72 12 [2,5,0,1,11,8,4,10,6,3] [] [] t178936 = true := by
  decide +kernel
def t178935 : CertTree := (.conflictDup 0 4 7 10)
theorem t178935_ok : checkTreeNode 11 72 12 [2,5,11,1,0,8,4,10,6,3] [] [] t178935 = true := by
  decide +kernel
def t178934 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178934_ok : checkTreeNode 11 72 12 [2,5,0,1,0,8,4,10,6,3] [11] [] t178934 = true := by
  decide +kernel
def t178933 : CertTree := (.advance 5 7 t204381)
theorem t178933_ok : checkTreeNode 11 72 12 [2,5,0,1,10,8,4,0,6,3] [] [] t178933 = true := by
  dsimp only [t178933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204381_ok]
  decide +kernel
def t178932 : CertTree := (.advance 5 7 t204380)
theorem t178932_ok : checkTreeNode 11 72 12 [2,5,10,1,0,8,4,0,6,3] [] [] t178932 = true := by
  dsimp only [t178932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204380_ok]
  decide +kernel
def t178931 : CertTree := (.branch false t204377 [(2,t204378),(4,t204379)])
theorem t178931_ok : checkTreeNode 11 72 12 [2,5,0,1,0,9,4,6,8,3] [] [] t178931 = true := by
  dsimp only [t178931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204377_ok,t204378_ok,t204379_ok]
  decide +kernel
def t178930 : CertTree := (.branch false t204374 [(2,t204375),(5,t204376)])
theorem t178930_ok : checkTreeNode 11 72 12 [2,5,0,1,8,0,4,6,11,3] [] [] t178930 = true := by
  dsimp only [t178930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204374_ok,t204375_ok,t204376_ok]
  decide +kernel
def t178929 : CertTree := (.branch false t204371 [(2,t204372),(8,t204373)])
theorem t178929_ok : checkTreeNode 11 72 12 [2,5,0,1,8,11,4,6,0,3] [] [] t178929 = true := by
  dsimp only [t178929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204371_ok,t204372_ok,t204373_ok]
  decide +kernel
def t178928 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t178928_ok : checkTreeNode 11 72 12 [2,5,11,1,8,0,4,6,0,3] [] [] t178928 = true := by
  decide +kernel
def t178927 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t178927_ok : checkTreeNode 11 72 12 [2,5,0,1,8,0,4,6,0,3] [11] [] t178927 = true := by
  decide +kernel
def t178926 : CertTree := (.branch false t204368 [(2,t204369),(4,t204370)])
theorem t178926_ok : checkTreeNode 11 72 12 [2,5,0,1,0,6,4,9,8,3] [] [] t178926 = true := by
  dsimp only [t178926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204368_ok,t204369_ok,t204370_ok]
  decide +kernel
def t178925 : CertTree := (.conflictDup 4 6 8 10)
theorem t178925_ok : checkTreeNode 11 72 12 [2,5,0,1,8,6,4,0,11,3] [] [] t178925 = true := by
  decide +kernel
def t178924 : CertTree := (.conflictDup 3 6 6 8)
theorem t178924_ok : checkTreeNode 11 72 12 [2,5,0,1,8,6,4,11,0,3] [] [] t178924 = true := by
  decide +kernel
def t178923 : CertTree := (.conflictDup 0 3 4 7)
theorem t178923_ok : checkTreeNode 11 72 12 [2,5,11,1,8,6,4,0,0,3] [] [] t178923 = true := by
  decide +kernel
def t178922 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t178922_ok : checkTreeNode 11 72 12 [2,5,0,1,8,6,4,0,0,3] [11] [] t178922 = true := by
  decide +kernel
def t145117 : CertTree := (.conflictDup 4 6 7 10)
theorem t145117_ok : checkTreeNode 11 72 11 [2,0,0,1,6,10,4,5,8,3] [] [] t145117 = true := by
  decide +kernel
def t145116 : CertTree := (.conflictDup 2 4 8 10)
theorem t145116_ok : checkTreeNode 11 72 11 [2,0,10,1,6,0,4,5,8,3] [] [] t145116 = true := by
  decide +kernel
def t145115 : CertTree := (.advance 8 10 t178950)
theorem t145115_ok : checkTreeNode 11 72 11 [2,10,0,1,6,0,4,5,8,3] [] [] t145115 = true := by
  dsimp only [t145115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178950_ok]
  decide +kernel
def t145114 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t145114_ok : checkTreeNode 11 72 11 [2,0,0,1,6,0,4,5,8,3] [10] [] t145114 = true := by
  decide +kernel
def t145113 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t145113_ok : checkTreeNode 11 72 11 [2,6,0,1,0,7,4,5,10,3] [] [] t145113 = true := by
  decide +kernel
def t145112 : CertTree := (.conflictDup 3 5 5 7)
theorem t145112_ok : checkTreeNode 11 72 11 [2,6,0,1,10,7,4,5,0,3] [] [] t145112 = true := by
  decide +kernel
def t145111 : CertTree := (.conflictDup 1 3 5 8)
theorem t145111_ok : checkTreeNode 11 72 11 [2,6,10,1,0,7,4,5,0,3] [] [] t145111 = true := by
  decide +kernel
def t145110 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t145110_ok : checkTreeNode 11 72 11 [2,6,0,1,0,7,4,5,0,3] [10] [] t145110 = true := by
  decide +kernel
def t145109 : CertTree := (.dual 9999 [(667,p 0x1e394814a3162082),(666,p 0x1e394814a3122082),(1334,p 0x1084)] [])
theorem t145109_ok : checkTreeNode 11 72 11 [2,0,6,1,0,5,4,10,8,3] [] [] t145109 = true := by
  decide +kernel
def t145108 : CertTree := (.conflictDup 3 5 8 10)
theorem t145108_ok : checkTreeNode 11 72 11 [2,0,6,1,10,5,4,0,8,3] [] [] t145108 = true := by
  decide +kernel
def t145107 : CertTree := (.advance 8 10 t178949)
theorem t145107_ok : checkTreeNode 11 72 11 [2,10,6,1,0,5,4,0,8,3] [] [] t145107 = true := by
  dsimp only [t145107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178949_ok]
  decide +kernel
def t145106 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145106_ok : checkTreeNode 11 72 11 [2,0,6,1,0,5,4,0,8,3] [10] [] t145106 = true := by
  decide +kernel
def t145105 : CertTree := (.branch false t178945 [(2,t178946),(4,t178947),(7,t178948)])
theorem t145105_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,4,0,7,3] [] [] t145105 = true := by
  dsimp only [t145105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178945_ok,t178946_ok,t178947_ok,t178948_ok]
  decide +kernel
def t145104 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t145104_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,4,7,10,3] [] [] t145104 = true := by
  decide +kernel
def t145103 : CertTree := (.conflictDup 3 5 6 8)
theorem t145103_ok : checkTreeNode 11 72 11 [2,6,0,1,10,5,4,7,0,3] [] [] t145103 = true := by
  decide +kernel
def t145102 : CertTree := (.conflictDup 2 4 6 8)
theorem t145102_ok : checkTreeNode 11 72 11 [2,6,10,1,0,5,4,7,0,3] [] [] t145102 = true := by
  decide +kernel
def t145101 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t145101_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,4,7,0,3] [10] [] t145101 = true := by
  decide +kernel
def t145100 : CertTree := (.advance 0 2 t178944)
theorem t145100_ok : checkTreeNode 11 72 11 [2,9,0,1,5,0,4,8,7,3] [] [] t145100 = true := by
  dsimp only [t145100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178944_ok]
  decide +kernel
def t145099 : CertTree := (.advance 6 8 t178943)
theorem t145099_ok : checkTreeNode 11 72 11 [2,8,0,1,5,0,4,7,9,3] [] [] t145099 = true := by
  dsimp only [t145099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178943_ok]
  decide +kernel
def t145098 : CertTree := (.advance 8 10 t178942)
theorem t145098_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,4,10,8,3] [] [] t145098 = true := by
  dsimp only [t145098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178942_ok]
  decide +kernel
def t145097 : CertTree := (.advance 8 10 t178941)
theorem t145097_ok : checkTreeNode 11 72 11 [2,7,0,1,5,10,4,0,8,3] [] [] t145097 = true := by
  dsimp only [t145097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178941_ok]
  decide +kernel
def t145096 : CertTree := (.conflictDup 2 4 8 10)
theorem t145096_ok : checkTreeNode 11 72 11 [2,7,10,1,5,0,4,0,8,3] [] [] t145096 = true := by
  decide +kernel
def t145095 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t145095_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,4,0,8,3] [10] [] t145095 = true := by
  decide +kernel
def t145094 : CertTree := (.branch false t178938 [(2,t178939),(5,t178940)])
theorem t145094_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,4,8,10,3] [] [] t145094 = true := by
  dsimp only [t145094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178938_ok,t178939_ok,t178940_ok]
  decide +kernel
def t145093 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2)] [])
theorem t145093_ok : checkTreeNode 11 72 11 [2,7,0,1,5,10,4,8,0,3] [] [] t145093 = true := by
  decide +kernel
def t145092 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t145092_ok : checkTreeNode 11 72 11 [2,7,10,1,5,0,4,8,0,3] [] [] t145092 = true := by
  decide +kernel
def t145091 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145091_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,4,8,0,3] [10] [] t145091 = true := by
  decide +kernel
def t145090 : CertTree := (.conflictDup 5 7 7 9)
theorem t145090_ok : checkTreeNode 11 72 11 [2,5,0,1,0,10,4,8,6,3] [] [] t145090 = true := by
  decide +kernel
def t145089 : CertTree := (.advance 3 5 t178937)
theorem t145089_ok : checkTreeNode 11 72 11 [2,5,0,1,10,0,4,8,6,3] [] [] t145089 = true := by
  dsimp only [t145089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178937_ok]
  decide +kernel
def t145088 : CertTree := (.conflictDup 0 3 7 10)
theorem t145088_ok : checkTreeNode 11 72 11 [2,5,10,1,0,0,4,8,6,3] [] [] t145088 = true := by
  decide +kernel
def t145087 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t145087_ok : checkTreeNode 11 72 11 [2,5,0,1,0,0,4,8,6,3] [10] [] t145087 = true := by
  decide +kernel
def t145086 : CertTree := (.branch false t178934 [(2,t178935),(4,t178936)])
theorem t145086_ok : checkTreeNode 11 72 11 [2,5,0,1,0,8,4,10,6,3] [] [] t145086 = true := by
  dsimp only [t145086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178934_ok,t178935_ok,t178936_ok]
  decide +kernel
def t145085 : CertTree := (.advance 3 5 t178933)
theorem t145085_ok : checkTreeNode 11 72 11 [2,5,0,1,10,8,4,0,6,3] [] [] t145085 = true := by
  dsimp only [t145085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178933_ok]
  decide +kernel
def t145084 : CertTree := (.advance 2 4 t178932)
theorem t145084_ok : checkTreeNode 11 72 11 [2,5,10,1,0,8,4,0,6,3] [] [] t145084 = true := by
  dsimp only [t145084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178932_ok]
  decide +kernel
def t145083 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t145083_ok : checkTreeNode 11 72 11 [2,5,0,1,0,8,4,0,6,3] [10] [] t145083 = true := by
  decide +kernel
def t145082 : CertTree := (.advance 8 10 t178931)
theorem t145082_ok : checkTreeNode 11 72 11 [2,5,0,1,0,9,4,6,8,3] [] [] t145082 = true := by
  dsimp only [t145082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178931_ok]
  decide +kernel
def t145081 : CertTree := (.branch false t178927 [(2,t178928),(5,t178929),(8,t178930)])
theorem t145081_ok : checkTreeNode 11 72 11 [2,5,0,1,8,0,4,6,0,3] [] [] t145081 = true := by
  dsimp only [t145081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178927_ok,t178928_ok,t178929_ok,t178930_ok]
  decide +kernel
def t145080 : CertTree := (.advance 8 10 t178926)
theorem t145080_ok : checkTreeNode 11 72 11 [2,5,0,1,0,6,4,9,8,3] [] [] t145080 = true := by
  dsimp only [t145080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178926_ok]
  decide +kernel
def t145079 : CertTree := (.branch false t178922 [(2,t178923),(7,t178924),(8,t178925)])
theorem t145079_ok : checkTreeNode 11 72 11 [2,5,0,1,8,6,4,0,0,3] [] [] t145079 = true := by
  dsimp only [t145079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178922_ok,t178923_ok,t178924_ok,t178925_ok]
  decide +kernel
def t105865 : CertTree := (.branch false t145114 [(1,t145115),(2,t145116),(5,t145117)])
theorem t105865_ok : checkTreeNode 11 72 10 [2,0,0,1,6,0,4,5,8,3] [] [] t105865 = true := by
  dsimp only [t105865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145114_ok,t145115_ok,t145116_ok,t145117_ok]
  decide +kernel
def t105864 : CertTree := (.branch false t145110 [(2,t145111),(4,t145112),(8,t145113)])
theorem t105864_ok : checkTreeNode 11 72 10 [2,6,0,1,0,7,4,5,0,3] [] [] t105864 = true := by
  dsimp only [t105864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145110_ok,t145111_ok,t145112_ok,t145113_ok]
  decide +kernel
def t105863 : CertTree := (.branch false t145106 [(1,t145107),(4,t145108),(7,t145109)])
theorem t105863_ok : checkTreeNode 11 72 10 [2,0,6,1,0,5,4,0,8,3] [] [] t105863 = true := by
  dsimp only [t105863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145106_ok,t145107_ok,t145108_ok,t145109_ok]
  decide +kernel
def t105862 : CertTree := (.advance 8 10 t145105)
theorem t105862_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,4,0,7,3] [] [] t105862 = true := by
  dsimp only [t105862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145105_ok]
  decide +kernel
def t105861 : CertTree := (.branch false t145101 [(2,t145102),(4,t145103),(8,t145104)])
theorem t105861_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,4,7,0,3] [] [] t105861 = true := by
  dsimp only [t105861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145101_ok,t145102_ok,t145103_ok,t145104_ok]
  decide +kernel
def t105860 : CertTree := (.conflictDup 4 7 7 10)
theorem t105860_ok : checkTreeNode 11 72 10 [2,0,0,1,5,9,4,8,7,3] [] [] t105860 = true := by
  decide +kernel
def t105859 : CertTree := (.conflictDup 2 4 8 10)
theorem t105859_ok : checkTreeNode 11 72 10 [2,0,9,1,5,0,4,8,7,3] [] [] t105859 = true := by
  decide +kernel
def t105858 : CertTree := (.advance 8 10 t145100)
theorem t105858_ok : checkTreeNode 11 72 10 [2,9,0,1,5,0,4,8,7,3] [] [] t105858 = true := by
  dsimp only [t105858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145100_ok]
  decide +kernel
def t105857 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t105857_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,4,8,7,3] [9] [] t105857 = true := by
  decide +kernel
def t105856 : CertTree := (.advance 0 2 t145099)
theorem t105856_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,4,7,9,3] [] [] t105856 = true := by
  dsimp only [t105856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145099_ok]
  decide +kernel
def t105855 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t105855_ok : checkTreeNode 11 72 10 [2,8,0,1,5,9,4,7,0,3] [] [] t105855 = true := by
  decide +kernel
def t105854 : CertTree := (.conflictDup 0 2 2 4)
theorem t105854_ok : checkTreeNode 11 72 10 [2,8,9,1,5,0,4,7,0,3] [] [] t105854 = true := by
  decide +kernel
def t105853 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t105853_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,4,7,0,3] [9] [] t105853 = true := by
  decide +kernel
def t105852 : CertTree := (.branch false t145095 [(2,t145096),(5,t145097),(7,t145098)])
theorem t105852_ok : checkTreeNode 11 72 10 [2,7,0,1,5,0,4,0,8,3] [] [] t105852 = true := by
  dsimp only [t105852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145095_ok,t145096_ok,t145097_ok,t145098_ok]
  decide +kernel
def t105851 : CertTree := (.branch false t145091 [(2,t145092),(5,t145093),(8,t145094)])
theorem t105851_ok : checkTreeNode 11 72 10 [2,7,0,1,5,0,4,8,0,3] [] [] t105851 = true := by
  dsimp only [t105851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145091_ok,t145092_ok,t145093_ok,t145094_ok]
  decide +kernel
def t105850 : CertTree := (.dual 10002 [(1389,p 0x1e314818a3122082),(278,p 0x14a5122082)] [])
theorem t105850_ok : checkTreeNode 11 72 10 [2,0,5,1,0,8,4,9,7,3] [] [] t105850 = true := by
  decide +kernel
def t105849 : CertTree := (.conflictDup 3 5 8 10)
theorem t105849_ok : checkTreeNode 11 72 10 [2,0,5,1,9,8,4,0,7,3] [] [] t105849 = true := by
  decide +kernel
def t105848 : CertTree := (.dual 2 [(1,p 0x112107162948)] [])
theorem t105848_ok : checkTreeNode 11 72 10 [2,9,5,1,0,8,4,0,7,3] [] [] t105848 = true := by
  decide +kernel
def t105847 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105847_ok : checkTreeNode 11 72 10 [2,0,5,1,0,8,4,0,7,3] [9] [] t105847 = true := by
  decide +kernel
def t105846 : CertTree := (.branch false t145087 [(2,t145088),(4,t145089),(5,t145090)])
theorem t105846_ok : checkTreeNode 11 72 10 [2,5,0,1,0,0,4,8,6,3] [] [] t105846 = true := by
  dsimp only [t105846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145087_ok,t145088_ok,t145089_ok,t145090_ok]
  decide +kernel
def t105845 : CertTree := (.branch false t145083 [(2,t145084),(4,t145085),(7,t145086)])
theorem t105845_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,4,0,6,3] [] [] t105845 = true := by
  dsimp only [t105845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145083_ok,t145084_ok,t145085_ok,t145086_ok]
  decide +kernel
def t105844 : CertTree := (.advance 6 8 t145082)
theorem t105844_ok : checkTreeNode 11 72 10 [2,5,0,1,0,9,4,6,8,3] [] [] t105844 = true := by
  dsimp only [t105844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145082_ok]
  decide +kernel
def t105843 : CertTree := (.conflictDup 3 5 6 8)
theorem t105843_ok : checkTreeNode 11 72 10 [2,5,0,1,9,0,4,6,8,3] [] [] t105843 = true := by
  decide +kernel
def t105842 : CertTree := (.conflictDup 0 4 7 10)
theorem t105842_ok : checkTreeNode 11 72 10 [2,5,9,1,0,0,4,6,8,3] [] [] t105842 = true := by
  decide +kernel
def t105841 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105841_ok : checkTreeNode 11 72 10 [2,5,0,1,0,0,4,6,8,3] [9] [] t105841 = true := by
  decide +kernel
def t105840 : CertTree := (.conflictDup 5 7 8 10)
theorem t105840_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,4,6,9,3] [] [] t105840 = true := by
  decide +kernel
def t105839 : CertTree := (.conflictDup 3 5 6 8)
theorem t105839_ok : checkTreeNode 11 72 10 [2,5,0,1,9,8,4,6,0,3] [] [] t105839 = true := by
  decide +kernel
def t105838 : CertTree := (.conflictDup 2 4 6 8)
theorem t105838_ok : checkTreeNode 11 72 10 [2,5,9,1,0,8,4,6,0,3] [] [] t105838 = true := by
  decide +kernel
def t105837 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105837_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,4,6,0,3] [9] [] t105837 = true := by
  decide +kernel
def t105836 : CertTree := (.advance 6 8 t145081)
theorem t105836_ok : checkTreeNode 11 72 10 [2,5,0,1,8,0,4,6,0,3] [] [] t105836 = true := by
  dsimp only [t105836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145081_ok]
  decide +kernel
def t105835 : CertTree := (.advance 5 7 t145080)
theorem t105835_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,4,9,8,3] [] [] t105835 = true := by
  dsimp only [t105835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145080_ok]
  decide +kernel
def t105834 : CertTree := (.conflictDup 3 5 5 7)
theorem t105834_ok : checkTreeNode 11 72 10 [2,5,0,1,9,6,4,0,8,3] [] [] t105834 = true := by
  decide +kernel
def t105833 : CertTree := (.conflictDup 2 4 5 7)
theorem t105833_ok : checkTreeNode 11 72 10 [2,5,9,1,0,6,4,0,8,3] [] [] t105833 = true := by
  decide +kernel
def t105832 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t105832_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,4,0,8,3] [9] [] t105832 = true := by
  decide +kernel
def t105831 : CertTree := (.conflictDup 6 8 8 10)
theorem t105831_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,4,8,9,3] [] [] t105831 = true := by
  decide +kernel
def t105830 : CertTree := (.conflictDup 3 5 5 7)
theorem t105830_ok : checkTreeNode 11 72 10 [2,5,0,1,9,6,4,8,0,3] [] [] t105830 = true := by
  decide +kernel
def t105829 : CertTree := (.conflictDup 2 4 5 7)
theorem t105829_ok : checkTreeNode 11 72 10 [2,5,9,1,0,6,4,8,0,3] [] [] t105829 = true := by
  decide +kernel
def t105828 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105828_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,4,8,0,3] [9] [] t105828 = true := by
  decide +kernel
def t105827 : CertTree := (.advance 5 7 t145079)
theorem t105827_ok : checkTreeNode 11 72 10 [2,5,0,1,8,6,4,0,0,3] [] [] t105827 = true := by
  dsimp only [t105827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145079_ok]
  decide +kernel
def t66742 : CertTree := (.advance 6 8 t105865)
theorem t66742_ok : checkTreeNode 11 72 9 [2,0,0,1,6,0,4,5,8,3] [] [] t66742 = true := by
  dsimp only [t66742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105865_ok]
  decide +kernel
def t66741 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t66741_ok : checkTreeNode 11 72 9 [2,0,0,1,6,8,4,5,0,3] [] [] t66741 = true := by
  decide +kernel
def t66740 : CertTree := (.conflictDup 2 4 6 8)
theorem t66740_ok : checkTreeNode 11 72 9 [2,0,8,1,6,0,4,5,0,3] [] [] t66740 = true := by
  decide +kernel
def t66739 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t66739_ok : checkTreeNode 11 72 9 [2,8,0,1,6,0,4,5,0,3] [] [] t66739 = true := by
  decide +kernel
def t66738 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t66738_ok : checkTreeNode 11 72 9 [2,0,0,1,6,0,4,5,0,3] [8] [] t66738 = true := by
  decide +kernel
def t66737 : CertTree := (.advance 6 8 t105864)
theorem t66737_ok : checkTreeNode 11 72 9 [2,6,0,1,0,7,4,5,0,3] [] [] t66737 = true := by
  dsimp only [t66737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105864_ok]
  decide +kernel
def t66736 : CertTree := (.advance 5 7 t105863)
theorem t66736_ok : checkTreeNode 11 72 9 [2,0,6,1,0,5,4,0,8,3] [] [] t66736 = true := by
  dsimp only [t66736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105863_ok]
  decide +kernel
def t66735 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t66735_ok : checkTreeNode 11 72 9 [2,0,6,1,0,5,4,8,0,3] [] [] t66735 = true := by
  decide +kernel
def t66734 : CertTree := (.conflictDup 3 5 5 7)
theorem t66734_ok : checkTreeNode 11 72 9 [2,0,6,1,8,5,4,0,0,3] [] [] t66734 = true := by
  decide +kernel
def t66733 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t66733_ok : checkTreeNode 11 72 9 [2,8,6,1,0,5,4,0,0,3] [] [] t66733 = true := by
  decide +kernel
def t66732 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t66732_ok : checkTreeNode 11 72 9 [2,0,6,1,0,5,4,0,0,3] [8] [] t66732 = true := by
  decide +kernel
def t66731 : CertTree := (.advance 5 7 t105862)
theorem t66731_ok : checkTreeNode 11 72 9 [2,6,0,1,0,5,4,0,7,3] [] [] t66731 = true := by
  dsimp only [t66731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105862_ok]
  decide +kernel
def t66730 : CertTree := (.advance 5 7 t105861)
theorem t66730_ok : checkTreeNode 11 72 9 [2,6,0,1,0,5,4,7,0,3] [] [] t66730 = true := by
  dsimp only [t66730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105861_ok]
  decide +kernel
def t66729 : CertTree := (.branch false t105857 [(1,t105858),(2,t105859),(5,t105860)])
theorem t66729_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,4,8,7,3] [] [] t66729 = true := by
  dsimp only [t66729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105857_ok,t105858_ok,t105859_ok,t105860_ok]
  decide +kernel
def t66728 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(2308,p 0x1084)] [])
theorem t66728_ok : checkTreeNode 11 72 9 [2,0,0,1,5,8,4,0,7,3] [] [] t66728 = true := by
  decide +kernel
def t66727 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t66727_ok : checkTreeNode 11 72 9 [2,0,8,1,5,0,4,0,7,3] [] [] t66727 = true := by
  decide +kernel
def t66726 : CertTree := (.conflictDup 0 2 8 10)
theorem t66726_ok : checkTreeNode 11 72 9 [2,8,0,1,5,0,4,0,7,3] [] [] t66726 = true := by
  decide +kernel
def t66725 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t66725_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,4,0,7,3] [8] [] t66725 = true := by
  decide +kernel
def t66724 : CertTree := (.conflictDup 6 8 8 10)
theorem t66724_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,4,7,8,3] [] [] t66724 = true := by
  decide +kernel
def t66723 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t66723_ok : checkTreeNode 11 72 9 [2,0,0,1,5,8,4,7,0,3] [] [] t66723 = true := by
  decide +kernel
def t66722 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882),(2,p 0x4a52)] [])
theorem t66722_ok : checkTreeNode 11 72 9 [2,0,8,1,5,0,4,7,0,3] [] [] t66722 = true := by
  decide +kernel
def t66721 : CertTree := (.branch false t105853 [(2,t105854),(5,t105855),(8,t105856)])
theorem t66721_ok : checkTreeNode 11 72 9 [2,8,0,1,5,0,4,7,0,3] [] [] t66721 = true := by
  dsimp only [t66721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105853_ok,t105854_ok,t105855_ok,t105856_ok]
  decide +kernel
def t66720 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t66720_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,4,7,0,3] [8] [] t66720 = true := by
  decide +kernel
def t66719 : CertTree := (.advance 0 2 t105852)
theorem t66719_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,4,0,8,3] [] [] t66719 = true := by
  dsimp only [t66719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105852_ok]
  decide +kernel
def t66718 : CertTree := (.advance 0 2 t105851)
theorem t66718_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,4,8,0,3] [] [] t66718 = true := by
  dsimp only [t66718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105851_ok]
  decide +kernel
def t66717 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t66717_ok : checkTreeNode 11 72 9 [2,7,0,1,5,8,4,0,0,3] [] [] t66717 = true := by
  decide +kernel
def t66716 : CertTree := (.conflictDup 0 2 2 4)
theorem t66716_ok : checkTreeNode 11 72 9 [2,7,8,1,5,0,4,0,0,3] [] [] t66716 = true := by
  decide +kernel
def t66715 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t66715_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,4,0,0,3] [8] [] t66715 = true := by
  decide +kernel
def t66714 : CertTree := (.dual 10000 [(263,p 0xaa241481ca3162882),(1316,p 0x89a314814a3122082)] [])
theorem t66714_ok : checkTreeNode 11 72 9 [2,0,5,1,0,0,4,8,7,3] [] [] t66714 = true := by
  decide +kernel
def t66713 : CertTree := (.branch false t105847 [(1,t105848),(4,t105849),(7,t105850)])
theorem t66713_ok : checkTreeNode 11 72 9 [2,0,5,1,0,8,4,0,7,3] [] [] t66713 = true := by
  dsimp only [t66713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105847_ok,t105848_ok,t105849_ok,t105850_ok]
  decide +kernel
def t66712 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t66712_ok : checkTreeNode 11 72 9 [2,0,5,1,8,0,4,0,7,3] [] [] t66712 = true := by
  decide +kernel
def t66711 : CertTree := (.conflictDup 0 2 8 10)
theorem t66711_ok : checkTreeNode 11 72 9 [2,8,5,1,0,0,4,0,7,3] [] [] t66711 = true := by
  decide +kernel
def t66710 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t66710_ok : checkTreeNode 11 72 9 [2,0,5,1,0,0,4,0,7,3] [8] [] t66710 = true := by
  decide +kernel
def t66709 : CertTree := (.conflictDup 5 7 8 10)
theorem t66709_ok : checkTreeNode 11 72 9 [2,0,5,1,0,7,4,0,8,3] [] [] t66709 = true := by
  decide +kernel
def t66708 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t66708_ok : checkTreeNode 11 72 9 [2,0,5,1,0,7,4,8,0,3] [] [] t66708 = true := by
  decide +kernel
def t66707 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t66707_ok : checkTreeNode 11 72 9 [2,0,5,1,8,7,4,0,0,3] [] [] t66707 = true := by
  decide +kernel
def t66706 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t66706_ok : checkTreeNode 11 72 9 [2,8,5,1,0,7,4,0,0,3] [] [] t66706 = true := by
  decide +kernel
def t66705 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t66705_ok : checkTreeNode 11 72 9 [2,0,5,1,0,7,4,0,0,3] [8] [] t66705 = true := by
  decide +kernel
def t66704 : CertTree := (.advance 8 10 t105846)
theorem t66704_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,4,8,6,3] [] [] t66704 = true := by
  dsimp only [t66704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105846_ok]
  decide +kernel
def t66703 : CertTree := (.advance 8 10 t105845)
theorem t66703_ok : checkTreeNode 11 72 9 [2,5,0,1,0,8,4,0,6,3] [] [] t66703 = true := by
  dsimp only [t66703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105845_ok]
  decide +kernel
def t66702 : CertTree := (.conflictDup 3 5 8 10)
theorem t66702_ok : checkTreeNode 11 72 9 [2,5,0,1,8,0,4,0,6,3] [] [] t66702 = true := by
  decide +kernel
def t66701 : CertTree := (.conflictDup 2 4 8 10)
theorem t66701_ok : checkTreeNode 11 72 9 [2,5,8,1,0,0,4,0,6,3] [] [] t66701 = true := by
  decide +kernel
def t66700 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t66700_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,4,0,6,3] [8] [] t66700 = true := by
  decide +kernel
def t66699 : CertTree := (.branch false t105841 [(2,t105842),(4,t105843),(5,t105844)])
theorem t66699_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,4,6,8,3] [] [] t66699 = true := by
  dsimp only [t66699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105841_ok,t105842_ok,t105843_ok,t105844_ok]
  decide +kernel
def t66698 : CertTree := (.branch false t105837 [(2,t105838),(4,t105839),(8,t105840)])
theorem t66698_ok : checkTreeNode 11 72 9 [2,5,0,1,0,8,4,6,0,3] [] [] t66698 = true := by
  dsimp only [t66698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105837_ok,t105838_ok,t105839_ok,t105840_ok]
  decide +kernel
def t66697 : CertTree := (.advance 3 5 t105836)
theorem t66697_ok : checkTreeNode 11 72 9 [2,5,0,1,8,0,4,6,0,3] [] [] t66697 = true := by
  dsimp only [t66697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105836_ok]
  decide +kernel
def t66696 : CertTree := (.dual 10000 [(3333,p 0xa92940f2c52902946),(3334,p 0x318c)] [])
theorem t66696_ok : checkTreeNode 11 72 9 [2,5,8,1,0,0,4,6,0,3] [] [] t66696 = true := by
  decide +kernel
def t66695 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66695_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,4,6,0,3] [8] [] t66695 = true := by
  decide +kernel
def t66694 : CertTree := (.branch false t105832 [(2,t105833),(4,t105834),(7,t105835)])
theorem t66694_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,4,0,8,3] [] [] t66694 = true := by
  dsimp only [t66694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105832_ok,t105833_ok,t105834_ok,t105835_ok]
  decide +kernel
def t66693 : CertTree := (.branch false t105828 [(2,t105829),(4,t105830),(8,t105831)])
theorem t66693_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,4,8,0,3] [] [] t66693 = true := by
  dsimp only [t66693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105828_ok,t105829_ok,t105830_ok,t105831_ok]
  decide +kernel
def t66692 : CertTree := (.advance 3 5 t105827)
theorem t66692_ok : checkTreeNode 11 72 9 [2,5,0,1,8,6,4,0,0,3] [] [] t66692 = true := by
  dsimp only [t66692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105827_ok]
  decide +kernel
def t66691 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t66691_ok : checkTreeNode 11 72 9 [2,5,8,1,0,6,4,0,0,3] [] [] t66691 = true := by
  decide +kernel
def t66690 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t66690_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,4,0,0,3] [8] [] t66690 = true := by
  decide +kernel
def t35382 : CertTree := (.branch false t66738 [(1,t66739),(2,t66740),(5,t66741),(8,t66742)])
theorem t35382_ok : checkTreeNode 11 72 8 [2,0,0,1,6,0,4,5,0,3] [] [] t35382 = true := by
  dsimp only [t35382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66738_ok,t66739_ok,t66740_ok,t66741_ok,t66742_ok]
  decide +kernel
def t35381 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t35381_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,4,5,7,3] [] [] t35381 = true := by
  decide +kernel
def t35380 : CertTree := (.advance 0 2 t66737)
theorem t35380_ok : checkTreeNode 11 72 8 [2,6,0,1,0,7,4,5,0,3] [] [] t35380 = true := by
  dsimp only [t35380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66737_ok]
  decide +kernel
def t35379 : CertTree := (.conflictDup 0 2 3 5)
theorem t35379_ok : checkTreeNode 11 72 8 [2,6,0,1,7,0,4,5,0,3] [] [] t35379 = true := by
  decide +kernel
def t35378 : CertTree := (.conflictDup 0 2 2 4)
theorem t35378_ok : checkTreeNode 11 72 8 [2,6,7,1,0,0,4,5,0,3] [] [] t35378 = true := by
  decide +kernel
def t35377 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t35377_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,4,5,0,3] [7] [] t35377 = true := by
  decide +kernel
def t35376 : CertTree := (.branch false t66732 [(1,t66733),(4,t66734),(7,t66735),(8,t66736)])
theorem t35376_ok : checkTreeNode 11 72 8 [2,0,6,1,0,5,4,0,0,3] [] [] t35376 = true := by
  dsimp only [t35376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66732_ok,t66733_ok,t66734_ok,t66735_ok,t66736_ok]
  decide +kernel
def t35375 : CertTree := (.advance 0 2 t66731)
theorem t35375_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,4,0,7,3] [] [] t35375 = true := by
  dsimp only [t35375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66731_ok]
  decide +kernel
def t35374 : CertTree := (.advance 0 2 t66730)
theorem t35374_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,4,7,0,3] [] [] t35374 = true := by
  dsimp only [t35374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66730_ok]
  decide +kernel
def t35373 : CertTree := (.conflictDup 0 2 3 5)
theorem t35373_ok : checkTreeNode 11 72 8 [2,6,0,1,7,5,4,0,0,3] [] [] t35373 = true := by
  decide +kernel
def t35372 : CertTree := (.conflictDup 0 2 2 4)
theorem t35372_ok : checkTreeNode 11 72 8 [2,6,7,1,0,5,4,0,0,3] [] [] t35372 = true := by
  decide +kernel
def t35371 : CertTree := (.dual 10001 [(588,p 0xaaa4a0e21061e314824418820c2),(588,p 0xaaa420e21061e314824418820c2),(589,p 0x55521071e314824418818c2),(1176,p 0x548420294a)] [])
theorem t35371_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,4,0,0,3] [7] [] t35371 = true := by
  decide +kernel
def t35370 : CertTree := (.branch false t66725 [(1,t66726),(2,t66727),(5,t66728),(7,t66729)])
theorem t35370_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,4,0,7,3] [] [] t35370 = true := by
  dsimp only [t35370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66725_ok,t66726_ok,t66727_ok,t66728_ok,t66729_ok]
  decide +kernel
def t35369 : CertTree := (.branch false t66720 [(1,t66721),(2,t66722),(5,t66723),(8,t66724)])
theorem t35369_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,4,7,0,3] [] [] t35369 = true := by
  dsimp only [t35369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66720_ok,t66721_ok,t66722_ok,t66723_ok,t66724_ok]
  decide +kernel
def t35368 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t35368_ok : checkTreeNode 11 72 8 [2,0,0,1,5,7,4,0,0,3] [] [] t35368 = true := by
  decide +kernel
def t35367 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t35367_ok : checkTreeNode 11 72 8 [2,0,7,1,5,0,4,0,0,3] [] [] t35367 = true := by
  decide +kernel
def t35366 : CertTree := (.branch false t66715 [(2,t66716),(5,t66717),(7,t66718),(8,t66719)])
theorem t35366_ok : checkTreeNode 11 72 8 [2,7,0,1,5,0,4,0,0,3] [] [] t35366 = true := by
  dsimp only [t35366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66715_ok,t66716_ok,t66717_ok,t66718_ok,t66719_ok]
  decide +kernel
def t35365 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t35365_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,4,0,0,3] [7] [] t35365 = true := by
  decide +kernel
def t35364 : CertTree := (.branch false t66710 [(1,t66711),(4,t66712),(5,t66713),(7,t66714)])
theorem t35364_ok : checkTreeNode 11 72 8 [2,0,5,1,0,0,4,0,7,3] [] [] t35364 = true := by
  dsimp only [t35364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66710_ok,t66711_ok,t66712_ok,t66713_ok,t66714_ok]
  decide +kernel
def t35363 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t35363_ok : checkTreeNode 11 72 8 [2,0,5,1,0,0,4,7,0,3] [] [] t35363 = true := by
  decide +kernel
def t35362 : CertTree := (.branch false t66705 [(1,t66706),(4,t66707),(7,t66708),(8,t66709)])
theorem t35362_ok : checkTreeNode 11 72 8 [2,0,5,1,0,7,4,0,0,3] [] [] t35362 = true := by
  dsimp only [t35362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66705_ok,t66706_ok,t66707_ok,t66708_ok,t66709_ok]
  decide +kernel
def t35361 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t35361_ok : checkTreeNode 11 72 8 [2,0,5,1,7,0,4,0,0,3] [] [] t35361 = true := by
  decide +kernel
def t35360 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t35360_ok : checkTreeNode 11 72 8 [2,7,5,1,0,0,4,0,0,3] [] [] t35360 = true := by
  decide +kernel
def t35359 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t35359_ok : checkTreeNode 11 72 8 [2,0,5,1,0,0,4,0,0,3] [7] [] t35359 = true := by
  decide +kernel
def t35358 : CertTree := (.branch false t66700 [(2,t66701),(4,t66702),(5,t66703),(7,t66704)])
theorem t35358_ok : checkTreeNode 11 72 8 [2,5,0,1,0,0,4,0,6,3] [] [] t35358 = true := by
  dsimp only [t35358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66700_ok,t66701_ok,t66702_ok,t66703_ok,t66704_ok]
  decide +kernel
def t35357 : CertTree := (.branch false t66695 [(2,t66696),(4,t66697),(5,t66698),(8,t66699)])
theorem t35357_ok : checkTreeNode 11 72 8 [2,5,0,1,0,0,4,6,0,3] [] [] t35357 = true := by
  dsimp only [t35357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66695_ok,t66696_ok,t66697_ok,t66698_ok,t66699_ok]
  decide +kernel
def t35356 : CertTree := (.branch false t66690 [(2,t66691),(4,t66692),(7,t66693),(8,t66694)])
theorem t35356_ok : checkTreeNode 11 72 8 [2,5,0,1,0,6,4,0,0,3] [] [] t35356 = true := by
  dsimp only [t35356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66690_ok,t66691_ok,t66692_ok,t66693_ok,t66694_ok]
  decide +kernel
def t15896 : CertTree := (.conflictDup 6 8 8 10)
theorem t15896_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,4,5,6,3] [] [] t15896 = true := by
  decide +kernel
def t15895 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t15895_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,4,5,0,3] [] [] t15895 = true := by
  decide +kernel
def t15894 : CertTree := (.advance 3 5 t35382)
theorem t15894_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,4,5,0,3] [] [] t15894 = true := by
  dsimp only [t15894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35382_ok]
  decide +kernel
def t15893 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t15893_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,4,5,0,3] [] [] t15893 = true := by
  decide +kernel
def t15892 : CertTree := (.branch false t35377 [(2,t35378),(4,t35379),(5,t35380),(8,t35381)])
theorem t15892_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,4,5,0,3] [] [] t15892 = true := by
  dsimp only [t15892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35377_ok,t35378_ok,t35379_ok,t35380_ok,t35381_ok]
  decide +kernel
def t15891 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t15891_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,4,5,0,3] [6] [] t15891 = true := by
  decide +kernel
def t15890 : CertTree := (.conflictDup 5 7 8 10)
theorem t15890_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,4,0,6,3] [] [] t15890 = true := by
  decide +kernel
def t15889 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t15889_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,4,6,0,3] [] [] t15889 = true := by
  decide +kernel
def t15888 : CertTree := (.dual 10000 [(312,p 0xaaa520e290612828941079a3082),(313,p 0xaaa520e250610828841069a3082),(938,p 0x54942048a1082),(156,p 0x54842048a1082),(781,p 0x1521080a1082)] [])
theorem t15888_ok : checkTreeNode 11 72 7 [2,0,0,1,6,5,4,0,0,3] [] [] t15888 = true := by
  decide +kernel
def t15887 : CertTree := (.advance 2 4 t35376)
theorem t15887_ok : checkTreeNode 11 72 7 [2,0,6,1,0,5,4,0,0,3] [] [] t15887 = true := by
  dsimp only [t15887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35376_ok]
  decide +kernel
def t15886 : CertTree := (.branch false t35371 [(2,t35372),(4,t35373),(7,t35374),(8,t35375)])
theorem t15886_ok : checkTreeNode 11 72 7 [2,6,0,1,0,5,4,0,0,3] [] [] t15886 = true := by
  dsimp only [t15886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35371_ok,t35372_ok,t35373_ok,t35374_ok,t35375_ok]
  decide +kernel
def t15885 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t15885_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,4,0,0,3] [6] [] t15885 = true := by
  decide +kernel
def t15884 : CertTree := (.branch false t35365 [(1,t35366),(2,t35367),(5,t35368),(7,t35369),(8,t35370)])
theorem t15884_ok : checkTreeNode 11 72 7 [2,0,0,1,5,0,4,0,0,3] [] [] t15884 = true := by
  dsimp only [t15884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35365_ok,t35366_ok,t35367_ok,t35368_ok,t35369_ok,t35370_ok]
  decide +kernel
def t15883 : CertTree := (.branch false t35359 [(1,t35360),(4,t35361),(5,t35362),(7,t35363),(8,t35364)])
theorem t15883_ok : checkTreeNode 11 72 7 [2,0,5,1,0,0,4,0,0,3] [] [] t15883 = true := by
  dsimp only [t15883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35359_ok,t35360_ok,t35361_ok,t35362_ok,t35363_ok,t35364_ok]
  decide +kernel
def t15882 : CertTree := (.advance 0 2 t35358)
theorem t15882_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,4,0,6,3] [] [] t15882 = true := by
  dsimp only [t15882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35358_ok]
  decide +kernel
def t15881 : CertTree := (.advance 0 2 t35357)
theorem t15881_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,4,6,0,3] [] [] t15881 = true := by
  dsimp only [t15881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35357_ok]
  decide +kernel
def t15880 : CertTree := (.advance 0 2 t35356)
theorem t15880_ok : checkTreeNode 11 72 7 [2,5,0,1,0,6,4,0,0,3] [] [] t15880 = true := by
  dsimp only [t15880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35356_ok]
  decide +kernel
def t15879 : CertTree := (.conflictDup 0 2 3 5)
theorem t15879_ok : checkTreeNode 11 72 7 [2,5,0,1,6,0,4,0,0,3] [] [] t15879 = true := by
  decide +kernel
def t15878 : CertTree := (.conflictDup 0 2 2 4)
theorem t15878_ok : checkTreeNode 11 72 7 [2,5,6,1,0,0,4,0,0,3] [] [] t15878 = true := by
  decide +kernel
def t15877 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t15877_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,4,0,0,3] [6] [] t15877 = true := by
  decide +kernel
def t5468 : CertTree := (.branch false t15891 [(1,t15892),(2,t15893),(4,t15894),(5,t15895),(8,t15896)])
theorem t5468_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,4,5,0,3] [] [] t5468 = true := by
  dsimp only [t5468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15891_ok,t15892_ok,t15893_ok,t15894_ok,t15895_ok,t15896_ok]
  decide +kernel
def t5467 : CertTree := (.branch false t15885 [(1,t15886),(2,t15887),(4,t15888),(7,t15889),(8,t15890)])
theorem t5467_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,4,0,0,3] [] [] t5467 = true := by
  dsimp only [t5467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15885_ok,t15886_ok,t15887_ok,t15888_ok,t15889_ok,t15890_ok]
  decide +kernel
def t5466 : CertTree := (.advance 3 5 t15884)
theorem t5466_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,4,0,0,3] [] [] t5466 = true := by
  dsimp only [t5466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15884_ok]
  decide +kernel
def t5465 : CertTree := (.advance 2 4 t15883)
theorem t5465_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,4,0,0,3] [] [] t5465 = true := by
  dsimp only [t5465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15883_ok]
  decide +kernel
def t5464 : CertTree := (.branch false t15877 [(2,t15878),(4,t15879),(5,t15880),(7,t15881),(8,t15882)])
theorem t5464_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,4,0,0,3] [] [] t5464 = true := by
  dsimp only [t5464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15877_ok,t15878_ok,t15879_ok,t15880_ok,t15881_ok,t15882_ok]
  decide +kernel
end Pure11L72
