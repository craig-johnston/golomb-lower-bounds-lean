import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228568 : CertTree := (.conflictDup 0 3 6 9)
theorem t228568_ok : checkTreeNode 11 72 17 [1,14,8,2,11,6,16,3,4,5] [] [] t228568 = true := by
  decide +kernel
def t228567 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228567_ok : checkTreeNode 11 72 17 [1,14,8,2,11,6,0,3,4,5] [16] [] t228567 = true := by
  decide +kernel
def t225993 : CertTree := (.branch false t228567 [(6,t228568)])
theorem t225993_ok : checkTreeNode 11 72 16 [1,14,8,2,11,6,0,3,4,5] [] [] t225993 = true := by
  dsimp only [t225993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228567_ok,t228568_ok]
  decide +kernel
def t225992 : CertTree := (.conflictDup 1 5 5 9)
theorem t225992_ok : checkTreeNode 11 72 16 [1,5,15,2,8,12,11,3,4,9] [] [] t225992 = true := by
  decide +kernel
def t225991 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225991_ok : checkTreeNode 11 72 16 [1,5,0,2,8,12,11,3,4,9] [15] [] t225991 = true := by
  decide +kernel
def t220629 : CertTree := (.conflictDup 2 5 6 9)
theorem t220629_ok : checkTreeNode 11 72 15 [1,0,8,2,11,6,14,3,4,5] [] [] t220629 = true := by
  decide +kernel
def t220628 : CertTree := (.advance 0 2 t225993)
theorem t220628_ok : checkTreeNode 11 72 15 [1,14,8,2,11,6,0,3,4,5] [] [] t220628 = true := by
  dsimp only [t220628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225993_ok]
  decide +kernel
def t220627 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t220627_ok : checkTreeNode 11 72 15 [1,0,8,2,11,6,0,3,4,5] [14] [] t220627 = true := by
  decide +kernel
def t220626 : CertTree := (.conflictDup 0 3 6 9)
theorem t220626_ok : checkTreeNode 11 72 15 [1,5,14,2,9,10,13,3,4,8] [] [] t220626 = true := by
  decide +kernel
def t220625 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220625_ok : checkTreeNode 11 72 15 [1,5,0,2,9,10,13,3,4,8] [14] [] t220625 = true := by
  decide +kernel
def t220624 : CertTree := (.branch false t225991 [(2,t225992)])
theorem t220624_ok : checkTreeNode 11 72 15 [1,5,0,2,8,12,11,3,4,9] [] [] t220624 = true := by
  dsimp only [t220624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225991_ok,t225992_ok]
  decide +kernel
def t208425 : CertTree := (.branch false t220627 [(1,t220628),(6,t220629)])
theorem t208425_ok : checkTreeNode 11 72 14 [1,0,8,2,11,6,0,3,4,5] [] [] t208425 = true := by
  dsimp only [t208425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220627_ok,t220628_ok,t220629_ok]
  decide +kernel
def t208424 : CertTree := (.branch false t220625 [(2,t220626)])
theorem t208424_ok : checkTreeNode 11 72 14 [1,5,0,2,9,10,13,3,4,8] [] [] t208424 = true := by
  dsimp only [t208424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220625_ok,t220626_ok]
  decide +kernel
def t208423 : CertTree := (.conflictDup 2 4 7 10)
theorem t208423_ok : checkTreeNode 11 72 14 [1,5,13,2,9,10,0,3,4,8] [] [] t208423 = true := by
  decide +kernel
def t208422 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t208422_ok : checkTreeNode 11 72 14 [1,5,0,2,9,10,0,3,4,8] [13] [] t208422 = true := by
  decide +kernel
def t208421 : CertTree := (.advance 6 8 t220624)
theorem t208421_ok : checkTreeNode 11 72 14 [1,5,0,2,8,12,11,3,4,9] [] [] t208421 = true := by
  dsimp only [t208421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220624_ok]
  decide +kernel
def t185332 : CertTree := (.advance 3 5 t208425)
theorem t185332_ok : checkTreeNode 11 72 13 [1,0,8,2,11,6,0,3,4,5] [] [] t185332 = true := by
  dsimp only [t185332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208425_ok]
  decide +kernel
def t185331 : CertTree := (.branch false t208422 [(2,t208423),(6,t208424)])
theorem t185331_ok : checkTreeNode 11 72 13 [1,5,0,2,9,10,0,3,4,8] [] [] t185331 = true := by
  dsimp only [t185331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208422_ok,t208423_ok,t208424_ok]
  decide +kernel
def t185330 : CertTree := (.advance 8 10 t208421)
theorem t185330_ok : checkTreeNode 11 72 13 [1,5,0,2,8,12,11,3,4,9] [] [] t185330 = true := by
  dsimp only [t185330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208421_ok]
  decide +kernel
def t185329 : CertTree := (.conflictDup 1 5 6 10)
theorem t185329_ok : checkTreeNode 11 72 13 [1,5,12,2,8,0,11,3,4,9] [] [] t185329 = true := by
  decide +kernel
def t185328 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185328_ok : checkTreeNode 11 72 13 [1,5,0,2,8,0,11,3,4,9] [12] [] t185328 = true := by
  decide +kernel
def t185327 : CertTree := (.conflictDup 4 6 6 9)
theorem t185327_ok : checkTreeNode 11 72 13 [1,5,0,2,8,11,12,3,4,9] [] [] t185327 = true := by
  decide +kernel
def t185326 : CertTree := (.conflictDup 1 4 4 6)
theorem t185326_ok : checkTreeNode 11 72 13 [1,5,12,2,8,11,0,3,4,9] [] [] t185326 = true := by
  decide +kernel
def t185325 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t185325_ok : checkTreeNode 11 72 13 [1,5,0,2,8,11,0,3,4,9] [12] [] t185325 = true := by
  decide +kernel
def t153551 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t153551_ok : checkTreeNode 11 72 12 [1,0,8,2,0,6,11,3,4,5] [] [] t153551 = true := by
  decide +kernel
def t153550 : CertTree := (.advance 7 10 t185332)
theorem t153550_ok : checkTreeNode 11 72 12 [1,0,8,2,11,6,0,3,4,5] [] [] t153550 = true := by
  dsimp only [t153550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185332_ok]
  decide +kernel
def t153549 : CertTree := (.conflictDup 0 2 7 10)
theorem t153549_ok : checkTreeNode 11 72 12 [1,11,8,2,0,6,0,3,4,5] [] [] t153549 = true := by
  decide +kernel
def t153548 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t153548_ok : checkTreeNode 11 72 12 [1,0,8,2,0,6,0,3,4,5] [11] [] t153548 = true := by
  decide +kernel
def t153547 : CertTree := (.dual 8 [(1,p 0x1a314824418820c2),(1,p 0x34629020c6)] [])
theorem t153547_ok : checkTreeNode 11 72 12 [1,8,0,2,0,5,11,3,4,6] [] [] t153547 = true := by
  decide +kernel
def t153546 : CertTree := (.conflictDup 3 5 7 10)
theorem t153546_ok : checkTreeNode 11 72 12 [1,8,0,2,11,5,0,3,4,6] [] [] t153546 = true := by
  decide +kernel
def t153545 : CertTree := (.conflictDup 2 4 7 10)
theorem t153545_ok : checkTreeNode 11 72 12 [1,8,11,2,0,5,0,3,4,6] [] [] t153545 = true := by
  decide +kernel
def t153544 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153544_ok : checkTreeNode 11 72 12 [1,8,0,2,0,5,0,3,4,6] [11] [] t153544 = true := by
  decide +kernel
def t153543 : CertTree := (.advance 8 10 t185331)
theorem t153543_ok : checkTreeNode 11 72 12 [1,5,0,2,9,10,0,3,4,8] [] [] t153543 = true := by
  dsimp only [t153543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185331_ok]
  decide +kernel
def t153542 : CertTree := (.conflictDup 4 6 6 9)
theorem t153542_ok : checkTreeNode 11 72 12 [1,5,0,2,10,8,11,3,4,9] [] [] t153542 = true := by
  decide +kernel
def t153541 : CertTree := (.conflictDup 2 4 8 10)
theorem t153541_ok : checkTreeNode 11 72 12 [1,5,11,2,10,8,0,3,4,9] [] [] t153541 = true := by
  decide +kernel
def t153540 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t153540_ok : checkTreeNode 11 72 12 [1,5,0,2,10,8,0,3,4,9] [11] [] t153540 = true := by
  decide +kernel
def t153539 : CertTree := (.branch false t185328 [(2,t185329),(5,t185330)])
theorem t153539_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,11,3,4,9] [] [] t153539 = true := by
  dsimp only [t153539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185328_ok,t185329_ok,t185330_ok]
  decide +kernel
def t153538 : CertTree := (.branch false t185325 [(2,t185326),(6,t185327)])
theorem t153538_ok : checkTreeNode 11 72 12 [1,5,0,2,8,11,0,3,4,9] [] [] t153538 = true := by
  dsimp only [t153538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185325_ok,t185326_ok,t185327_ok]
  decide +kernel
def t153537 : CertTree := (.conflictDup 2 4 8 10)
theorem t153537_ok : checkTreeNode 11 72 12 [1,5,11,2,8,0,0,3,4,9] [] [] t153537 = true := by
  decide +kernel
def t153536 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153536_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,0,3,4,9] [11] [] t153536 = true := by
  decide +kernel
def t115757 : CertTree := (.branch false t153548 [(1,t153549),(4,t153550),(6,t153551)])
theorem t115757_ok : checkTreeNode 11 72 11 [1,0,8,2,0,6,0,3,4,5] [] [] t115757 = true := by
  dsimp only [t115757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153548_ok,t153549_ok,t153550_ok,t153551_ok]
  decide +kernel
def t115756 : CertTree := (.branch false t153544 [(2,t153545),(4,t153546),(6,t153547)])
theorem t115756_ok : checkTreeNode 11 72 11 [1,8,0,2,0,5,0,3,4,6] [] [] t115756 = true := by
  dsimp only [t115756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153544_ok,t153545_ok,t153546_ok,t153547_ok]
  decide +kernel
def t115755 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x162948)] [])
theorem t115755_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,10,3,4,8] [] [] t115755 = true := by
  decide +kernel
def t115754 : CertTree := (.conflictDup 3 5 8 10)
theorem t115754_ok : checkTreeNode 11 72 11 [1,5,0,2,10,9,0,3,4,8] [] [] t115754 = true := by
  decide +kernel
def t115753 : CertTree := (.conflictDup 2 4 8 10)
theorem t115753_ok : checkTreeNode 11 72 11 [1,5,10,2,0,9,0,3,4,8] [] [] t115753 = true := by
  decide +kernel
def t115752 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115752_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,0,3,4,8] [10] [] t115752 = true := by
  decide +kernel
def t115751 : CertTree := (.dual 2 [(1,p 0x631820c6),(1,p 0x318c)] [])
theorem t115751_ok : checkTreeNode 11 72 11 [1,5,0,2,9,0,10,3,4,8] [] [] t115751 = true := by
  decide +kernel
def t115750 : CertTree := (.advance 3 5 t153543)
theorem t115750_ok : checkTreeNode 11 72 11 [1,5,0,2,9,10,0,3,4,8] [] [] t115750 = true := by
  dsimp only [t115750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153543_ok]
  decide +kernel
def t115749 : CertTree := (.conflictDup 2 4 8 10)
theorem t115749_ok : checkTreeNode 11 72 11 [1,5,10,2,9,0,0,3,4,8] [] [] t115749 = true := by
  decide +kernel
def t115748 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115748_ok : checkTreeNode 11 72 11 [1,5,0,2,9,0,0,3,4,8] [10] [] t115748 = true := by
  decide +kernel
def t115747 : CertTree := (.conflictDup 6 8 8 10)
theorem t115747_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,10,3,4,9] [] [] t115747 = true := by
  decide +kernel
def t115746 : CertTree := (.branch false t153540 [(2,t153541),(6,t153542)])
theorem t115746_ok : checkTreeNode 11 72 11 [1,5,0,2,10,8,0,3,4,9] [] [] t115746 = true := by
  dsimp only [t115746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153540_ok,t153541_ok,t153542_ok]
  decide +kernel
def t115745 : CertTree := (.conflictDup 0 3 7 10)
theorem t115745_ok : checkTreeNode 11 72 11 [1,5,10,2,0,8,0,3,4,9] [] [] t115745 = true := by
  decide +kernel
def t115744 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115744_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,0,3,4,9] [10] [] t115744 = true := by
  decide +kernel
def t115743 : CertTree := (.conflictDup 4 6 7 10)
theorem t115743_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,0,3,4,10] [] [] t115743 = true := by
  decide +kernel
def t115742 : CertTree := (.conflictDup 4 6 6 9)
theorem t115742_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,10,3,4,0] [] [] t115742 = true := by
  decide +kernel
def t115741 : CertTree := (.conflictDup 1 4 4 6)
theorem t115741_ok : checkTreeNode 11 72 11 [1,5,10,2,9,8,0,3,4,0] [] [] t115741 = true := by
  decide +kernel
def t115740 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t115740_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,0,3,4,0] [10] [] t115740 = true := by
  decide +kernel
def t115739 : CertTree := (.branch false t153536 [(2,t153537),(5,t153538),(6,t153539)])
theorem t115739_ok : checkTreeNode 11 72 11 [1,5,0,2,8,0,0,3,4,9] [] [] t115739 = true := by
  dsimp only [t115739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153536_ok,t153537_ok,t153538_ok,t153539_ok]
  decide +kernel
def t77303 : CertTree := (.advance 2 4 t115757)
theorem t77303_ok : checkTreeNode 11 72 10 [1,0,8,2,0,6,0,3,4,5] [] [] t77303 = true := by
  dsimp only [t77303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115757_ok]
  decide +kernel
def t77302 : CertTree := (.advance 8 10 t115756)
theorem t77302_ok : checkTreeNode 11 72 10 [1,8,0,2,0,5,0,3,4,6] [] [] t77302 = true := by
  dsimp only [t77302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115756_ok]
  decide +kernel
def t77301 : CertTree := (.conflictDup 6 8 8 10)
theorem t77301_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,9,3,4,8] [] [] t77301 = true := by
  decide +kernel
def t77300 : CertTree := (.branch false t115752 [(2,t115753),(4,t115754),(6,t115755)])
theorem t77300_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,0,3,4,8] [] [] t77300 = true := by
  dsimp only [t77300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115752_ok,t115753_ok,t115754_ok,t115755_ok]
  decide +kernel
def t77299 : CertTree := (.branch false t115748 [(2,t115749),(5,t115750),(6,t115751)])
theorem t77299_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,0,3,4,8] [] [] t77299 = true := by
  dsimp only [t77299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115748_ok,t115749_ok,t115750_ok,t115751_ok]
  decide +kernel
def t77298 : CertTree := (.conflictDup 0 3 7 10)
theorem t77298_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,0,3,4,8] [] [] t77298 = true := by
  decide +kernel
def t77297 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t77297_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,0,3,4,8] [9] [] t77297 = true := by
  decide +kernel
def t77296 : CertTree := (.branch false t115744 [(2,t115745),(4,t115746),(6,t115747)])
theorem t77296_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,0,3,4,9] [] [] t77296 = true := by
  dsimp only [t77296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115744_ok,t115745_ok,t115746_ok,t115747_ok]
  decide +kernel
def t77295 : CertTree := (.dual 10004 [(78,p 0xa94a48a520528e294626494834618828c2),(310,p 0x54a524529029471e31482c418820c2),(930,p 0x54a524529029471a31482c418820c2),(232,p 0x54a524529034629020c6),(698,p 0x2a52922948162948),(1861,p 0x5294)] [])
theorem t77295_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,9,3,4,0] [] [] t77295 = true := by
  decide +kernel
def t77294 : CertTree := (.branch false t115740 [(2,t115741),(6,t115742),(9,t115743)])
theorem t77294_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,0,3,4,0] [] [] t77294 = true := by
  dsimp only [t77294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115740_ok,t115741_ok,t115742_ok,t115743_ok]
  decide +kernel
def t77293 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t77293_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,0,3,4,0] [] [] t77293 = true := by
  decide +kernel
def t77292 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t77292_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,0,3,4,0] [9] [] t77292 = true := by
  decide +kernel
def t77291 : CertTree := (.advance 3 5 t115739)
theorem t77291_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,0,3,4,9] [] [] t77291 = true := by
  dsimp only [t77291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115739_ok]
  decide +kernel
def t77290 : CertTree := (.dual 10 [(1,p 0xa94a48a520528e4c931439882c518828c2),(6,p 0x5294)] [])
theorem t77290_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,9,3,4,0] [] [] t77290 = true := by
  decide +kernel
def t77289 : CertTree := (.dual 10000 [(847,p 0xa94a48a520a94730839439c834518828c2),(170,p 0x2a529229482639cc2c518828c2),(5254,p 0x5294)] [])
theorem t77289_ok : checkTreeNode 11 72 10 [1,5,0,2,8,9,0,3,4,0] [] [] t77289 = true := by
  decide +kernel
def t77288 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t77288_ok : checkTreeNode 11 72 10 [1,5,9,2,8,0,0,3,4,0] [] [] t77288 = true := by
  decide +kernel
def t77287 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t77287_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,0,3,4,0] [9] [] t77287 = true := by
  decide +kernel
def t44184 : CertTree := (.dual 10004 [(78,p 0x4c929069a2882),(310,p 0x3c62905922082),(930,p 0x3462905922082),(232,p 0x34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t44184_ok : checkTreeNode 11 72 9 [1,0,0,2,0,6,8,3,4,5] [] [] t44184 = true := by
  decide +kernel
def t44183 : CertTree := (.dual 2 [(1,p 0x839c48a1082)] [])
theorem t44183_ok : checkTreeNode 11 72 9 [1,0,0,2,8,6,0,3,4,5] [] [] t44183 = true := by
  decide +kernel
def t44182 : CertTree := (.advance 8 10 t77303)
theorem t44182_ok : checkTreeNode 11 72 9 [1,0,8,2,0,6,0,3,4,5] [] [] t44182 = true := by
  dsimp only [t44182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77303_ok]
  decide +kernel
def t44181 : CertTree := (.conflictDup 0 2 8 10)
theorem t44181_ok : checkTreeNode 11 72 9 [1,8,0,2,0,6,0,3,4,5] [] [] t44181 = true := by
  decide +kernel
def t44180 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t44180_ok : checkTreeNode 11 72 9 [1,0,0,2,0,6,0,3,4,5] [8] [] t44180 = true := by
  decide +kernel
def t44179 : CertTree := (.conflictDup 5 7 7 10)
theorem t44179_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,8,3,4,6] [] [] t44179 = true := by
  decide +kernel
def t44178 : CertTree := (.conflictDup 3 5 8 10)
theorem t44178_ok : checkTreeNode 11 72 9 [1,0,0,2,8,5,0,3,4,6] [] [] t44178 = true := by
  decide +kernel
def t44177 : CertTree := (.conflictDup 2 4 8 10)
theorem t44177_ok : checkTreeNode 11 72 9 [1,0,8,2,0,5,0,3,4,6] [] [] t44177 = true := by
  decide +kernel
def t44176 : CertTree := (.advance 0 2 t77302)
theorem t44176_ok : checkTreeNode 11 72 9 [1,8,0,2,0,5,0,3,4,6] [] [] t44176 = true := by
  dsimp only [t44176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77302_ok]
  decide +kernel
def t44175 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t44175_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,0,3,4,6] [8] [] t44175 = true := by
  decide +kernel
def t44174 : CertTree := (.branch false t77297 [(2,t77298),(4,t77299),(5,t77300),(6,t77301)])
theorem t44174_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,0,3,4,8] [] [] t44174 = true := by
  dsimp only [t44174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77297_ok,t77298_ok,t77299_ok,t77300_ok,t77301_ok]
  decide +kernel
def t44173 : CertTree := (.dual 10004 [(78,p 0x15294914a40a51caa6494834618828c2),(310,p 0x15294914a40a51c99e31482c418820c2),(620,p 0x15294914a40a51c99a31482c418820c2),(310,p 0x15294914a40a51c89a31482c418820c2),(232,p 0x15294914a40d34629020c6),(698,p 0xa94a48a5206962948),(1861,p 0x5294)] [])
theorem t44173_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,8,3,4,0] [] [] t44173 = true := by
  decide +kernel
def t44172 : CertTree := (.branch false t77292 [(2,t77293),(4,t77294),(6,t77295),(9,t77296)])
theorem t44172_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,0,3,4,0] [] [] t44172 = true := by
  dsimp only [t44172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77292_ok,t77293_ok,t77294_ok,t77295_ok,t77296_ok]
  decide +kernel
def t44171 : CertTree := (.branch false t77287 [(2,t77288),(5,t77289),(6,t77290),(9,t77291)])
theorem t44171_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,0,3,4,0] [] [] t44171 = true := by
  dsimp only [t44171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77287_ok,t77288_ok,t77289_ok,t77290_ok,t77291_ok]
  decide +kernel
def t44170 : CertTree := (.dual 30 [(1,p 0x15294914a4155511ca40c51852882942),(2,p 0x54a52452905513c62902946),(2,p 0x2a529229481e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t44170_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,0,3,4,0] [] [] t44170 = true := by
  decide +kernel
def t44169 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t44169_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,0,3,4,0] [8] [] t44169 = true := by
  decide +kernel
def t21619 : CertTree := (.branch false t44180 [(1,t44181),(2,t44182),(4,t44183),(6,t44184)])
theorem t21619_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,0,3,4,5] [] [] t21619 = true := by
  dsimp only [t21619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44180_ok,t44181_ok,t44182_ok,t44183_ok,t44184_ok]
  decide +kernel
def t21618 : CertTree := (.branch false t44175 [(1,t44176),(2,t44177),(4,t44178),(6,t44179)])
theorem t21618_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,0,3,4,6] [] [] t21618 = true := by
  dsimp only [t21618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44175_ok,t44176_ok,t44177_ok,t44178_ok,t44179_ok]
  decide +kernel
def t21617 : CertTree := (.branch false t44169 [(2,t44170),(4,t44171),(5,t44172),(6,t44173),(9,t44174)])
theorem t21617_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,0,3,4,0] [] [] t21617 = true := by
  dsimp only [t21617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44169_ok,t44170_ok,t44171_ok,t44172_ok,t44173_ok,t44174_ok]
  decide +kernel
def t8112 : CertTree := (.conflictDup 6 8 8 10)
theorem t8112_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,6,3,4,5] [] [] t8112 = true := by
  decide +kernel
def t8111 : CertTree := (.advance 7 9 t21619)
theorem t8111_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,0,3,4,5] [] [] t8111 = true := by
  dsimp only [t8111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21619_ok]
  decide +kernel
def t8110 : CertTree := (.dual 2 [(1,p 0x1134631448a1082)] [])
theorem t8110_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,0,3,4,5] [] [] t8110 = true := by
  decide +kernel
def t8109 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t8109_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,0,3,4,5] [] [] t8109 = true := by
  decide +kernel
def t8108 : CertTree := (.conflictDup 0 2 7 9)
theorem t8108_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,0,3,4,5] [] [] t8108 = true := by
  decide +kernel
def t8107 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t8107_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,0,3,4,5] [6] [] t8107 = true := by
  decide +kernel
def t8106 : CertTree := (.advance 7 9 t21618)
theorem t8106_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,3,4,6] [] [] t8106 = true := by
  dsimp only [t8106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21618_ok]
  decide +kernel
def t8105 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t8105_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,6,3,4,0] [] [] t8105 = true := by
  decide +kernel
def t8104 : CertTree := (.dual 9996 [(789,p 0x15294914a41524e612728839069a3082),(527,p 0xa94a48739c38a1082),(526,p 0x1529490a1082)] [])
theorem t8104_ok : checkTreeNode 11 72 7 [1,0,0,2,6,5,0,3,4,0] [] [] t8104 = true := by
  decide +kernel
def t8103 : CertTree := (.dual 10001 [(294,p 0x15294914a41528e626494818a31a2882),(882,p 0x15294914a41324e61a314814a3122082),(295,p 0x2a5292294810738d18a40a1082),(1470,p 0xa5281084),(3530,p 0x5294)] [])
theorem t8103_ok : checkTreeNode 11 72 7 [1,0,6,2,0,5,0,3,4,0] [] [] t8103 = true := by
  decide +kernel
def t8102 : CertTree := (.conflictDup 0 2 7 9)
theorem t8102_ok : checkTreeNode 11 72 7 [1,6,0,2,0,5,0,3,4,0] [] [] t8102 = true := by
  decide +kernel
def t8101 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t8101_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,3,4,0] [6] [] t8101 = true := by
  decide +kernel
def t8100 : CertTree := (.advance 7 9 t21617)
theorem t8100_ok : checkTreeNode 11 72 7 [1,5,0,2,0,0,0,3,4,0] [] [] t8100 = true := by
  dsimp only [t8100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21617_ok]
  decide +kernel
def t2375 : CertTree := (.branch false t8107 [(1,t8108),(2,t8109),(4,t8110),(5,t8111),(6,t8112)])
theorem t2375_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,3,4,5] [] [] t2375 = true := by
  dsimp only [t2375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8107_ok,t8108_ok,t8109_ok,t8110_ok,t8111_ok,t8112_ok]
  decide +kernel
def t2374 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t2374_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,5,3,4,0] [] [] t2374 = true := by
  decide +kernel
def t2373 : CertTree := (.branch false t8101 [(1,t8102),(2,t8103),(4,t8104),(6,t8105),(9,t8106)])
theorem t2373_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,0,3,4,0] [] [] t2373 = true := by
  dsimp only [t2373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8101_ok,t8102_ok,t8103_ok,t8104_ok,t8105_ok,t8106_ok]
  decide +kernel
def t2372 : CertTree := (.conflictDup 3 5 7 9)
theorem t2372_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,0,3,4,0] [] [] t2372 = true := by
  decide +kernel
def t2371 : CertTree := (.conflictDup 2 4 7 9)
theorem t2371_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,0,3,4,0] [] [] t2371 = true := by
  decide +kernel
def t2370 : CertTree := (.advance 0 2 t8100)
theorem t2370_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,0,3,4,0] [] [] t2370 = true := by
  dsimp only [t2370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8100_ok]
  decide +kernel
def t2369 : CertTree := (.dual 30 [(1,p 0x54a52452905554472906962882),(2,p 0x54a52452905513c62905922082),(2,p 0x54a52452903cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t2369_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,3,4,0] [5] [] t2369 = true := by
  decide +kernel
def t487 : CertTree := (.branch false t2369 [(1,t2370),(2,t2371),(4,t2372),(5,t2373),(6,t2374),(9,t2375)])
theorem t487_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,0,3,4,0] [] [] t487 = true := by
  dsimp only [t487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2369_ok,t2370_ok,t2371_ok,t2372_ok,t2373_ok,t2374_ok,t2375_ok]
  decide +kernel
end Pure11L72
