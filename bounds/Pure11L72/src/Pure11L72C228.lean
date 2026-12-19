import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229554 : CertTree := (.conflictDup 1 3 7 9)
theorem t229554_ok : checkTreeNode 11 72 17 [5,1,16,8,4,11,3,10,7,2] [] [] t229554 = true := by
  decide +kernel
def t229553 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229553_ok : checkTreeNode 11 72 17 [5,1,0,8,4,11,3,10,7,2] [16] [] t229553 = true := by
  decide +kernel
def t227886 : CertTree := (.branch false t229553 [(2,t229554)])
theorem t227886_ok : checkTreeNode 11 72 16 [5,1,0,8,4,11,3,10,7,2] [] [] t227886 = true := by
  dsimp only [t227886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229553_ok,t229554_ok]
  decide +kernel
def t227885 : CertTree := (.conflictDup 2 4 7 9)
theorem t227885_ok : checkTreeNode 11 72 16 [5,1,15,7,4,9,3,14,8,2] [] [] t227885 = true := by
  decide +kernel
def t227884 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227884_ok : checkTreeNode 11 72 16 [5,1,0,7,4,9,3,14,8,2] [15] [] t227884 = true := by
  decide +kernel
def t224679 : CertTree := (.advance 4 6 t227886)
theorem t224679_ok : checkTreeNode 11 72 15 [5,1,0,8,4,11,3,10,7,2] [] [] t224679 = true := by
  dsimp only [t224679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227886_ok]
  decide +kernel
def t224678 : CertTree := (.branch false t227884 [(2,t227885)])
theorem t224678_ok : checkTreeNode 11 72 15 [5,1,0,7,4,9,3,14,8,2] [] [] t224678 = true := by
  dsimp only [t224678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227884_ok,t227885_ok]
  decide +kernel
def t224677 : CertTree := (.conflictDup 0 3 3 6)
theorem t224677_ok : checkTreeNode 11 72 15 [5,1,14,7,4,9,3,0,8,2] [] [] t224677 = true := by
  decide +kernel
def t224676 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224676_ok : checkTreeNode 11 72 15 [5,1,0,7,4,9,3,0,8,2] [14] [] t224676 = true := by
  decide +kernel
def t217398 : CertTree := (.conflictDup 3 6 7 10)
theorem t217398_ok : checkTreeNode 11 72 14 [5,1,0,10,4,8,3,13,7,2] [] [] t217398 = true := by
  decide +kernel
def t217397 : CertTree := (.conflictDup 1 3 3 5)
theorem t217397_ok : checkTreeNode 11 72 14 [5,1,13,10,4,8,3,0,7,2] [] [] t217397 = true := by
  decide +kernel
def t217396 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t217396_ok : checkTreeNode 11 72 14 [5,1,0,10,4,8,3,0,7,2] [13] [] t217396 = true := by
  decide +kernel
def t217395 : CertTree := (.advance 5 7 t224679)
theorem t217395_ok : checkTreeNode 11 72 14 [5,1,0,8,4,11,3,10,7,2] [] [] t217395 = true := by
  dsimp only [t217395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224679_ok]
  decide +kernel
def t217394 : CertTree := (.conflictDup 2 5 7 10)
theorem t217394_ok : checkTreeNode 11 72 14 [5,1,10,8,4,0,3,13,7,2] [] [] t217394 = true := by
  decide +kernel
def t217393 : CertTree := (.conflictDup 0 3 5 7)
theorem t217393_ok : checkTreeNode 11 72 14 [5,1,10,8,4,13,3,0,7,2] [] [] t217393 = true := by
  decide +kernel
def t217392 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t217392_ok : checkTreeNode 11 72 14 [5,1,10,8,4,0,3,0,7,2] [13] [] t217392 = true := by
  decide +kernel
def t217391 : CertTree := (.conflictDup 5 7 7 9)
theorem t217391_ok : checkTreeNode 11 72 14 [5,1,0,8,4,13,3,7,9,2] [] [] t217391 = true := by
  decide +kernel
def t217390 : CertTree := (.conflictDup 2 4 6 10)
theorem t217390_ok : checkTreeNode 11 72 14 [5,1,13,8,4,0,3,7,9,2] [] [] t217390 = true := by
  decide +kernel
def t217389 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217389_ok : checkTreeNode 11 72 14 [5,1,0,8,4,0,3,7,9,2] [13] [] t217389 = true := by
  decide +kernel
def t217388 : CertTree := (.conflictDup 4 6 7 9)
theorem t217388_ok : checkTreeNode 11 72 14 [5,1,0,7,4,13,3,9,8,2] [] [] t217388 = true := by
  decide +kernel
def t217387 : CertTree := (.conflictDup 0 3 7 10)
theorem t217387_ok : checkTreeNode 11 72 14 [5,1,13,7,4,0,3,9,8,2] [] [] t217387 = true := by
  decide +kernel
def t217386 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217386_ok : checkTreeNode 11 72 14 [5,1,0,7,4,0,3,9,8,2] [13] [] t217386 = true := by
  decide +kernel
def t217385 : CertTree := (.branch false t224676 [(2,t224677),(7,t224678)])
theorem t217385_ok : checkTreeNode 11 72 14 [5,1,0,7,4,9,3,0,8,2] [] [] t217385 = true := by
  dsimp only [t217385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224676_ok,t224677_ok,t224678_ok]
  decide +kernel
def t202690 : CertTree := (.conflictDup 4 6 7 9)
theorem t202690_ok : checkTreeNode 11 72 13 [8,1,0,6,4,12,3,11,5,2] [] [] t202690 = true := by
  decide +kernel
def t202689 : CertTree := (.conflictDup 2 4 7 10)
theorem t202689_ok : checkTreeNode 11 72 13 [8,1,12,6,4,0,3,11,5,2] [] [] t202689 = true := by
  decide +kernel
def t202688 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202688_ok : checkTreeNode 11 72 13 [8,1,0,6,4,0,3,11,5,2] [12] [] t202688 = true := by
  decide +kernel
def t202687 : CertTree := (.conflictDup 4 6 6 8)
theorem t202687_ok : checkTreeNode 11 72 13 [8,1,0,6,4,11,3,12,5,2] [] [] t202687 = true := by
  decide +kernel
def t202686 : CertTree := (.conflictDup 2 4 4 7)
theorem t202686_ok : checkTreeNode 11 72 13 [8,1,12,6,4,11,3,0,5,2] [] [] t202686 = true := by
  decide +kernel
def t202685 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202685_ok : checkTreeNode 11 72 13 [8,1,0,6,4,11,3,0,5,2] [12] [] t202685 = true := by
  decide +kernel
def t202684 : CertTree := (.conflictDup 3 6 7 10)
theorem t202684_ok : checkTreeNode 11 72 13 [6,1,0,5,4,12,3,11,8,2] [] [] t202684 = true := by
  decide +kernel
def t202683 : CertTree := (.conflictDup 2 5 7 10)
theorem t202683_ok : checkTreeNode 11 72 13 [6,1,12,5,4,0,3,11,8,2] [] [] t202683 = true := by
  decide +kernel
def t202682 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202682_ok : checkTreeNode 11 72 13 [6,1,0,5,4,0,3,11,8,2] [12] [] t202682 = true := by
  decide +kernel
def t202681 : CertTree := (.conflictDup 3 6 7 9)
theorem t202681_ok : checkTreeNode 11 72 13 [6,1,0,5,4,11,3,12,8,2] [] [] t202681 = true := by
  decide +kernel
def t202680 : CertTree := (.conflictDup 1 4 4 7)
theorem t202680_ok : checkTreeNode 11 72 13 [6,1,12,5,4,11,3,0,8,2] [] [] t202680 = true := by
  decide +kernel
def t202679 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202679_ok : checkTreeNode 11 72 13 [6,1,0,5,4,11,3,0,8,2] [12] [] t202679 = true := by
  decide +kernel
def t202678 : CertTree := (.conflictDup 5 7 7 9)
theorem t202678_ok : checkTreeNode 11 72 13 [5,1,0,10,4,12,3,8,7,2] [] [] t202678 = true := by
  decide +kernel
def t202677 : CertTree := (.conflictDup 0 3 6 9)
theorem t202677_ok : checkTreeNode 11 72 13 [5,1,12,10,4,0,3,8,7,2] [] [] t202677 = true := by
  decide +kernel
def t202676 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202676_ok : checkTreeNode 11 72 13 [5,1,0,10,4,0,3,8,7,2] [12] [] t202676 = true := by
  decide +kernel
def t202675 : CertTree := (.branch false t217396 [(2,t217397),(7,t217398)])
theorem t202675_ok : checkTreeNode 11 72 13 [5,1,0,10,4,8,3,0,7,2] [] [] t202675 = true := by
  dsimp only [t202675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217396_ok,t217397_ok,t217398_ok]
  decide +kernel
def t202674 : CertTree := (.advance 6 8 t217395)
theorem t202674_ok : checkTreeNode 11 72 13 [5,1,0,8,4,11,3,10,7,2] [] [] t202674 = true := by
  dsimp only [t202674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217395_ok]
  decide +kernel
def t202673 : CertTree := (.branch false t217392 [(5,t217393),(7,t217394)])
theorem t202673_ok : checkTreeNode 11 72 13 [5,1,10,8,4,0,3,0,7,2] [] [] t202673 = true := by
  dsimp only [t202673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217392_ok,t217393_ok,t217394_ok]
  decide +kernel
def t202672 : CertTree := (.branch false t217389 [(2,t217390),(5,t217391)])
theorem t202672_ok : checkTreeNode 11 72 13 [5,1,0,8,4,0,3,7,9,2] [] [] t202672 = true := by
  dsimp only [t202672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217389_ok,t217390_ok,t217391_ok]
  decide +kernel
def t202671 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t202671_ok : checkTreeNode 11 72 13 [5,1,8,0,4,12,3,7,11,2] [] [] t202671 = true := by
  decide +kernel
def t202670 : CertTree := (.conflictDup 2 4 7 10)
theorem t202670_ok : checkTreeNode 11 72 13 [5,1,8,12,4,0,3,7,11,2] [] [] t202670 = true := by
  decide +kernel
def t202669 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202669_ok : checkTreeNode 11 72 13 [5,1,8,0,4,0,3,7,11,2] [12] [] t202669 = true := by
  decide +kernel
def t202668 : CertTree := (.branch false t217386 [(2,t217387),(5,t217388)])
theorem t202668_ok : checkTreeNode 11 72 13 [5,1,0,7,4,0,3,9,8,2] [] [] t202668 = true := by
  dsimp only [t202668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217386_ok,t217387_ok,t217388_ok]
  decide +kernel
def t202667 : CertTree := (.advance 4 6 t217385)
theorem t202667_ok : checkTreeNode 11 72 13 [5,1,0,7,4,9,3,0,8,2] [] [] t202667 = true := by
  dsimp only [t202667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217385_ok]
  decide +kernel
def t176384 : CertTree := (.branch false t202688 [(2,t202689),(5,t202690)])
theorem t176384_ok : checkTreeNode 11 72 12 [8,1,0,6,4,0,3,11,5,2] [] [] t176384 = true := by
  dsimp only [t176384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202688_ok,t202689_ok,t202690_ok]
  decide +kernel
def t176383 : CertTree := (.branch false t202685 [(2,t202686),(7,t202687)])
theorem t176383_ok : checkTreeNode 11 72 12 [8,1,0,6,4,11,3,0,5,2] [] [] t176383 = true := by
  dsimp only [t176383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202685_ok,t202686_ok,t202687_ok]
  decide +kernel
def t176382 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t176382_ok : checkTreeNode 11 72 12 [8,1,11,6,4,0,3,0,5,2] [] [] t176382 = true := by
  decide +kernel
def t176381 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t176381_ok : checkTreeNode 11 72 12 [8,1,0,6,4,0,3,0,5,2] [11] [] t176381 = true := by
  decide +kernel
def t176380 : CertTree := (.conflictDup 4 6 7 9)
theorem t176380_ok : checkTreeNode 11 72 12 [6,1,0,9,4,11,3,5,10,2] [] [] t176380 = true := by
  decide +kernel
def t176379 : CertTree := (.conflictDup 1 3 8 10)
theorem t176379_ok : checkTreeNode 11 72 12 [6,1,11,9,4,0,3,5,10,2] [] [] t176379 = true := by
  decide +kernel
def t176378 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176378_ok : checkTreeNode 11 72 12 [6,1,0,9,4,0,3,5,10,2] [11] [] t176378 = true := by
  decide +kernel
def t176377 : CertTree := (.branch false t202682 [(2,t202683),(5,t202684)])
theorem t176377_ok : checkTreeNode 11 72 12 [6,1,0,5,4,0,3,11,8,2] [] [] t176377 = true := by
  dsimp only [t176377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202682_ok,t202683_ok,t202684_ok]
  decide +kernel
def t176376 : CertTree := (.branch false t202679 [(2,t202680),(7,t202681)])
theorem t176376_ok : checkTreeNode 11 72 12 [6,1,0,5,4,11,3,0,8,2] [] [] t176376 = true := by
  dsimp only [t176376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202679_ok,t202680_ok,t202681_ok]
  decide +kernel
def t176375 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t176375_ok : checkTreeNode 11 72 12 [6,1,11,5,4,0,3,0,8,2] [] [] t176375 = true := by
  decide +kernel
def t176374 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t176374_ok : checkTreeNode 11 72 12 [6,1,0,5,4,0,3,0,8,2] [11] [] t176374 = true := by
  decide +kernel
def t176373 : CertTree := (.branch false t202676 [(2,t202677),(5,t202678)])
theorem t176373_ok : checkTreeNode 11 72 12 [5,1,0,10,4,0,3,8,7,2] [] [] t176373 = true := by
  dsimp only [t176373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202676_ok,t202677_ok,t202678_ok]
  decide +kernel
def t176372 : CertTree := (.advance 4 6 t202675)
theorem t176372_ok : checkTreeNode 11 72 12 [5,1,0,10,4,8,3,0,7,2] [] [] t176372 = true := by
  dsimp only [t176372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202675_ok]
  decide +kernel
def t176371 : CertTree := (.advance 3 5 t202674)
theorem t176371_ok : checkTreeNode 11 72 12 [5,1,0,8,4,11,3,10,7,2] [] [] t176371 = true := by
  dsimp only [t176371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202674_ok]
  decide +kernel
def t176370 : CertTree := (.conflictDup 2 4 7 10)
theorem t176370_ok : checkTreeNode 11 72 12 [5,1,11,8,4,0,3,10,7,2] [] [] t176370 = true := by
  decide +kernel
def t176369 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176369_ok : checkTreeNode 11 72 12 [5,1,0,8,4,0,3,10,7,2] [11] [] t176369 = true := by
  decide +kernel
def t176368 : CertTree := (.conflictDup 4 6 6 8)
theorem t176368_ok : checkTreeNode 11 72 12 [5,1,0,8,4,10,3,11,7,2] [] [] t176368 = true := by
  decide +kernel
def t176367 : CertTree := (.conflictDup 0 3 4 7)
theorem t176367_ok : checkTreeNode 11 72 12 [5,1,11,8,4,10,3,0,7,2] [] [] t176367 = true := by
  decide +kernel
def t176366 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176366_ok : checkTreeNode 11 72 12 [5,1,0,8,4,10,3,0,7,2] [11] [] t176366 = true := by
  decide +kernel
def t176365 : CertTree := (.advance 3 5 t202673)
theorem t176365_ok : checkTreeNode 11 72 12 [5,1,10,8,4,0,3,0,7,2] [] [] t176365 = true := by
  dsimp only [t176365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202673_ok]
  decide +kernel
def t176364 : CertTree := (.advance 3 5 t202672)
theorem t176364_ok : checkTreeNode 11 72 12 [5,1,0,8,4,0,3,7,9,2] [] [] t176364 = true := by
  dsimp only [t176364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202672_ok]
  decide +kernel
def t176363 : CertTree := (.branch false t202669 [(3,t202670),(5,t202671)])
theorem t176363_ok : checkTreeNode 11 72 12 [5,1,8,0,4,0,3,7,11,2] [] [] t176363 = true := by
  dsimp only [t176363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202669_ok,t202670_ok,t202671_ok]
  decide +kernel
def t176362 : CertTree := (.conflictDup 0 3 5 7)
theorem t176362_ok : checkTreeNode 11 72 12 [5,1,8,0,4,11,3,7,0,2] [] [] t176362 = true := by
  decide +kernel
def t176361 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t176361_ok : checkTreeNode 11 72 12 [5,1,8,11,4,0,3,7,0,2] [] [] t176361 = true := by
  decide +kernel
def t176360 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t176360_ok : checkTreeNode 11 72 12 [5,1,8,0,4,0,3,7,0,2] [11] [] t176360 = true := by
  decide +kernel
def t176359 : CertTree := (.advance 6 8 t202668)
theorem t176359_ok : checkTreeNode 11 72 12 [5,1,0,7,4,0,3,9,8,2] [] [] t176359 = true := by
  dsimp only [t176359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202668_ok]
  decide +kernel
def t176358 : CertTree := (.advance 5 7 t202667)
theorem t176358_ok : checkTreeNode 11 72 12 [5,1,0,7,4,9,3,0,8,2] [] [] t176358 = true := by
  dsimp only [t176358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202667_ok]
  decide +kernel
def t141918 : CertTree := (.branch false t176381 [(2,t176382),(5,t176383),(7,t176384)])
theorem t141918_ok : checkTreeNode 11 72 11 [8,1,0,6,4,0,3,0,5,2] [] [] t141918 = true := by
  dsimp only [t141918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176381_ok,t176382_ok,t176383_ok,t176384_ok]
  decide +kernel
def t141917 : CertTree := (.conflictDup 4 6 7 9)
theorem t141917_ok : checkTreeNode 11 72 11 [6,1,0,0,4,10,3,5,9,2] [] [] t141917 = true := by
  decide +kernel
def t141916 : CertTree := (.conflictDup 3 5 7 9)
theorem t141916_ok : checkTreeNode 11 72 11 [6,1,0,10,4,0,3,5,9,2] [] [] t141916 = true := by
  decide +kernel
def t141915 : CertTree := (.conflictDup 1 3 8 10)
theorem t141915_ok : checkTreeNode 11 72 11 [6,1,10,0,4,0,3,5,9,2] [] [] t141915 = true := by
  decide +kernel
def t141914 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141914_ok : checkTreeNode 11 72 11 [6,1,0,0,4,0,3,5,9,2] [10] [] t141914 = true := by
  decide +kernel
def t141913 : CertTree := (.branch false t176378 [(2,t176379),(5,t176380)])
theorem t141913_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,3,5,10,2] [] [] t141913 = true := by
  dsimp only [t141913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176378_ok,t176379_ok,t176380_ok]
  decide +kernel
def t141912 : CertTree := (.conflictDup 3 5 5 7)
theorem t141912_ok : checkTreeNode 11 72 11 [6,1,0,9,4,10,3,5,0,2] [] [] t141912 = true := by
  decide +kernel
def t141911 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t141911_ok : checkTreeNode 11 72 11 [6,1,10,9,4,0,3,5,0,2] [] [] t141911 = true := by
  decide +kernel
def t141910 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141910_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,3,5,0,2] [10] [] t141910 = true := by
  decide +kernel
def t141909 : CertTree := (.branch false t176374 [(2,t176375),(5,t176376),(7,t176377)])
theorem t141909_ok : checkTreeNode 11 72 11 [6,1,0,5,4,0,3,0,8,2] [] [] t141909 = true := by
  dsimp only [t141909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176374_ok,t176375_ok,t176376_ok,t176377_ok]
  decide +kernel
def t141908 : CertTree := (.conflictDup 0 3 6 8)
theorem t141908_ok : checkTreeNode 11 72 11 [7,1,5,0,4,0,3,10,9,2] [] [] t141908 = true := by
  decide +kernel
def t141907 : CertTree := (.conflictDup 0 3 5 7)
theorem t141907_ok : checkTreeNode 11 72 11 [7,1,5,0,4,10,3,0,9,2] [] [] t141907 = true := by
  decide +kernel
def t141906 : CertTree := (.dual 9 [(1,p 0x2a520e3c73143188),(1,p 0x1321071e398a)] [])
theorem t141906_ok : checkTreeNode 11 72 11 [7,1,5,10,4,0,3,0,9,2] [] [] t141906 = true := by
  decide +kernel
def t141905 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t141905_ok : checkTreeNode 11 72 11 [7,1,5,0,4,0,3,0,9,2] [10] [] t141905 = true := by
  decide +kernel
def t141904 : CertTree := (.conflictDup 4 7 7 10)
theorem t141904_ok : checkTreeNode 11 72 11 [5,1,0,0,4,10,3,8,7,2] [] [] t141904 = true := by
  decide +kernel
def t141903 : CertTree := (.advance 6 8 t176373)
theorem t141903_ok : checkTreeNode 11 72 11 [5,1,0,10,4,0,3,8,7,2] [] [] t141903 = true := by
  dsimp only [t141903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176373_ok]
  decide +kernel
def t141902 : CertTree := (.conflictDup 1 3 6 8)
theorem t141902_ok : checkTreeNode 11 72 11 [5,1,10,0,4,0,3,8,7,2] [] [] t141902 = true := by
  decide +kernel
def t141901 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141901_ok : checkTreeNode 11 72 11 [5,1,0,0,4,0,3,8,7,2] [10] [] t141901 = true := by
  decide +kernel
def t141900 : CertTree := (.dual 11 [(1,p 0xd24418818c2),(2,p 0xb1c318818c2)] [])
theorem t141900_ok : checkTreeNode 11 72 11 [5,1,0,0,4,8,3,10,7,2] [] [] t141900 = true := by
  decide +kernel
def t141899 : CertTree := (.advance 5 7 t176372)
theorem t141899_ok : checkTreeNode 11 72 11 [5,1,0,10,4,8,3,0,7,2] [] [] t141899 = true := by
  dsimp only [t141899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176372_ok]
  decide +kernel
def t141898 : CertTree := (.conflictDup 1 3 5 7)
theorem t141898_ok : checkTreeNode 11 72 11 [5,1,10,0,4,8,3,0,7,2] [] [] t141898 = true := by
  decide +kernel
def t141897 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t141897_ok : checkTreeNode 11 72 11 [5,1,0,0,4,8,3,0,7,2] [10] [] t141897 = true := by
  decide +kernel
def t141896 : CertTree := (.branch false t176369 [(2,t176370),(5,t176371)])
theorem t141896_ok : checkTreeNode 11 72 11 [5,1,0,8,4,0,3,10,7,2] [] [] t141896 = true := by
  dsimp only [t141896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176369_ok,t176370_ok,t176371_ok]
  decide +kernel
def t141895 : CertTree := (.branch false t176366 [(2,t176367),(7,t176368)])
theorem t141895_ok : checkTreeNode 11 72 11 [5,1,0,8,4,10,3,0,7,2] [] [] t141895 = true := by
  dsimp only [t141895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176366_ok,t176367_ok,t176368_ok]
  decide +kernel
def t141894 : CertTree := (.advance 1 3 t176365)
theorem t141894_ok : checkTreeNode 11 72 11 [5,1,10,8,4,0,3,0,7,2] [] [] t141894 = true := by
  dsimp only [t141894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176365_ok]
  decide +kernel
def t141893 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t141893_ok : checkTreeNode 11 72 11 [5,1,0,8,4,0,3,0,7,2] [10] [] t141893 = true := by
  decide +kernel
def t141892 : CertTree := (.advance 8 10 t176364)
theorem t141892_ok : checkTreeNode 11 72 11 [5,1,0,8,4,0,3,7,9,2] [] [] t141892 = true := by
  dsimp only [t141892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176364_ok]
  decide +kernel
def t141891 : CertTree := (.branch false t176360 [(3,t176361),(5,t176362),(8,t176363)])
theorem t141891_ok : checkTreeNode 11 72 11 [5,1,8,0,4,0,3,7,0,2] [] [] t141891 = true := by
  dsimp only [t141891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176360_ok,t176361_ok,t176362_ok,t176363_ok]
  decide +kernel
def t141890 : CertTree := (.advance 3 5 t176359)
theorem t141890_ok : checkTreeNode 11 72 11 [5,1,0,7,4,0,3,9,8,2] [] [] t141890 = true := by
  dsimp only [t141890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176359_ok]
  decide +kernel
def t141889 : CertTree := (.advance 3 5 t176358)
theorem t141889_ok : checkTreeNode 11 72 11 [5,1,0,7,4,9,3,0,8,2] [] [] t141889 = true := by
  dsimp only [t141889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176358_ok]
  decide +kernel
def t141888 : CertTree := (.conflictDup 0 3 6 8)
theorem t141888_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,3,10,9,2] [] [] t141888 = true := by
  decide +kernel
def t141887 : CertTree := (.conflictDup 0 3 5 7)
theorem t141887_ok : checkTreeNode 11 72 11 [5,1,7,0,4,10,3,0,9,2] [] [] t141887 = true := by
  decide +kernel
def t141886 : CertTree := (.dual 9 [(1,p 0x2a520e3c73143188),(1,p 0x1321071e398a)] [])
theorem t141886_ok : checkTreeNode 11 72 11 [5,1,7,10,4,0,3,0,9,2] [] [] t141886 = true := by
  decide +kernel
def t141885 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t141885_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,3,0,9,2] [10] [] t141885 = true := by
  decide +kernel
def t141884 : CertTree := (.conflictDup 6 8 8 10)
theorem t141884_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,3,9,10,2] [] [] t141884 = true := by
  decide +kernel
def t141883 : CertTree := (.conflictDup 0 3 5 7)
theorem t141883_ok : checkTreeNode 11 72 11 [5,1,7,0,4,10,3,9,0,2] [] [] t141883 = true := by
  decide +kernel
def t141882 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t141882_ok : checkTreeNode 11 72 11 [5,1,7,10,4,0,3,9,0,2] [] [] t141882 = true := by
  decide +kernel
def t141881 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141881_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,3,9,0,2] [10] [] t141881 = true := by
  decide +kernel
def t102480 : CertTree := (.advance 3 5 t141918)
theorem t102480_ok : checkTreeNode 11 72 10 [8,1,0,6,4,0,3,0,5,2] [] [] t102480 = true := by
  dsimp only [t102480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141918_ok]
  decide +kernel
def t102479 : CertTree := (.branch false t141914 [(2,t141915),(3,t141916),(5,t141917)])
theorem t102479_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,3,5,9,2] [] [] t102479 = true := by
  dsimp only [t102479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141914_ok,t141915_ok,t141916_ok,t141917_ok]
  decide +kernel
def t102478 : CertTree := (.dual 11 [(1,p 0x2a5250292712930f2c518820c2),(1,p 0x15252812938b1c318818c2)] [])
theorem t102478_ok : checkTreeNode 11 72 10 [6,1,0,0,4,9,3,5,0,2] [] [] t102478 = true := by
  decide +kernel
def t102477 : CertTree := (.branch false t141910 [(2,t141911),(5,t141912),(8,t141913)])
theorem t102477_ok : checkTreeNode 11 72 10 [6,1,0,9,4,0,3,5,0,2] [] [] t102477 = true := by
  dsimp only [t102477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141910_ok,t141911_ok,t141912_ok,t141913_ok]
  decide +kernel
def t102476 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e44831458a41852082102),(556,p 0x2a5250292722418a2c420c2104)] [])
theorem t102476_ok : checkTreeNode 11 72 10 [6,1,9,0,4,0,3,5,0,2] [] [] t102476 = true := by
  decide +kernel
def t102475 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t102475_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,3,5,0,2] [9] [] t102475 = true := by
  decide +kernel
def t102474 : CertTree := (.advance 8 10 t141909)
theorem t102474_ok : checkTreeNode 11 72 10 [6,1,0,5,4,0,3,0,8,2] [] [] t102474 = true := by
  dsimp only [t102474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141909_ok]
  decide +kernel
def t102473 : CertTree := (.branch false t141905 [(3,t141906),(5,t141907),(7,t141908)])
theorem t102473_ok : checkTreeNode 11 72 10 [7,1,5,0,4,0,3,0,9,2] [] [] t102473 = true := by
  dsimp only [t102473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141905_ok,t141906_ok,t141907_ok,t141908_ok]
  decide +kernel
def t102472 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t102472_ok : checkTreeNode 11 72 10 [7,1,5,0,4,0,3,9,0,2] [] [] t102472 = true := by
  decide +kernel
def t102471 : CertTree := (.conflictDup 0 3 4 6)
theorem t102471_ok : checkTreeNode 11 72 10 [7,1,5,0,4,9,3,0,0,2] [] [] t102471 = true := by
  decide +kernel
def t102470 : CertTree := (.conflictDup 0 3 3 5)
theorem t102470_ok : checkTreeNode 11 72 10 [7,1,5,9,4,0,3,0,0,2] [] [] t102470 = true := by
  decide +kernel
def t102469 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t102469_ok : checkTreeNode 11 72 10 [7,1,5,0,4,0,3,0,0,2] [9] [] t102469 = true := by
  decide +kernel
def t102468 : CertTree := (.branch false t141901 [(2,t141902),(3,t141903),(5,t141904)])
theorem t102468_ok : checkTreeNode 11 72 10 [5,1,0,0,4,0,3,8,7,2] [] [] t102468 = true := by
  dsimp only [t102468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141901_ok,t141902_ok,t141903_ok,t141904_ok]
  decide +kernel
def t102467 : CertTree := (.branch false t141897 [(2,t141898),(3,t141899),(7,t141900)])
theorem t102467_ok : checkTreeNode 11 72 10 [5,1,0,0,4,8,3,0,7,2] [] [] t102467 = true := by
  dsimp only [t102467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141897_ok,t141898_ok,t141899_ok,t141900_ok]
  decide +kernel
def t102466 : CertTree := (.branch false t141893 [(2,t141894),(5,t141895),(7,t141896)])
theorem t102466_ok : checkTreeNode 11 72 10 [5,1,0,8,4,0,3,0,7,2] [] [] t102466 = true := by
  dsimp only [t102466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141893_ok,t141894_ok,t141895_ok,t141896_ok]
  decide +kernel
def t102465 : CertTree := (.conflictDup 5 7 8 10)
theorem t102465_ok : checkTreeNode 11 72 10 [5,1,0,0,4,8,3,7,9,2] [] [] t102465 = true := by
  decide +kernel
def t102464 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t102464_ok : checkTreeNode 11 72 10 [5,1,0,9,4,8,3,7,0,2] [] [] t102464 = true := by
  decide +kernel
def t102463 : CertTree := (.conflictDup 1 3 6 8)
theorem t102463_ok : checkTreeNode 11 72 10 [5,1,9,0,4,8,3,7,0,2] [] [] t102463 = true := by
  decide +kernel
def t102462 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102462_ok : checkTreeNode 11 72 10 [5,1,0,0,4,8,3,7,0,2] [9] [] t102462 = true := by
  decide +kernel
def t102461 : CertTree := (.advance 6 8 t141892)
theorem t102461_ok : checkTreeNode 11 72 10 [5,1,0,8,4,0,3,7,9,2] [] [] t102461 = true := by
  dsimp only [t102461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141892_ok]
  decide +kernel
def t102460 : CertTree := (.conflictDup 3 5 5 7)
theorem t102460_ok : checkTreeNode 11 72 10 [5,1,0,8,4,9,3,7,0,2] [] [] t102460 = true := by
  decide +kernel
def t102459 : CertTree := (.conflictDup 1 3 6 8)
theorem t102459_ok : checkTreeNode 11 72 10 [5,1,9,8,4,0,3,7,0,2] [] [] t102459 = true := by
  decide +kernel
def t102458 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102458_ok : checkTreeNode 11 72 10 [5,1,0,8,4,0,3,7,0,2] [9] [] t102458 = true := by
  decide +kernel
def t102457 : CertTree := (.advance 6 8 t141891)
theorem t102457_ok : checkTreeNode 11 72 10 [5,1,8,0,4,0,3,7,0,2] [] [] t102457 = true := by
  dsimp only [t102457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141891_ok]
  decide +kernel
def t102456 : CertTree := (.conflictDup 4 6 8 10)
theorem t102456_ok : checkTreeNode 11 72 10 [5,1,0,8,4,7,3,0,9,2] [] [] t102456 = true := by
  decide +kernel
def t102455 : CertTree := (.conflictDup 3 5 6 8)
theorem t102455_ok : checkTreeNode 11 72 10 [5,1,0,8,4,7,3,9,0,2] [] [] t102455 = true := by
  decide +kernel
def t102454 : CertTree := (.conflictDup 1 3 5 7)
theorem t102454_ok : checkTreeNode 11 72 10 [5,1,9,8,4,7,3,0,0,2] [] [] t102454 = true := by
  decide +kernel
def t102453 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t102453_ok : checkTreeNode 11 72 10 [5,1,0,8,4,7,3,0,0,2] [9] [] t102453 = true := by
  decide +kernel
def t102452 : CertTree := (.advance 8 10 t141890)
theorem t102452_ok : checkTreeNode 11 72 10 [5,1,0,7,4,0,3,9,8,2] [] [] t102452 = true := by
  dsimp only [t102452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141890_ok]
  decide +kernel
def t102451 : CertTree := (.advance 8 10 t141889)
theorem t102451_ok : checkTreeNode 11 72 10 [5,1,0,7,4,9,3,0,8,2] [] [] t102451 = true := by
  dsimp only [t102451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141889_ok]
  decide +kernel
def t102450 : CertTree := (.conflictDup 1 3 8 10)
theorem t102450_ok : checkTreeNode 11 72 10 [5,1,9,7,4,0,3,0,8,2] [] [] t102450 = true := by
  decide +kernel
def t102449 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t102449_ok : checkTreeNode 11 72 10 [5,1,0,7,4,0,3,0,8,2] [9] [] t102449 = true := by
  decide +kernel
def t102448 : CertTree := (.branch false t141885 [(3,t141886),(5,t141887),(7,t141888)])
theorem t102448_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,3,0,9,2] [] [] t102448 = true := by
  dsimp only [t102448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141885_ok,t141886_ok,t141887_ok,t141888_ok]
  decide +kernel
def t102447 : CertTree := (.branch false t141881 [(3,t141882),(5,t141883),(8,t141884)])
theorem t102447_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,3,9,0,2] [] [] t102447 = true := by
  dsimp only [t102447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141881_ok,t141882_ok,t141883_ok,t141884_ok]
  decide +kernel
def t102446 : CertTree := (.conflictDup 0 3 4 6)
theorem t102446_ok : checkTreeNode 11 72 10 [5,1,7,0,4,9,3,0,0,2] [] [] t102446 = true := by
  decide +kernel
def t102445 : CertTree := (.conflictDup 0 3 3 5)
theorem t102445_ok : checkTreeNode 11 72 10 [5,1,7,9,4,0,3,0,0,2] [] [] t102445 = true := by
  decide +kernel
def t102444 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t102444_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,3,0,0,2] [9] [] t102444 = true := by
  decide +kernel
def t63357 : CertTree := (.dual 9 [(1,p 0x88e628631058a3107),(1,p 0x3c63143863105),(2,p 0x5)] [])
theorem t63357_ok : checkTreeNode 11 72 9 [0,1,0,6,4,0,3,8,5,2] [] [] t63357 = true := by
  decide +kernel
def t63356 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t63356_ok : checkTreeNode 11 72 9 [0,1,0,6,4,8,3,0,5,2] [] [] t63356 = true := by
  decide +kernel
def t63355 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63355_ok : checkTreeNode 11 72 9 [0,1,8,6,4,0,3,0,5,2] [] [] t63355 = true := by
  decide +kernel
def t63354 : CertTree := (.advance 0 2 t102480)
theorem t63354_ok : checkTreeNode 11 72 9 [8,1,0,6,4,0,3,0,5,2] [] [] t63354 = true := by
  dsimp only [t63354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102480_ok]
  decide +kernel
def t63353 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63353_ok : checkTreeNode 11 72 9 [0,1,0,6,4,0,3,0,5,2] [8] [] t63353 = true := by
  decide +kernel
def t63352 : CertTree := (.branch false t102475 [(2,t102476),(3,t102477),(5,t102478),(8,t102479)])
theorem t63352_ok : checkTreeNode 11 72 9 [6,1,0,0,4,0,3,5,0,2] [] [] t63352 = true := by
  dsimp only [t63352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102475_ok,t102476_ok,t102477_ok,t102478_ok,t102479_ok]
  decide +kernel
def t63351 : CertTree := (.advance 3 5 t102474)
theorem t63351_ok : checkTreeNode 11 72 9 [6,1,0,5,4,0,3,0,8,2] [] [] t63351 = true := by
  dsimp only [t63351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102474_ok]
  decide +kernel
def t63350 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44831439882c518820c2),(1,p 0x5252)] [])
theorem t63350_ok : checkTreeNode 11 72 9 [6,1,0,5,4,0,3,8,0,2] [] [] t63350 = true := by
  decide +kernel
def t63349 : CertTree := (.dual 9997 [(476,p 0x555290714830941442083c718828c2),(476,p 0x2aa948389418420a2c518820c2),(2381,p 0x4a52)] [])
theorem t63349_ok : checkTreeNode 11 72 9 [6,1,0,5,4,8,3,0,0,2] [] [] t63349 = true := by
  decide +kernel
def t63348 : CertTree := (.conflictDup 1 3 3 5)
theorem t63348_ok : checkTreeNode 11 72 9 [6,1,8,5,4,0,3,0,0,2] [] [] t63348 = true := by
  decide +kernel
def t63347 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t63347_ok : checkTreeNode 11 72 9 [6,1,0,5,4,0,3,0,0,2] [8] [] t63347 = true := by
  decide +kernel
def t63346 : CertTree := (.dual 10002 [(1667,p 0x78e628b14830a4107),(2500,p 0xc6305)] [])
theorem t63346_ok : checkTreeNode 11 72 9 [0,1,5,0,4,0,3,8,7,2] [] [] t63346 = true := by
  decide +kernel
def t63345 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t63345_ok : checkTreeNode 11 72 9 [0,1,5,0,4,8,3,0,7,2] [] [] t63345 = true := by
  decide +kernel
def t63344 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63344_ok : checkTreeNode 11 72 9 [0,1,5,8,4,0,3,0,7,2] [] [] t63344 = true := by
  decide +kernel
def t63343 : CertTree := (.conflictDup 0 2 8 10)
theorem t63343_ok : checkTreeNode 11 72 9 [8,1,5,0,4,0,3,0,7,2] [] [] t63343 = true := by
  decide +kernel
def t63342 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t63342_ok : checkTreeNode 11 72 9 [0,1,5,0,4,0,3,0,7,2] [8] [] t63342 = true := by
  decide +kernel
def t63341 : CertTree := (.branch false t102469 [(3,t102470),(5,t102471),(7,t102472),(8,t102473)])
theorem t63341_ok : checkTreeNode 11 72 9 [7,1,5,0,4,0,3,0,0,2] [] [] t63341 = true := by
  dsimp only [t63341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102469_ok,t102470_ok,t102471_ok,t102472_ok,t102473_ok]
  decide +kernel
def t63340 : CertTree := (.advance 8 10 t102468)
theorem t63340_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,3,8,7,2] [] [] t63340 = true := by
  dsimp only [t63340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102468_ok]
  decide +kernel
def t63339 : CertTree := (.advance 8 10 t102467)
theorem t63339_ok : checkTreeNode 11 72 9 [5,1,0,0,4,8,3,0,7,2] [] [] t63339 = true := by
  dsimp only [t63339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102467_ok]
  decide +kernel
def t63338 : CertTree := (.advance 8 10 t102466)
theorem t63338_ok : checkTreeNode 11 72 9 [5,1,0,8,4,0,3,0,7,2] [] [] t63338 = true := by
  dsimp only [t63338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102466_ok]
  decide +kernel
def t63337 : CertTree := (.conflictDup 1 3 8 10)
theorem t63337_ok : checkTreeNode 11 72 9 [5,1,8,0,4,0,3,0,7,2] [] [] t63337 = true := by
  decide +kernel
def t63336 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t63336_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,3,0,7,2] [8] [] t63336 = true := by
  decide +kernel
def t63335 : CertTree := (.conflictDup 6 8 8 10)
theorem t63335_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,3,7,8,2] [] [] t63335 = true := by
  decide +kernel
def t63334 : CertTree := (.branch false t102462 [(2,t102463),(3,t102464),(8,t102465)])
theorem t63334_ok : checkTreeNode 11 72 9 [5,1,0,0,4,8,3,7,0,2] [] [] t63334 = true := by
  dsimp only [t63334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102462_ok,t102463_ok,t102464_ok,t102465_ok]
  decide +kernel
def t63333 : CertTree := (.branch false t102458 [(2,t102459),(5,t102460),(8,t102461)])
theorem t63333_ok : checkTreeNode 11 72 9 [5,1,0,8,4,0,3,7,0,2] [] [] t63333 = true := by
  dsimp only [t63333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102458_ok,t102459_ok,t102460_ok,t102461_ok]
  decide +kernel
def t63332 : CertTree := (.advance 1 3 t102457)
theorem t63332_ok : checkTreeNode 11 72 9 [5,1,8,0,4,0,3,7,0,2] [] [] t63332 = true := by
  dsimp only [t63332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102457_ok]
  decide +kernel
def t63331 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t63331_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,3,7,0,2] [8] [] t63331 = true := by
  decide +kernel
def t63330 : CertTree := (.conflictDup 5 7 8 10)
theorem t63330_ok : checkTreeNode 11 72 9 [5,1,0,0,4,7,3,0,8,2] [] [] t63330 = true := by
  decide +kernel
def t63329 : CertTree := (.conflictDup 4 6 6 8)
theorem t63329_ok : checkTreeNode 11 72 9 [5,1,0,0,4,7,3,8,0,2] [] [] t63329 = true := by
  decide +kernel
def t63328 : CertTree := (.branch false t102453 [(2,t102454),(7,t102455),(8,t102456)])
theorem t63328_ok : checkTreeNode 11 72 9 [5,1,0,8,4,7,3,0,0,2] [] [] t63328 = true := by
  dsimp only [t63328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102453_ok,t102454_ok,t102455_ok,t102456_ok]
  decide +kernel
def t63327 : CertTree := (.conflictDup 0 3 4 7)
theorem t63327_ok : checkTreeNode 11 72 9 [5,1,8,0,4,7,3,0,0,2] [] [] t63327 = true := by
  decide +kernel
def t63326 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t63326_ok : checkTreeNode 11 72 9 [5,1,0,0,4,7,3,0,0,2] [8] [] t63326 = true := by
  decide +kernel
def t63325 : CertTree := (.branch false t102449 [(2,t102450),(5,t102451),(7,t102452)])
theorem t63325_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,3,0,8,2] [] [] t63325 = true := by
  dsimp only [t63325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102449_ok,t102450_ok,t102451_ok,t102452_ok]
  decide +kernel
def t63324 : CertTree := (.conflictDup 3 5 6 8)
theorem t63324_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,3,8,0,2] [] [] t63324 = true := by
  decide +kernel
def t63323 : CertTree := (.conflictDup 3 5 5 7)
theorem t63323_ok : checkTreeNode 11 72 9 [5,1,0,7,4,8,3,0,0,2] [] [] t63323 = true := by
  decide +kernel
def t63322 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143188),(834,p 0xaaa420e3c73143188),(833,p 0x548420318c)] [])
theorem t63322_ok : checkTreeNode 11 72 9 [5,1,8,7,4,0,3,0,0,2] [] [] t63322 = true := by
  decide +kernel
def t63321 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t63321_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,3,0,0,2] [8] [] t63321 = true := by
  decide +kernel
def t63320 : CertTree := (.branch false t102444 [(3,t102445),(5,t102446),(7,t102447),(8,t102448)])
theorem t63320_ok : checkTreeNode 11 72 9 [5,1,7,0,4,0,3,0,0,2] [] [] t63320 = true := by
  dsimp only [t63320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102444_ok,t102445_ok,t102446_ok,t102447_ok,t102448_ok]
  decide +kernel
def t32328 : CertTree := (.branch false t63353 [(0,t63354),(2,t63355),(5,t63356),(7,t63357)])
theorem t32328_ok : checkTreeNode 11 72 8 [0,1,0,6,4,0,3,0,5,2] [] [] t32328 = true := by
  dsimp only [t32328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63353_ok,t63354_ok,t63355_ok,t63356_ok,t63357_ok]
  decide +kernel
def t32327 : CertTree := (.advance 6 8 t63352)
theorem t32327_ok : checkTreeNode 11 72 8 [6,1,0,0,4,0,3,5,0,2] [] [] t32327 = true := by
  dsimp only [t32327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63352_ok]
  decide +kernel
def t32326 : CertTree := (.branch false t63347 [(2,t63348),(5,t63349),(7,t63350),(8,t63351)])
theorem t32326_ok : checkTreeNode 11 72 8 [6,1,0,5,4,0,3,0,0,2] [] [] t32326 = true := by
  dsimp only [t32326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63347_ok,t63348_ok,t63349_ok,t63350_ok,t63351_ok]
  decide +kernel
def t32325 : CertTree := (.branch false t63342 [(0,t63343),(3,t63344),(5,t63345),(7,t63346)])
theorem t32325_ok : checkTreeNode 11 72 8 [0,1,5,0,4,0,3,0,7,2] [] [] t32325 = true := by
  dsimp only [t32325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63342_ok,t63343_ok,t63344_ok,t63345_ok,t63346_ok]
  decide +kernel
def t32324 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t32324_ok : checkTreeNode 11 72 8 [0,1,5,0,4,0,3,7,0,2] [] [] t32324 = true := by
  decide +kernel
def t32323 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t32323_ok : checkTreeNode 11 72 8 [0,1,5,0,4,7,3,0,0,2] [] [] t32323 = true := by
  decide +kernel
def t32322 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t32322_ok : checkTreeNode 11 72 8 [0,1,5,7,4,0,3,0,0,2] [] [] t32322 = true := by
  decide +kernel
def t32321 : CertTree := (.advance 0 2 t63341)
theorem t32321_ok : checkTreeNode 11 72 8 [7,1,5,0,4,0,3,0,0,2] [] [] t32321 = true := by
  dsimp only [t32321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63341_ok]
  decide +kernel
def t32320 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t32320_ok : checkTreeNode 11 72 8 [0,1,5,0,4,0,3,0,0,2] [7] [] t32320 = true := by
  decide +kernel
def t32319 : CertTree := (.branch false t63336 [(2,t63337),(3,t63338),(5,t63339),(7,t63340)])
theorem t32319_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,3,0,7,2] [] [] t32319 = true := by
  dsimp only [t32319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63336_ok,t63337_ok,t63338_ok,t63339_ok,t63340_ok]
  decide +kernel
def t32318 : CertTree := (.branch false t63331 [(2,t63332),(3,t63333),(5,t63334),(8,t63335)])
theorem t32318_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,3,7,0,2] [] [] t32318 = true := by
  dsimp only [t32318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63331_ok,t63332_ok,t63333_ok,t63334_ok,t63335_ok]
  decide +kernel
def t32317 : CertTree := (.branch false t63326 [(2,t63327),(3,t63328),(7,t63329),(8,t63330)])
theorem t32317_ok : checkTreeNode 11 72 8 [5,1,0,0,4,7,3,0,0,2] [] [] t32317 = true := by
  dsimp only [t32317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63326_ok,t63327_ok,t63328_ok,t63329_ok,t63330_ok]
  decide +kernel
def t32316 : CertTree := (.branch false t63321 [(2,t63322),(5,t63323),(7,t63324),(8,t63325)])
theorem t32316_ok : checkTreeNode 11 72 8 [5,1,0,7,4,0,3,0,0,2] [] [] t32316 = true := by
  dsimp only [t32316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63321_ok,t63322_ok,t63323_ok,t63324_ok,t63325_ok]
  decide +kernel
def t32315 : CertTree := (.advance 1 3 t63320)
theorem t32315_ok : checkTreeNode 11 72 8 [5,1,7,0,4,0,3,0,0,2] [] [] t32315 = true := by
  dsimp only [t32315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63320_ok]
  decide +kernel
def t32314 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t32314_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,3,0,0,2] [7] [] t32314 = true := by
  decide +kernel
def t13680 : CertTree := (.dual 3 [(1,p 0xf18c5163863107)] [])
theorem t13680_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,3,6,5,2] [] [] t13680 = true := by
  decide +kernel
def t13679 : CertTree := (.dual 10000 [(833,p 0x54a41c520c29051e58a3107),(2084,p 0x123863105),(1250,p 0x84205),(833,p 0x3)] [])
theorem t13679_ok : checkTreeNode 11 72 7 [0,1,0,0,4,6,3,0,5,2] [] [] t13679 = true := by
  decide +kernel
def t13678 : CertTree := (.advance 8 10 t32328)
theorem t13678_ok : checkTreeNode 11 72 7 [0,1,0,6,4,0,3,0,5,2] [] [] t13678 = true := by
  dsimp only [t13678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32328_ok]
  decide +kernel
def t13677 : CertTree := (.conflictDup 1 3 8 10)
theorem t13677_ok : checkTreeNode 11 72 7 [0,1,6,0,4,0,3,0,5,2] [] [] t13677 = true := by
  decide +kernel
def t13676 : CertTree := (.conflictDup 0 2 8 10)
theorem t13676_ok : checkTreeNode 11 72 7 [6,1,0,0,4,0,3,0,5,2] [] [] t13676 = true := by
  decide +kernel
def t13675 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13675_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,3,0,5,2] [6] [] t13675 = true := by
  decide +kernel
def t13674 : CertTree := (.conflictDup 6 8 8 10)
theorem t13674_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,3,5,6,2] [] [] t13674 = true := by
  decide +kernel
def t13673 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t13673_ok : checkTreeNode 11 72 7 [0,1,0,0,4,6,3,5,0,2] [] [] t13673 = true := by
  decide +kernel
def t13672 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t13672_ok : checkTreeNode 11 72 7 [0,1,0,6,4,0,3,5,0,2] [] [] t13672 = true := by
  decide +kernel
def t13671 : CertTree := (.dual 7 [(1,p 0xa94940a49c990628b14830a4109)] [])
theorem t13671_ok : checkTreeNode 11 72 7 [0,1,6,0,4,0,3,5,0,2] [] [] t13671 = true := by
  decide +kernel
def t13670 : CertTree := (.advance 0 2 t32327)
theorem t13670_ok : checkTreeNode 11 72 7 [6,1,0,0,4,0,3,5,0,2] [] [] t13670 = true := by
  dsimp only [t13670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32327_ok]
  decide +kernel
def t13669 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e68a310b),(2,p 0x1529281493911cc51a5883109),(2,p 0xa94940f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t13669_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,3,5,0,2] [6] [] t13669 = true := by
  decide +kernel
def t13668 : CertTree := (.dual 10003 [(1429,p 0x54a41c88e628731058a3107),(2857,p 0x5)] [])
theorem t13668_ok : checkTreeNode 11 72 7 [0,1,0,5,4,0,3,0,6,2] [] [] t13668 = true := by
  decide +kernel
def t13667 : CertTree := (.conflictDup 3 5 6 8)
theorem t13667_ok : checkTreeNode 11 72 7 [0,1,0,5,4,0,3,6,0,2] [] [] t13667 = true := by
  decide +kernel
def t13666 : CertTree := (.conflictDup 3 5 5 7)
theorem t13666_ok : checkTreeNode 11 72 7 [0,1,0,5,4,6,3,0,0,2] [] [] t13666 = true := by
  decide +kernel
def t13665 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t13665_ok : checkTreeNode 11 72 7 [0,1,6,5,4,0,3,0,0,2] [] [] t13665 = true := by
  decide +kernel
def t13664 : CertTree := (.advance 0 2 t32326)
theorem t13664_ok : checkTreeNode 11 72 7 [6,1,0,5,4,0,3,0,0,2] [] [] t13664 = true := by
  dsimp only [t13664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32326_ok]
  decide +kernel
def t13663 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731068a310b),(2,p 0x1554a41c88e62863105883109),(2,p 0x2a52103c63143863107),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t13663_ok : checkTreeNode 11 72 7 [0,1,0,5,4,0,3,0,0,2] [6] [] t13663 = true := by
  decide +kernel
def t13662 : CertTree := (.branch false t32320 [(0,t32321),(3,t32322),(5,t32323),(7,t32324),(8,t32325)])
theorem t13662_ok : checkTreeNode 11 72 7 [0,1,5,0,4,0,3,0,0,2] [] [] t13662 = true := by
  dsimp only [t13662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32320_ok,t32321_ok,t32322_ok,t32323_ok,t32324_ok,t32325_ok]
  decide +kernel
def t13661 : CertTree := (.branch false t32314 [(2,t32315),(3,t32316),(5,t32317),(7,t32318),(8,t32319)])
theorem t13661_ok : checkTreeNode 11 72 7 [5,1,0,0,4,0,3,0,0,2] [] [] t13661 = true := by
  dsimp only [t13661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32314_ok,t32315_ok,t32316_ok,t32317_ok,t32318_ok,t32319_ok]
  decide +kernel
def t4457 : CertTree := (.branch false t13675 [(0,t13676),(2,t13677),(3,t13678),(5,t13679),(7,t13680)])
theorem t4457_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,3,0,5,2] [] [] t4457 = true := by
  dsimp only [t4457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13675_ok,t13676_ok,t13677_ok,t13678_ok,t13679_ok,t13680_ok]
  decide +kernel
def t4456 : CertTree := (.branch false t13669 [(0,t13670),(2,t13671),(3,t13672),(5,t13673),(8,t13674)])
theorem t4456_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,3,5,0,2] [] [] t4456 = true := by
  dsimp only [t4456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13669_ok,t13670_ok,t13671_ok,t13672_ok,t13673_ok,t13674_ok]
  decide +kernel
def t4455 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4455_ok : checkTreeNode 11 72 6 [0,1,0,0,4,5,3,0,0,2] [] [] t4455 = true := by
  decide +kernel
def t4454 : CertTree := (.branch false t13663 [(0,t13664),(2,t13665),(5,t13666),(7,t13667),(8,t13668)])
theorem t4454_ok : checkTreeNode 11 72 6 [0,1,0,5,4,0,3,0,0,2] [] [] t4454 = true := by
  dsimp only [t4454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13663_ok,t13664_ok,t13665_ok,t13666_ok,t13667_ok,t13668_ok]
  decide +kernel
def t4453 : CertTree := (.advance 1 3 t13662)
theorem t4453_ok : checkTreeNode 11 72 6 [0,1,5,0,4,0,3,0,0,2] [] [] t4453 = true := by
  dsimp only [t4453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13662_ok]
  decide +kernel
def t4452 : CertTree := (.advance 0 2 t13661)
theorem t4452_ok : checkTreeNode 11 72 6 [5,1,0,0,4,0,3,0,0,2] [] [] t4452 = true := by
  dsimp only [t4452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13661_ok]
  decide +kernel
def t4451 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t4451_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,3,0,0,2] [5] [] t4451 = true := by
  decide +kernel
def t1116 : CertTree := (.branch false t4451 [(0,t4452),(2,t4453),(3,t4454),(5,t4455),(7,t4456),(8,t4457)])
theorem t1116_ok : checkTreeNode 11 72 5 [0,1,0,0,4,0,3,0,0,2] [] [] t1116 = true := by
  dsimp only [t1116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4451_ok,t4452_ok,t4453_ok,t4454_ok,t4455_ok,t4456_ok,t4457_ok]
  decide +kernel
end Pure11L72
