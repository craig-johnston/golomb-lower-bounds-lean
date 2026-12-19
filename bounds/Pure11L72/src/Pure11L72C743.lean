import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229040 : CertTree := (.conflictDup 4 6 7 9)
theorem t229040_ok : checkTreeNode 11 72 17 [1,3,8,6,13,10,5,16,7,2] [] [] t229040 = true := by
  decide +kernel
def t229039 : CertTree := (.dual 1 [] [])
theorem t229039_ok : checkTreeNode 11 72 17 [1,3,8,6,13,10,5,0,7,2] [16] [] t229039 = true := by
  decide +kernel
def t229038 : CertTree := (.conflictDup 2 4 7 9)
theorem t229038_ok : checkTreeNode 11 72 17 [1,3,16,6,8,7,5,13,9,2] [10] [] t229038 = true := by
  decide +kernel
def t229037 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229037_ok : checkTreeNode 11 72 17 [1,3,0,6,8,7,5,13,9,2] [16,10] [] t229037 = true := by
  decide +kernel
def t226824 : CertTree := (.branch false t229039 [(7,t229040)])
theorem t226824_ok : checkTreeNode 11 72 16 [1,3,8,6,13,10,5,0,7,2] [] [] t226824 = true := by
  dsimp only [t226824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229039_ok,t229040_ok]
  decide +kernel
def t226823 : CertTree := (.branch false t229037 [(2,t229038)])
theorem t226823_ok : checkTreeNode 11 72 16 [1,3,0,6,8,7,5,13,9,2] [10] [] t226823 = true := by
  dsimp only [t226823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229037_ok,t229038_ok]
  decide +kernel
def t226822 : CertTree := (.conflictDup 3 5 7 10)
theorem t226822_ok : checkTreeNode 11 72 16 [1,3,6,15,7,11,5,8,12,2] [] [] t226822 = true := by
  decide +kernel
def t226821 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t226821_ok : checkTreeNode 11 72 16 [1,3,6,0,7,11,5,8,12,2] [15] [] t226821 = true := by
  decide +kernel
def t222553 : CertTree := (.conflictDup 1 4 7 9)
theorem t222553_ok : checkTreeNode 11 72 15 [1,3,12,6,11,8,5,14,7,2] [10] [] t222553 = true := by
  decide +kernel
def t222552 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222552_ok : checkTreeNode 11 72 15 [1,3,12,6,11,8,5,0,7,2] [14,10] [] t222552 = true := by
  decide +kernel
def t222551 : CertTree := (.advance 5 7 t226824)
theorem t222551_ok : checkTreeNode 11 72 15 [1,3,8,6,13,10,5,0,7,2] [] [] t222551 = true := by
  dsimp only [t222551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226824_ok]
  decide +kernel
def t222550 : CertTree := (.advance 4 6 t226823)
theorem t222550_ok : checkTreeNode 11 72 15 [1,3,0,6,8,7,5,13,9,2] [10] [] t222550 = true := by
  dsimp only [t222550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226823_ok]
  decide +kernel
def t222549 : CertTree := (.conflictDup 2 4 7 9)
theorem t222549_ok : checkTreeNode 11 72 15 [1,3,14,6,7,11,5,12,8,2] [9] [] t222549 = true := by
  decide +kernel
def t222548 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222548_ok : checkTreeNode 11 72 15 [1,3,0,6,7,11,5,12,8,2] [14,9] [] t222548 = true := by
  decide +kernel
def t222547 : CertTree := (.conflictDup 3 5 7 10)
theorem t222547_ok : checkTreeNode 11 72 15 [1,3,6,14,8,11,5,7,13,2] [] [] t222547 = true := by
  decide +kernel
def t222546 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222546_ok : checkTreeNode 11 72 15 [1,3,6,0,8,11,5,7,13,2] [14] [] t222546 = true := by
  decide +kernel
def t222545 : CertTree := (.branch false t226821 [(3,t226822)])
theorem t222545_ok : checkTreeNode 11 72 15 [1,3,6,0,7,11,5,8,12,2] [] [] t222545 = true := by
  dsimp only [t222545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226821_ok,t226822_ok]
  decide +kernel
def t222544 : CertTree := (.conflictDup 6 8 8 10)
theorem t222544_ok : checkTreeNode 11 72 15 [1,3,6,12,7,8,5,11,14,2] [] [] t222544 = true := by
  decide +kernel
def t222543 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t222543_ok : checkTreeNode 11 72 15 [1,3,6,12,7,8,5,11,0,2] [14] [] t222543 = true := by
  decide +kernel
def t212578 : CertTree := (.branch false t222552 [(7,t222553)])
theorem t212578_ok : checkTreeNode 11 72 14 [1,3,12,6,11,8,5,0,7,2] [10] [] t212578 = true := by
  dsimp only [t212578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222552_ok,t222553_ok]
  decide +kernel
def t212577 : CertTree := (.conflictDup 0 4 6 8)
theorem t212577_ok : checkTreeNode 11 72 14 [1,3,8,6,0,10,5,13,7,2] [] [] t212577 = true := by
  decide +kernel
def t212576 : CertTree := (.advance 2 4 t222551)
theorem t212576_ok : checkTreeNode 11 72 14 [1,3,8,6,13,10,5,0,7,2] [] [] t212576 = true := by
  dsimp only [t212576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222551_ok]
  decide +kernel
def t212575 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t212575_ok : checkTreeNode 11 72 14 [1,3,8,6,0,10,5,0,7,2] [13] [] t212575 = true := by
  decide +kernel
def t212574 : CertTree := (.conflictDup 1 5 6 10)
theorem t212574_ok : checkTreeNode 11 72 14 [1,3,8,6,10,0,5,13,7,2] [] [] t212574 = true := by
  decide +kernel
def t212573 : CertTree := (.conflictDup 0 4 5 7)
theorem t212573_ok : checkTreeNode 11 72 14 [1,3,8,6,10,13,5,0,7,2] [] [] t212573 = true := by
  decide +kernel
def t212572 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t212572_ok : checkTreeNode 11 72 14 [1,3,8,6,10,0,5,0,7,2] [13] [] t212572 = true := by
  decide +kernel
def t212571 : CertTree := (.conflictDup 4 7 7 9)
theorem t212571_ok : checkTreeNode 11 72 14 [1,3,0,6,9,7,5,13,8,2] [11] [] t212571 = true := by
  decide +kernel
def t212570 : CertTree := (.conflictDup 1 3 4 6)
theorem t212570_ok : checkTreeNode 11 72 14 [1,3,13,6,9,7,5,0,8,2] [11] [] t212570 = true := by
  decide +kernel
def t212569 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212569_ok : checkTreeNode 11 72 14 [1,3,0,6,9,7,5,0,8,2] [13,11] [] t212569 = true := by
  decide +kernel
def t212568 : CertTree := (.conflictDup 4 7 7 10)
theorem t212568_ok : checkTreeNode 11 72 14 [1,3,0,6,11,7,5,13,8,2] [9] [] t212568 = true := by
  decide +kernel
def t212567 : CertTree := (.conflictDup 0 4 4 7)
theorem t212567_ok : checkTreeNode 11 72 14 [1,3,13,6,11,7,5,0,8,2] [9] [] t212567 = true := by
  decide +kernel
def t212566 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212566_ok : checkTreeNode 11 72 14 [1,3,0,6,11,7,5,0,8,2] [13,9] [] t212566 = true := by
  decide +kernel
def t212565 : CertTree := (.advance 3 5 t222550)
theorem t212565_ok : checkTreeNode 11 72 14 [1,3,0,6,8,7,5,13,9,2] [10] [] t212565 = true := by
  dsimp only [t212565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222550_ok]
  decide +kernel
def t212564 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t212564_ok : checkTreeNode 11 72 14 [1,3,13,6,8,7,5,0,9,2] [10] [] t212564 = true := by
  decide +kernel
def t212563 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212563_ok : checkTreeNode 11 72 14 [1,3,0,6,8,7,5,0,9,2] [13,10] [] t212563 = true := by
  decide +kernel
def t212562 : CertTree := (.branch false t222548 [(2,t222549)])
theorem t212562_ok : checkTreeNode 11 72 14 [1,3,0,6,7,11,5,12,8,2] [9] [] t212562 = true := by
  dsimp only [t212562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222548_ok,t222549_ok]
  decide +kernel
def t212561 : CertTree := (.branch false t222546 [(3,t222547)])
theorem t212561_ok : checkTreeNode 11 72 14 [1,3,6,0,8,11,5,7,13,2] [] [] t212561 = true := by
  dsimp only [t212561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222546_ok,t222547_ok]
  decide +kernel
def t212560 : CertTree := (.conflictDup 0 4 5 8)
theorem t212560_ok : checkTreeNode 11 72 14 [1,3,6,13,8,11,5,7,0,2] [] [] t212560 = true := by
  decide +kernel
def t212559 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t212559_ok : checkTreeNode 11 72 14 [1,3,6,0,8,11,5,7,0,2] [13] [] t212559 = true := by
  decide +kernel
def t212558 : CertTree := (.conflictDup 1 4 7 9)
theorem t212558_ok : checkTreeNode 11 72 14 [1,3,6,11,8,0,5,7,13,2] [] [] t212558 = true := by
  decide +kernel
def t212557 : CertTree := (.conflictDup 2 5 5 8)
theorem t212557_ok : checkTreeNode 11 72 14 [1,3,6,11,8,13,5,7,0,2] [] [] t212557 = true := by
  decide +kernel
def t212556 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t212556_ok : checkTreeNode 11 72 14 [1,3,6,11,8,0,5,7,0,2] [13] [] t212556 = true := by
  decide +kernel
def t212555 : CertTree := (.conflictDup 4 6 8 10)
theorem t212555_ok : checkTreeNode 11 72 14 [1,3,6,0,8,7,5,11,13,2] [] [] t212555 = true := by
  decide +kernel
def t212554 : CertTree := (.conflictDup 0 4 5 8)
theorem t212554_ok : checkTreeNode 11 72 14 [1,3,6,13,8,7,5,11,0,2] [] [] t212554 = true := by
  decide +kernel
def t212553 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t212553_ok : checkTreeNode 11 72 14 [1,3,6,0,8,7,5,11,0,2] [13] [] t212553 = true := by
  decide +kernel
def t212552 : CertTree := (.advance 8 10 t222545)
theorem t212552_ok : checkTreeNode 11 72 14 [1,3,6,0,7,11,5,8,12,2] [] [] t212552 = true := by
  dsimp only [t212552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222545_ok]
  decide +kernel
def t212551 : CertTree := (.branch false t222543 [(8,t222544)])
theorem t212551_ok : checkTreeNode 11 72 14 [1,3,6,12,7,8,5,11,0,2] [] [] t212551 = true := by
  dsimp only [t212551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222543_ok,t222544_ok]
  decide +kernel
def t192873 : CertTree := (.conflictDup 0 4 7 10)
theorem t192873_ok : checkTreeNode 11 72 13 [1,3,11,6,10,8,5,12,7,2] [] [] t192873 = true := by
  decide +kernel
def t192872 : CertTree := (.dual 4 [(1,p 0x22420e),(2,p 0x4210)] [])
theorem t192872_ok : checkTreeNode 11 72 13 [1,3,11,6,10,8,5,0,7,2] [12] [] t192872 = true := by
  decide +kernel
def t192871 : CertTree := (.conflictDup 3 6 6 9)
theorem t192871_ok : checkTreeNode 11 72 13 [1,3,0,6,10,8,5,12,7,2] [11] [] t192871 = true := by
  decide +kernel
def t192870 : CertTree := (.conflictDup 2 4 4 6)
theorem t192870_ok : checkTreeNode 11 72 13 [1,3,12,6,10,8,5,0,7,2] [11] [] t192870 = true := by
  decide +kernel
def t192869 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192869_ok : checkTreeNode 11 72 13 [1,3,0,6,10,8,5,0,7,2] [12,11] [] t192869 = true := by
  decide +kernel
def t192868 : CertTree := (.conflictDup 4 6 7 9)
theorem t192868_ok : checkTreeNode 11 72 13 [1,3,0,6,11,8,5,12,7,2] [10] [] t192868 = true := by
  decide +kernel
def t192867 : CertTree := (.advance 5 7 t212578)
theorem t192867_ok : checkTreeNode 11 72 13 [1,3,12,6,11,8,5,0,7,2] [10] [] t192867 = true := by
  dsimp only [t192867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212578_ok]
  decide +kernel
def t192866 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192866_ok : checkTreeNode 11 72 13 [1,3,0,6,11,8,5,0,7,2] [12,10] [] t192866 = true := by
  decide +kernel
def t192865 : CertTree := (.conflictDup 0 4 7 10)
theorem t192865_ok : checkTreeNode 11 72 13 [1,3,11,6,0,8,5,12,7,2] [10] [] t192865 = true := by
  decide +kernel
def t192864 : CertTree := (.conflictDup 1 4 4 6)
theorem t192864_ok : checkTreeNode 11 72 13 [1,3,11,6,12,8,5,0,7,2] [10] [] t192864 = true := by
  decide +kernel
def t192863 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t192863_ok : checkTreeNode 11 72 13 [1,3,11,6,0,8,5,0,7,2] [12,10] [] t192863 = true := by
  decide +kernel
def t192862 : CertTree := (.conflictDup 5 7 7 9)
theorem t192862_ok : checkTreeNode 11 72 13 [1,3,0,6,8,12,5,10,7,2] [11] [] t192862 = true := by
  decide +kernel
def t192861 : CertTree := (.conflictDup 0 4 6 9)
theorem t192861_ok : checkTreeNode 11 72 13 [1,3,12,6,8,0,5,10,7,2] [11] [] t192861 = true := by
  decide +kernel
def t192860 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192860_ok : checkTreeNode 11 72 13 [1,3,0,6,8,0,5,10,7,2] [12,11] [] t192860 = true := by
  decide +kernel
def t192859 : CertTree := (.conflictDup 3 6 6 9)
theorem t192859_ok : checkTreeNode 11 72 13 [1,3,0,6,8,10,5,12,7,2] [11] [] t192859 = true := by
  decide +kernel
def t192858 : CertTree := (.conflictDup 1 3 5 7)
theorem t192858_ok : checkTreeNode 11 72 13 [1,3,12,6,8,10,5,0,7,2] [11] [] t192858 = true := by
  decide +kernel
def t192857 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192857_ok : checkTreeNode 11 72 13 [1,3,0,6,8,10,5,0,7,2] [12,11] [] t192857 = true := by
  decide +kernel
def t192856 : CertTree := (.conflictDup 4 6 7 10)
theorem t192856_ok : checkTreeNode 11 72 13 [1,3,0,6,8,12,5,11,7,2] [10] [] t192856 = true := by
  decide +kernel
def t192855 : CertTree := (.conflictDup 2 4 7 9)
theorem t192855_ok : checkTreeNode 11 72 13 [1,3,12,6,8,0,5,11,7,2] [10] [] t192855 = true := by
  decide +kernel
def t192854 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192854_ok : checkTreeNode 11 72 13 [1,3,0,6,8,0,5,11,7,2] [12,10] [] t192854 = true := by
  decide +kernel
def t192853 : CertTree := (.conflictDup 4 6 7 9)
theorem t192853_ok : checkTreeNode 11 72 13 [1,3,0,6,8,11,5,12,7,2] [10] [] t192853 = true := by
  decide +kernel
def t192852 : CertTree := (.conflictDup 0 3 5 7)
theorem t192852_ok : checkTreeNode 11 72 13 [1,3,12,6,8,11,5,0,7,2] [10] [] t192852 = true := by
  decide +kernel
def t192851 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192851_ok : checkTreeNode 11 72 13 [1,3,0,6,8,11,5,0,7,2] [12,10] [] t192851 = true := by
  decide +kernel
def t192850 : CertTree := (.branch false t212575 [(4,t212576),(7,t212577)])
theorem t192850_ok : checkTreeNode 11 72 13 [1,3,8,6,0,10,5,0,7,2] [] [] t192850 = true := by
  dsimp only [t192850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212575_ok,t212576_ok,t212577_ok]
  decide +kernel
def t192849 : CertTree := (.branch false t212572 [(5,t212573),(7,t212574)])
theorem t192849_ok : checkTreeNode 11 72 13 [1,3,8,6,10,0,5,0,7,2] [] [] t192849 = true := by
  dsimp only [t192849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212572_ok,t212573_ok,t212574_ok]
  decide +kernel
def t192848 : CertTree := (.conflictDup 4 6 7 10)
theorem t192848_ok : checkTreeNode 11 72 13 [1,3,0,6,11,10,5,12,7,2] [8] [] t192848 = true := by
  decide +kernel
def t192847 : CertTree := (.conflictDup 1 3 5 7)
theorem t192847_ok : checkTreeNode 11 72 13 [1,3,12,6,11,10,5,0,7,2] [8] [] t192847 = true := by
  decide +kernel
def t192846 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192846_ok : checkTreeNode 11 72 13 [1,3,0,6,11,10,5,0,7,2] [12,8] [] t192846 = true := by
  decide +kernel
def t192845 : CertTree := (.branch false t212569 [(2,t212570),(7,t212571)])
theorem t192845_ok : checkTreeNode 11 72 13 [1,3,0,6,9,7,5,0,8,2] [11] [] t192845 = true := by
  dsimp only [t192845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212569_ok,t212570_ok,t212571_ok]
  decide +kernel
def t192844 : CertTree := (.branch false t212566 [(2,t212567),(7,t212568)])
theorem t192844_ok : checkTreeNode 11 72 13 [1,3,0,6,11,7,5,0,8,2] [9] [] t192844 = true := by
  dsimp only [t192844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212566_ok,t212567_ok,t212568_ok]
  decide +kernel
def t192843 : CertTree := (.branch false t212563 [(2,t212564),(7,t212565)])
theorem t192843_ok : checkTreeNode 11 72 13 [1,3,0,6,8,7,5,0,9,2] [10] [] t192843 = true := by
  dsimp only [t192843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212563_ok,t212564_ok,t212565_ok]
  decide +kernel
def t192842 : CertTree := (.conflictDup 4 6 7 10)
theorem t192842_ok : checkTreeNode 11 72 13 [1,3,0,6,7,12,5,9,8,2] [11] [] t192842 = true := by
  decide +kernel
def t192841 : CertTree := (.conflictDup 0 4 6 9)
theorem t192841_ok : checkTreeNode 11 72 13 [1,3,12,6,7,0,5,9,8,2] [11] [] t192841 = true := by
  decide +kernel
def t192840 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192840_ok : checkTreeNode 11 72 13 [1,3,0,6,7,0,5,9,8,2] [12,11] [] t192840 = true := by
  decide +kernel
def t192839 : CertTree := (.conflictDup 3 6 7 10)
theorem t192839_ok : checkTreeNode 11 72 13 [1,3,0,6,7,9,5,12,8,2] [11] [] t192839 = true := by
  decide +kernel
def t192838 : CertTree := (.conflictDup 1 4 4 7)
theorem t192838_ok : checkTreeNode 11 72 13 [1,3,12,6,7,9,5,0,8,2] [11] [] t192838 = true := by
  decide +kernel
def t192837 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192837_ok : checkTreeNode 11 72 13 [1,3,0,6,7,9,5,0,8,2] [12,11] [] t192837 = true := by
  decide +kernel
def t192836 : CertTree := (.conflictDup 4 6 7 9)
theorem t192836_ok : checkTreeNode 11 72 13 [1,3,0,6,7,12,5,11,8,2] [9] [] t192836 = true := by
  decide +kernel
def t192835 : CertTree := (.conflictDup 1 4 7 10)
theorem t192835_ok : checkTreeNode 11 72 13 [1,3,12,6,7,0,5,11,8,2] [9] [] t192835 = true := by
  decide +kernel
def t192834 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192834_ok : checkTreeNode 11 72 13 [1,3,0,6,7,0,5,11,8,2] [12,9] [] t192834 = true := by
  decide +kernel
def t192833 : CertTree := (.advance 3 5 t212562)
theorem t192833_ok : checkTreeNode 11 72 13 [1,3,0,6,7,11,5,12,8,2] [9] [] t192833 = true := by
  dsimp only [t192833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212562_ok]
  decide +kernel
def t192832 : CertTree := (.conflictDup 0 3 5 7)
theorem t192832_ok : checkTreeNode 11 72 13 [1,3,12,6,7,11,5,0,8,2] [9] [] t192832 = true := by
  decide +kernel
def t192831 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192831_ok : checkTreeNode 11 72 13 [1,3,0,6,7,11,5,0,8,2] [12,9] [] t192831 = true := by
  decide +kernel
def t192830 : CertTree := (.branch false t212559 [(3,t212560),(8,t212561)])
theorem t192830_ok : checkTreeNode 11 72 13 [1,3,6,0,8,11,5,7,0,2] [] [] t192830 = true := by
  dsimp only [t192830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212559_ok,t212560_ok,t212561_ok]
  decide +kernel
def t192829 : CertTree := (.branch false t212556 [(5,t212557),(8,t212558)])
theorem t192829_ok : checkTreeNode 11 72 13 [1,3,6,11,8,0,5,7,0,2] [] [] t192829 = true := by
  dsimp only [t192829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212556_ok,t212557_ok,t212558_ok]
  decide +kernel
def t192828 : CertTree := (.branch false t212553 [(3,t212554),(8,t212555)])
theorem t192828_ok : checkTreeNode 11 72 13 [1,3,6,0,8,7,5,11,0,2] [] [] t192828 = true := by
  dsimp only [t192828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212553_ok,t212554_ok,t212555_ok]
  decide +kernel
def t192827 : CertTree := (.advance 6 8 t212552)
theorem t192827_ok : checkTreeNode 11 72 13 [1,3,6,0,7,11,5,8,12,2] [] [] t192827 = true := by
  dsimp only [t192827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212552_ok]
  decide +kernel
def t192826 : CertTree := (.conflictDup 2 4 4 6)
theorem t192826_ok : checkTreeNode 11 72 13 [1,3,6,12,7,11,5,8,0,2] [] [] t192826 = true := by
  decide +kernel
def t192825 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192825_ok : checkTreeNode 11 72 13 [1,3,6,0,7,11,5,8,0,2] [12] [] t192825 = true := by
  decide +kernel
def t192824 : CertTree := (.conflictDup 1 4 7 9)
theorem t192824_ok : checkTreeNode 11 72 13 [1,3,6,11,7,0,5,8,12,2] [] [] t192824 = true := by
  decide +kernel
def t192823 : CertTree := (.conflictDup 2 4 5 7)
theorem t192823_ok : checkTreeNode 11 72 13 [1,3,6,11,7,12,5,8,0,2] [] [] t192823 = true := by
  decide +kernel
def t192822 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t192822_ok : checkTreeNode 11 72 13 [1,3,6,11,7,0,5,8,0,2] [12] [] t192822 = true := by
  decide +kernel
def t192821 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t192821_ok : checkTreeNode 11 72 13 [1,3,6,0,7,8,5,11,12,2] [] [] t192821 = true := by
  decide +kernel
def t192820 : CertTree := (.advance 5 7 t212551)
theorem t192820_ok : checkTreeNode 11 72 13 [1,3,6,12,7,8,5,11,0,2] [] [] t192820 = true := by
  dsimp only [t192820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212551_ok]
  decide +kernel
def t192819 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192819_ok : checkTreeNode 11 72 13 [1,3,6,0,7,8,5,11,0,2] [12] [] t192819 = true := by
  decide +kernel
def t163760 : CertTree := (.conflictDup 3 5 5 7)
theorem t163760_ok : checkTreeNode 11 72 12 [1,3,0,6,10,11,5,8,7,2] [] [] t163760 = true := by
  decide +kernel
def t163759 : CertTree := (.conflictDup 2 4 7 10)
theorem t163759_ok : checkTreeNode 11 72 12 [1,3,11,6,10,0,5,8,7,2] [] [] t163759 = true := by
  decide +kernel
def t163758 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t163758_ok : checkTreeNode 11 72 12 [1,3,0,6,10,0,5,8,7,2] [11] [] t163758 = true := by
  decide +kernel
def t163757 : CertTree := (.conflictDup 4 6 7 10)
theorem t163757_ok : checkTreeNode 11 72 12 [1,3,0,6,11,8,5,10,7,2] [] [] t163757 = true := by
  decide +kernel
def t163756 : CertTree := (.conflictDup 2 4 7 9)
theorem t163756_ok : checkTreeNode 11 72 12 [1,3,11,6,0,8,5,10,7,2] [] [] t163756 = true := by
  decide +kernel
def t163755 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t163755_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,5,10,7,2] [11] [] t163755 = true := by
  decide +kernel
def t163754 : CertTree := (.conflictDup 4 6 7 9)
theorem t163754_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,5,11,7,2] [] [] t163754 = true := by
  decide +kernel
def t163753 : CertTree := (.branch false t192872 [(7,t192873)])
theorem t163753_ok : checkTreeNode 11 72 12 [1,3,11,6,10,8,5,0,7,2] [] [] t163753 = true := by
  dsimp only [t163753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192872_ok,t192873_ok]
  decide +kernel
def t163752 : CertTree := (.branch false t192869 [(2,t192870),(7,t192871)])
theorem t163752_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,5,0,7,2] [11] [] t163752 = true := by
  dsimp only [t163752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192869_ok,t192870_ok,t192871_ok]
  decide +kernel
def t163751 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t163751_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,5,11,7,2] [10] [] t163751 = true := by
  decide +kernel
def t163750 : CertTree := (.branch false t192866 [(2,t192867),(7,t192868)])
theorem t163750_ok : checkTreeNode 11 72 12 [1,3,0,6,11,8,5,0,7,2] [10] [] t163750 = true := by
  dsimp only [t163750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192866_ok,t192867_ok,t192868_ok]
  decide +kernel
def t163749 : CertTree := (.branch false t192863 [(4,t192864),(7,t192865)])
theorem t163749_ok : checkTreeNode 11 72 12 [1,3,11,6,0,8,5,0,7,2] [10] [] t163749 = true := by
  dsimp only [t163749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192863_ok,t192864_ok,t192865_ok]
  decide +kernel
def t163748 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163748_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,5,0,7,2] [11,10] [] t163748 = true := by
  decide +kernel
def t163747 : CertTree := (.conflictDup 4 6 7 10)
theorem t163747_ok : checkTreeNode 11 72 12 [1,3,0,6,8,11,5,10,7,2] [] [] t163747 = true := by
  decide +kernel
def t163746 : CertTree := (.conflictDup 2 4 7 9)
theorem t163746_ok : checkTreeNode 11 72 12 [1,3,11,6,8,0,5,10,7,2] [] [] t163746 = true := by
  decide +kernel
def t163745 : CertTree := (.branch false t192860 [(2,t192861),(5,t192862)])
theorem t163745_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,5,10,7,2] [11] [] t163745 = true := by
  dsimp only [t163745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192860_ok,t192861_ok,t192862_ok]
  decide +kernel
def t163744 : CertTree := (.conflictDup 4 6 7 9)
theorem t163744_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,5,11,7,2] [] [] t163744 = true := by
  decide +kernel
def t163743 : CertTree := (.conflictDup 0 3 5 7)
theorem t163743_ok : checkTreeNode 11 72 12 [1,3,11,6,8,10,5,0,7,2] [] [] t163743 = true := by
  decide +kernel
def t163742 : CertTree := (.branch false t192857 [(2,t192858),(7,t192859)])
theorem t163742_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,5,0,7,2] [11] [] t163742 = true := by
  dsimp only [t163742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192857_ok,t192858_ok,t192859_ok]
  decide +kernel
def t163741 : CertTree := (.branch false t192854 [(2,t192855),(5,t192856)])
theorem t163741_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,5,11,7,2] [10] [] t163741 = true := by
  dsimp only [t163741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192854_ok,t192855_ok,t192856_ok]
  decide +kernel
def t163740 : CertTree := (.branch false t192851 [(2,t192852),(7,t192853)])
theorem t163740_ok : checkTreeNode 11 72 12 [1,3,0,6,8,11,5,0,7,2] [10] [] t163740 = true := by
  dsimp only [t163740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192851_ok,t192852_ok,t192853_ok]
  decide +kernel
def t163739 : CertTree := (.conflictDup 1 3 3 5)
theorem t163739_ok : checkTreeNode 11 72 12 [1,3,11,6,8,0,5,0,7,2] [10] [] t163739 = true := by
  decide +kernel
def t163738 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163738_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,5,0,7,2] [11,10] [] t163738 = true := by
  decide +kernel
def t163737 : CertTree := (.advance 0 3 t192850)
theorem t163737_ok : checkTreeNode 11 72 12 [1,3,8,6,0,10,5,0,7,2] [] [] t163737 = true := by
  dsimp only [t163737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192850_ok]
  decide +kernel
def t163736 : CertTree := (.advance 0 3 t192849)
theorem t163736_ok : checkTreeNode 11 72 12 [1,3,8,6,10,0,5,0,7,2] [] [] t163736 = true := by
  dsimp only [t163736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192849_ok]
  decide +kernel
def t163735 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t163735_ok : checkTreeNode 11 72 12 [1,3,0,6,0,10,5,11,7,2] [8] [] t163735 = true := by
  decide +kernel
def t163734 : CertTree := (.branch false t192846 [(2,t192847),(7,t192848)])
theorem t163734_ok : checkTreeNode 11 72 12 [1,3,0,6,11,10,5,0,7,2] [8] [] t163734 = true := by
  dsimp only [t163734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192846_ok,t192847_ok,t192848_ok]
  decide +kernel
def t163733 : CertTree := (.conflictDup 0 3 5 7)
theorem t163733_ok : checkTreeNode 11 72 12 [1,3,11,6,0,10,5,0,7,2] [8] [] t163733 = true := by
  decide +kernel
def t163732 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163732_ok : checkTreeNode 11 72 12 [1,3,0,6,0,10,5,0,7,2] [11,8] [] t163732 = true := by
  decide +kernel
def t163731 : CertTree := (.conflictDup 3 5 6 8)
theorem t163731_ok : checkTreeNode 11 72 12 [1,3,0,6,10,0,5,11,7,2] [8] [] t163731 = true := by
  decide +kernel
def t163730 : CertTree := (.conflictDup 3 5 5 7)
theorem t163730_ok : checkTreeNode 11 72 12 [1,3,0,6,10,11,5,0,7,2] [8] [] t163730 = true := by
  decide +kernel
def t163729 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163729_ok : checkTreeNode 11 72 12 [1,3,11,6,10,0,5,0,7,2] [8] [] t163729 = true := by
  decide +kernel
def t163728 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163728_ok : checkTreeNode 11 72 12 [1,3,0,6,10,0,5,0,7,2] [11,8] [] t163728 = true := by
  decide +kernel
def t163727 : CertTree := (.conflictDup 3 5 7 10)
theorem t163727_ok : checkTreeNode 11 72 12 [1,3,0,6,11,9,5,7,8,2] [] [] t163727 = true := by
  decide +kernel
def t163726 : CertTree := (.conflictDup 2 4 7 10)
theorem t163726_ok : checkTreeNode 11 72 12 [1,3,11,6,0,9,5,7,8,2] [] [] t163726 = true := by
  decide +kernel
def t163725 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t163725_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,5,7,8,2] [11] [] t163725 = true := by
  decide +kernel
def t163724 : CertTree := (.conflictDup 3 5 7 9)
theorem t163724_ok : checkTreeNode 11 72 12 [1,3,0,6,11,7,5,9,8,2] [] [] t163724 = true := by
  decide +kernel
def t163723 : CertTree := (.conflictDup 2 4 7 9)
theorem t163723_ok : checkTreeNode 11 72 12 [1,3,11,6,0,7,5,9,8,2] [] [] t163723 = true := by
  decide +kernel
def t163722 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t163722_ok : checkTreeNode 11 72 12 [1,3,0,6,0,7,5,9,8,2] [11] [] t163722 = true := by
  decide +kernel
def t163721 : CertTree := (.conflictDup 4 7 7 10)
theorem t163721_ok : checkTreeNode 11 72 12 [1,3,0,6,9,7,5,11,8,2] [] [] t163721 = true := by
  decide +kernel
def t163720 : CertTree := (.conflictDup 0 4 4 7)
theorem t163720_ok : checkTreeNode 11 72 12 [1,3,11,6,9,7,5,0,8,2] [] [] t163720 = true := by
  decide +kernel
def t163719 : CertTree := (.advance 5 7 t192845)
theorem t163719_ok : checkTreeNode 11 72 12 [1,3,0,6,9,7,5,0,8,2] [11] [] t163719 = true := by
  dsimp only [t163719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192845_ok]
  decide +kernel
def t163718 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t163718_ok : checkTreeNode 11 72 12 [1,3,0,6,0,7,5,11,8,2] [9] [] t163718 = true := by
  decide +kernel
def t163717 : CertTree := (.advance 5 7 t192844)
theorem t163717_ok : checkTreeNode 11 72 12 [1,3,0,6,11,7,5,0,8,2] [9] [] t163717 = true := by
  dsimp only [t163717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192844_ok]
  decide +kernel
def t163716 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t163716_ok : checkTreeNode 11 72 12 [1,3,11,6,0,7,5,0,8,2] [9] [] t163716 = true := by
  decide +kernel
def t163715 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163715_ok : checkTreeNode 11 72 12 [1,3,0,6,0,7,5,0,8,2] [11,9] [] t163715 = true := by
  decide +kernel
def t163714 : CertTree := (.advance 5 7 t192843)
theorem t163714_ok : checkTreeNode 11 72 12 [1,3,0,6,8,7,5,0,9,2] [10] [] t163714 = true := by
  dsimp only [t163714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192843_ok]
  decide +kernel
def t163713 : CertTree := (.conflictDup 3 6 6 10)
theorem t163713_ok : checkTreeNode 11 72 12 [1,3,0,6,7,11,5,9,8,2] [] [] t163713 = true := by
  decide +kernel
def t163712 : CertTree := (.conflictDup 2 4 7 9)
theorem t163712_ok : checkTreeNode 11 72 12 [1,3,11,6,7,0,5,9,8,2] [] [] t163712 = true := by
  decide +kernel
def t163711 : CertTree := (.branch false t192840 [(2,t192841),(5,t192842)])
theorem t163711_ok : checkTreeNode 11 72 12 [1,3,0,6,7,0,5,9,8,2] [11] [] t163711 = true := by
  dsimp only [t163711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192840_ok,t192841_ok,t192842_ok]
  decide +kernel
def t163710 : CertTree := (.conflictDup 4 7 7 10)
theorem t163710_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,5,11,8,2] [] [] t163710 = true := by
  decide +kernel
def t163709 : CertTree := (.conflictDup 1 3 5 7)
theorem t163709_ok : checkTreeNode 11 72 12 [1,3,11,6,7,9,5,0,8,2] [] [] t163709 = true := by
  decide +kernel
def t163708 : CertTree := (.branch false t192837 [(2,t192838),(7,t192839)])
theorem t163708_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,5,0,8,2] [11] [] t163708 = true := by
  dsimp only [t163708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192837_ok,t192838_ok,t192839_ok]
  decide +kernel
def t163707 : CertTree := (.branch false t192834 [(2,t192835),(5,t192836)])
theorem t163707_ok : checkTreeNode 11 72 12 [1,3,0,6,7,0,5,11,8,2] [9] [] t163707 = true := by
  dsimp only [t163707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192834_ok,t192835_ok,t192836_ok]
  decide +kernel
def t163706 : CertTree := (.branch false t192831 [(2,t192832),(7,t192833)])
theorem t163706_ok : checkTreeNode 11 72 12 [1,3,0,6,7,11,5,0,8,2] [9] [] t163706 = true := by
  dsimp only [t163706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192831_ok,t192832_ok,t192833_ok]
  decide +kernel
def t163705 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163705_ok : checkTreeNode 11 72 12 [1,3,11,6,7,0,5,0,8,2] [9] [] t163705 = true := by
  decide +kernel
def t163704 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163704_ok : checkTreeNode 11 72 12 [1,3,0,6,7,0,5,0,8,2] [11,9] [] t163704 = true := by
  decide +kernel
def t163703 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t163703_ok : checkTreeNode 11 72 12 [1,3,6,0,8,0,5,7,11,2] [] [] t163703 = true := by
  decide +kernel
def t163702 : CertTree := (.advance 6 8 t192830)
theorem t163702_ok : checkTreeNode 11 72 12 [1,3,6,0,8,11,5,7,0,2] [] [] t163702 = true := by
  dsimp only [t163702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192830_ok]
  decide +kernel
def t163701 : CertTree := (.advance 6 8 t192829)
theorem t163701_ok : checkTreeNode 11 72 12 [1,3,6,11,8,0,5,7,0,2] [] [] t163701 = true := by
  dsimp only [t163701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192829_ok]
  decide +kernel
def t163700 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t163700_ok : checkTreeNode 11 72 12 [1,3,6,0,8,0,5,7,0,2] [11] [] t163700 = true := by
  decide +kernel
def t163699 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t163699_ok : checkTreeNode 11 72 12 [1,3,6,0,8,7,5,0,11,2] [] [] t163699 = true := by
  decide +kernel
def t163698 : CertTree := (.advance 5 7 t192828)
theorem t163698_ok : checkTreeNode 11 72 12 [1,3,6,0,8,7,5,11,0,2] [] [] t163698 = true := by
  dsimp only [t163698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192828_ok]
  decide +kernel
def t163697 : CertTree := (.conflictDup 1 4 4 7)
theorem t163697_ok : checkTreeNode 11 72 12 [1,3,6,11,8,7,5,0,0,2] [] [] t163697 = true := by
  decide +kernel
def t163696 : CertTree := (.dual 8 [(1,p 0x2aa94838841868a41842082102),(1,p 0x5484202108)] [])
theorem t163696_ok : checkTreeNode 11 72 12 [1,3,6,0,8,7,5,0,0,2] [11] [] t163696 = true := by
  decide +kernel
def t163695 : CertTree := (.conflictDup 6 8 8 10)
theorem t163695_ok : checkTreeNode 11 72 12 [1,3,6,0,7,0,5,8,11,2] [] [] t163695 = true := by
  decide +kernel
def t163694 : CertTree := (.branch false t192825 [(3,t192826),(8,t192827)])
theorem t163694_ok : checkTreeNode 11 72 12 [1,3,6,0,7,11,5,8,0,2] [] [] t163694 = true := by
  dsimp only [t163694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192825_ok,t192826_ok,t192827_ok]
  decide +kernel
def t163693 : CertTree := (.branch false t192822 [(5,t192823),(8,t192824)])
theorem t163693_ok : checkTreeNode 11 72 12 [1,3,6,11,7,0,5,8,0,2] [] [] t163693 = true := by
  dsimp only [t163693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192822_ok,t192823_ok,t192824_ok]
  decide +kernel
def t163692 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t163692_ok : checkTreeNode 11 72 12 [1,3,6,0,7,0,5,8,0,2] [11] [] t163692 = true := by
  decide +kernel
def t163691 : CertTree := (.conflictDup 5 7 8 10)
theorem t163691_ok : checkTreeNode 11 72 12 [1,3,6,0,7,8,5,0,11,2] [] [] t163691 = true := by
  decide +kernel
def t163690 : CertTree := (.branch false t192819 [(3,t192820),(8,t192821)])
theorem t163690_ok : checkTreeNode 11 72 12 [1,3,6,0,7,8,5,11,0,2] [] [] t163690 = true := by
  dsimp only [t163690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192819_ok,t192820_ok,t192821_ok]
  decide +kernel
def t163689 : CertTree := (.conflictDup 1 4 4 7)
theorem t163689_ok : checkTreeNode 11 72 12 [1,3,6,11,7,8,5,0,0,2] [] [] t163689 = true := by
  decide +kernel
def t163688 : CertTree := (.dual 8 [(1,p 0x2aa94838841868a41842082102),(1,p 0x5484202108)] [])
theorem t163688_ok : checkTreeNode 11 72 12 [1,3,6,0,7,8,5,0,0,2] [11] [] t163688 = true := by
  decide +kernel
def t127225 : CertTree := (.conflictDup 5 7 7 9)
theorem t127225_ok : checkTreeNode 11 72 11 [1,3,0,6,0,10,5,8,7,2] [] [] t127225 = true := by
  decide +kernel
def t127224 : CertTree := (.branch false t163758 [(2,t163759),(5,t163760)])
theorem t127224_ok : checkTreeNode 11 72 11 [1,3,0,6,10,0,5,8,7,2] [] [] t127224 = true := by
  dsimp only [t127224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163758_ok,t163759_ok,t163760_ok]
  decide +kernel
def t127223 : CertTree := (.conflictDup 0 4 6 9)
theorem t127223_ok : checkTreeNode 11 72 11 [1,3,10,6,0,0,5,8,7,2] [] [] t127223 = true := by
  decide +kernel
def t127222 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127222_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,5,8,7,2] [10] [] t127222 = true := by
  decide +kernel
def t127221 : CertTree := (.branch false t163755 [(2,t163756),(4,t163757)])
theorem t127221_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,5,10,7,2] [] [] t127221 = true := by
  dsimp only [t127221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163755_ok,t163756_ok,t163757_ok]
  decide +kernel
def t127220 : CertTree := (.branch false t163752 [(2,t163753),(7,t163754)])
theorem t127220_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,5,0,7,2] [] [] t127220 = true := by
  dsimp only [t127220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163752_ok,t163753_ok,t163754_ok]
  decide +kernel
def t127219 : CertTree := (.conflictDup 1 3 5 7)
theorem t127219_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,5,0,7,2] [] [] t127219 = true := by
  decide +kernel
def t127218 : CertTree := (.branch false t163748 [(2,t163749),(4,t163750),(7,t163751)])
theorem t127218_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,5,0,7,2] [10] [] t127218 = true := by
  dsimp only [t127218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163748_ok,t163749_ok,t163750_ok,t163751_ok]
  decide +kernel
def t127217 : CertTree := (.branch false t163745 [(2,t163746),(5,t163747)])
theorem t127217_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,5,10,7,2] [] [] t127217 = true := by
  dsimp only [t127217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163745_ok,t163746_ok,t163747_ok]
  decide +kernel
def t127216 : CertTree := (.branch false t163742 [(2,t163743),(7,t163744)])
theorem t127216_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,5,0,7,2] [] [] t127216 = true := by
  dsimp only [t127216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163742_ok,t163743_ok,t163744_ok]
  decide +kernel
def t127215 : CertTree := (.conflictDup 0 3 3 5)
theorem t127215_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,5,0,7,2] [] [] t127215 = true := by
  decide +kernel
def t127214 : CertTree := (.branch false t163738 [(2,t163739),(5,t163740),(7,t163741)])
theorem t127214_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,5,0,7,2] [10] [] t127214 = true := by
  dsimp only [t127214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163738_ok,t163739_ok,t163740_ok,t163741_ok]
  decide +kernel
def t127213 : CertTree := (.conflictDup 1 4 7 9)
theorem t127213_ok : checkTreeNode 11 72 11 [1,3,8,6,0,0,5,10,7,2] [] [] t127213 = true := by
  decide +kernel
def t127212 : CertTree := (.advance 1 3 t163737)
theorem t127212_ok : checkTreeNode 11 72 11 [1,3,8,6,0,10,5,0,7,2] [] [] t127212 = true := by
  dsimp only [t127212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163737_ok]
  decide +kernel
def t127211 : CertTree := (.advance 1 3 t163736)
theorem t127211_ok : checkTreeNode 11 72 11 [1,3,8,6,10,0,5,0,7,2] [] [] t127211 = true := by
  dsimp only [t127211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163736_ok]
  decide +kernel
def t127210 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t127210_ok : checkTreeNode 11 72 11 [1,3,8,6,0,0,5,0,7,2] [10] [] t127210 = true := by
  decide +kernel
def t127209 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127209_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,5,10,7,2] [8] [] t127209 = true := by
  decide +kernel
def t127208 : CertTree := (.branch false t163732 [(2,t163733),(4,t163734),(7,t163735)])
theorem t127208_ok : checkTreeNode 11 72 11 [1,3,0,6,0,10,5,0,7,2] [8] [] t127208 = true := by
  dsimp only [t127208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163732_ok,t163733_ok,t163734_ok,t163735_ok]
  decide +kernel
def t127207 : CertTree := (.branch false t163728 [(2,t163729),(5,t163730),(7,t163731)])
theorem t127207_ok : checkTreeNode 11 72 11 [1,3,0,6,10,0,5,0,7,2] [8] [] t127207 = true := by
  dsimp only [t127207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163728_ok,t163729_ok,t163730_ok,t163731_ok]
  decide +kernel
def t127206 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t127206_ok : checkTreeNode 11 72 11 [1,3,10,6,0,0,5,0,7,2] [8] [] t127206 = true := by
  decide +kernel
def t127205 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t127205_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,5,0,7,2] [10,8] [] t127205 = true := by
  decide +kernel
def t127204 : CertTree := (.branch false t163725 [(2,t163726),(4,t163727)])
theorem t127204_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,5,7,8,2] [] [] t127204 = true := by
  dsimp only [t127204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163725_ok,t163726_ok,t163727_ok]
  decide +kernel
def t127203 : CertTree := (.conflictDup 4 6 7 10)
theorem t127203_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,5,7,9,2] [] [] t127203 = true := by
  decide +kernel
def t127202 : CertTree := (.conflictDup 2 4 7 9)
theorem t127202_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,5,7,9,2] [] [] t127202 = true := by
  decide +kernel
def t127201 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t127201_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,5,7,9,2] [10] [] t127201 = true := by
  decide +kernel
def t127200 : CertTree := (.conflictDup 6 8 8 10)
theorem t127200_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,5,7,10,2] [] [] t127200 = true := by
  decide +kernel
def t127199 : CertTree := (.conflictDup 0 4 5 8)
theorem t127199_ok : checkTreeNode 11 72 11 [1,3,10,6,9,8,5,7,0,2] [] [] t127199 = true := by
  decide +kernel
def t127198 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127198_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,5,7,0,2] [10] [] t127198 = true := by
  decide +kernel
def t127197 : CertTree := (.conflictDup 4 6 7 10)
theorem t127197_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,5,7,9,2] [] [] t127197 = true := by
  decide +kernel
def t127196 : CertTree := (.conflictDup 2 4 7 9)
theorem t127196_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,5,7,9,2] [] [] t127196 = true := by
  decide +kernel
def t127195 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t127195_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,5,7,9,2] [10] [] t127195 = true := by
  decide +kernel
def t127194 : CertTree := (.branch false t163722 [(2,t163723),(4,t163724)])
theorem t127194_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,5,9,8,2] [] [] t127194 = true := by
  dsimp only [t127194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163722_ok,t163723_ok,t163724_ok]
  decide +kernel
def t127193 : CertTree := (.branch false t163719 [(2,t163720),(7,t163721)])
theorem t127193_ok : checkTreeNode 11 72 11 [1,3,0,6,9,7,5,0,8,2] [] [] t127193 = true := by
  dsimp only [t127193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163719_ok,t163720_ok,t163721_ok]
  decide +kernel
def t127192 : CertTree := (.branch false t163715 [(2,t163716),(4,t163717),(7,t163718)])
theorem t127192_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,5,0,8,2] [9] [] t127192 = true := by
  dsimp only [t127192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163715_ok,t163716_ok,t163717_ok,t163718_ok]
  decide +kernel
def t127191 : CertTree := (.conflictDup 4 6 7 9)
theorem t127191_ok : checkTreeNode 11 72 11 [1,3,0,6,10,7,5,8,9,2] [] [] t127191 = true := by
  decide +kernel
def t127190 : CertTree := (.conflictDup 1 4 7 10)
theorem t127190_ok : checkTreeNode 11 72 11 [1,3,10,6,0,7,5,8,9,2] [] [] t127190 = true := by
  decide +kernel
def t127189 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t127189_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,5,8,9,2] [10] [] t127189 = true := by
  decide +kernel
def t127188 : CertTree := (.conflictDup 5 7 8 10)
theorem t127188_ok : checkTreeNode 11 72 11 [1,3,0,6,9,7,5,8,10,2] [] [] t127188 = true := by
  decide +kernel
def t127187 : CertTree := (.conflictDup 1 3 6 8)
theorem t127187_ok : checkTreeNode 11 72 11 [1,3,10,6,9,7,5,8,0,2] [] [] t127187 = true := by
  decide +kernel
def t127186 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127186_ok : checkTreeNode 11 72 11 [1,3,0,6,9,7,5,8,0,2] [10] [] t127186 = true := by
  decide +kernel
def t127185 : CertTree := (.conflictDup 3 6 7 10)
theorem t127185_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,5,10,9,2] [] [] t127185 = true := by
  decide +kernel
def t127184 : CertTree := (.conflictDup 0 4 4 7)
theorem t127184_ok : checkTreeNode 11 72 11 [1,3,10,6,8,7,5,0,9,2] [] [] t127184 = true := by
  decide +kernel
def t127183 : CertTree := (.advance 8 10 t163714)
theorem t127183_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,5,0,9,2] [10] [] t127183 = true := by
  dsimp only [t127183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163714_ok]
  decide +kernel
def t127182 : CertTree := (.branch false t163711 [(2,t163712),(5,t163713)])
theorem t127182_ok : checkTreeNode 11 72 11 [1,3,0,6,7,0,5,9,8,2] [] [] t127182 = true := by
  dsimp only [t127182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163711_ok,t163712_ok,t163713_ok]
  decide +kernel
def t127181 : CertTree := (.branch false t163708 [(2,t163709),(7,t163710)])
theorem t127181_ok : checkTreeNode 11 72 11 [1,3,0,6,7,9,5,0,8,2] [] [] t127181 = true := by
  dsimp only [t127181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163708_ok,t163709_ok,t163710_ok]
  decide +kernel
def t127180 : CertTree := (.branch false t163704 [(2,t163705),(5,t163706),(7,t163707)])
theorem t127180_ok : checkTreeNode 11 72 11 [1,3,0,6,7,0,5,0,8,2] [9] [] t127180 = true := by
  dsimp only [t127180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163704_ok,t163705_ok,t163706_ok,t163707_ok]
  decide +kernel
def t127179 : CertTree := (.branch false t163700 [(3,t163701),(5,t163702),(8,t163703)])
theorem t127179_ok : checkTreeNode 11 72 11 [1,3,6,0,8,0,5,7,0,2] [] [] t127179 = true := by
  dsimp only [t127179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163700_ok,t163701_ok,t163702_ok,t163703_ok]
  decide +kernel
def t127178 : CertTree := (.branch false t163696 [(3,t163697),(7,t163698),(8,t163699)])
theorem t127178_ok : checkTreeNode 11 72 11 [1,3,6,0,8,7,5,0,0,2] [] [] t127178 = true := by
  dsimp only [t127178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163696_ok,t163697_ok,t163698_ok,t163699_ok]
  decide +kernel
def t127177 : CertTree := (.branch false t163692 [(3,t163693),(5,t163694),(8,t163695)])
theorem t127177_ok : checkTreeNode 11 72 11 [1,3,6,0,7,0,5,8,0,2] [] [] t127177 = true := by
  dsimp only [t127177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163692_ok,t163693_ok,t163694_ok,t163695_ok]
  decide +kernel
def t127176 : CertTree := (.branch false t163688 [(3,t163689),(7,t163690),(8,t163691)])
theorem t127176_ok : checkTreeNode 11 72 11 [1,3,6,0,7,8,5,0,0,2] [] [] t127176 = true := by
  dsimp only [t127176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163688_ok,t163689_ok,t163690_ok,t163691_ok]
  decide +kernel
def t87976 : CertTree := (.branch false t127222 [(2,t127223),(4,t127224),(5,t127225)])
theorem t87976_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,5,8,7,2] [] [] t87976 = true := by
  dsimp only [t87976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127222_ok,t127223_ok,t127224_ok,t127225_ok]
  decide +kernel
def t87975 : CertTree := (.branch false t127218 [(2,t127219),(4,t127220),(7,t127221)])
theorem t87975_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,5,0,7,2] [] [] t87975 = true := by
  dsimp only [t87975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127218_ok,t127219_ok,t127220_ok,t127221_ok]
  decide +kernel
def t87974 : CertTree := (.branch false t127214 [(2,t127215),(5,t127216),(7,t127217)])
theorem t87974_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,5,0,7,2] [] [] t87974 = true := by
  dsimp only [t87974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127214_ok,t127215_ok,t127216_ok,t127217_ok]
  decide +kernel
def t87973 : CertTree := (.branch false t127210 [(4,t127211),(5,t127212),(7,t127213)])
theorem t87973_ok : checkTreeNode 11 72 10 [1,3,8,6,0,0,5,0,7,2] [] [] t87973 = true := by
  dsimp only [t87973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127210_ok,t127211_ok,t127212_ok,t127213_ok]
  decide +kernel
def t87972 : CertTree := (.branch false t127205 [(2,t127206),(4,t127207),(5,t127208),(7,t127209)])
theorem t87972_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,5,0,7,2] [8] [] t87972 = true := by
  dsimp only [t87972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127205_ok,t127206_ok,t127207_ok,t127208_ok,t127209_ok]
  decide +kernel
def t87971 : CertTree := (.advance 8 10 t127204)
theorem t87971_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,5,7,8,2] [] [] t87971 = true := by
  dsimp only [t87971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127204_ok]
  decide +kernel
def t87970 : CertTree := (.conflictDup 3 5 7 9)
theorem t87970_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,5,7,8,2] [] [] t87970 = true := by
  decide +kernel
def t87969 : CertTree := (.conflictDup 2 4 7 9)
theorem t87969_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,5,7,8,2] [] [] t87969 = true := by
  decide +kernel
def t87968 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t87968_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,5,7,8,2] [9] [] t87968 = true := by
  decide +kernel
def t87967 : CertTree := (.branch false t127201 [(2,t127202),(4,t127203)])
theorem t87967_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,5,7,9,2] [] [] t87967 = true := by
  dsimp only [t87967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127201_ok,t127202_ok,t127203_ok]
  decide +kernel
def t87966 : CertTree := (.branch false t127198 [(2,t127199),(8,t127200)])
theorem t87966_ok : checkTreeNode 11 72 10 [1,3,0,6,9,8,5,7,0,2] [] [] t87966 = true := by
  dsimp only [t87966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127198_ok,t127199_ok,t127200_ok]
  decide +kernel
def t87965 : CertTree := (.conflictDup 1 3 6 8)
theorem t87965_ok : checkTreeNode 11 72 10 [1,3,9,6,0,8,5,7,0,2] [] [] t87965 = true := by
  decide +kernel
def t87964 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t87964_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,5,7,0,2] [9] [] t87964 = true := by
  decide +kernel
def t87963 : CertTree := (.branch false t127195 [(2,t127196),(5,t127197)])
theorem t87963_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,5,7,9,2] [] [] t87963 = true := by
  dsimp only [t87963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127195_ok,t127196_ok,t127197_ok]
  decide +kernel
def t87962 : CertTree := (.conflictDup 3 5 5 7)
theorem t87962_ok : checkTreeNode 11 72 10 [1,3,0,6,8,9,5,7,0,2] [] [] t87962 = true := by
  decide +kernel
def t87961 : CertTree := (.conflictDup 1 3 6 8)
theorem t87961_ok : checkTreeNode 11 72 10 [1,3,9,6,8,0,5,7,0,2] [] [] t87961 = true := by
  decide +kernel
def t87960 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t87960_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,5,7,0,2] [9] [] t87960 = true := by
  decide +kernel
def t87959 : CertTree := (.advance 8 10 t127194)
theorem t87959_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,5,9,8,2] [] [] t87959 = true := by
  dsimp only [t87959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127194_ok]
  decide +kernel
def t87958 : CertTree := (.advance 8 10 t127193)
theorem t87958_ok : checkTreeNode 11 72 10 [1,3,0,6,9,7,5,0,8,2] [] [] t87958 = true := by
  dsimp only [t87958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127193_ok]
  decide +kernel
def t87957 : CertTree := (.conflictDup 1 3 5 7)
theorem t87957_ok : checkTreeNode 11 72 10 [1,3,9,6,0,7,5,0,8,2] [] [] t87957 = true := by
  decide +kernel
def t87956 : CertTree := (.advance 8 10 t127192)
theorem t87956_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,5,0,8,2] [9] [] t87956 = true := by
  dsimp only [t87956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127192_ok]
  decide +kernel
def t87955 : CertTree := (.branch false t127189 [(2,t127190),(4,t127191)])
theorem t87955_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,5,8,9,2] [] [] t87955 = true := by
  dsimp only [t87955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127189_ok,t127190_ok,t127191_ok]
  decide +kernel
def t87954 : CertTree := (.branch false t127186 [(2,t127187),(8,t127188)])
theorem t87954_ok : checkTreeNode 11 72 10 [1,3,0,6,9,7,5,8,0,2] [] [] t87954 = true := by
  dsimp only [t87954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127186_ok,t127187_ok,t127188_ok]
  decide +kernel
def t87953 : CertTree := (.conflictDup 0 3 6 8)
theorem t87953_ok : checkTreeNode 11 72 10 [1,3,9,6,0,7,5,8,0,2] [] [] t87953 = true := by
  decide +kernel
def t87952 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t87952_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,5,8,0,2] [9] [] t87952 = true := by
  decide +kernel
def t87951 : CertTree := (.branch false t127183 [(2,t127184),(7,t127185)])
theorem t87951_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,5,0,9,2] [] [] t87951 = true := by
  dsimp only [t87951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127183_ok,t127184_ok,t127185_ok]
  decide +kernel
def t87950 : CertTree := (.conflictDup 3 5 6 8)
theorem t87950_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,5,9,0,2] [] [] t87950 = true := by
  decide +kernel
def t87949 : CertTree := (.conflictDup 1 3 5 7)
theorem t87949_ok : checkTreeNode 11 72 10 [1,3,9,6,8,7,5,0,0,2] [] [] t87949 = true := by
  decide +kernel
def t87948 : CertTree := (.dual 7 [(1,p 0x1554a41c420c2c418820c2)] [])
theorem t87948_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,5,0,0,2] [9] [] t87948 = true := by
  decide +kernel
def t87947 : CertTree := (.advance 8 10 t127182)
theorem t87947_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,5,9,8,2] [] [] t87947 = true := by
  dsimp only [t87947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127182_ok]
  decide +kernel
def t87946 : CertTree := (.advance 8 10 t127181)
theorem t87946_ok : checkTreeNode 11 72 10 [1,3,0,6,7,9,5,0,8,2] [] [] t87946 = true := by
  dsimp only [t87946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127181_ok]
  decide +kernel
def t87945 : CertTree := (.conflictDup 0 3 3 5)
theorem t87945_ok : checkTreeNode 11 72 10 [1,3,9,6,7,0,5,0,8,2] [] [] t87945 = true := by
  decide +kernel
def t87944 : CertTree := (.advance 8 10 t127180)
theorem t87944_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,5,0,8,2] [9] [] t87944 = true := by
  dsimp only [t87944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127180_ok]
  decide +kernel
def t87943 : CertTree := (.conflictDup 1 3 8 10)
theorem t87943_ok : checkTreeNode 11 72 10 [1,3,8,6,7,0,5,0,9,2] [] [] t87943 = true := by
  decide +kernel
def t87942 : CertTree := (.conflictDup 2 4 6 8)
theorem t87942_ok : checkTreeNode 11 72 10 [1,3,8,6,7,0,5,9,0,2] [] [] t87942 = true := by
  decide +kernel
def t87941 : CertTree := (.conflictDup 2 4 5 7)
theorem t87941_ok : checkTreeNode 11 72 10 [1,3,8,6,7,9,5,0,0,2] [] [] t87941 = true := by
  decide +kernel
def t87940 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t87940_ok : checkTreeNode 11 72 10 [1,3,8,6,7,0,5,0,0,2] [9] [] t87940 = true := by
  decide +kernel
def t87939 : CertTree := (.advance 0 3 t127179)
theorem t87939_ok : checkTreeNode 11 72 10 [1,3,6,0,8,0,5,7,0,2] [] [] t87939 = true := by
  dsimp only [t87939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127179_ok]
  decide +kernel
def t87938 : CertTree := (.advance 0 3 t127178)
theorem t87938_ok : checkTreeNode 11 72 10 [1,3,6,0,8,7,5,0,0,2] [] [] t87938 = true := by
  dsimp only [t87938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127178_ok]
  decide +kernel
def t87937 : CertTree := (.advance 0 3 t127177)
theorem t87937_ok : checkTreeNode 11 72 10 [1,3,6,0,7,0,5,8,0,2] [] [] t87937 = true := by
  dsimp only [t87937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127177_ok]
  decide +kernel
def t87936 : CertTree := (.advance 0 3 t127176)
theorem t87936_ok : checkTreeNode 11 72 10 [1,3,6,0,7,8,5,0,0,2] [] [] t87936 = true := by
  dsimp only [t87936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127176_ok]
  decide +kernel
def t52779 : CertTree := (.advance 8 10 t87976)
theorem t52779_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,5,8,7,2] [] [] t52779 = true := by
  dsimp only [t52779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87976_ok]
  decide +kernel
def t52778 : CertTree := (.advance 8 10 t87975)
theorem t52778_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,5,0,7,2] [] [] t52778 = true := by
  dsimp only [t52778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87975_ok]
  decide +kernel
def t52777 : CertTree := (.advance 8 10 t87974)
theorem t52777_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,5,0,7,2] [] [] t52777 = true := by
  dsimp only [t52777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87974_ok]
  decide +kernel
def t52776 : CertTree := (.advance 8 10 t87973)
theorem t52776_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,5,0,7,2] [] [] t52776 = true := by
  dsimp only [t52776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87973_ok]
  decide +kernel
def t52775 : CertTree := (.advance 8 10 t87972)
theorem t52775_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,5,0,7,2] [8] [] t52775 = true := by
  dsimp only [t52775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87972_ok]
  decide +kernel
def t52774 : CertTree := (.branch false t87968 [(2,t87969),(4,t87970),(5,t87971)])
theorem t52774_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,5,7,8,2] [] [] t52774 = true := by
  dsimp only [t52774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87968_ok,t87969_ok,t87970_ok,t87971_ok]
  decide +kernel
def t52773 : CertTree := (.branch false t87964 [(2,t87965),(4,t87966),(8,t87967)])
theorem t52773_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,5,7,0,2] [] [] t52773 = true := by
  dsimp only [t52773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87964_ok,t87965_ok,t87966_ok,t87967_ok]
  decide +kernel
def t52772 : CertTree := (.branch false t87960 [(2,t87961),(5,t87962),(8,t87963)])
theorem t52772_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,5,7,0,2] [] [] t52772 = true := by
  dsimp only [t52772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87960_ok,t87961_ok,t87962_ok,t87963_ok]
  decide +kernel
def t52771 : CertTree := (.conflictDup 0 3 6 8)
theorem t52771_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,5,7,0,2] [] [] t52771 = true := by
  decide +kernel
def t52770 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t52770_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,5,7,0,2] [8] [] t52770 = true := by
  decide +kernel
def t52769 : CertTree := (.branch false t87956 [(2,t87957),(4,t87958),(7,t87959)])
theorem t52769_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,5,0,8,2] [] [] t52769 = true := by
  dsimp only [t52769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87956_ok,t87957_ok,t87958_ok,t87959_ok]
  decide +kernel
def t52768 : CertTree := (.branch false t87952 [(2,t87953),(4,t87954),(8,t87955)])
theorem t52768_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,5,8,0,2] [] [] t52768 = true := by
  dsimp only [t52768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87952_ok,t87953_ok,t87954_ok,t87955_ok]
  decide +kernel
def t52767 : CertTree := (.branch false t87948 [(2,t87949),(7,t87950),(8,t87951)])
theorem t52767_ok : checkTreeNode 11 72 9 [1,3,0,6,8,7,5,0,0,2] [] [] t52767 = true := by
  dsimp only [t52767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87948_ok,t87949_ok,t87950_ok,t87951_ok]
  decide +kernel
def t52766 : CertTree := (.conflictDup 0 3 5 7)
theorem t52766_ok : checkTreeNode 11 72 9 [1,3,8,6,0,7,5,0,0,2] [] [] t52766 = true := by
  decide +kernel
def t52765 : CertTree := (.dual 7 [(1,p 0xaaa520e21061e39482c418820c2)] [])
theorem t52765_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,5,0,0,2] [8] [] t52765 = true := by
  decide +kernel
def t52764 : CertTree := (.branch false t87944 [(2,t87945),(5,t87946),(7,t87947)])
theorem t52764_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,5,0,8,2] [] [] t52764 = true := by
  dsimp only [t52764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87944_ok,t87945_ok,t87946_ok,t87947_ok]
  decide +kernel
def t52763 : CertTree := (.conflictDup 3 5 6 8)
theorem t52763_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,5,8,0,2] [] [] t52763 = true := by
  decide +kernel
def t52762 : CertTree := (.conflictDup 3 5 5 7)
theorem t52762_ok : checkTreeNode 11 72 9 [1,3,0,6,7,8,5,0,0,2] [] [] t52762 = true := by
  decide +kernel
def t52761 : CertTree := (.branch false t87940 [(5,t87941),(7,t87942),(8,t87943)])
theorem t52761_ok : checkTreeNode 11 72 9 [1,3,8,6,7,0,5,0,0,2] [] [] t52761 = true := by
  dsimp only [t52761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87940_ok,t87941_ok,t87942_ok,t87943_ok]
  decide +kernel
def t52760 : CertTree := (.dual 10000 [(370,p 0xaaa520e4c831439882c518828c2),(741,p 0xaaa520e44731439882c518828c2),(1482,p 0x548420318c)] [])
theorem t52760_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,5,0,0,2] [8] [] t52760 = true := by
  decide +kernel
def t52759 : CertTree := (.conflictDup 0 3 8 10)
theorem t52759_ok : checkTreeNode 11 72 9 [1,3,6,0,0,0,5,7,8,2] [] [] t52759 = true := by
  decide +kernel
def t52758 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t52758_ok : checkTreeNode 11 72 9 [1,3,6,0,0,8,5,7,0,2] [] [] t52758 = true := by
  decide +kernel
def t52757 : CertTree := (.advance 1 3 t87939)
theorem t52757_ok : checkTreeNode 11 72 9 [1,3,6,0,8,0,5,7,0,2] [] [] t52757 = true := by
  dsimp only [t52757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87939_ok]
  decide +kernel
def t52756 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t52756_ok : checkTreeNode 11 72 9 [1,3,6,8,0,0,5,7,0,2] [] [] t52756 = true := by
  decide +kernel
def t52755 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t52755_ok : checkTreeNode 11 72 9 [1,3,6,0,0,0,5,7,0,2] [8] [] t52755 = true := by
  decide +kernel
def t52754 : CertTree := (.conflictDup 0 3 8 10)
theorem t52754_ok : checkTreeNode 11 72 9 [1,3,6,0,0,7,5,0,8,2] [] [] t52754 = true := by
  decide +kernel
def t52753 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t52753_ok : checkTreeNode 11 72 9 [1,3,6,0,0,7,5,8,0,2] [] [] t52753 = true := by
  decide +kernel
def t52752 : CertTree := (.advance 1 3 t87938)
theorem t52752_ok : checkTreeNode 11 72 9 [1,3,6,0,8,7,5,0,0,2] [] [] t52752 = true := by
  dsimp only [t52752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87938_ok]
  decide +kernel
def t52751 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t52751_ok : checkTreeNode 11 72 9 [1,3,6,8,0,7,5,0,0,2] [] [] t52751 = true := by
  decide +kernel
def t52750 : CertTree := (.dual 8 [(1,p 0xaaa520e21061e68a41842082102),(1,p 0x1521081a2108)] [])
theorem t52750_ok : checkTreeNode 11 72 9 [1,3,6,0,0,7,5,0,0,2] [8] [] t52750 = true := by
  decide +kernel
def t52749 : CertTree := (.conflictDup 0 3 8 10)
theorem t52749_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,5,0,8,2] [] [] t52749 = true := by
  decide +kernel
def t52748 : CertTree := (.advance 1 3 t87937)
theorem t52748_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,5,8,0,2] [] [] t52748 = true := by
  dsimp only [t52748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87937_ok]
  decide +kernel
def t52747 : CertTree := (.advance 1 3 t87936)
theorem t52747_ok : checkTreeNode 11 72 9 [1,3,6,0,7,8,5,0,0,2] [] [] t52747 = true := by
  dsimp only [t52747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87936_ok]
  decide +kernel
def t52746 : CertTree := (.dual 4 [(1,p 0x55121071e318a),(1,p 0x1544841c318c)] [])
theorem t52746_ok : checkTreeNode 11 72 9 [1,3,6,8,7,0,5,0,0,2] [] [] t52746 = true := by
  decide +kernel
def t52745 : CertTree := (.dual 8 [(1,p 0xaaa520e44731468a41842082102),(1,p 0x2a42103463142108)] [])
theorem t52745_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,5,0,0,2] [8] [] t52745 = true := by
  decide +kernel
def t27000 : CertTree := (.branch false t52775 [(2,t52776),(4,t52777),(5,t52778),(7,t52779)])
theorem t27000_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,5,0,7,2] [] [] t27000 = true := by
  dsimp only [t27000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52775_ok,t52776_ok,t52777_ok,t52778_ok,t52779_ok]
  decide +kernel
def t26999 : CertTree := (.branch false t52770 [(2,t52771),(4,t52772),(5,t52773),(8,t52774)])
theorem t26999_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,5,7,0,2] [] [] t26999 = true := by
  dsimp only [t26999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52770_ok,t52771_ok,t52772_ok,t52773_ok,t52774_ok]
  decide +kernel
def t26998 : CertTree := (.branch false t52765 [(2,t52766),(4,t52767),(7,t52768),(8,t52769)])
theorem t26998_ok : checkTreeNode 11 72 8 [1,3,0,6,0,7,5,0,0,2] [] [] t26998 = true := by
  dsimp only [t26998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52765_ok,t52766_ok,t52767_ok,t52768_ok,t52769_ok]
  decide +kernel
def t26997 : CertTree := (.branch false t52760 [(2,t52761),(5,t52762),(7,t52763),(8,t52764)])
theorem t26997_ok : checkTreeNode 11 72 8 [1,3,0,6,7,0,5,0,0,2] [] [] t26997 = true := by
  dsimp only [t26997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52760_ok,t52761_ok,t52762_ok,t52763_ok,t52764_ok]
  decide +kernel
def t26996 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t26996_ok : checkTreeNode 11 72 8 [1,3,7,6,0,0,5,0,0,2] [] [] t26996 = true := by
  decide +kernel
def t26995 : CertTree := (.dual 10003 [(714,p 0x1554a41c89e39482c418820c2),(715,p 0x1554a41c89e31482c418820c2),(714,p 0x29291a294a)] [])
theorem t26995_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,5,0,0,2] [7] [] t26995 = true := by
  decide +kernel
def t26994 : CertTree := (.conflictDup 1 3 8 10)
theorem t26994_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,5,0,7,2] [] [] t26994 = true := by
  decide +kernel
def t26993 : CertTree := (.branch false t52755 [(3,t52756),(4,t52757),(5,t52758),(8,t52759)])
theorem t26993_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,5,7,0,2] [] [] t26993 = true := by
  dsimp only [t26993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52755_ok,t52756_ok,t52757_ok,t52758_ok,t52759_ok]
  decide +kernel
def t26992 : CertTree := (.branch false t52750 [(3,t52751),(4,t52752),(7,t52753),(8,t52754)])
theorem t26992_ok : checkTreeNode 11 72 8 [1,3,6,0,0,7,5,0,0,2] [] [] t26992 = true := by
  dsimp only [t26992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52750_ok,t52751_ok,t52752_ok,t52753_ok,t52754_ok]
  decide +kernel
def t26991 : CertTree := (.branch false t52745 [(3,t52746),(5,t52747),(7,t52748),(8,t52749)])
theorem t26991_ok : checkTreeNode 11 72 8 [1,3,6,0,7,0,5,0,0,2] [] [] t26991 = true := by
  dsimp only [t26991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52745_ok,t52746_ok,t52747_ok,t52748_ok,t52749_ok]
  decide +kernel
def t26990 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t26990_ok : checkTreeNode 11 72 8 [1,3,6,7,0,0,5,0,0,2] [] [] t26990 = true := by
  decide +kernel
def t26989 : CertTree := (.dual 8 [(1,p 0x1554a41c89e68a41842082102),(1,p 0x54842069a2108)] [])
theorem t26989_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,5,0,0,2] [7] [] t26989 = true := by
  decide +kernel
def t11089 : CertTree := (.branch false t26995 [(2,t26996),(4,t26997),(5,t26998),(7,t26999),(8,t27000)])
theorem t11089_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,5,0,0,2] [] [] t11089 = true := by
  dsimp only [t11089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26995_ok,t26996_ok,t26997_ok,t26998_ok,t26999_ok,t27000_ok]
  decide +kernel
def t11088 : CertTree := (.branch false t26989 [(3,t26990),(4,t26991),(5,t26992),(7,t26993),(8,t26994)])
theorem t11088_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,5,0,0,2] [] [] t11088 = true := by
  dsimp only [t11088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26989_ok,t26990_ok,t26991_ok,t26992_ok,t26993_ok,t26994_ok]
  decide +kernel
end Pure11L72
