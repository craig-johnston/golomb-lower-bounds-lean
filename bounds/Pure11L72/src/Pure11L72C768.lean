import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230590 : CertTree := (.conflictDup 1 5 7 10)
theorem t230590_ok : checkTreeNode 11 72 20 [1,4,8,10,6,11,3,19,7,2] [15] [] t230590 = true := by
  decide +kernel
def t230589 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230589_ok : checkTreeNode 11 72 20 [1,4,8,10,6,11,3,0,7,2] [19,15] [] t230589 = true := by
  decide +kernel
def t230464 : CertTree := (.branch false t230589 [(7,t230590)])
theorem t230464_ok : checkTreeNode 11 72 19 [1,4,8,10,6,11,3,0,7,2] [15] [] t230464 = true := by
  dsimp only [t230464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230589_ok,t230590_ok]
  decide +kernel
def t230104 : CertTree := (.advance 2 4 t230464)
theorem t230104_ok : checkTreeNode 11 72 18 [1,4,8,10,6,11,3,0,7,2] [15] [] t230104 = true := by
  dsimp only [t230104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230464_ok]
  decide +kernel
def t229254 : CertTree := (.advance 4 6 t230104)
theorem t229254_ok : checkTreeNode 11 72 17 [1,4,8,10,6,11,3,0,7,2] [15] [] t229254 = true := by
  dsimp only [t229254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230104_ok]
  decide +kernel
def t227211 : CertTree := (.conflictDup 2 5 7 10)
theorem t227211_ok : checkTreeNode 11 72 16 [1,4,8,10,6,11,3,15,7,2] [] [] t227211 = true := by
  decide +kernel
def t227210 : CertTree := (.advance 3 5 t229254)
theorem t227210_ok : checkTreeNode 11 72 16 [1,4,8,10,6,11,3,0,7,2] [15] [] t227210 = true := by
  dsimp only [t227210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229254_ok]
  decide +kernel
def t227209 : CertTree := (.conflictDup 3 5 6 10)
theorem t227209_ok : checkTreeNode 11 72 16 [1,4,8,15,6,14,3,7,9,2] [] [] t227209 = true := by
  decide +kernel
def t227208 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t227208_ok : checkTreeNode 11 72 16 [1,4,8,0,6,14,3,7,9,2] [15] [] t227208 = true := by
  decide +kernel
def t227207 : CertTree := (.conflictDup 5 7 7 10)
theorem t227207_ok : checkTreeNode 11 72 16 [1,4,8,14,6,15,3,7,9,2] [] [] t227207 = true := by
  decide +kernel
def t227206 : CertTree := (.dual 4 [(1,p 0x1e398a)] [])
theorem t227206_ok : checkTreeNode 11 72 16 [1,4,8,14,6,0,3,7,9,2] [15] [] t227206 = true := by
  decide +kernel
def t223337 : CertTree := (.branch false t227210 [(7,t227211)])
theorem t223337_ok : checkTreeNode 11 72 15 [1,4,8,10,6,11,3,0,7,2] [] [] t223337 = true := by
  dsimp only [t223337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227210_ok,t227211_ok]
  decide +kernel
def t223336 : CertTree := (.branch false t227208 [(3,t227209)])
theorem t223336_ok : checkTreeNode 11 72 15 [1,4,8,0,6,14,3,7,9,2] [] [] t223336 = true := by
  dsimp only [t223336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227208_ok,t227209_ok]
  decide +kernel
def t223335 : CertTree := (.branch false t227206 [(5,t227207)])
theorem t223335_ok : checkTreeNode 11 72 15 [1,4,8,14,6,0,3,7,9,2] [] [] t223335 = true := by
  dsimp only [t223335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227206_ok,t227207_ok]
  decide +kernel
def t223334 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t223334_ok : checkTreeNode 11 72 15 [1,4,8,0,6,0,3,7,9,2] [14] [] t223334 = true := by
  decide +kernel
def t223333 : CertTree := (.conflictDup 5 7 7 9)
theorem t223333_ok : checkTreeNode 11 72 15 [1,4,0,7,6,14,3,9,8,2] [11] [] t223333 = true := by
  decide +kernel
def t223332 : CertTree := (.conflictDup 0 3 7 10)
theorem t223332_ok : checkTreeNode 11 72 15 [1,4,14,7,6,0,3,9,8,2] [11] [] t223332 = true := by
  decide +kernel
def t223331 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t223331_ok : checkTreeNode 11 72 15 [1,4,0,7,6,0,3,9,8,2] [14,11] [] t223331 = true := by
  decide +kernel
def t223330 : CertTree := (.conflictDup 3 6 7 9)
theorem t223330_ok : checkTreeNode 11 72 15 [1,4,0,7,6,9,3,14,8,2] [11] [] t223330 = true := by
  decide +kernel
def t223329 : CertTree := (.conflictDup 1 3 4 7)
theorem t223329_ok : checkTreeNode 11 72 15 [1,4,14,7,6,9,3,0,8,2] [11] [] t223329 = true := by
  decide +kernel
def t223328 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223328_ok : checkTreeNode 11 72 15 [1,4,0,7,6,9,3,0,8,2] [14,11] [] t223328 = true := by
  decide +kernel
def t214212 : CertTree := (.conflictDup 3 5 6 8)
theorem t214212_ok : checkTreeNode 11 72 14 [1,4,0,10,6,8,3,13,7,2] [12] [] t214212 = true := by
  decide +kernel
def t214211 : CertTree := (.conflictDup 1 3 4 7)
theorem t214211_ok : checkTreeNode 11 72 14 [1,4,13,10,6,8,3,0,7,2] [12] [] t214211 = true := by
  decide +kernel
def t214210 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214210_ok : checkTreeNode 11 72 14 [1,4,0,10,6,8,3,0,7,2] [13,12] [] t214210 = true := by
  decide +kernel
def t214209 : CertTree := (.advance 5 7 t223337)
theorem t214209_ok : checkTreeNode 11 72 14 [1,4,8,10,6,11,3,0,7,2] [] [] t214209 = true := by
  dsimp only [t214209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223337_ok]
  decide +kernel
def t214208 : CertTree := (.conflictDup 1 5 5 9)
theorem t214208_ok : checkTreeNode 11 72 14 [1,4,13,10,6,11,3,12,7,2] [8] [] t214208 = true := by
  decide +kernel
def t214207 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t214207_ok : checkTreeNode 11 72 14 [1,4,0,10,6,11,3,12,7,2] [13,8] [] t214207 = true := by
  decide +kernel
def t214206 : CertTree := (.conflictDup 5 7 7 9)
theorem t214206_ok : checkTreeNode 11 72 14 [1,4,0,8,6,13,3,7,9,2] [12] [] t214206 = true := by
  decide +kernel
def t214205 : CertTree := (.conflictDup 0 3 7 10)
theorem t214205_ok : checkTreeNode 11 72 14 [1,4,13,8,6,0,3,7,9,2] [12] [] t214205 = true := by
  decide +kernel
def t214204 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214204_ok : checkTreeNode 11 72 14 [1,4,0,8,6,0,3,7,9,2] [13,12] [] t214204 = true := by
  decide +kernel
def t214203 : CertTree := (.branch false t223334 [(3,t223335),(5,t223336)])
theorem t214203_ok : checkTreeNode 11 72 14 [1,4,8,0,6,0,3,7,9,2] [] [] t214203 = true := by
  dsimp only [t214203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223334_ok,t223335_ok,t223336_ok]
  decide +kernel
def t214202 : CertTree := (.branch false t223331 [(2,t223332),(5,t223333)])
theorem t214202_ok : checkTreeNode 11 72 14 [1,4,0,7,6,0,3,9,8,2] [11] [] t214202 = true := by
  dsimp only [t214202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223331_ok,t223332_ok,t223333_ok]
  decide +kernel
def t214201 : CertTree := (.branch false t223328 [(2,t223329),(7,t223330)])
theorem t214201_ok : checkTreeNode 11 72 14 [1,4,0,7,6,9,3,0,8,2] [11] [] t214201 = true := by
  dsimp only [t214201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223328_ok,t223329_ok,t223330_ok]
  decide +kernel
def t214200 : CertTree := (.conflictDup 0 4 7 9)
theorem t214200_ok : checkTreeNode 11 72 14 [1,4,7,9,6,0,3,13,8,2] [] [] t214200 = true := by
  decide +kernel
def t214199 : CertTree := (.conflictDup 2 4 5 7)
theorem t214199_ok : checkTreeNode 11 72 14 [1,4,7,9,6,13,3,0,8,2] [] [] t214199 = true := by
  decide +kernel
def t214198 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t214198_ok : checkTreeNode 11 72 14 [1,4,7,9,6,0,3,0,8,2] [13] [] t214198 = true := by
  decide +kernel
def t195816 : CertTree := (.conflictDup 5 7 7 9)
theorem t195816_ok : checkTreeNode 11 72 13 [1,4,0,10,6,12,3,8,7,2] [] [] t195816 = true := by
  decide +kernel
def t195815 : CertTree := (.conflictDup 0 3 7 10)
theorem t195815_ok : checkTreeNode 11 72 13 [1,4,12,10,6,0,3,8,7,2] [] [] t195815 = true := by
  decide +kernel
def t195814 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t195814_ok : checkTreeNode 11 72 13 [1,4,0,10,6,0,3,8,7,2] [12] [] t195814 = true := by
  decide +kernel
def t195813 : CertTree := (.conflictDup 3 6 6 10)
theorem t195813_ok : checkTreeNode 11 72 13 [1,4,0,10,6,8,3,12,7,2] [] [] t195813 = true := by
  decide +kernel
def t195812 : CertTree := (.conflictDup 0 3 4 7)
theorem t195812_ok : checkTreeNode 11 72 13 [1,4,12,10,6,8,3,0,7,2] [] [] t195812 = true := by
  decide +kernel
def t195811 : CertTree := (.branch false t214210 [(2,t214211),(7,t214212)])
theorem t195811_ok : checkTreeNode 11 72 13 [1,4,0,10,6,8,3,0,7,2] [12] [] t195811 = true := by
  dsimp only [t195811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214210_ok,t214211_ok,t214212_ok]
  decide +kernel
def t195810 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t195810_ok : checkTreeNode 11 72 13 [1,4,0,8,6,12,3,10,7,2] [11] [] t195810 = true := by
  decide +kernel
def t195809 : CertTree := (.conflictDup 0 3 7 9)
theorem t195809_ok : checkTreeNode 11 72 13 [1,4,12,8,6,0,3,10,7,2] [11] [] t195809 = true := by
  decide +kernel
def t195808 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195808_ok : checkTreeNode 11 72 13 [1,4,0,8,6,0,3,10,7,2] [12,11] [] t195808 = true := by
  decide +kernel
def t195807 : CertTree := (.conflictDup 4 7 7 9)
theorem t195807_ok : checkTreeNode 11 72 13 [1,4,0,8,6,10,3,12,7,2] [11] [] t195807 = true := by
  decide +kernel
def t195806 : CertTree := (.conflictDup 1 3 4 6)
theorem t195806_ok : checkTreeNode 11 72 13 [1,4,12,8,6,10,3,0,7,2] [11] [] t195806 = true := by
  decide +kernel
def t195805 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195805_ok : checkTreeNode 11 72 13 [1,4,0,8,6,10,3,0,7,2] [12,11] [] t195805 = true := by
  decide +kernel
def t195804 : CertTree := (.advance 0 3 t214209)
theorem t195804_ok : checkTreeNode 11 72 13 [1,4,8,10,6,11,3,0,7,2] [] [] t195804 = true := by
  dsimp only [t195804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214209_ok]
  decide +kernel
def t195803 : CertTree := (.conflictDup 4 7 7 9)
theorem t195803_ok : checkTreeNode 11 72 13 [1,4,0,11,6,10,3,12,7,2] [8] [] t195803 = true := by
  decide +kernel
def t195802 : CertTree := (.conflictDup 1 3 4 6)
theorem t195802_ok : checkTreeNode 11 72 13 [1,4,12,11,6,10,3,0,7,2] [8] [] t195802 = true := by
  decide +kernel
def t195801 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195801_ok : checkTreeNode 11 72 13 [1,4,0,11,6,10,3,0,7,2] [12,8] [] t195801 = true := by
  decide +kernel
def t195800 : CertTree := (.branch false t214207 [(2,t214208)])
theorem t195800_ok : checkTreeNode 11 72 13 [1,4,0,10,6,11,3,12,7,2] [8] [] t195800 = true := by
  dsimp only [t195800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214207_ok,t214208_ok]
  decide +kernel
def t195799 : CertTree := (.conflictDup 0 3 4 6)
theorem t195799_ok : checkTreeNode 11 72 13 [1,4,12,10,6,11,3,0,7,2] [8] [] t195799 = true := by
  decide +kernel
def t195798 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195798_ok : checkTreeNode 11 72 13 [1,4,0,10,6,11,3,0,7,2] [12,8] [] t195798 = true := by
  decide +kernel
def t195797 : CertTree := (.conflictDup 2 4 7 10)
theorem t195797_ok : checkTreeNode 11 72 13 [1,4,10,11,6,0,3,12,7,2] [8] [] t195797 = true := by
  decide +kernel
def t195796 : CertTree := (.conflictDup 0 3 5 7)
theorem t195796_ok : checkTreeNode 11 72 13 [1,4,10,11,6,12,3,0,7,2] [8] [] t195796 = true := by
  decide +kernel
def t195795 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t195795_ok : checkTreeNode 11 72 13 [1,4,10,11,6,0,3,0,7,2] [12,8] [] t195795 = true := by
  decide +kernel
def t195794 : CertTree := (.conflictDup 4 6 8 10)
theorem t195794_ok : checkTreeNode 11 72 13 [1,4,0,9,6,8,3,7,12,2] [] [] t195794 = true := by
  decide +kernel
def t195793 : CertTree := (.conflictDup 0 3 4 7)
theorem t195793_ok : checkTreeNode 11 72 13 [1,4,12,9,6,8,3,7,0,2] [] [] t195793 = true := by
  decide +kernel
def t195792 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195792_ok : checkTreeNode 11 72 13 [1,4,0,9,6,8,3,7,0,2] [12] [] t195792 = true := by
  decide +kernel
def t195791 : CertTree := (.conflictDup 4 6 7 10)
theorem t195791_ok : checkTreeNode 11 72 13 [1,4,0,8,6,12,3,7,9,2] [] [] t195791 = true := by
  decide +kernel
def t195790 : CertTree := (.conflictDup 1 3 7 9)
theorem t195790_ok : checkTreeNode 11 72 13 [1,4,12,8,6,0,3,7,9,2] [] [] t195790 = true := by
  decide +kernel
def t195789 : CertTree := (.branch false t214204 [(2,t214205),(5,t214206)])
theorem t195789_ok : checkTreeNode 11 72 13 [1,4,0,8,6,0,3,7,9,2] [12] [] t195789 = true := by
  dsimp only [t195789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214204_ok,t214205_ok,t214206_ok]
  decide +kernel
def t195788 : CertTree := (.advance 0 3 t214203)
theorem t195788_ok : checkTreeNode 11 72 13 [1,4,8,0,6,0,3,7,9,2] [] [] t195788 = true := by
  dsimp only [t195788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214203_ok]
  decide +kernel
def t195787 : CertTree := (.conflictDup 3 6 7 10)
theorem t195787_ok : checkTreeNode 11 72 13 [1,4,0,9,6,7,3,8,12,2] [] [] t195787 = true := by
  decide +kernel
def t195786 : CertTree := (.conflictDup 1 3 4 7)
theorem t195786_ok : checkTreeNode 11 72 13 [1,4,12,9,6,7,3,8,0,2] [] [] t195786 = true := by
  decide +kernel
def t195785 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195785_ok : checkTreeNode 11 72 13 [1,4,0,9,6,7,3,8,0,2] [12] [] t195785 = true := by
  decide +kernel
def t195784 : CertTree := (.conflictDup 3 6 7 9)
theorem t195784_ok : checkTreeNode 11 72 13 [1,4,0,8,6,7,3,12,9,2] [] [] t195784 = true := by
  decide +kernel
def t195783 : CertTree := (.conflictDup 1 3 4 7)
theorem t195783_ok : checkTreeNode 11 72 13 [1,4,12,8,6,7,3,0,9,2] [] [] t195783 = true := by
  decide +kernel
def t195782 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t195782_ok : checkTreeNode 11 72 13 [1,4,0,8,6,7,3,0,9,2] [12] [] t195782 = true := by
  decide +kernel
def t195781 : CertTree := (.advance 3 5 t214202)
theorem t195781_ok : checkTreeNode 11 72 13 [1,4,0,7,6,0,3,9,8,2] [11] [] t195781 = true := by
  dsimp only [t195781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214202_ok]
  decide +kernel
def t195780 : CertTree := (.advance 3 5 t214201)
theorem t195780_ok : checkTreeNode 11 72 13 [1,4,0,7,6,9,3,0,8,2] [11] [] t195780 = true := by
  dsimp only [t195780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214201_ok]
  decide +kernel
def t195779 : CertTree := (.branch false t214198 [(5,t214199),(7,t214200)])
theorem t195779_ok : checkTreeNode 11 72 13 [1,4,7,9,6,0,3,0,8,2] [] [] t195779 = true := by
  dsimp only [t195779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214198_ok,t214199_ok,t214200_ok]
  decide +kernel
def t167103 : CertTree := (.branch false t195814 [(2,t195815),(5,t195816)])
theorem t167103_ok : checkTreeNode 11 72 12 [1,4,0,10,6,0,3,8,7,2] [] [] t167103 = true := by
  dsimp only [t167103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195814_ok,t195815_ok,t195816_ok]
  decide +kernel
def t167102 : CertTree := (.branch false t195811 [(2,t195812),(7,t195813)])
theorem t167102_ok : checkTreeNode 11 72 12 [1,4,0,10,6,8,3,0,7,2] [] [] t167102 = true := by
  dsimp only [t167102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195811_ok,t195812_ok,t195813_ok]
  decide +kernel
def t167101 : CertTree := (.conflictDup 4 6 7 9)
theorem t167101_ok : checkTreeNode 11 72 12 [1,4,0,8,6,11,3,10,7,2] [] [] t167101 = true := by
  decide +kernel
def t167100 : CertTree := (.conflictDup 2 4 7 10)
theorem t167100_ok : checkTreeNode 11 72 12 [1,4,11,8,6,0,3,10,7,2] [] [] t167100 = true := by
  decide +kernel
def t167099 : CertTree := (.branch false t195808 [(2,t195809),(5,t195810)])
theorem t167099_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,3,10,7,2] [11] [] t167099 = true := by
  dsimp only [t167099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195808_ok,t195809_ok,t195810_ok]
  decide +kernel
def t167098 : CertTree := (.conflictDup 3 5 6 8)
theorem t167098_ok : checkTreeNode 11 72 12 [1,4,0,8,6,10,3,11,7,2] [] [] t167098 = true := by
  decide +kernel
def t167097 : CertTree := (.conflictDup 2 4 4 7)
theorem t167097_ok : checkTreeNode 11 72 12 [1,4,11,8,6,10,3,0,7,2] [] [] t167097 = true := by
  decide +kernel
def t167096 : CertTree := (.branch false t195805 [(2,t195806),(7,t195807)])
theorem t167096_ok : checkTreeNode 11 72 12 [1,4,0,8,6,10,3,0,7,2] [11] [] t167096 = true := by
  dsimp only [t167096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195805_ok,t195806_ok,t195807_ok]
  decide +kernel
def t167095 : CertTree := (.conflictDup 3 5 6 8)
theorem t167095_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,3,11,7,2] [10] [] t167095 = true := by
  decide +kernel
def t167094 : CertTree := (.conflictDup 3 5 5 7)
theorem t167094_ok : checkTreeNode 11 72 12 [1,4,0,8,6,11,3,0,7,2] [10] [] t167094 = true := by
  decide +kernel
def t167093 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t167093_ok : checkTreeNode 11 72 12 [1,4,11,8,6,0,3,0,7,2] [10] [] t167093 = true := by
  decide +kernel
def t167092 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167092_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,3,0,7,2] [11,10] [] t167092 = true := by
  decide +kernel
def t167091 : CertTree := (.conflictDup 2 4 7 9)
theorem t167091_ok : checkTreeNode 11 72 12 [1,4,8,10,6,0,3,11,7,2] [] [] t167091 = true := by
  decide +kernel
def t167090 : CertTree := (.advance 1 3 t195804)
theorem t167090_ok : checkTreeNode 11 72 12 [1,4,8,10,6,11,3,0,7,2] [] [] t167090 = true := by
  dsimp only [t167090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195804_ok]
  decide +kernel
def t167089 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t167089_ok : checkTreeNode 11 72 12 [1,4,8,10,6,0,3,0,7,2] [11] [] t167089 = true := by
  decide +kernel
def t167088 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t167088_ok : checkTreeNode 11 72 12 [1,4,8,0,6,0,3,11,7,2] [10] [] t167088 = true := by
  decide +kernel
def t167087 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t167087_ok : checkTreeNode 11 72 12 [1,4,8,0,6,11,3,0,7,2] [10] [] t167087 = true := by
  decide +kernel
def t167086 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t167086_ok : checkTreeNode 11 72 12 [1,4,8,11,6,0,3,0,7,2] [10] [] t167086 = true := by
  decide +kernel
def t167085 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167085_ok : checkTreeNode 11 72 12 [1,4,8,0,6,0,3,0,7,2] [11,10] [] t167085 = true := by
  decide +kernel
def t167084 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t167084_ok : checkTreeNode 11 72 12 [1,4,0,0,6,10,3,11,7,2] [8] [] t167084 = true := by
  decide +kernel
def t167083 : CertTree := (.branch false t195801 [(2,t195802),(7,t195803)])
theorem t167083_ok : checkTreeNode 11 72 12 [1,4,0,11,6,10,3,0,7,2] [8] [] t167083 = true := by
  dsimp only [t167083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195801_ok,t195802_ok,t195803_ok]
  decide +kernel
def t167082 : CertTree := (.conflictDup 0 3 4 6)
theorem t167082_ok : checkTreeNode 11 72 12 [1,4,11,0,6,10,3,0,7,2] [8] [] t167082 = true := by
  decide +kernel
def t167081 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t167081_ok : checkTreeNode 11 72 12 [1,4,0,0,6,10,3,0,7,2] [11,8] [] t167081 = true := by
  decide +kernel
def t167080 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t167080_ok : checkTreeNode 11 72 12 [1,4,0,10,6,0,3,11,7,2] [8] [] t167080 = true := by
  decide +kernel
def t167079 : CertTree := (.branch false t195798 [(2,t195799),(7,t195800)])
theorem t167079_ok : checkTreeNode 11 72 12 [1,4,0,10,6,11,3,0,7,2] [8] [] t167079 = true := by
  dsimp only [t167079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195798_ok,t195799_ok,t195800_ok]
  decide +kernel
def t167078 : CertTree := (.conflictDup 0 3 3 5)
theorem t167078_ok : checkTreeNode 11 72 12 [1,4,11,10,6,0,3,0,7,2] [8] [] t167078 = true := by
  decide +kernel
def t167077 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167077_ok : checkTreeNode 11 72 12 [1,4,0,10,6,0,3,0,7,2] [11,8] [] t167077 = true := by
  decide +kernel
def t167076 : CertTree := (.conflictDup 1 3 6 8)
theorem t167076_ok : checkTreeNode 11 72 12 [1,4,10,0,6,0,3,11,7,2] [8] [] t167076 = true := by
  decide +kernel
def t167075 : CertTree := (.conflictDup 1 3 5 7)
theorem t167075_ok : checkTreeNode 11 72 12 [1,4,10,0,6,11,3,0,7,2] [8] [] t167075 = true := by
  decide +kernel
def t167074 : CertTree := (.branch false t195795 [(5,t195796),(7,t195797)])
theorem t167074_ok : checkTreeNode 11 72 12 [1,4,10,11,6,0,3,0,7,2] [8] [] t167074 = true := by
  dsimp only [t167074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195795_ok,t195796_ok,t195797_ok]
  decide +kernel
def t167073 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167073_ok : checkTreeNode 11 72 12 [1,4,10,0,6,0,3,0,7,2] [11,8] [] t167073 = true := by
  decide +kernel
def t167072 : CertTree := (.branch false t195792 [(2,t195793),(8,t195794)])
theorem t167072_ok : checkTreeNode 11 72 12 [1,4,0,9,6,8,3,7,0,2] [] [] t167072 = true := by
  dsimp only [t167072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195792_ok,t195793_ok,t195794_ok]
  decide +kernel
def t167071 : CertTree := (.branch false t195789 [(2,t195790),(5,t195791)])
theorem t167071_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,3,7,9,2] [] [] t167071 = true := by
  dsimp only [t167071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195789_ok,t195790_ok,t195791_ok]
  decide +kernel
def t167070 : CertTree := (.conflictDup 4 7 7 9)
theorem t167070_ok : checkTreeNode 11 72 12 [1,4,0,8,6,9,3,7,11,2] [] [] t167070 = true := by
  decide +kernel
def t167069 : CertTree := (.conflictDup 2 4 5 8)
theorem t167069_ok : checkTreeNode 11 72 12 [1,4,11,8,6,9,3,7,0,2] [] [] t167069 = true := by
  decide +kernel
def t167068 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167068_ok : checkTreeNode 11 72 12 [1,4,0,8,6,9,3,7,0,2] [11] [] t167068 = true := by
  decide +kernel
def t167067 : CertTree := (.advance 1 3 t195788)
theorem t167067_ok : checkTreeNode 11 72 12 [1,4,8,0,6,0,3,7,9,2] [] [] t167067 = true := by
  dsimp only [t167067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195788_ok]
  decide +kernel
def t167066 : CertTree := (.conflictDup 0 3 8 10)
theorem t167066_ok : checkTreeNode 11 72 12 [1,4,8,9,6,0,3,7,11,2] [] [] t167066 = true := by
  decide +kernel
def t167065 : CertTree := (.conflictDup 1 4 5 8)
theorem t167065_ok : checkTreeNode 11 72 12 [1,4,8,9,6,11,3,7,0,2] [] [] t167065 = true := by
  decide +kernel
def t167064 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167064_ok : checkTreeNode 11 72 12 [1,4,8,9,6,0,3,7,0,2] [11] [] t167064 = true := by
  decide +kernel
def t167063 : CertTree := (.branch false t195785 [(2,t195786),(8,t195787)])
theorem t167063_ok : checkTreeNode 11 72 12 [1,4,0,9,6,7,3,8,0,2] [] [] t167063 = true := by
  dsimp only [t167063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195785_ok,t195786_ok,t195787_ok]
  decide +kernel
def t167062 : CertTree := (.branch false t195782 [(2,t195783),(7,t195784)])
theorem t167062_ok : checkTreeNode 11 72 12 [1,4,0,8,6,7,3,0,9,2] [] [] t167062 = true := by
  dsimp only [t167062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195782_ok,t195783_ok,t195784_ok]
  decide +kernel
def t167061 : CertTree := (.conflictDup 4 6 8 10)
theorem t167061_ok : checkTreeNode 11 72 12 [1,4,0,8,6,7,3,9,11,2] [] [] t167061 = true := by
  decide +kernel
def t167060 : CertTree := (.conflictDup 2 4 5 8)
theorem t167060_ok : checkTreeNode 11 72 12 [1,4,11,8,6,7,3,9,0,2] [] [] t167060 = true := by
  decide +kernel
def t167059 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167059_ok : checkTreeNode 11 72 12 [1,4,0,8,6,7,3,9,0,2] [11] [] t167059 = true := by
  decide +kernel
def t167058 : CertTree := (.conflictDup 4 6 7 9)
theorem t167058_ok : checkTreeNode 11 72 12 [1,4,0,7,6,11,3,9,8,2] [] [] t167058 = true := by
  decide +kernel
def t167057 : CertTree := (.conflictDup 1 4 6 10)
theorem t167057_ok : checkTreeNode 11 72 12 [1,4,11,7,6,0,3,9,8,2] [] [] t167057 = true := by
  decide +kernel
def t167056 : CertTree := (.advance 6 8 t195781)
theorem t167056_ok : checkTreeNode 11 72 12 [1,4,0,7,6,0,3,9,8,2] [11] [] t167056 = true := by
  dsimp only [t167056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195781_ok]
  decide +kernel
def t167055 : CertTree := (.conflictDup 3 6 6 9)
theorem t167055_ok : checkTreeNode 11 72 12 [1,4,0,7,6,9,3,11,8,2] [] [] t167055 = true := by
  decide +kernel
def t167054 : CertTree := (.conflictDup 2 4 4 7)
theorem t167054_ok : checkTreeNode 11 72 12 [1,4,11,7,6,9,3,0,8,2] [] [] t167054 = true := by
  decide +kernel
def t167053 : CertTree := (.advance 5 7 t195780)
theorem t167053_ok : checkTreeNode 11 72 12 [1,4,0,7,6,9,3,0,8,2] [11] [] t167053 = true := by
  dsimp only [t167053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195780_ok]
  decide +kernel
def t167052 : CertTree := (.advance 0 3 t195779)
theorem t167052_ok : checkTreeNode 11 72 12 [1,4,7,9,6,0,3,0,8,2] [] [] t167052 = true := by
  dsimp only [t167052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195779_ok]
  decide +kernel
def t130550 : CertTree := (.dual 10000 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2),(1667,p 0x2108)] [])
theorem t130550_ok : checkTreeNode 11 72 11 [1,4,0,0,6,10,3,8,7,2] [] [] t130550 = true := by
  decide +kernel
def t130549 : CertTree := (.advance 6 8 t167103)
theorem t130549_ok : checkTreeNode 11 72 11 [1,4,0,10,6,0,3,8,7,2] [] [] t130549 = true := by
  dsimp only [t130549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167103_ok]
  decide +kernel
def t130548 : CertTree := (.conflictDup 0 3 7 9)
theorem t130548_ok : checkTreeNode 11 72 11 [1,4,10,0,6,0,3,8,7,2] [] [] t130548 = true := by
  decide +kernel
def t130547 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t130547_ok : checkTreeNode 11 72 11 [1,4,0,0,6,0,3,8,7,2] [10] [] t130547 = true := by
  decide +kernel
def t130546 : CertTree := (.conflictDup 4 7 7 9)
theorem t130546_ok : checkTreeNode 11 72 11 [1,4,0,0,6,8,3,10,7,2] [] [] t130546 = true := by
  decide +kernel
def t130545 : CertTree := (.advance 5 7 t167102)
theorem t130545_ok : checkTreeNode 11 72 11 [1,4,0,10,6,8,3,0,7,2] [] [] t130545 = true := by
  dsimp only [t130545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167102_ok]
  decide +kernel
def t130544 : CertTree := (.conflictDup 1 3 4 6)
theorem t130544_ok : checkTreeNode 11 72 11 [1,4,10,0,6,8,3,0,7,2] [] [] t130544 = true := by
  decide +kernel
def t130543 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t130543_ok : checkTreeNode 11 72 11 [1,4,0,0,6,8,3,0,7,2] [10] [] t130543 = true := by
  decide +kernel
def t130542 : CertTree := (.branch false t167099 [(2,t167100),(5,t167101)])
theorem t130542_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,3,10,7,2] [] [] t130542 = true := by
  dsimp only [t130542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167099_ok,t167100_ok,t167101_ok]
  decide +kernel
def t130541 : CertTree := (.branch false t167096 [(2,t167097),(7,t167098)])
theorem t130541_ok : checkTreeNode 11 72 11 [1,4,0,8,6,10,3,0,7,2] [] [] t130541 = true := by
  dsimp only [t130541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167096_ok,t167097_ok,t167098_ok]
  decide +kernel
def t130540 : CertTree := (.conflictDup 1 3 3 5)
theorem t130540_ok : checkTreeNode 11 72 11 [1,4,10,8,6,0,3,0,7,2] [] [] t130540 = true := by
  decide +kernel
def t130539 : CertTree := (.branch false t167092 [(2,t167093),(5,t167094),(7,t167095)])
theorem t130539_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,3,0,7,2] [10] [] t130539 = true := by
  dsimp only [t130539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167092_ok,t167093_ok,t167094_ok,t167095_ok]
  decide +kernel
def t130538 : CertTree := (.conflictDup 0 3 6 8)
theorem t130538_ok : checkTreeNode 11 72 11 [1,4,8,0,6,0,3,10,7,2] [] [] t130538 = true := by
  decide +kernel
def t130537 : CertTree := (.conflictDup 0 3 5 7)
theorem t130537_ok : checkTreeNode 11 72 11 [1,4,8,0,6,10,3,0,7,2] [] [] t130537 = true := by
  decide +kernel
def t130536 : CertTree := (.branch false t167089 [(5,t167090),(7,t167091)])
theorem t130536_ok : checkTreeNode 11 72 11 [1,4,8,10,6,0,3,0,7,2] [] [] t130536 = true := by
  dsimp only [t130536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167089_ok,t167090_ok,t167091_ok]
  decide +kernel
def t130535 : CertTree := (.branch false t167085 [(3,t167086),(5,t167087),(7,t167088)])
theorem t130535_ok : checkTreeNode 11 72 11 [1,4,8,0,6,0,3,0,7,2] [10] [] t130535 = true := by
  dsimp only [t130535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167085_ok,t167086_ok,t167087_ok,t167088_ok]
  decide +kernel
def t130534 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t130534_ok : checkTreeNode 11 72 11 [1,4,0,0,6,0,3,10,7,2] [8] [] t130534 = true := by
  decide +kernel
def t130533 : CertTree := (.branch false t167081 [(2,t167082),(3,t167083),(7,t167084)])
theorem t130533_ok : checkTreeNode 11 72 11 [1,4,0,0,6,10,3,0,7,2] [8] [] t130533 = true := by
  dsimp only [t130533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167081_ok,t167082_ok,t167083_ok,t167084_ok]
  decide +kernel
def t130532 : CertTree := (.branch false t167077 [(2,t167078),(5,t167079),(7,t167080)])
theorem t130532_ok : checkTreeNode 11 72 11 [1,4,0,10,6,0,3,0,7,2] [8] [] t130532 = true := by
  dsimp only [t130532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167077_ok,t167078_ok,t167079_ok,t167080_ok]
  decide +kernel
def t130531 : CertTree := (.branch false t167073 [(3,t167074),(5,t167075),(7,t167076)])
theorem t130531_ok : checkTreeNode 11 72 11 [1,4,10,0,6,0,3,0,7,2] [8] [] t130531 = true := by
  dsimp only [t130531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167073_ok,t167074_ok,t167075_ok,t167076_ok]
  decide +kernel
def t130530 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t130530_ok : checkTreeNode 11 72 11 [1,4,0,0,6,0,3,0,7,2] [10,8] [] t130530 = true := by
  decide +kernel
def t130529 : CertTree := (.advance 5 7 t167072)
theorem t130529_ok : checkTreeNode 11 72 11 [1,4,0,9,6,8,3,7,0,2] [] [] t130529 = true := by
  dsimp only [t130529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167072_ok]
  decide +kernel
def t130528 : CertTree := (.advance 8 10 t167071)
theorem t130528_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,3,7,9,2] [] [] t130528 = true := by
  dsimp only [t130528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167071_ok]
  decide +kernel
def t130527 : CertTree := (.branch false t167068 [(2,t167069),(8,t167070)])
theorem t130527_ok : checkTreeNode 11 72 11 [1,4,0,8,6,9,3,7,0,2] [] [] t130527 = true := by
  dsimp only [t130527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167068_ok,t167069_ok,t167070_ok]
  decide +kernel
def t130526 : CertTree := (.advance 8 10 t167067)
theorem t130526_ok : checkTreeNode 11 72 11 [1,4,8,0,6,0,3,7,9,2] [] [] t130526 = true := by
  dsimp only [t130526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167067_ok]
  decide +kernel
def t130525 : CertTree := (.branch false t167064 [(5,t167065),(8,t167066)])
theorem t130525_ok : checkTreeNode 11 72 11 [1,4,8,9,6,0,3,7,0,2] [] [] t130525 = true := by
  dsimp only [t130525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167064_ok,t167065_ok,t167066_ok]
  decide +kernel
def t130524 : CertTree := (.advance 6 8 t167063)
theorem t130524_ok : checkTreeNode 11 72 11 [1,4,0,9,6,7,3,8,0,2] [] [] t130524 = true := by
  dsimp only [t130524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167063_ok]
  decide +kernel
def t130523 : CertTree := (.advance 8 10 t167062)
theorem t130523_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,3,0,9,2] [] [] t130523 = true := by
  dsimp only [t130523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167062_ok]
  decide +kernel
def t130522 : CertTree := (.branch false t167059 [(2,t167060),(8,t167061)])
theorem t130522_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,3,9,0,2] [] [] t130522 = true := by
  dsimp only [t130522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167059_ok,t167060_ok,t167061_ok]
  decide +kernel
def t130521 : CertTree := (.branch false t167056 [(2,t167057),(5,t167058)])
theorem t130521_ok : checkTreeNode 11 72 11 [1,4,0,7,6,0,3,9,8,2] [] [] t130521 = true := by
  dsimp only [t130521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167056_ok,t167057_ok,t167058_ok]
  decide +kernel
def t130520 : CertTree := (.branch false t167053 [(2,t167054),(7,t167055)])
theorem t130520_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,3,0,8,2] [] [] t130520 = true := by
  dsimp only [t130520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167053_ok,t167054_ok,t167055_ok]
  decide +kernel
def t130519 : CertTree := (.conflictDup 5 7 8 10)
theorem t130519_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,3,8,10,2] [] [] t130519 = true := by
  decide +kernel
def t130518 : CertTree := (.conflictDup 0 3 4 6)
theorem t130518_ok : checkTreeNode 11 72 11 [1,4,10,7,6,9,3,8,0,2] [] [] t130518 = true := by
  decide +kernel
def t130517 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t130517_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,3,8,0,2] [10] [] t130517 = true := by
  decide +kernel
def t130516 : CertTree := (.conflictDup 6 8 8 10)
theorem t130516_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,3,9,10,2] [] [] t130516 = true := by
  decide +kernel
def t130515 : CertTree := (.conflictDup 2 4 4 7)
theorem t130515_ok : checkTreeNode 11 72 11 [1,4,10,7,6,8,3,9,0,2] [] [] t130515 = true := by
  decide +kernel
def t130514 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t130514_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,3,9,0,2] [10] [] t130514 = true := by
  decide +kernel
def t130513 : CertTree := (.advance 1 3 t167052)
theorem t130513_ok : checkTreeNode 11 72 11 [1,4,7,9,6,0,3,0,8,2] [] [] t130513 = true := by
  dsimp only [t130513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167052_ok]
  decide +kernel
def t90941 : CertTree := (.branch false t130547 [(2,t130548),(3,t130549),(5,t130550)])
theorem t90941_ok : checkTreeNode 11 72 10 [1,4,0,0,6,0,3,8,7,2] [] [] t90941 = true := by
  dsimp only [t90941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130547_ok,t130548_ok,t130549_ok,t130550_ok]
  decide +kernel
def t90940 : CertTree := (.branch false t130543 [(2,t130544),(3,t130545),(7,t130546)])
theorem t90940_ok : checkTreeNode 11 72 10 [1,4,0,0,6,8,3,0,7,2] [] [] t90940 = true := by
  dsimp only [t90940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130543_ok,t130544_ok,t130545_ok,t130546_ok]
  decide +kernel
def t90939 : CertTree := (.branch false t130539 [(2,t130540),(5,t130541),(7,t130542)])
theorem t90939_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,3,0,7,2] [] [] t90939 = true := by
  dsimp only [t90939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130539_ok,t130540_ok,t130541_ok,t130542_ok]
  decide +kernel
def t90938 : CertTree := (.branch false t130535 [(3,t130536),(5,t130537),(7,t130538)])
theorem t90938_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,3,0,7,2] [] [] t90938 = true := by
  dsimp only [t90938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130535_ok,t130536_ok,t130537_ok,t130538_ok]
  decide +kernel
def t90937 : CertTree := (.branch false t130530 [(2,t130531),(3,t130532),(5,t130533),(7,t130534)])
theorem t90937_ok : checkTreeNode 11 72 10 [1,4,0,0,6,0,3,0,7,2] [8] [] t90937 = true := by
  dsimp only [t90937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130530_ok,t130531_ok,t130532_ok,t130533_ok,t130534_ok]
  decide +kernel
def t90936 : CertTree := (.conflictDup 5 7 8 10)
theorem t90936_ok : checkTreeNode 11 72 10 [1,4,0,0,6,8,3,7,9,2] [] [] t90936 = true := by
  decide +kernel
def t90935 : CertTree := (.advance 6 8 t130529)
theorem t90935_ok : checkTreeNode 11 72 10 [1,4,0,9,6,8,3,7,0,2] [] [] t90935 = true := by
  dsimp only [t90935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130529_ok]
  decide +kernel
def t90934 : CertTree := (.conflictDup 0 3 4 6)
theorem t90934_ok : checkTreeNode 11 72 10 [1,4,9,0,6,8,3,7,0,2] [] [] t90934 = true := by
  decide +kernel
def t90933 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t90933_ok : checkTreeNode 11 72 10 [1,4,0,0,6,8,3,7,0,2] [9] [] t90933 = true := by
  decide +kernel
def t90932 : CertTree := (.advance 6 8 t130528)
theorem t90932_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,3,7,9,2] [] [] t90932 = true := by
  dsimp only [t90932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130528_ok]
  decide +kernel
def t90931 : CertTree := (.advance 6 8 t130527)
theorem t90931_ok : checkTreeNode 11 72 10 [1,4,0,8,6,9,3,7,0,2] [] [] t90931 = true := by
  dsimp only [t90931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130527_ok]
  decide +kernel
def t90930 : CertTree := (.conflictDup 0 3 3 5)
theorem t90930_ok : checkTreeNode 11 72 10 [1,4,9,8,6,0,3,7,0,2] [] [] t90930 = true := by
  decide +kernel
def t90929 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t90929_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,3,7,0,2] [9] [] t90929 = true := by
  decide +kernel
def t90928 : CertTree := (.advance 6 8 t130526)
theorem t90928_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,3,7,9,2] [] [] t90928 = true := by
  dsimp only [t90928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130526_ok]
  decide +kernel
def t90927 : CertTree := (.conflictDup 1 3 5 7)
theorem t90927_ok : checkTreeNode 11 72 10 [1,4,8,0,6,9,3,7,0,2] [] [] t90927 = true := by
  decide +kernel
def t90926 : CertTree := (.advance 6 8 t130525)
theorem t90926_ok : checkTreeNode 11 72 10 [1,4,8,9,6,0,3,7,0,2] [] [] t90926 = true := by
  dsimp only [t90926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130525_ok]
  decide +kernel
def t90925 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t90925_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,3,7,0,2] [9] [] t90925 = true := by
  decide +kernel
def t90924 : CertTree := (.conflictDup 6 8 8 10)
theorem t90924_ok : checkTreeNode 11 72 10 [1,4,0,0,6,7,3,8,9,2] [] [] t90924 = true := by
  decide +kernel
def t90923 : CertTree := (.advance 5 7 t130524)
theorem t90923_ok : checkTreeNode 11 72 10 [1,4,0,9,6,7,3,8,0,2] [] [] t90923 = true := by
  dsimp only [t90923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130524_ok]
  decide +kernel
def t90922 : CertTree := (.conflictDup 1 3 4 6)
theorem t90922_ok : checkTreeNode 11 72 10 [1,4,9,0,6,7,3,8,0,2] [] [] t90922 = true := by
  decide +kernel
def t90921 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t90921_ok : checkTreeNode 11 72 10 [1,4,0,0,6,7,3,8,0,2] [9] [] t90921 = true := by
  decide +kernel
def t90920 : CertTree := (.advance 5 7 t130523)
theorem t90920_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,3,0,9,2] [] [] t90920 = true := by
  dsimp only [t90920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130523_ok]
  decide +kernel
def t90919 : CertTree := (.advance 5 7 t130522)
theorem t90919_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,3,9,0,2] [] [] t90919 = true := by
  dsimp only [t90919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130522_ok]
  decide +kernel
def t90918 : CertTree := (.conflictDup 1 3 4 6)
theorem t90918_ok : checkTreeNode 11 72 10 [1,4,9,8,6,7,3,0,0,2] [] [] t90918 = true := by
  decide +kernel
def t90917 : CertTree := (.dual 10000 [(3333,p 0x1544841c420c1c318818c2),(1667,p 0x5252)] [])
theorem t90917_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,3,0,0,2] [9] [] t90917 = true := by
  decide +kernel
def t90916 : CertTree := (.advance 8 10 t130521)
theorem t90916_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,3,9,8,2] [] [] t90916 = true := by
  dsimp only [t90916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130521_ok]
  decide +kernel
def t90915 : CertTree := (.advance 8 10 t130520)
theorem t90915_ok : checkTreeNode 11 72 10 [1,4,0,7,6,9,3,0,8,2] [] [] t90915 = true := by
  dsimp only [t90915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130520_ok]
  decide +kernel
def t90914 : CertTree := (.conflictDup 1 3 3 5)
theorem t90914_ok : checkTreeNode 11 72 10 [1,4,9,7,6,0,3,0,8,2] [] [] t90914 = true := by
  decide +kernel
def t90913 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t90913_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,3,0,8,2] [9] [] t90913 = true := by
  decide +kernel
def t90912 : CertTree := (.conflictDup 6 8 8 10)
theorem t90912_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,3,8,9,2] [] [] t90912 = true := by
  decide +kernel
def t90911 : CertTree := (.branch false t130517 [(2,t130518),(8,t130519)])
theorem t90911_ok : checkTreeNode 11 72 10 [1,4,0,7,6,9,3,8,0,2] [] [] t90911 = true := by
  dsimp only [t90911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130517_ok,t130518_ok,t130519_ok]
  decide +kernel
def t90910 : CertTree := (.conflictDup 1 3 3 5)
theorem t90910_ok : checkTreeNode 11 72 10 [1,4,9,7,6,0,3,8,0,2] [] [] t90910 = true := by
  decide +kernel
def t90909 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t90909_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,3,8,0,2] [9] [] t90909 = true := by
  decide +kernel
def t90908 : CertTree := (.conflictDup 5 7 8 10)
theorem t90908_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,3,0,9,2] [] [] t90908 = true := by
  decide +kernel
def t90907 : CertTree := (.branch false t130514 [(2,t130515),(8,t130516)])
theorem t90907_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,3,9,0,2] [] [] t90907 = true := by
  dsimp only [t90907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130514_ok,t130515_ok,t130516_ok]
  decide +kernel
def t90906 : CertTree := (.conflictDup 0 3 4 6)
theorem t90906_ok : checkTreeNode 11 72 10 [1,4,9,7,6,8,3,0,0,2] [] [] t90906 = true := by
  decide +kernel
def t90905 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t90905_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,3,0,0,2] [9] [] t90905 = true := by
  decide +kernel
def t90904 : CertTree := (.conflictDup 0 3 6 8)
theorem t90904_ok : checkTreeNode 11 72 10 [1,4,7,0,6,0,3,9,8,2] [] [] t90904 = true := by
  decide +kernel
def t90903 : CertTree := (.conflictDup 0 3 5 7)
theorem t90903_ok : checkTreeNode 11 72 10 [1,4,7,0,6,9,3,0,8,2] [] [] t90903 = true := by
  decide +kernel
def t90902 : CertTree := (.advance 8 10 t130513)
theorem t90902_ok : checkTreeNode 11 72 10 [1,4,7,9,6,0,3,0,8,2] [] [] t90902 = true := by
  dsimp only [t90902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130513_ok]
  decide +kernel
def t90901 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t90901_ok : checkTreeNode 11 72 10 [1,4,7,0,6,0,3,0,8,2] [9] [] t90901 = true := by
  decide +kernel
def t90900 : CertTree := (.conflictDup 1 3 8 10)
theorem t90900_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,3,0,9,2] [] [] t90900 = true := by
  decide +kernel
def t90899 : CertTree := (.conflictDup 0 3 6 8)
theorem t90899_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,3,9,0,2] [] [] t90899 = true := by
  decide +kernel
def t90898 : CertTree := (.conflictDup 0 3 5 7)
theorem t90898_ok : checkTreeNode 11 72 10 [1,4,7,8,6,9,3,0,0,2] [] [] t90898 = true := by
  decide +kernel
def t90897 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t90897_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,3,0,0,2] [9] [] t90897 = true := by
  decide +kernel
def t90896 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90896_ok : checkTreeNode 11 72 10 [1,4,0,0,6,0,3,9,8,2] [7] [] t90896 = true := by
  decide +kernel
def t90895 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t90895_ok : checkTreeNode 11 72 10 [1,4,0,0,6,9,3,0,8,2] [7] [] t90895 = true := by
  decide +kernel
def t90894 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t90894_ok : checkTreeNode 11 72 10 [1,4,0,9,6,0,3,0,8,2] [7] [] t90894 = true := by
  decide +kernel
def t90893 : CertTree := (.dual 10000 [(588,p 0x2a520e44731468a41852082902),(1177,p 0xa90838f1cc5162106),(588,p 0x22420e3c63142908)] [])
theorem t90893_ok : checkTreeNode 11 72 10 [1,4,9,0,6,0,3,0,8,2] [7] [] t90893 = true := by
  decide +kernel
def t90892 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90892_ok : checkTreeNode 11 72 10 [1,4,0,0,6,0,3,0,8,2] [9,7] [] t90892 = true := by
  decide +kernel
def t54870 : CertTree := (.advance 8 10 t90941)
theorem t54870_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,3,8,7,2] [] [] t54870 = true := by
  dsimp only [t54870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90941_ok]
  decide +kernel
def t54869 : CertTree := (.advance 8 10 t90940)
theorem t54869_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,3,0,7,2] [] [] t54869 = true := by
  dsimp only [t54869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90940_ok]
  decide +kernel
def t54868 : CertTree := (.advance 8 10 t90939)
theorem t54868_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,3,0,7,2] [] [] t54868 = true := by
  dsimp only [t54868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90939_ok]
  decide +kernel
def t54867 : CertTree := (.advance 8 10 t90938)
theorem t54867_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,3,0,7,2] [] [] t54867 = true := by
  dsimp only [t54867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90938_ok]
  decide +kernel
def t54866 : CertTree := (.advance 8 10 t90937)
theorem t54866_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,3,0,7,2] [8] [] t54866 = true := by
  dsimp only [t54866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90937_ok]
  decide +kernel
def t54865 : CertTree := (.conflictDup 6 8 8 10)
theorem t54865_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,3,7,8,2] [] [] t54865 = true := by
  decide +kernel
def t54864 : CertTree := (.branch false t90933 [(2,t90934),(3,t90935),(8,t90936)])
theorem t54864_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,3,7,0,2] [] [] t54864 = true := by
  dsimp only [t54864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90933_ok,t90934_ok,t90935_ok,t90936_ok]
  decide +kernel
def t54863 : CertTree := (.branch false t90929 [(2,t90930),(5,t90931),(8,t90932)])
theorem t54863_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,3,7,0,2] [] [] t54863 = true := by
  dsimp only [t54863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90929_ok,t90930_ok,t90931_ok,t90932_ok]
  decide +kernel
def t54862 : CertTree := (.branch false t90925 [(3,t90926),(5,t90927),(8,t90928)])
theorem t54862_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,3,7,0,2] [] [] t54862 = true := by
  dsimp only [t54862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90925_ok,t90926_ok,t90927_ok,t90928_ok]
  decide +kernel
def t54861 : CertTree := (.dual 10002 [(741,p 0xa94940a49c990628f2c518828c2),(1111,p 0x54a4a078c628b1c318818c2),(370,p 0x94a42108)] [])
theorem t54861_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,3,7,0,2] [8] [] t54861 = true := by
  decide +kernel
def t54860 : CertTree := (.conflictDup 5 7 8 10)
theorem t54860_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,3,0,8,2] [] [] t54860 = true := by
  decide +kernel
def t54859 : CertTree := (.branch false t90921 [(2,t90922),(3,t90923),(8,t90924)])
theorem t54859_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,3,8,0,2] [] [] t54859 = true := by
  dsimp only [t54859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90921_ok,t90922_ok,t90923_ok,t90924_ok]
  decide +kernel
def t54858 : CertTree := (.branch false t90917 [(2,t90918),(7,t90919),(8,t90920)])
theorem t54858_ok : checkTreeNode 11 72 9 [1,4,0,8,6,7,3,0,0,2] [] [] t54858 = true := by
  dsimp only [t54858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90917_ok,t90918_ok,t90919_ok,t90920_ok]
  decide +kernel
def t54857 : CertTree := (.conflictDup 0 3 4 6)
theorem t54857_ok : checkTreeNode 11 72 9 [1,4,8,0,6,7,3,0,0,2] [] [] t54857 = true := by
  decide +kernel
def t54856 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t54856_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,3,0,0,2] [8] [] t54856 = true := by
  decide +kernel
def t54855 : CertTree := (.branch false t90913 [(2,t90914),(5,t90915),(7,t90916)])
theorem t54855_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,3,0,8,2] [] [] t54855 = true := by
  dsimp only [t54855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90913_ok,t90914_ok,t90915_ok,t90916_ok]
  decide +kernel
def t54854 : CertTree := (.branch false t90909 [(2,t90910),(5,t90911),(8,t90912)])
theorem t54854_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,3,8,0,2] [] [] t54854 = true := by
  dsimp only [t54854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90909_ok,t90910_ok,t90911_ok,t90912_ok]
  decide +kernel
def t54853 : CertTree := (.branch false t90905 [(2,t90906),(7,t90907),(8,t90908)])
theorem t54853_ok : checkTreeNode 11 72 9 [1,4,0,7,6,8,3,0,0,2] [] [] t54853 = true := by
  dsimp only [t54853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90905_ok,t90906_ok,t90907_ok,t90908_ok]
  decide +kernel
def t54852 : CertTree := (.conflictDup 0 3 3 5)
theorem t54852_ok : checkTreeNode 11 72 9 [1,4,8,7,6,0,3,0,0,2] [] [] t54852 = true := by
  decide +kernel
def t54851 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t54851_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,3,0,0,2] [8] [] t54851 = true := by
  decide +kernel
def t54850 : CertTree := (.branch false t90901 [(3,t90902),(5,t90903),(7,t90904)])
theorem t54850_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,3,0,8,2] [] [] t54850 = true := by
  dsimp only [t54850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90901_ok,t90902_ok,t90903_ok,t90904_ok]
  decide +kernel
def t54849 : CertTree := (.conflictDup 1 3 6 8)
theorem t54849_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,3,8,0,2] [] [] t54849 = true := by
  decide +kernel
def t54848 : CertTree := (.conflictDup 1 3 5 7)
theorem t54848_ok : checkTreeNode 11 72 9 [1,4,7,0,6,8,3,0,0,2] [] [] t54848 = true := by
  decide +kernel
def t54847 : CertTree := (.branch false t90897 [(5,t90898),(7,t90899),(8,t90900)])
theorem t54847_ok : checkTreeNode 11 72 9 [1,4,7,8,6,0,3,0,0,2] [] [] t54847 = true := by
  dsimp only [t54847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90897_ok,t90898_ok,t90899_ok,t90900_ok]
  decide +kernel
def t54846 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t54846_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,3,0,0,2] [8] [] t54846 = true := by
  decide +kernel
def t54845 : CertTree := (.branch false t90892 [(2,t90893),(3,t90894),(5,t90895),(7,t90896)])
theorem t54845_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,3,0,8,2] [7] [] t54845 = true := by
  dsimp only [t54845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90892_ok,t90893_ok,t90894_ok,t90895_ok,t90896_ok]
  decide +kernel
def t54844 : CertTree := (.dual 10002 [(741,p 0xa94940a49c990628f2c518828c2),(1111,p 0x54a4a078c628b1c318818c2),(370,p 0x94a42108)] [])
theorem t54844_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,3,8,0,2] [7] [] t54844 = true := by
  decide +kernel
def t54843 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t54843_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,3,0,0,2] [7] [] t54843 = true := by
  decide +kernel
def t54842 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t54842_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,3,0,0,2] [7] [] t54842 = true := by
  decide +kernel
def t54841 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t54841_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,3,0,0,2] [7] [] t54841 = true := by
  decide +kernel
def t54840 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t54840_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,3,0,0,2] [8,7] [] t54840 = true := by
  decide +kernel
def t28233 : CertTree := (.branch false t54866 [(2,t54867),(3,t54868),(5,t54869),(7,t54870)])
theorem t28233_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,3,0,7,2] [] [] t28233 = true := by
  dsimp only [t28233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54866_ok,t54867_ok,t54868_ok,t54869_ok,t54870_ok]
  decide +kernel
def t28232 : CertTree := (.branch false t54861 [(2,t54862),(3,t54863),(5,t54864),(8,t54865)])
theorem t28232_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,3,7,0,2] [] [] t28232 = true := by
  dsimp only [t28232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54861_ok,t54862_ok,t54863_ok,t54864_ok,t54865_ok]
  decide +kernel
def t28231 : CertTree := (.branch false t54856 [(2,t54857),(3,t54858),(7,t54859),(8,t54860)])
theorem t28231_ok : checkTreeNode 11 72 8 [1,4,0,0,6,7,3,0,0,2] [] [] t28231 = true := by
  dsimp only [t28231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54856_ok,t54857_ok,t54858_ok,t54859_ok,t54860_ok]
  decide +kernel
def t28230 : CertTree := (.branch false t54851 [(2,t54852),(5,t54853),(7,t54854),(8,t54855)])
theorem t28230_ok : checkTreeNode 11 72 8 [1,4,0,7,6,0,3,0,0,2] [] [] t28230 = true := by
  dsimp only [t28230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54851_ok,t54852_ok,t54853_ok,t54854_ok,t54855_ok]
  decide +kernel
def t28229 : CertTree := (.branch false t54846 [(3,t54847),(5,t54848),(7,t54849),(8,t54850)])
theorem t28229_ok : checkTreeNode 11 72 8 [1,4,7,0,6,0,3,0,0,2] [] [] t28229 = true := by
  dsimp only [t28229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54846_ok,t54847_ok,t54848_ok,t54849_ok,t54850_ok]
  decide +kernel
def t28228 : CertTree := (.branch false t54840 [(2,t54841),(3,t54842),(5,t54843),(7,t54844),(8,t54845)])
theorem t28228_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,3,0,0,2] [7] [] t28228 = true := by
  dsimp only [t28228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54840_ok,t54841_ok,t54842_ok,t54843_ok,t54844_ok,t54845_ok]
  decide +kernel
def t11735 : CertTree := (.branch false t28228 [(2,t28229),(3,t28230),(5,t28231),(7,t28232),(8,t28233)])
theorem t11735_ok : checkTreeNode 11 72 7 [1,4,0,0,6,0,3,0,0,2] [] [] t11735 = true := by
  dsimp only [t11735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28228_ok,t28229_ok,t28230_ok,t28231_ok,t28232_ok,t28233_ok]
  decide +kernel
end Pure11L72
