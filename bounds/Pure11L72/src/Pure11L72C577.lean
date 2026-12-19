import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228041 : CertTree := (.conflictDup 1 4 7 9)
theorem t228041_ok : checkTreeNode 11 72 16 [3,10,1,8,0,7,5,15,4,2] [] [] t228041 = true := by
  decide +kernel
def t228040 : CertTree := (.conflictDup 0 4 4 6)
theorem t228040_ok : checkTreeNode 11 72 16 [3,10,1,8,15,7,5,0,4,2] [] [] t228040 = true := by
  decide +kernel
def t228039 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c62902946)] [])
theorem t228039_ok : checkTreeNode 11 72 16 [3,10,1,8,0,7,5,0,4,2] [15] [] t228039 = true := by
  decide +kernel
def t228038 : CertTree := (.conflictDup 3 5 7 10)
theorem t228038_ok : checkTreeNode 11 72 16 [3,9,1,7,14,11,5,15,4,2] [] [] t228038 = true := by
  decide +kernel
def t228037 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228037_ok : checkTreeNode 11 72 16 [3,9,1,7,14,11,5,0,4,2] [15] [] t228037 = true := by
  decide +kernel
def t228036 : CertTree := (.conflictDup 3 5 5 8)
theorem t228036_ok : checkTreeNode 11 72 16 [3,7,1,15,12,9,5,13,4,2] [] [] t228036 = true := by
  decide +kernel
def t228035 : CertTree := (.dual 1 [] [])
theorem t228035_ok : checkTreeNode 11 72 16 [3,7,1,0,12,9,5,13,4,2] [15] [] t228035 = true := by
  decide +kernel
def t224944 : CertTree := (.conflictDup 0 4 7 10)
theorem t224944_ok : checkTreeNode 11 72 15 [5,3,1,14,7,12,6,10,11,2] [] [] t224944 = true := by
  decide +kernel
def t224943 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224943_ok : checkTreeNode 11 72 15 [5,3,1,0,7,12,6,10,11,2] [14] [] t224943 = true := by
  decide +kernel
def t224942 : CertTree := (.branch false t228039 [(4,t228040),(7,t228041)])
theorem t224942_ok : checkTreeNode 11 72 15 [3,10,1,8,0,7,5,0,4,2] [] [] t224942 = true := by
  dsimp only [t224942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228039_ok,t228040_ok,t228041_ok]
  decide +kernel
def t224941 : CertTree := (.conflictDup 0 4 7 10)
theorem t224941_ok : checkTreeNode 11 72 15 [3,9,1,7,0,11,5,14,4,2] [] [] t224941 = true := by
  decide +kernel
def t224940 : CertTree := (.branch false t228037 [(7,t228038)])
theorem t224940_ok : checkTreeNode 11 72 15 [3,9,1,7,14,11,5,0,4,2] [] [] t224940 = true := by
  dsimp only [t224940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228037_ok,t228038_ok]
  decide +kernel
def t224939 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t224939_ok : checkTreeNode 11 72 15 [3,9,1,7,0,11,5,0,4,2] [14] [] t224939 = true := by
  decide +kernel
def t224938 : CertTree := (.branch false t228035 [(3,t228036)])
theorem t224938_ok : checkTreeNode 11 72 15 [3,7,1,0,12,9,5,13,4,2] [] [] t224938 = true := by
  dsimp only [t224938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228035_ok,t228036_ok]
  decide +kernel
def t218084 : CertTree := (.branch false t224943 [(3,t224944)])
theorem t218084_ok : checkTreeNode 11 72 14 [5,3,1,0,7,12,6,10,11,2] [] [] t218084 = true := by
  dsimp only [t218084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224943_ok,t224944_ok]
  decide +kernel
def t218083 : CertTree := (.advance 0 3 t224942)
theorem t218083_ok : checkTreeNode 11 72 14 [3,10,1,8,0,7,5,0,4,2] [] [] t218083 = true := by
  dsimp only [t218083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224942_ok]
  decide +kernel
def t218082 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t218082_ok : checkTreeNode 11 72 14 [3,8,1,0,7,13,5,10,4,2] [] [] t218082 = true := by
  decide +kernel
def t218081 : CertTree := (.conflictDup 2 4 7 9)
theorem t218081_ok : checkTreeNode 11 72 14 [3,8,1,13,7,0,5,10,4,2] [] [] t218081 = true := by
  decide +kernel
def t218080 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t218080_ok : checkTreeNode 11 72 14 [3,8,1,0,7,0,5,10,4,2] [13] [] t218080 = true := by
  decide +kernel
def t218079 : CertTree := (.conflictDup 4 6 7 9)
theorem t218079_ok : checkTreeNode 11 72 14 [3,8,1,0,7,10,5,13,4,2] [] [] t218079 = true := by
  decide +kernel
def t218078 : CertTree := (.conflictDup 1 4 4 7)
theorem t218078_ok : checkTreeNode 11 72 14 [3,8,1,13,7,10,5,0,4,2] [] [] t218078 = true := by
  decide +kernel
def t218077 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t218077_ok : checkTreeNode 11 72 14 [3,8,1,0,7,10,5,0,4,2] [13] [] t218077 = true := by
  decide +kernel
def t218076 : CertTree := (.branch false t224939 [(4,t224940),(7,t224941)])
theorem t218076_ok : checkTreeNode 11 72 14 [3,9,1,7,0,11,5,0,4,2] [] [] t218076 = true := by
  dsimp only [t218076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224939_ok,t224940_ok,t224941_ok]
  decide +kernel
def t218075 : CertTree := (.advance 5 7 t224938)
theorem t218075_ok : checkTreeNode 11 72 14 [3,7,1,0,12,9,5,13,4,2] [] [] t218075 = true := by
  dsimp only [t218075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224938_ok]
  decide +kernel
def t218074 : CertTree := (.conflictDup 2 4 5 7)
theorem t218074_ok : checkTreeNode 11 72 14 [3,7,1,13,12,9,5,0,4,2] [] [] t218074 = true := by
  decide +kernel
def t218073 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t218073_ok : checkTreeNode 11 72 14 [3,7,1,0,12,9,5,0,4,2] [13] [] t218073 = true := by
  decide +kernel
def t218072 : CertTree := (.conflictDup 5 7 7 10)
theorem t218072_ok : checkTreeNode 11 72 14 [3,7,1,0,9,13,5,12,4,2] [] [] t218072 = true := by
  decide +kernel
def t218071 : CertTree := (.conflictDup 2 5 6 10)
theorem t218071_ok : checkTreeNode 11 72 14 [3,7,1,13,9,0,5,12,4,2] [] [] t218071 = true := by
  decide +kernel
def t218070 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t218070_ok : checkTreeNode 11 72 14 [3,7,1,0,9,0,5,12,4,2] [13] [] t218070 = true := by
  decide +kernel
def t218069 : CertTree := (.conflictDup 5 7 7 9)
theorem t218069_ok : checkTreeNode 11 72 14 [3,7,1,0,9,12,5,13,4,2] [] [] t218069 = true := by
  decide +kernel
def t218068 : CertTree := (.conflictDup 1 4 4 6)
theorem t218068_ok : checkTreeNode 11 72 14 [3,7,1,13,9,12,5,0,4,2] [] [] t218068 = true := by
  decide +kernel
def t218067 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t218067_ok : checkTreeNode 11 72 14 [3,7,1,0,9,12,5,0,4,2] [13] [] t218067 = true := by
  decide +kernel
def t203729 : CertTree := (.advance 8 10 t218084)
theorem t203729_ok : checkTreeNode 11 72 13 [5,3,1,0,7,12,6,10,11,2] [] [] t203729 = true := by
  dsimp only [t203729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218084_ok]
  decide +kernel
def t203728 : CertTree := (.conflictDup 2 4 8 10)
theorem t203728_ok : checkTreeNode 11 72 13 [5,3,1,12,7,0,6,10,11,2] [] [] t203728 = true := by
  decide +kernel
def t203727 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203727_ok : checkTreeNode 11 72 13 [5,3,1,0,7,0,6,10,11,2] [12] [] t203727 = true := by
  decide +kernel
def t203726 : CertTree := (.conflictDup 4 7 7 10)
theorem t203726_ok : checkTreeNode 11 72 13 [5,3,1,0,7,11,6,10,12,2] [] [] t203726 = true := by
  decide +kernel
def t203725 : CertTree := (.conflictDup 1 4 6 8)
theorem t203725_ok : checkTreeNode 11 72 13 [5,3,1,12,7,11,6,10,0,2] [] [] t203725 = true := by
  decide +kernel
def t203724 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203724_ok : checkTreeNode 11 72 13 [5,3,1,0,7,11,6,10,0,2] [12] [] t203724 = true := by
  decide +kernel
def t203723 : CertTree := (.advance 0 2 t218083)
theorem t203723_ok : checkTreeNode 11 72 13 [3,10,1,8,0,7,5,0,4,2] [] [] t203723 = true := by
  dsimp only [t203723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218083_ok]
  decide +kernel
def t203722 : CertTree := (.conflictDup 2 5 7 9)
theorem t203722_ok : checkTreeNode 11 72 13 [3,10,1,8,7,0,5,12,4,2] [] [] t203722 = true := by
  decide +kernel
def t203721 : CertTree := (.conflictDup 1 4 4 6)
theorem t203721_ok : checkTreeNode 11 72 13 [3,10,1,8,7,12,5,0,4,2] [] [] t203721 = true := by
  decide +kernel
def t203720 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203720_ok : checkTreeNode 11 72 13 [3,10,1,8,7,0,5,0,4,2] [12] [] t203720 = true := by
  decide +kernel
def t203719 : CertTree := (.branch false t218080 [(3,t218081),(5,t218082)])
theorem t203719_ok : checkTreeNode 11 72 13 [3,8,1,0,7,0,5,10,4,2] [] [] t203719 = true := by
  dsimp only [t203719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218080_ok,t218081_ok,t218082_ok]
  decide +kernel
def t203718 : CertTree := (.branch false t218077 [(3,t218078),(7,t218079)])
theorem t203718_ok : checkTreeNode 11 72 13 [3,8,1,0,7,10,5,0,4,2] [] [] t203718 = true := by
  dsimp only [t203718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218077_ok,t218078_ok,t218079_ok]
  decide +kernel
def t203717 : CertTree := (.conflictDup 1 4 7 10)
theorem t203717_ok : checkTreeNode 11 72 13 [3,10,1,7,9,0,5,12,4,2] [] [] t203717 = true := by
  decide +kernel
def t203716 : CertTree := (.conflictDup 2 5 5 7)
theorem t203716_ok : checkTreeNode 11 72 13 [3,10,1,7,9,12,5,0,4,2] [] [] t203716 = true := by
  decide +kernel
def t203715 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203715_ok : checkTreeNode 11 72 13 [3,10,1,7,9,0,5,0,4,2] [12] [] t203715 = true := by
  decide +kernel
def t203714 : CertTree := (.advance 0 3 t218076)
theorem t203714_ok : checkTreeNode 11 72 13 [3,9,1,7,0,11,5,0,4,2] [] [] t203714 = true := by
  dsimp only [t203714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218076_ok]
  decide +kernel
def t203713 : CertTree := (.dual 2 [(1,p 0x5922106)] [])
theorem t203713_ok : checkTreeNode 11 72 13 [3,7,1,0,0,9,5,12,4,2] [] [] t203713 = true := by
  decide +kernel
def t203712 : CertTree := (.branch false t218073 [(3,t218074),(7,t218075)])
theorem t203712_ok : checkTreeNode 11 72 13 [3,7,1,0,12,9,5,0,4,2] [] [] t203712 = true := by
  dsimp only [t203712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218073_ok,t218074_ok,t218075_ok]
  decide +kernel
def t203711 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t203711_ok : checkTreeNode 11 72 13 [3,7,1,12,0,9,5,0,4,2] [] [] t203711 = true := by
  decide +kernel
def t203710 : CertTree := (.dual 2 [(1,p 0x5922106)] [])
theorem t203710_ok : checkTreeNode 11 72 13 [3,7,1,0,0,9,5,0,4,2] [12] [] t203710 = true := by
  decide +kernel
def t203709 : CertTree := (.branch false t218070 [(3,t218071),(5,t218072)])
theorem t203709_ok : checkTreeNode 11 72 13 [3,7,1,0,9,0,5,12,4,2] [] [] t203709 = true := by
  dsimp only [t203709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218070_ok,t218071_ok,t218072_ok]
  decide +kernel
def t203708 : CertTree := (.branch false t218067 [(3,t218068),(7,t218069)])
theorem t203708_ok : checkTreeNode 11 72 13 [3,7,1,0,9,12,5,0,4,2] [] [] t203708 = true := by
  dsimp only [t203708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218067_ok,t218068_ok,t218069_ok]
  decide +kernel
def t203707 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t203707_ok : checkTreeNode 11 72 13 [3,7,1,12,9,0,5,0,4,2] [] [] t203707 = true := by
  decide +kernel
def t203706 : CertTree := (.dual 2 [(1,p 0x4a1018c6122106)] [])
theorem t203706_ok : checkTreeNode 11 72 13 [3,7,1,0,9,0,5,0,4,2] [12] [] t203706 = true := by
  decide +kernel
def t177824 : CertTree := (.branch false t203727 [(3,t203728),(5,t203729)])
theorem t177824_ok : checkTreeNode 11 72 12 [5,3,1,0,7,0,6,10,11,2] [] [] t177824 = true := by
  dsimp only [t177824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203727_ok,t203728_ok,t203729_ok]
  decide +kernel
def t177823 : CertTree := (.branch false t203724 [(3,t203725),(8,t203726)])
theorem t177823_ok : checkTreeNode 11 72 12 [5,3,1,0,7,11,6,10,0,2] [] [] t177823 = true := by
  dsimp only [t177823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203724_ok,t203725_ok,t203726_ok]
  decide +kernel
def t177822 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177822_ok : checkTreeNode 11 72 12 [5,3,1,11,7,0,6,10,0,2] [] [] t177822 = true := by
  decide +kernel
def t177821 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177821_ok : checkTreeNode 11 72 12 [5,3,1,0,7,0,6,10,0,2] [11] [] t177821 = true := by
  decide +kernel
def t177820 : CertTree := (.conflictDup 3 5 7 10)
theorem t177820_ok : checkTreeNode 11 72 12 [3,0,1,9,8,7,5,11,4,2] [] [] t177820 = true := by
  decide +kernel
def t177819 : CertTree := (.conflictDup 1 3 5 7)
theorem t177819_ok : checkTreeNode 11 72 12 [3,11,1,9,8,7,5,0,4,2] [] [] t177819 = true := by
  decide +kernel
def t177818 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177818_ok : checkTreeNode 11 72 12 [3,0,1,9,8,7,5,0,4,2] [11] [] t177818 = true := by
  decide +kernel
def t177817 : CertTree := (.conflictDup 4 6 7 10)
theorem t177817_ok : checkTreeNode 11 72 12 [3,0,1,8,10,7,5,11,4,2] [] [] t177817 = true := by
  decide +kernel
def t177816 : CertTree := (.conflictDup 1 3 5 7)
theorem t177816_ok : checkTreeNode 11 72 12 [3,11,1,8,10,7,5,0,4,2] [] [] t177816 = true := by
  decide +kernel
def t177815 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177815_ok : checkTreeNode 11 72 12 [3,0,1,8,10,7,5,0,4,2] [11] [] t177815 = true := by
  decide +kernel
def t177814 : CertTree := (.advance 5 7 t203723)
theorem t177814_ok : checkTreeNode 11 72 12 [3,10,1,8,0,7,5,0,4,2] [] [] t177814 = true := by
  dsimp only [t177814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203723_ok]
  decide +kernel
def t177813 : CertTree := (.conflictDup 2 5 7 10)
theorem t177813_ok : checkTreeNode 11 72 12 [3,0,1,9,7,8,5,11,4,2] [] [] t177813 = true := by
  decide +kernel
def t177812 : CertTree := (.conflictDup 0 3 4 6)
theorem t177812_ok : checkTreeNode 11 72 12 [3,11,1,9,7,8,5,0,4,2] [] [] t177812 = true := by
  decide +kernel
def t177811 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177811_ok : checkTreeNode 11 72 12 [3,0,1,9,7,8,5,0,4,2] [11] [] t177811 = true := by
  decide +kernel
def t177810 : CertTree := (.branch false t203720 [(5,t203721),(7,t203722)])
theorem t177810_ok : checkTreeNode 11 72 12 [3,10,1,8,7,0,5,0,4,2] [] [] t177810 = true := by
  dsimp only [t177810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203720_ok,t203721_ok,t203722_ok]
  decide +kernel
def t177809 : CertTree := (.advance 0 3 t203719)
theorem t177809_ok : checkTreeNode 11 72 12 [3,8,1,0,7,0,5,10,4,2] [] [] t177809 = true := by
  dsimp only [t177809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203719_ok]
  decide +kernel
def t177808 : CertTree := (.advance 0 3 t203718)
theorem t177808_ok : checkTreeNode 11 72 12 [3,8,1,0,7,10,5,0,4,2] [] [] t177808 = true := by
  dsimp only [t177808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203718_ok]
  decide +kernel
def t177807 : CertTree := (.conflictDup 3 5 7 10)
theorem t177807_ok : checkTreeNode 11 72 12 [3,0,1,7,10,9,5,11,4,2] [] [] t177807 = true := by
  decide +kernel
def t177806 : CertTree := (.conflictDup 0 2 5 7)
theorem t177806_ok : checkTreeNode 11 72 12 [3,11,1,7,10,9,5,0,4,2] [] [] t177806 = true := by
  decide +kernel
def t177805 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177805_ok : checkTreeNode 11 72 12 [3,0,1,7,10,9,5,0,4,2] [11] [] t177805 = true := by
  decide +kernel
def t177804 : CertTree := (.conflictDup 2 5 7 10)
theorem t177804_ok : checkTreeNode 11 72 12 [3,0,1,7,9,10,5,11,4,2] [] [] t177804 = true := by
  decide +kernel
def t177803 : CertTree := (.conflictDup 0 3 5 7)
theorem t177803_ok : checkTreeNode 11 72 12 [3,11,1,7,9,10,5,0,4,2] [] [] t177803 = true := by
  decide +kernel
def t177802 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177802_ok : checkTreeNode 11 72 12 [3,0,1,7,9,10,5,0,4,2] [11] [] t177802 = true := by
  decide +kernel
def t177801 : CertTree := (.branch false t203715 [(5,t203716),(7,t203717)])
theorem t177801_ok : checkTreeNode 11 72 12 [3,10,1,7,9,0,5,0,4,2] [] [] t177801 = true := by
  dsimp only [t177801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203715_ok,t203716_ok,t203717_ok]
  decide +kernel
def t177800 : CertTree := (.conflictDup 1 4 7 10)
theorem t177800_ok : checkTreeNode 11 72 12 [3,9,1,7,0,0,5,11,4,2] [] [] t177800 = true := by
  decide +kernel
def t177799 : CertTree := (.advance 0 2 t203714)
theorem t177799_ok : checkTreeNode 11 72 12 [3,9,1,7,0,11,5,0,4,2] [] [] t177799 = true := by
  dsimp only [t177799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203714_ok]
  decide +kernel
def t177798 : CertTree := (.dual 5 [(1,p 0x54941c398c),(3,p 0x318c)] [])
theorem t177798_ok : checkTreeNode 11 72 12 [3,9,1,7,11,0,5,0,4,2] [] [] t177798 = true := by
  decide +kernel
def t177797 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t177797_ok : checkTreeNode 11 72 12 [3,9,1,7,0,0,5,0,4,2] [11] [] t177797 = true := by
  decide +kernel
def t177796 : CertTree := (.branch false t203710 [(3,t203711),(4,t203712),(7,t203713)])
theorem t177796_ok : checkTreeNode 11 72 12 [3,7,1,0,0,9,5,0,4,2] [] [] t177796 = true := by
  dsimp only [t177796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203710_ok,t203711_ok,t203712_ok,t203713_ok]
  decide +kernel
def t177795 : CertTree := (.branch false t203706 [(3,t203707),(5,t203708),(7,t203709)])
theorem t177795_ok : checkTreeNode 11 72 12 [3,7,1,0,9,0,5,0,4,2] [] [] t177795 = true := by
  dsimp only [t177795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203706_ok,t203707_ok,t203708_ok,t203709_ok]
  decide +kernel
def t143709 : CertTree := (.dual 2 [(1,p 0x421018c6122106),(1,p 0x8420318c)] [])
theorem t143709_ok : checkTreeNode 11 72 11 [5,3,1,0,7,0,6,0,10,2] [] [] t143709 = true := by
  decide +kernel
def t143708 : CertTree := (.branch false t177821 [(3,t177822),(5,t177823),(8,t177824)])
theorem t143708_ok : checkTreeNode 11 72 11 [5,3,1,0,7,0,6,10,0,2] [] [] t143708 = true := by
  dsimp only [t143708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177821_ok,t177822_ok,t177823_ok,t177824_ok]
  decide +kernel
def t143707 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t143707_ok : checkTreeNode 11 72 11 [5,3,1,0,7,10,6,0,0,2] [] [] t143707 = true := by
  decide +kernel
def t143706 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t143706_ok : checkTreeNode 11 72 11 [5,3,1,10,7,0,6,0,0,2] [] [] t143706 = true := by
  decide +kernel
def t143705 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t143705_ok : checkTreeNode 11 72 11 [5,3,1,0,7,0,6,0,0,2] [10] [] t143705 = true := by
  decide +kernel
def t143704 : CertTree := (.conflictDup 4 6 6 8)
theorem t143704_ok : checkTreeNode 11 72 11 [3,0,1,0,8,7,10,5,4,2] [] [] t143704 = true := by
  decide +kernel
def t143703 : CertTree := (.conflictDup 2 4 7 10)
theorem t143703_ok : checkTreeNode 11 72 11 [3,0,1,10,8,7,0,5,4,2] [] [] t143703 = true := by
  decide +kernel
def t143702 : CertTree := (.conflictDup 1 3 7 10)
theorem t143702_ok : checkTreeNode 11 72 11 [3,10,1,0,8,7,0,5,4,2] [] [] t143702 = true := by
  decide +kernel
def t143701 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143701_ok : checkTreeNode 11 72 11 [3,0,1,0,8,7,0,5,4,2] [10] [] t143701 = true := by
  decide +kernel
def t143700 : CertTree := (.conflictDup 4 6 6 8)
theorem t143700_ok : checkTreeNode 11 72 11 [3,0,1,0,7,8,10,5,4,2] [] [] t143700 = true := by
  decide +kernel
def t143699 : CertTree := (.conflictDup 2 4 7 10)
theorem t143699_ok : checkTreeNode 11 72 11 [3,0,1,10,7,8,0,5,4,2] [] [] t143699 = true := by
  decide +kernel
def t143698 : CertTree := (.conflictDup 1 3 7 10)
theorem t143698_ok : checkTreeNode 11 72 11 [3,10,1,0,7,8,0,5,4,2] [] [] t143698 = true := by
  decide +kernel
def t143697 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143697_ok : checkTreeNode 11 72 11 [3,0,1,0,7,8,0,5,4,2] [10] [] t143697 = true := by
  decide +kernel
def t143696 : CertTree := (.branch false t177818 [(1,t177819),(7,t177820)])
theorem t143696_ok : checkTreeNode 11 72 11 [3,0,1,9,8,7,5,0,4,2] [] [] t143696 = true := by
  dsimp only [t143696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177818_ok,t177819_ok,t177820_ok]
  decide +kernel
def t143695 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143695_ok : checkTreeNode 11 72 11 [3,0,1,8,0,7,5,10,4,2] [] [] t143695 = true := by
  decide +kernel
def t143694 : CertTree := (.branch false t177815 [(1,t177816),(7,t177817)])
theorem t143694_ok : checkTreeNode 11 72 11 [3,0,1,8,10,7,5,0,4,2] [] [] t143694 = true := by
  dsimp only [t143694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177815_ok,t177816_ok,t177817_ok]
  decide +kernel
def t143693 : CertTree := (.advance 1 3 t177814)
theorem t143693_ok : checkTreeNode 11 72 11 [3,10,1,8,0,7,5,0,4,2] [] [] t143693 = true := by
  dsimp only [t143693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177814_ok]
  decide +kernel
def t143692 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143692_ok : checkTreeNode 11 72 11 [3,0,1,8,0,7,5,0,4,2] [10] [] t143692 = true := by
  decide +kernel
def t143691 : CertTree := (.branch false t177811 [(1,t177812),(7,t177813)])
theorem t143691_ok : checkTreeNode 11 72 11 [3,0,1,9,7,8,5,0,4,2] [] [] t143691 = true := by
  dsimp only [t143691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177811_ok,t177812_ok,t177813_ok]
  decide +kernel
def t143690 : CertTree := (.conflictDup 2 5 7 10)
theorem t143690_ok : checkTreeNode 11 72 11 [3,0,1,8,7,0,5,10,4,2] [] [] t143690 = true := by
  decide +kernel
def t143689 : CertTree := (.conflictDup 3 5 5 7)
theorem t143689_ok : checkTreeNode 11 72 11 [3,0,1,8,7,10,5,0,4,2] [] [] t143689 = true := by
  decide +kernel
def t143688 : CertTree := (.advance 1 3 t177810)
theorem t143688_ok : checkTreeNode 11 72 11 [3,10,1,8,7,0,5,0,4,2] [] [] t143688 = true := by
  dsimp only [t143688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177810_ok]
  decide +kernel
def t143687 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143687_ok : checkTreeNode 11 72 11 [3,0,1,8,7,0,5,0,4,2] [10] [] t143687 = true := by
  decide +kernel
def t143686 : CertTree := (.advance 0 2 t177809)
theorem t143686_ok : checkTreeNode 11 72 11 [3,8,1,0,7,0,5,10,4,2] [] [] t143686 = true := by
  dsimp only [t143686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177809_ok]
  decide +kernel
def t143685 : CertTree := (.advance 0 2 t177808)
theorem t143685_ok : checkTreeNode 11 72 11 [3,8,1,0,7,10,5,0,4,2] [] [] t143685 = true := by
  dsimp only [t143685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177808_ok]
  decide +kernel
def t143684 : CertTree := (.conflictDup 0 2 2 4)
theorem t143684_ok : checkTreeNode 11 72 11 [3,8,1,10,7,0,5,0,4,2] [] [] t143684 = true := by
  decide +kernel
def t143683 : CertTree := (.dual 10000 [(294,p 0x2a520e3c731458a41852082102),(1471,p 0x1521071e398a2c420c2104),(588,p 0x29081e318a24420c2104),(294,p 0x1284063182108),(882,p 0x318c)] [])
theorem t143683_ok : checkTreeNode 11 72 11 [3,8,1,0,7,0,5,0,4,2] [10] [] t143683 = true := by
  decide +kernel
def t143682 : CertTree := (.conflictDup 5 7 7 10)
theorem t143682_ok : checkTreeNode 11 72 11 [3,0,1,7,0,10,5,9,4,2] [] [] t143682 = true := by
  decide +kernel
def t143681 : CertTree := (.conflictDup 2 5 6 9)
theorem t143681_ok : checkTreeNode 11 72 11 [3,0,1,7,10,0,5,9,4,2] [] [] t143681 = true := by
  decide +kernel
def t143680 : CertTree := (.conflictDup 0 2 7 9)
theorem t143680_ok : checkTreeNode 11 72 11 [3,10,1,7,0,0,5,9,4,2] [] [] t143680 = true := by
  decide +kernel
def t143679 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t143679_ok : checkTreeNode 11 72 11 [3,0,1,7,0,0,5,9,4,2] [10] [] t143679 = true := by
  decide +kernel
def t143678 : CertTree := (.conflictDup 5 7 7 9)
theorem t143678_ok : checkTreeNode 11 72 11 [3,0,1,7,0,9,5,10,4,2] [] [] t143678 = true := by
  decide +kernel
def t143677 : CertTree := (.branch false t177805 [(1,t177806),(7,t177807)])
theorem t143677_ok : checkTreeNode 11 72 11 [3,0,1,7,10,9,5,0,4,2] [] [] t143677 = true := by
  dsimp only [t143677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177805_ok,t177806_ok,t177807_ok]
  decide +kernel
def t143676 : CertTree := (.conflictDup 0 3 5 7)
theorem t143676_ok : checkTreeNode 11 72 11 [3,10,1,7,0,9,5,0,4,2] [] [] t143676 = true := by
  decide +kernel
def t143675 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143675_ok : checkTreeNode 11 72 11 [3,0,1,7,0,9,5,0,4,2] [10] [] t143675 = true := by
  decide +kernel
def t143674 : CertTree := (.conflictDup 3 5 7 10)
theorem t143674_ok : checkTreeNode 11 72 11 [3,0,1,7,9,0,5,10,4,2] [] [] t143674 = true := by
  decide +kernel
def t143673 : CertTree := (.branch false t177802 [(1,t177803),(7,t177804)])
theorem t143673_ok : checkTreeNode 11 72 11 [3,0,1,7,9,10,5,0,4,2] [] [] t143673 = true := by
  dsimp only [t143673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177802_ok,t177803_ok,t177804_ok]
  decide +kernel
def t143672 : CertTree := (.advance 1 3 t177801)
theorem t143672_ok : checkTreeNode 11 72 11 [3,10,1,7,9,0,5,0,4,2] [] [] t143672 = true := by
  dsimp only [t143672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177801_ok]
  decide +kernel
def t143671 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143671_ok : checkTreeNode 11 72 11 [3,0,1,7,9,0,5,0,4,2] [10] [] t143671 = true := by
  decide +kernel
def t143670 : CertTree := (.branch false t177797 [(4,t177798),(5,t177799),(7,t177800)])
theorem t143670_ok : checkTreeNode 11 72 11 [3,9,1,7,0,0,5,0,4,2] [] [] t143670 = true := by
  dsimp only [t143670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177797_ok,t177798_ok,t177799_ok,t177800_ok]
  decide +kernel
def t143669 : CertTree := (.advance 0 3 t177796)
theorem t143669_ok : checkTreeNode 11 72 11 [3,7,1,0,0,9,5,0,4,2] [] [] t143669 = true := by
  dsimp only [t143669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177796_ok]
  decide +kernel
def t143668 : CertTree := (.advance 0 3 t177795)
theorem t143668_ok : checkTreeNode 11 72 11 [3,7,1,0,9,0,5,0,4,2] [] [] t143668 = true := by
  dsimp only [t143668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177795_ok]
  decide +kernel
def t104290 : CertTree := (.branch false t143705 [(3,t143706),(5,t143707),(7,t143708),(8,t143709)])
theorem t104290_ok : checkTreeNode 11 72 10 [5,3,1,0,7,0,6,0,0,2] [] [] t104290 = true := by
  dsimp only [t104290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143705_ok,t143706_ok,t143707_ok,t143708_ok,t143709_ok]
  decide +kernel
def t104289 : CertTree := (.branch false t143701 [(1,t143702),(3,t143703),(6,t143704)])
theorem t104289_ok : checkTreeNode 11 72 10 [3,0,1,0,8,7,0,5,4,2] [] [] t104289 = true := by
  dsimp only [t104289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143701_ok,t143702_ok,t143703_ok,t143704_ok]
  decide +kernel
def t104288 : CertTree := (.branch false t143697 [(1,t143698),(3,t143699),(6,t143700)])
theorem t104288_ok : checkTreeNode 11 72 10 [3,0,1,0,7,8,0,5,4,2] [] [] t104288 = true := by
  dsimp only [t104288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143697_ok,t143698_ok,t143699_ok,t143700_ok]
  decide +kernel
def t104287 : CertTree := (.conflictDup 4 6 7 10)
theorem t104287_ok : checkTreeNode 11 72 10 [3,0,1,0,8,7,5,9,4,2] [] [] t104287 = true := by
  decide +kernel
def t104286 : CertTree := (.advance 2 4 t143696)
theorem t104286_ok : checkTreeNode 11 72 10 [3,0,1,9,8,7,5,0,4,2] [] [] t104286 = true := by
  dsimp only [t104286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143696_ok]
  decide +kernel
def t104285 : CertTree := (.conflictDup 0 2 5 7)
theorem t104285_ok : checkTreeNode 11 72 10 [3,9,1,0,8,7,5,0,4,2] [] [] t104285 = true := by
  decide +kernel
def t104284 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104284_ok : checkTreeNode 11 72 10 [3,0,1,0,8,7,5,0,4,2] [9] [] t104284 = true := by
  decide +kernel
def t104283 : CertTree := (.branch false t143692 [(1,t143693),(4,t143694),(7,t143695)])
theorem t104283_ok : checkTreeNode 11 72 10 [3,0,1,8,0,7,5,0,4,2] [] [] t104283 = true := by
  dsimp only [t104283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143692_ok,t143693_ok,t143694_ok,t143695_ok]
  decide +kernel
def t104282 : CertTree := (.conflictDup 4 6 7 10)
theorem t104282_ok : checkTreeNode 11 72 10 [3,0,1,0,7,8,5,9,4,2] [] [] t104282 = true := by
  decide +kernel
def t104281 : CertTree := (.advance 2 4 t143691)
theorem t104281_ok : checkTreeNode 11 72 10 [3,0,1,9,7,8,5,0,4,2] [] [] t104281 = true := by
  dsimp only [t104281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143691_ok]
  decide +kernel
def t104280 : CertTree := (.conflictDup 0 3 5 7)
theorem t104280_ok : checkTreeNode 11 72 10 [3,9,1,0,7,8,5,0,4,2] [] [] t104280 = true := by
  decide +kernel
def t104279 : CertTree := (.dual 7 [(1,p 0x15290710830d1483122082)] [])
theorem t104279_ok : checkTreeNode 11 72 10 [3,0,1,0,7,8,5,0,4,2] [9] [] t104279 = true := by
  decide +kernel
def t104278 : CertTree := (.branch false t143687 [(1,t143688),(5,t143689),(7,t143690)])
theorem t104278_ok : checkTreeNode 11 72 10 [3,0,1,8,7,0,5,0,4,2] [] [] t104278 = true := by
  dsimp only [t104278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143687_ok,t143688_ok,t143689_ok,t143690_ok]
  decide +kernel
def t104277 : CertTree := (.branch false t143683 [(3,t143684),(5,t143685),(7,t143686)])
theorem t104277_ok : checkTreeNode 11 72 10 [3,8,1,0,7,0,5,0,4,2] [] [] t104277 = true := by
  dsimp only [t104277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143683_ok,t143684_ok,t143685_ok,t143686_ok]
  decide +kernel
def t104276 : CertTree := (.branch false t143679 [(1,t143680),(4,t143681),(5,t143682)])
theorem t104276_ok : checkTreeNode 11 72 10 [3,0,1,7,0,0,5,9,4,2] [] [] t104276 = true := by
  dsimp only [t104276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143679_ok,t143680_ok,t143681_ok,t143682_ok]
  decide +kernel
def t104275 : CertTree := (.branch false t143675 [(1,t143676),(4,t143677),(7,t143678)])
theorem t104275_ok : checkTreeNode 11 72 10 [3,0,1,7,0,9,5,0,4,2] [] [] t104275 = true := by
  dsimp only [t104275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143675_ok,t143676_ok,t143677_ok,t143678_ok]
  decide +kernel
def t104274 : CertTree := (.branch false t143671 [(1,t143672),(5,t143673),(7,t143674)])
theorem t104274_ok : checkTreeNode 11 72 10 [3,0,1,7,9,0,5,0,4,2] [] [] t104274 = true := by
  dsimp only [t104274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143671_ok,t143672_ok,t143673_ok,t143674_ok]
  decide +kernel
def t104273 : CertTree := (.advance 1 3 t143670)
theorem t104273_ok : checkTreeNode 11 72 10 [3,9,1,7,0,0,5,0,4,2] [] [] t104273 = true := by
  dsimp only [t104273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143670_ok]
  decide +kernel
def t104272 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t104272_ok : checkTreeNode 11 72 10 [3,0,1,7,0,0,5,0,4,2] [9] [] t104272 = true := by
  decide +kernel
def t104271 : CertTree := (.dual 4 [(2,p 0x1a5922106),(2,p 0x1a294a)] [])
theorem t104271_ok : checkTreeNode 11 72 10 [3,7,1,0,0,0,5,9,4,2] [] [] t104271 = true := by
  decide +kernel
def t104270 : CertTree := (.advance 0 2 t143669)
theorem t104270_ok : checkTreeNode 11 72 10 [3,7,1,0,0,9,5,0,4,2] [] [] t104270 = true := by
  dsimp only [t104270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143669_ok]
  decide +kernel
def t104269 : CertTree := (.advance 0 2 t143668)
theorem t104269_ok : checkTreeNode 11 72 10 [3,7,1,0,9,0,5,0,4,2] [] [] t104269 = true := by
  dsimp only [t104269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143668_ok]
  decide +kernel
def t104268 : CertTree := (.conflictDup 0 2 2 4)
theorem t104268_ok : checkTreeNode 11 72 10 [3,7,1,9,0,0,5,0,4,2] [] [] t104268 = true := by
  decide +kernel
def t104267 : CertTree := (.dual 4 [(1,p 0x25281a5922106),(1,p 0x1a5922106),(2,p 0x1a294a)] [])
theorem t104267_ok : checkTreeNode 11 72 10 [3,7,1,0,0,0,5,0,4,2] [9] [] t104267 = true := by
  decide +kernel
def t65281 : CertTree := (.advance 0 3 t104290)
theorem t65281_ok : checkTreeNode 11 72 9 [5,3,1,0,7,0,6,0,0,2] [] [] t65281 = true := by
  dsimp only [t65281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104290_ok]
  decide +kernel
def t65280 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t65280_ok : checkTreeNode 11 72 9 [3,0,1,0,0,7,8,5,4,2] [] [] t65280 = true := by
  decide +kernel
def t65279 : CertTree := (.advance 7 9 t104289)
theorem t65279_ok : checkTreeNode 11 72 9 [3,0,1,0,8,7,0,5,4,2] [] [] t65279 = true := by
  dsimp only [t65279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104289_ok]
  decide +kernel
def t65278 : CertTree := (.conflictDup 2 4 7 9)
theorem t65278_ok : checkTreeNode 11 72 9 [3,0,1,8,0,7,0,5,4,2] [] [] t65278 = true := by
  decide +kernel
def t65277 : CertTree := (.conflictDup 0 2 7 10)
theorem t65277_ok : checkTreeNode 11 72 9 [3,8,1,0,0,7,0,5,4,2] [] [] t65277 = true := by
  decide +kernel
def t65276 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65276_ok : checkTreeNode 11 72 9 [3,0,1,0,0,7,0,5,4,2] [8] [] t65276 = true := by
  decide +kernel
def t65275 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65275_ok : checkTreeNode 11 72 9 [3,0,1,0,7,0,8,5,4,2] [] [] t65275 = true := by
  decide +kernel
def t65274 : CertTree := (.advance 7 9 t104288)
theorem t65274_ok : checkTreeNode 11 72 9 [3,0,1,0,7,8,0,5,4,2] [] [] t65274 = true := by
  dsimp only [t65274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104288_ok]
  decide +kernel
def t65273 : CertTree := (.conflictDup 2 4 7 9)
theorem t65273_ok : checkTreeNode 11 72 9 [3,0,1,8,7,0,0,5,4,2] [] [] t65273 = true := by
  decide +kernel
def t65272 : CertTree := (.conflictDup 0 2 7 10)
theorem t65272_ok : checkTreeNode 11 72 9 [3,8,1,0,7,0,0,5,4,2] [] [] t65272 = true := by
  decide +kernel
def t65271 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65271_ok : checkTreeNode 11 72 9 [3,0,1,0,7,0,0,5,4,2] [8] [] t65271 = true := by
  decide +kernel
def t65270 : CertTree := (.conflictDup 5 7 7 9)
theorem t65270_ok : checkTreeNode 11 72 9 [3,0,1,0,0,7,5,8,4,2] [] [] t65270 = true := by
  decide +kernel
def t65269 : CertTree := (.branch false t104284 [(1,t104285),(3,t104286),(7,t104287)])
theorem t65269_ok : checkTreeNode 11 72 9 [3,0,1,0,8,7,5,0,4,2] [] [] t65269 = true := by
  dsimp only [t65269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104284_ok,t104285_ok,t104286_ok,t104287_ok]
  decide +kernel
def t65268 : CertTree := (.advance 2 4 t104283)
theorem t65268_ok : checkTreeNode 11 72 9 [3,0,1,8,0,7,5,0,4,2] [] [] t65268 = true := by
  dsimp only [t65268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104283_ok]
  decide +kernel
def t65267 : CertTree := (.conflictDup 0 3 5 7)
theorem t65267_ok : checkTreeNode 11 72 9 [3,8,1,0,0,7,5,0,4,2] [] [] t65267 = true := by
  decide +kernel
def t65266 : CertTree := (.dual 7 [(1,p 0x54a41c420c3cd1483122082)] [])
theorem t65266_ok : checkTreeNode 11 72 9 [3,0,1,0,0,7,5,0,4,2] [8] [] t65266 = true := by
  decide +kernel
def t65265 : CertTree := (.dual 10000 [(833,p 0x98e628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t65265_ok : checkTreeNode 11 72 9 [3,0,1,0,7,0,5,8,4,2] [] [] t65265 = true := by
  decide +kernel
def t65264 : CertTree := (.branch false t104279 [(1,t104280),(3,t104281),(7,t104282)])
theorem t65264_ok : checkTreeNode 11 72 9 [3,0,1,0,7,8,5,0,4,2] [] [] t65264 = true := by
  dsimp only [t65264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104279_ok,t104280_ok,t104281_ok,t104282_ok]
  decide +kernel
def t65263 : CertTree := (.advance 2 4 t104278)
theorem t65263_ok : checkTreeNode 11 72 9 [3,0,1,8,7,0,5,0,4,2] [] [] t65263 = true := by
  dsimp only [t65263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104278_ok]
  decide +kernel
def t65262 : CertTree := (.advance 1 3 t104277)
theorem t65262_ok : checkTreeNode 11 72 9 [3,8,1,0,7,0,5,0,4,2] [] [] t65262 = true := by
  dsimp only [t65262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104277_ok]
  decide +kernel
def t65261 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d1483122082)] [])
theorem t65261_ok : checkTreeNode 11 72 9 [3,0,1,0,7,0,5,0,4,2] [8] [] t65261 = true := by
  decide +kernel
def t65260 : CertTree := (.branch false t104272 [(1,t104273),(4,t104274),(5,t104275),(7,t104276)])
theorem t65260_ok : checkTreeNode 11 72 9 [3,0,1,7,0,0,5,0,4,2] [] [] t65260 = true := by
  dsimp only [t65260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104272_ok,t104273_ok,t104274_ok,t104275_ok,t104276_ok]
  decide +kernel
def t65259 : CertTree := (.branch false t104267 [(3,t104268),(4,t104269),(5,t104270),(7,t104271)])
theorem t65259_ok : checkTreeNode 11 72 9 [3,7,1,0,0,0,5,0,4,2] [] [] t65259 = true := by
  dsimp only [t65259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104267_ok,t104268_ok,t104269_ok,t104270_ok,t104271_ok]
  decide +kernel
def t34321 : CertTree := (.conflictDup 0 3 8 10)
theorem t34321_ok : checkTreeNode 11 72 8 [5,3,1,0,0,0,6,0,7,2] [] [] t34321 = true := by
  decide +kernel
def t34320 : CertTree := (.dual 2 [(1,p 0x29291a5922106),(1,p 0x1a294a)] [])
theorem t34320_ok : checkTreeNode 11 72 8 [5,3,1,0,0,0,6,7,0,2] [] [] t34320 = true := by
  decide +kernel
def t34319 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t34319_ok : checkTreeNode 11 72 8 [5,3,1,0,0,7,6,0,0,2] [] [] t34319 = true := by
  decide +kernel
def t34318 : CertTree := (.advance 0 2 t65281)
theorem t34318_ok : checkTreeNode 11 72 8 [5,3,1,0,7,0,6,0,0,2] [] [] t34318 = true := by
  dsimp only [t34318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65281_ok]
  decide +kernel
def t34317 : CertTree := (.conflictDup 0 2 2 4)
theorem t34317_ok : checkTreeNode 11 72 8 [5,3,1,7,0,0,6,0,0,2] [] [] t34317 = true := by
  decide +kernel
def t34316 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t34316_ok : checkTreeNode 11 72 8 [5,3,1,0,0,0,6,0,0,2] [7] [] t34316 = true := by
  decide +kernel
def t34315 : CertTree := (.conflictDup 0 3 8 10)
theorem t34315_ok : checkTreeNode 11 72 8 [5,3,1,0,0,6,0,0,7,2] [] [] t34315 = true := by
  decide +kernel
def t34314 : CertTree := (.dual 10000 [(3333,p 0x5494a088e730d24420c2104),(3334,p 0x294a)] [])
theorem t34314_ok : checkTreeNode 11 72 8 [5,3,1,0,0,6,0,7,0,2] [] [] t34314 = true := by
  decide +kernel
def t34313 : CertTree := (.dual 10002 [(182,p 0xaaa520e29062278e41862082902),(909,p 0x553210710830d24420c2104),(1636,p 0x2a890838d24420c2104),(1273,p 0x548420314a)] [])
theorem t34313_ok : checkTreeNode 11 72 8 [5,3,1,0,0,6,7,0,0,2] [] [] t34313 = true := by
  decide +kernel
def t34312 : CertTree := (.dual 2 [(1,p 0x5511ce7122106),(1,p 0x2239ce)] [])
theorem t34312_ok : checkTreeNode 11 72 8 [5,3,1,0,7,6,0,0,0,2] [] [] t34312 = true := by
  decide +kernel
def t34311 : CertTree := (.conflictDup 0 2 2 4)
theorem t34311_ok : checkTreeNode 11 72 8 [5,3,1,7,0,6,0,0,0,2] [] [] t34311 = true := by
  decide +kernel
def t34310 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t34310_ok : checkTreeNode 11 72 8 [5,3,1,0,0,6,0,0,0,2] [7] [] t34310 = true := by
  decide +kernel
def t34309 : CertTree := (.dual 9 [(1,p 0x133cb1483121882),(1,p 0xf34b14830e1882)] [])
theorem t34309_ok : checkTreeNode 11 72 8 [3,0,1,0,0,0,7,5,4,2] [] [] t34309 = true := by
  decide +kernel
def t34308 : CertTree := (.branch false t65276 [(1,t65277),(3,t65278),(4,t65279),(6,t65280)])
theorem t34308_ok : checkTreeNode 11 72 8 [3,0,1,0,0,7,0,5,4,2] [] [] t34308 = true := by
  dsimp only [t34308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65276_ok,t65277_ok,t65278_ok,t65279_ok,t65280_ok]
  decide +kernel
def t34307 : CertTree := (.branch false t65271 [(1,t65272),(3,t65273),(5,t65274),(6,t65275)])
theorem t34307_ok : checkTreeNode 11 72 8 [3,0,1,0,7,0,0,5,4,2] [] [] t34307 = true := by
  dsimp only [t34307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65271_ok,t65272_ok,t65273_ok,t65274_ok,t65275_ok]
  decide +kernel
def t34306 : CertTree := (.dual 10002 [(1667,p 0x2a79a294814a3122082),(1666,p 0x79a294a),(1667,p 0x1a294a),(1667,p 0x318c)] [])
theorem t34306_ok : checkTreeNode 11 72 8 [3,0,1,7,0,0,0,5,4,2] [] [] t34306 = true := by
  decide +kernel
def t34305 : CertTree := (.conflictDup 0 3 7 10)
theorem t34305_ok : checkTreeNode 11 72 8 [3,7,1,0,0,0,0,5,4,2] [] [] t34305 = true := by
  decide +kernel
def t34304 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t34304_ok : checkTreeNode 11 72 8 [3,0,1,0,0,0,0,5,4,2] [7] [] t34304 = true := by
  decide +kernel
def t34303 : CertTree := (.dual 9 [(1,p 0x133cb1483121882),(1,p 0xf34b14830e1882)] [])
theorem t34303_ok : checkTreeNode 11 72 8 [3,0,1,0,0,0,5,7,4,2] [] [] t34303 = true := by
  decide +kernel
def t34302 : CertTree := (.branch false t65266 [(1,t65267),(3,t65268),(4,t65269),(7,t65270)])
theorem t34302_ok : checkTreeNode 11 72 8 [3,0,1,0,0,7,5,0,4,2] [] [] t34302 = true := by
  dsimp only [t34302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65266_ok,t65267_ok,t65268_ok,t65269_ok,t65270_ok]
  decide +kernel
def t34301 : CertTree := (.branch false t65261 [(1,t65262),(3,t65263),(5,t65264),(7,t65265)])
theorem t34301_ok : checkTreeNode 11 72 8 [3,0,1,0,7,0,5,0,4,2] [] [] t34301 = true := by
  dsimp only [t34301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65261_ok,t65262_ok,t65263_ok,t65264_ok,t65265_ok]
  decide +kernel
def t34300 : CertTree := (.advance 2 4 t65260)
theorem t34300_ok : checkTreeNode 11 72 8 [3,0,1,7,0,0,5,0,4,2] [] [] t34300 = true := by
  dsimp only [t34300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65260_ok]
  decide +kernel
def t34299 : CertTree := (.advance 1 3 t65259)
theorem t34299_ok : checkTreeNode 11 72 8 [3,7,1,0,0,0,5,0,4,2] [] [] t34299 = true := by
  dsimp only [t34299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65259_ok]
  decide +kernel
def t34298 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t34298_ok : checkTreeNode 11 72 8 [3,0,1,0,0,0,5,0,4,2] [7] [] t34298 = true := by
  decide +kernel
def t15199 : CertTree := (.conflictDup 0 2 8 10)
theorem t15199_ok : checkTreeNode 11 72 7 [5,3,1,0,0,0,0,0,6,2] [] [] t15199 = true := by
  decide +kernel
def t15198 : CertTree := (.dual 10000 [(1111,p 0x1529282279a58a41842082102),(1111,p 0xa9494113cd24420c2104),(1111,p 0x94a479a294a),(2223,p 0x79a294a)] [])
theorem t15198_ok : checkTreeNode 11 72 7 [5,3,1,0,0,0,0,6,0,2] [] [] t15198 = true := by
  decide +kernel
def t15197 : CertTree := (.branch false t34316 [(3,t34317),(4,t34318),(5,t34319),(7,t34320),(8,t34321)])
theorem t15197_ok : checkTreeNode 11 72 7 [5,3,1,0,0,0,6,0,0,2] [] [] t15197 = true := by
  dsimp only [t15197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34316_ok,t34317_ok,t34318_ok,t34319_ok,t34320_ok,t34321_ok]
  decide +kernel
def t15196 : CertTree := (.branch false t34310 [(3,t34311),(4,t34312),(6,t34313),(7,t34314),(8,t34315)])
theorem t15196_ok : checkTreeNode 11 72 7 [5,3,1,0,0,6,0,0,0,2] [] [] t15196 = true := by
  dsimp only [t15196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34310_ok,t34311_ok,t34312_ok,t34313_ok,t34314_ok,t34315_ok]
  decide +kernel
def t15195 : CertTree := (.dual 10003 [(1429,p 0x155513c731458a41852082102),(2142,p 0x2a89e318c),(2143,p 0x89e318c)] [])
theorem t15195_ok : checkTreeNode 11 72 7 [5,3,1,0,6,0,0,0,0,2] [] [] t15195 = true := by
  decide +kernel
def t15194 : CertTree := (.dual 30 [(1,p 0x155555511ca40c51852882942),(2,p 0x5555513c62902946),(2,p 0x2aa9e79a2948),(1,p 0xa4a479a294a)] [])
theorem t15194_ok : checkTreeNode 11 72 7 [5,3,1,6,0,0,0,0,0,2] [] [] t15194 = true := by
  decide +kernel
def t15193 : CertTree := (.dual 30 [(1,p 0x2aaaaaa278c41852082902),(2,p 0x2aaaa89e68a41842082102),(2,p 0x2aa9e79a2908),(1,p 0x29291e6962108)] [])
theorem t15193_ok : checkTreeNode 11 72 7 [5,3,1,0,0,0,0,0,0,2] [6] [] t15193 = true := by
  decide +kernel
def t15192 : CertTree := (.branch false t34304 [(1,t34305),(3,t34306),(4,t34307),(5,t34308),(6,t34309)])
theorem t15192_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,0,5,4,2] [] [] t15192 = true := by
  dsimp only [t15192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34304_ok,t34305_ok,t34306_ok,t34307_ok,t34308_ok,t34309_ok]
  decide +kernel
def t15191 : CertTree := (.branch false t34298 [(1,t34299),(3,t34300),(4,t34301),(5,t34302),(7,t34303)])
theorem t15191_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,5,0,4,2] [] [] t15191 = true := by
  dsimp only [t15191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34298_ok,t34299_ok,t34300_ok,t34301_ok,t34302_ok,t34303_ok]
  decide +kernel
def t5174 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a30a510b),(2,p 0x1555544f18a40a5189),(2,p 0xaaa79e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5174_ok : checkTreeNode 11 72 6 [0,3,1,5,0,0,0,0,0,2] [] [] t5174 = true := by
  decide +kernel
def t5173 : CertTree := (.branch false t15193 [(3,t15194),(4,t15195),(5,t15196),(6,t15197),(7,t15198),(8,t15199)])
theorem t5173_ok : checkTreeNode 11 72 6 [5,3,1,0,0,0,0,0,0,2] [] [] t5173 = true := by
  dsimp only [t5173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15193_ok,t15194_ok,t15195_ok,t15196_ok,t15197_ok,t15198_ok,t15199_ok]
  decide +kernel
def t5172 : CertTree := (.dual 30 [(1,p 0x55555544f18830a410b),(2,p 0x5555513cd1483084109),(2,p 0xaaa79e68a4207),(1,p 0xa4a479a5884205),(9,p 0x3)] [])
theorem t5172_ok : checkTreeNode 11 72 6 [0,3,1,0,0,0,0,0,0,2] [5] [] t5172 = true := by
  decide +kernel
def t5171 : CertTree := (.advance 8 10 t15192)
theorem t5171_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,5,4,2] [] [] t5171 = true := by
  dsimp only [t5171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15192_ok]
  decide +kernel
def t5170 : CertTree := (.advance 8 10 t15191)
theorem t5170_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,5,0,4,2] [] [] t5170 = true := by
  dsimp only [t5170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15191_ok]
  decide +kernel
end Pure11L72
