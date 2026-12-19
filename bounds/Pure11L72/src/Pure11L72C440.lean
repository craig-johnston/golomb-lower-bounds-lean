import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230605 : CertTree := (.conflictDup 2 5 6 8)
theorem t230605_ok : checkTreeNode 11 72 21 [1,5,7,9,8,2,20,4,11,3] [] [] t230605 = true := by
  decide +kernel
def t230604 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230604_ok : checkTreeNode 11 72 21 [1,5,7,9,8,2,0,4,11,3] [20] [] t230604 = true := by
  decide +kernel
def t230562 : CertTree := (.branch false t230604 [(6,t230605)])
theorem t230562_ok : checkTreeNode 11 72 20 [1,5,7,9,8,2,0,4,11,3] [] [] t230562 = true := by
  dsimp only [t230562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230604_ok,t230605_ok]
  decide +kernel
def t230386 : CertTree := (.advance 3 6 t230562)
theorem t230386_ok : checkTreeNode 11 72 19 [1,5,7,9,8,2,0,4,11,3] [] [] t230386 = true := by
  dsimp only [t230386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230562_ok]
  decide +kernel
def t229925 : CertTree := (.advance 7 10 t230386)
theorem t229925_ok : checkTreeNode 11 72 18 [1,5,7,9,8,2,0,4,11,3] [] [] t229925 = true := by
  dsimp only [t229925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230386_ok]
  decide +kernel
def t229923 : CertTree := (.conflictDup 2 6 6 10)
theorem t229923_ok : checkTreeNode 11 72 18 [1,6,17,4,9,2,10,14,5,3] [16] [] t229923 = true := by
  decide +kernel
def t229922 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229922_ok : checkTreeNode 11 72 18 [1,6,0,4,9,2,10,14,5,3] [17,16] [] t229922 = true := by
  decide +kernel
def t228725 : CertTree := (.advance 3 5 t229925)
theorem t228725_ok : checkTreeNode 11 72 17 [1,5,7,9,8,2,0,4,11,3] [] [] t228725 = true := by
  dsimp only [t228725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229925_ok]
  decide +kernel
def t228719 : CertTree := (.conflictDup 1 3 7 10)
theorem t228719_ok : checkTreeNode 11 72 17 [1,6,16,4,9,2,10,14,5,3] [] [] t228719 = true := by
  decide +kernel
def t228718 : CertTree := (.branch false t229922 [(2,t229923)])
theorem t228718_ok : checkTreeNode 11 72 17 [1,6,0,4,9,2,10,14,5,3] [16] [] t228718 = true := by
  dsimp only [t228718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229922_ok,t229923_ok]
  decide +kernel
def t226264 : CertTree := (.advance 2 4 t228725)
theorem t226264_ok : checkTreeNode 11 72 16 [1,5,7,9,8,2,0,4,11,3] [] [] t226264 = true := by
  dsimp only [t226264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228725_ok]
  decide +kernel
def t226260 : CertTree := (.conflictDup 1 4 7 10)
theorem t226260_ok : checkTreeNode 11 72 16 [1,6,13,4,10,2,9,15,5,3] [] [] t226260 = true := by
  decide +kernel
def t226259 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t226259_ok : checkTreeNode 11 72 16 [1,6,13,4,10,2,9,0,5,3] [15] [] t226259 = true := by
  decide +kernel
def t226258 : CertTree := (.branch false t228718 [(2,t228719)])
theorem t226258_ok : checkTreeNode 11 72 16 [1,6,0,4,9,2,10,14,5,3] [] [] t226258 = true := by
  dsimp only [t226258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228718_ok,t228719_ok]
  decide +kernel
def t221316 : CertTree := (.advance 7 9 t226264)
theorem t221316_ok : checkTreeNode 11 72 15 [1,5,7,9,8,2,0,4,11,3] [] [] t221316 = true := by
  dsimp only [t221316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226264_ok]
  decide +kernel
def t221305 : CertTree := (.branch false t226259 [(7,t226260)])
theorem t221305_ok : checkTreeNode 11 72 15 [1,6,13,4,10,2,9,0,5,3] [] [] t221305 = true := by
  dsimp only [t221305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226259_ok,t226260_ok]
  decide +kernel
def t221304 : CertTree := (.advance 3 6 t226258)
theorem t221304_ok : checkTreeNode 11 72 15 [1,6,0,4,9,2,10,14,5,3] [] [] t221304 = true := by
  dsimp only [t221304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226258_ok]
  decide +kernel
def t221303 : CertTree := (.conflictDup 0 3 4 7)
theorem t221303_ok : checkTreeNode 11 72 15 [1,6,14,4,9,2,10,0,5,3] [] [] t221303 = true := by
  decide +kernel
def t221302 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t221302_ok : checkTreeNode 11 72 15 [1,6,0,4,9,2,10,0,5,3] [14] [] t221302 = true := by
  decide +kernel
def t209937 : CertTree := (.conflictDup 5 7 7 10)
theorem t209937_ok : checkTreeNode 11 72 14 [1,5,0,10,7,2,13,4,8,3] [] [] t209937 = true := by
  decide +kernel
def t209936 : CertTree := (.conflictDup 0 3 3 6)
theorem t209936_ok : checkTreeNode 11 72 14 [1,5,13,10,7,2,0,4,8,3] [] [] t209936 = true := by
  decide +kernel
def t209935 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t209935_ok : checkTreeNode 11 72 14 [1,5,0,10,7,2,0,4,8,3] [13] [] t209935 = true := by
  decide +kernel
def t209934 : CertTree := (.advance 8 10 t221316)
theorem t209934_ok : checkTreeNode 11 72 14 [1,5,7,9,8,2,0,4,11,3] [] [] t209934 = true := by
  dsimp only [t209934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221316_ok]
  decide +kernel
def t209915 : CertTree := (.conflictDup 1 4 7 10)
theorem t209915_ok : checkTreeNode 11 72 14 [1,11,6,4,0,2,7,13,5,3] [] [] t209915 = true := by
  decide +kernel
def t209914 : CertTree := (.conflictDup 0 4 4 7)
theorem t209914_ok : checkTreeNode 11 72 14 [1,11,6,4,13,2,7,0,5,3] [] [] t209914 = true := by
  decide +kernel
def t209913 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t209913_ok : checkTreeNode 11 72 14 [1,11,6,4,0,2,7,0,5,3] [13] [] t209913 = true := by
  decide +kernel
def t209912 : CertTree := (.conflictDup 4 7 7 10)
theorem t209912_ok : checkTreeNode 11 72 14 [1,6,0,4,10,2,9,13,5,3] [] [] t209912 = true := by
  decide +kernel
def t209911 : CertTree := (.advance 3 5 t221305)
theorem t209911_ok : checkTreeNode 11 72 14 [1,6,13,4,10,2,9,0,5,3] [] [] t209911 = true := by
  dsimp only [t209911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221305_ok]
  decide +kernel
def t209910 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t209910_ok : checkTreeNode 11 72 14 [1,6,0,4,10,2,9,0,5,3] [13] [] t209910 = true := by
  decide +kernel
def t209909 : CertTree := (.branch false t221302 [(2,t221303),(7,t221304)])
theorem t209909_ok : checkTreeNode 11 72 14 [1,6,0,4,9,2,10,0,5,3] [] [] t209909 = true := by
  dsimp only [t209909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221302_ok,t221303_ok,t221304_ok]
  decide +kernel
def t187864 : CertTree := (.conflictDup 2 4 6 8)
theorem t187864_ok : checkTreeNode 11 72 13 [1,7,11,5,0,2,12,4,6,3] [] [] t187864 = true := by
  decide +kernel
def t187863 : CertTree := (.conflictDup 0 3 3 6)
theorem t187863_ok : checkTreeNode 11 72 13 [1,7,11,5,12,2,0,4,6,3] [] [] t187863 = true := by
  decide +kernel
def t187862 : CertTree := (.dual 10001 [(833,p 0x2a49cc3462903146),(834,p 0x2641cc3462902946)] [])
theorem t187862_ok : checkTreeNode 11 72 13 [1,7,11,5,0,2,0,4,6,3] [12] [] t187862 = true := by
  decide +kernel
def t187861 : CertTree := (.conflictDup 1 3 8 10)
theorem t187861_ok : checkTreeNode 11 72 13 [1,5,10,8,0,2,7,4,12,3] [] [] t187861 = true := by
  decide +kernel
def t187860 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c)] [])
theorem t187860_ok : checkTreeNode 11 72 13 [1,5,10,8,12,2,7,4,0,3] [] [] t187860 = true := by
  decide +kernel
def t187859 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t187859_ok : checkTreeNode 11 72 13 [1,5,10,8,0,2,7,4,0,3] [12] [] t187859 = true := by
  decide +kernel
def t187858 : CertTree := (.branch false t209935 [(2,t209936),(6,t209937)])
theorem t187858_ok : checkTreeNode 11 72 13 [1,5,0,10,7,2,0,4,8,3] [] [] t187858 = true := by
  dsimp only [t187858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209935_ok,t209936_ok,t209937_ok]
  decide +kernel
def t187857 : CertTree := (.advance 0 3 t209934)
theorem t187857_ok : checkTreeNode 11 72 13 [1,5,7,9,8,2,0,4,11,3] [] [] t187857 = true := by
  dsimp only [t187857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209934_ok]
  decide +kernel
def t187808 : CertTree := (.conflictDup 3 5 7 9)
theorem t187808_ok : checkTreeNode 11 72 13 [1,0,6,4,12,2,7,11,5,3] [] [] t187808 = true := by
  decide +kernel
def t187807 : CertTree := (.conflictDup 0 3 7 10)
theorem t187807_ok : checkTreeNode 11 72 13 [1,12,6,4,0,2,7,11,5,3] [] [] t187807 = true := by
  decide +kernel
def t187806 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t187806_ok : checkTreeNode 11 72 13 [1,0,6,4,0,2,7,11,5,3] [12] [] t187806 = true := by
  decide +kernel
def t187805 : CertTree := (.conflictDup 4 7 7 10)
theorem t187805_ok : checkTreeNode 11 72 13 [1,0,6,4,11,2,7,12,5,3] [] [] t187805 = true := by
  decide +kernel
def t187804 : CertTree := (.conflictDup 0 2 4 6)
theorem t187804_ok : checkTreeNode 11 72 13 [1,12,6,4,11,2,7,0,5,3] [] [] t187804 = true := by
  decide +kernel
def t187803 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t187803_ok : checkTreeNode 11 72 13 [1,0,6,4,11,2,7,0,5,3] [12] [] t187803 = true := by
  decide +kernel
def t187802 : CertTree := (.branch false t209913 [(4,t209914),(7,t209915)])
theorem t187802_ok : checkTreeNode 11 72 13 [1,11,6,4,0,2,7,0,5,3] [] [] t187802 = true := by
  dsimp only [t187802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209913_ok,t209914_ok,t209915_ok]
  decide +kernel
def t187801 : CertTree := (.conflictDup 3 6 7 10)
theorem t187801_ok : checkTreeNode 11 72 13 [1,6,0,4,12,2,9,10,5,3] [] [] t187801 = true := by
  decide +kernel
def t187800 : CertTree := (.conflictDup 1 3 7 10)
theorem t187800_ok : checkTreeNode 11 72 13 [1,6,12,4,0,2,9,10,5,3] [] [] t187800 = true := by
  decide +kernel
def t187799 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187799_ok : checkTreeNode 11 72 13 [1,6,0,4,0,2,9,10,5,3] [12] [] t187799 = true := by
  decide +kernel
def t187798 : CertTree := (.branch false t209910 [(2,t209911),(7,t209912)])
theorem t187798_ok : checkTreeNode 11 72 13 [1,6,0,4,10,2,9,0,5,3] [] [] t187798 = true := by
  dsimp only [t187798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209910_ok,t209911_ok,t209912_ok]
  decide +kernel
def t187797 : CertTree := (.conflictDup 1 4 7 10)
theorem t187797_ok : checkTreeNode 11 72 13 [1,6,10,4,0,2,9,12,5,3] [] [] t187797 = true := by
  decide +kernel
def t187796 : CertTree := (.conflictDup 2 4 4 6)
theorem t187796_ok : checkTreeNode 11 72 13 [1,6,10,4,12,2,9,0,5,3] [] [] t187796 = true := by
  decide +kernel
def t187795 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t187795_ok : checkTreeNode 11 72 13 [1,6,10,4,0,2,9,0,5,3] [12] [] t187795 = true := by
  decide +kernel
def t187794 : CertTree := (.advance 3 5 t209909)
theorem t187794_ok : checkTreeNode 11 72 13 [1,6,0,4,9,2,10,0,5,3] [] [] t187794 = true := by
  dsimp only [t187794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209909_ok]
  decide +kernel
def t157031 : CertTree := (.conflictDup 5 7 7 10)
theorem t157031_ok : checkTreeNode 11 72 12 [1,7,0,5,0,2,11,4,6,3] [] [] t157031 = true := by
  decide +kernel
def t157030 : CertTree := (.conflictDup 4 6 7 10)
theorem t157030_ok : checkTreeNode 11 72 12 [1,7,0,5,11,2,0,4,6,3] [] [] t157030 = true := by
  decide +kernel
def t157029 : CertTree := (.branch false t187862 [(4,t187863),(6,t187864)])
theorem t157029_ok : checkTreeNode 11 72 12 [1,7,11,5,0,2,0,4,6,3] [] [] t157029 = true := by
  dsimp only [t157029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187862_ok,t187863_ok,t187864_ok]
  decide +kernel
def t157028 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t157028_ok : checkTreeNode 11 72 12 [1,7,0,5,0,2,0,4,6,3] [11] [] t157028 = true := by
  decide +kernel
def t157027 : CertTree := (.branch false t187859 [(4,t187860),(8,t187861)])
theorem t157027_ok : checkTreeNode 11 72 12 [1,5,10,8,0,2,7,4,0,3] [] [] t157027 = true := by
  dsimp only [t157027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187859_ok,t187860_ok,t187861_ok]
  decide +kernel
def t157026 : CertTree := (.advance 7 9 t187858)
theorem t157026_ok : checkTreeNode 11 72 12 [1,5,0,10,7,2,0,4,8,3] [] [] t157026 = true := by
  dsimp only [t157026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187858_ok]
  decide +kernel
def t157025 : CertTree := (.conflictDup 6 8 8 10)
theorem t157025_ok : checkTreeNode 11 72 12 [1,5,0,8,7,2,10,4,11,3] [] [] t157025 = true := by
  decide +kernel
def t157024 : CertTree := (.conflictDup 1 3 5 8)
theorem t157024_ok : checkTreeNode 11 72 12 [1,5,11,8,7,2,10,4,0,3] [] [] t157024 = true := by
  decide +kernel
def t157023 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t157023_ok : checkTreeNode 11 72 12 [1,5,0,8,7,2,10,4,0,3] [11] [] t157023 = true := by
  decide +kernel
def t157022 : CertTree := (.conflictDup 0 3 8 10)
theorem t157022_ok : checkTreeNode 11 72 12 [1,5,8,10,7,2,0,4,11,3] [] [] t157022 = true := by
  decide +kernel
def t157021 : CertTree := (.conflictDup 3 5 5 8)
theorem t157021_ok : checkTreeNode 11 72 12 [1,5,8,10,7,2,11,4,0,3] [] [] t157021 = true := by
  decide +kernel
def t157020 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t157020_ok : checkTreeNode 11 72 12 [1,5,8,10,7,2,0,4,0,3] [11] [] t157020 = true := by
  decide +kernel
def t157019 : CertTree := (.conflictDup 5 7 7 9)
theorem t157019_ok : checkTreeNode 11 72 12 [1,5,0,7,8,2,11,4,9,3] [] [] t157019 = true := by
  decide +kernel
def t157018 : CertTree := (.conflictDup 1 3 7 10)
theorem t157018_ok : checkTreeNode 11 72 12 [1,5,11,7,8,2,0,4,9,3] [] [] t157018 = true := by
  decide +kernel
def t157017 : CertTree := (.dual 10003 [(667,p 0xa94730939441c834618830c2),(666,p 0x1e39cc1c318818c2)] [])
theorem t157017_ok : checkTreeNode 11 72 12 [1,5,0,7,8,2,0,4,9,3] [11] [] t157017 = true := by
  decide +kernel
def t157016 : CertTree := (.advance 1 3 t187857)
theorem t157016_ok : checkTreeNode 11 72 12 [1,5,7,9,8,2,0,4,11,3] [] [] t157016 = true := by
  dsimp only [t157016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187857_ok]
  decide +kernel
def t157015 : CertTree := (.conflictDup 3 5 5 8)
theorem t157015_ok : checkTreeNode 11 72 12 [1,5,7,9,8,2,11,4,0,3] [] [] t157015 = true := by
  decide +kernel
def t157014 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t157014_ok : checkTreeNode 11 72 12 [1,5,7,9,8,2,0,4,0,3] [11] [] t157014 = true := by
  decide +kernel
def t156939 : CertTree := (.branch false t187806 [(1,t187807),(4,t187808)])
theorem t156939_ok : checkTreeNode 11 72 12 [1,0,6,4,0,2,7,11,5,3] [] [] t156939 = true := by
  dsimp only [t156939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187806_ok,t187807_ok,t187808_ok]
  decide +kernel
def t156938 : CertTree := (.branch false t187803 [(1,t187804),(7,t187805)])
theorem t156938_ok : checkTreeNode 11 72 12 [1,0,6,4,11,2,7,0,5,3] [] [] t156938 = true := by
  dsimp only [t156938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187803_ok,t187804_ok,t187805_ok]
  decide +kernel
def t156937 : CertTree := (.advance 0 2 t187802)
theorem t156937_ok : checkTreeNode 11 72 12 [1,11,6,4,0,2,7,0,5,3] [] [] t156937 = true := by
  dsimp only [t156937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187802_ok]
  decide +kernel
def t156936 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t156936_ok : checkTreeNode 11 72 12 [1,0,6,4,0,2,7,0,5,3] [11] [] t156936 = true := by
  decide +kernel
def t156935 : CertTree := (.conflictDup 3 6 7 10)
theorem t156935_ok : checkTreeNode 11 72 12 [1,6,0,4,11,2,10,9,5,3] [] [] t156935 = true := by
  decide +kernel
def t156934 : CertTree := (.conflictDup 1 3 7 10)
theorem t156934_ok : checkTreeNode 11 72 12 [1,6,11,4,0,2,10,9,5,3] [] [] t156934 = true := by
  decide +kernel
def t156933 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t156933_ok : checkTreeNode 11 72 12 [1,6,0,4,0,2,10,9,5,3] [11] [] t156933 = true := by
  decide +kernel
def t156932 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t156932_ok : checkTreeNode 11 72 12 [1,6,0,4,0,2,11,9,5,3] [10] [] t156932 = true := by
  decide +kernel
def t156931 : CertTree := (.conflictDup 3 6 7 10)
theorem t156931_ok : checkTreeNode 11 72 12 [1,6,0,4,11,2,0,9,5,3] [10] [] t156931 = true := by
  decide +kernel
def t156930 : CertTree := (.conflictDup 1 3 7 10)
theorem t156930_ok : checkTreeNode 11 72 12 [1,6,11,4,0,2,0,9,5,3] [10] [] t156930 = true := by
  decide +kernel
def t156929 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156929_ok : checkTreeNode 11 72 12 [1,6,0,4,0,2,0,9,5,3] [11,10] [] t156929 = true := by
  decide +kernel
def t156928 : CertTree := (.branch false t187799 [(2,t187800),(4,t187801)])
theorem t156928_ok : checkTreeNode 11 72 12 [1,6,0,4,0,2,9,10,5,3] [] [] t156928 = true := by
  dsimp only [t156928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187799_ok,t187800_ok,t187801_ok]
  decide +kernel
def t156927 : CertTree := (.advance 4 6 t187798)
theorem t156927_ok : checkTreeNode 11 72 12 [1,6,0,4,10,2,9,0,5,3] [] [] t156927 = true := by
  dsimp only [t156927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187798_ok]
  decide +kernel
def t156926 : CertTree := (.branch false t187795 [(4,t187796),(7,t187797)])
theorem t156926_ok : checkTreeNode 11 72 12 [1,6,10,4,0,2,9,0,5,3] [] [] t156926 = true := by
  dsimp only [t156926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187795_ok,t187796_ok,t187797_ok]
  decide +kernel
def t156925 : CertTree := (.advance 5 7 t187794)
theorem t156925_ok : checkTreeNode 11 72 12 [1,6,0,4,9,2,10,0,5,3] [] [] t156925 = true := by
  dsimp only [t156925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187794_ok]
  decide +kernel
def t156924 : CertTree := (.conflictDup 1 4 7 10)
theorem t156924_ok : checkTreeNode 11 72 12 [1,6,9,4,0,2,10,11,5,3] [] [] t156924 = true := by
  decide +kernel
def t156923 : CertTree := (.conflictDup 2 4 4 6)
theorem t156923_ok : checkTreeNode 11 72 12 [1,6,9,4,11,2,10,0,5,3] [] [] t156923 = true := by
  decide +kernel
def t156922 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t156922_ok : checkTreeNode 11 72 12 [1,6,9,4,0,2,10,0,5,3] [11] [] t156922 = true := by
  decide +kernel
def t156921 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t156921_ok : checkTreeNode 11 72 12 [1,6,0,4,0,2,11,10,5,3] [9] [] t156921 = true := by
  decide +kernel
def t156920 : CertTree := (.conflictDup 3 5 7 9)
theorem t156920_ok : checkTreeNode 11 72 12 [1,6,0,4,11,2,0,10,5,3] [9] [] t156920 = true := by
  decide +kernel
def t156919 : CertTree := (.conflictDup 0 3 7 10)
theorem t156919_ok : checkTreeNode 11 72 12 [1,6,11,4,0,2,0,10,5,3] [9] [] t156919 = true := by
  decide +kernel
def t156918 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156918_ok : checkTreeNode 11 72 12 [1,6,0,4,0,2,0,10,5,3] [11,9] [] t156918 = true := by
  decide +kernel
def t119986 : CertTree := (.branch false t157028 [(2,t157029),(4,t157030),(6,t157031)])
theorem t119986_ok : checkTreeNode 11 72 11 [1,7,0,5,0,2,0,4,6,3] [] [] t119986 = true := by
  dsimp only [t119986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157028_ok,t157029_ok,t157030_ok,t157031_ok]
  decide +kernel
def t119985 : CertTree := (.conflictDup 5 8 8 10)
theorem t119985_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,7,4,10,3] [] [] t119985 = true := by
  decide +kernel
def t119984 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c34418820c2)] [])
theorem t119984_ok : checkTreeNode 11 72 11 [1,5,0,8,10,2,7,4,0,3] [] [] t119984 = true := by
  decide +kernel
def t119983 : CertTree := (.advance 6 8 t157027)
theorem t119983_ok : checkTreeNode 11 72 11 [1,5,10,8,0,2,7,4,0,3] [] [] t119983 = true := by
  dsimp only [t119983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157027_ok]
  decide +kernel
def t119982 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t119982_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,7,4,0,3] [10] [] t119982 = true := by
  decide +kernel
def t119981 : CertTree := (.conflictDup 5 7 7 9)
theorem t119981_ok : checkTreeNode 11 72 11 [1,5,0,0,7,2,10,4,8,3] [] [] t119981 = true := by
  decide +kernel
def t119980 : CertTree := (.advance 8 10 t157026)
theorem t119980_ok : checkTreeNode 11 72 11 [1,5,0,10,7,2,0,4,8,3] [] [] t119980 = true := by
  dsimp only [t119980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157026_ok]
  decide +kernel
def t119979 : CertTree := (.conflictDup 1 3 7 10)
theorem t119979_ok : checkTreeNode 11 72 11 [1,5,10,0,7,2,0,4,8,3] [] [] t119979 = true := by
  decide +kernel
def t119978 : CertTree := (.dual 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730b1c318818c2)] [])
theorem t119978_ok : checkTreeNode 11 72 11 [1,5,0,0,7,2,0,4,8,3] [10] [] t119978 = true := by
  decide +kernel
def t119977 : CertTree := (.conflictDup 3 6 7 10)
theorem t119977_ok : checkTreeNode 11 72 11 [1,5,0,8,7,2,0,4,10,3] [] [] t119977 = true := by
  decide +kernel
def t119976 : CertTree := (.branch false t157023 [(2,t157024),(8,t157025)])
theorem t119976_ok : checkTreeNode 11 72 11 [1,5,0,8,7,2,10,4,0,3] [] [] t119976 = true := by
  dsimp only [t119976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157023_ok,t157024_ok,t157025_ok]
  decide +kernel
def t119975 : CertTree := (.conflictDup 1 3 3 5)
theorem t119975_ok : checkTreeNode 11 72 11 [1,5,10,8,7,2,0,4,0,3] [] [] t119975 = true := by
  decide +kernel
def t119974 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t119974_ok : checkTreeNode 11 72 11 [1,5,0,8,7,2,0,4,0,3] [10] [] t119974 = true := by
  decide +kernel
def t119973 : CertTree := (.conflictDup 1 3 8 10)
theorem t119973_ok : checkTreeNode 11 72 11 [1,5,8,0,7,2,0,4,10,3] [] [] t119973 = true := by
  decide +kernel
def t119972 : CertTree := (.conflictDup 0 3 6 8)
theorem t119972_ok : checkTreeNode 11 72 11 [1,5,8,0,7,2,10,4,0,3] [] [] t119972 = true := by
  decide +kernel
def t119971 : CertTree := (.branch false t157020 [(6,t157021),(8,t157022)])
theorem t119971_ok : checkTreeNode 11 72 11 [1,5,8,10,7,2,0,4,0,3] [] [] t119971 = true := by
  dsimp only [t119971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157020_ok,t157021_ok,t157022_ok]
  decide +kernel
def t119970 : CertTree := (.dual 8 [(1,p 0x1529282241cc1ce51a2106),(1,p 0xa9494111ce61a2106)] [])
theorem t119970_ok : checkTreeNode 11 72 11 [1,5,8,0,7,2,0,4,0,3] [10] [] t119970 = true := by
  decide +kernel
def t119969 : CertTree := (.branch false t157017 [(2,t157018),(6,t157019)])
theorem t119969_ok : checkTreeNode 11 72 11 [1,5,0,7,8,2,0,4,9,3] [] [] t119969 = true := by
  dsimp only [t119969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157017_ok,t157018_ok,t157019_ok]
  decide +kernel
def t119968 : CertTree := (.branch false t157014 [(6,t157015),(8,t157016)])
theorem t119968_ok : checkTreeNode 11 72 11 [1,5,7,9,8,2,0,4,0,3] [] [] t119968 = true := by
  dsimp only [t119968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157014_ok,t157015_ok,t157016_ok]
  decide +kernel
def t119841 : CertTree := (.branch false t156936 [(1,t156937),(4,t156938),(7,t156939)])
theorem t119841_ok : checkTreeNode 11 72 11 [1,0,6,4,0,2,7,0,5,3] [] [] t119841 = true := by
  dsimp only [t119841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156936_ok,t156937_ok,t156938_ok,t156939_ok]
  decide +kernel
def t119840 : CertTree := (.branch false t156933 [(2,t156934),(4,t156935)])
theorem t119840_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,10,9,5,3] [] [] t119840 = true := by
  dsimp only [t119840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156933_ok,t156934_ok,t156935_ok]
  decide +kernel
def t119839 : CertTree := (.conflictDup 3 5 7 9)
theorem t119839_ok : checkTreeNode 11 72 11 [1,6,0,4,10,2,0,9,5,3] [] [] t119839 = true := by
  decide +kernel
def t119838 : CertTree := (.conflictDup 0 3 7 10)
theorem t119838_ok : checkTreeNode 11 72 11 [1,6,10,4,0,2,0,9,5,3] [] [] t119838 = true := by
  decide +kernel
def t119837 : CertTree := (.branch false t156929 [(2,t156930),(4,t156931),(6,t156932)])
theorem t119837_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,0,9,5,3] [10] [] t119837 = true := by
  dsimp only [t119837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156929_ok,t156930_ok,t156931_ok,t156932_ok]
  decide +kernel
def t119836 : CertTree := (.advance 5 7 t156928)
theorem t119836_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,9,10,5,3] [] [] t119836 = true := by
  dsimp only [t119836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156928_ok]
  decide +kernel
def t119835 : CertTree := (.advance 5 7 t156927)
theorem t119835_ok : checkTreeNode 11 72 11 [1,6,0,4,10,2,9,0,5,3] [] [] t119835 = true := by
  dsimp only [t119835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156927_ok]
  decide +kernel
def t119834 : CertTree := (.advance 5 7 t156926)
theorem t119834_ok : checkTreeNode 11 72 11 [1,6,10,4,0,2,9,0,5,3] [] [] t119834 = true := by
  dsimp only [t119834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156926_ok]
  decide +kernel
def t119833 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t119833_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,9,0,5,3] [10] [] t119833 = true := by
  decide +kernel
def t119832 : CertTree := (.conflictDup 3 6 7 9)
theorem t119832_ok : checkTreeNode 11 72 11 [1,6,0,4,9,2,0,10,5,3] [] [] t119832 = true := by
  decide +kernel
def t119831 : CertTree := (.advance 4 6 t156925)
theorem t119831_ok : checkTreeNode 11 72 11 [1,6,0,4,9,2,10,0,5,3] [] [] t119831 = true := by
  dsimp only [t119831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156925_ok]
  decide +kernel
def t119830 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t119830_ok : checkTreeNode 11 72 11 [1,6,10,4,9,2,0,0,5,3] [] [] t119830 = true := by
  decide +kernel
def t119829 : CertTree := (.dual 5 [(1,p 0xa9e39cc24318818c2),(1,p 0x133c739818c6)] [])
theorem t119829_ok : checkTreeNode 11 72 11 [1,6,0,4,9,2,0,0,5,3] [10] [] t119829 = true := by
  decide +kernel
def t119828 : CertTree := (.conflictDup 1 3 7 9)
theorem t119828_ok : checkTreeNode 11 72 11 [1,6,9,4,0,2,0,10,5,3] [] [] t119828 = true := by
  decide +kernel
def t119827 : CertTree := (.branch false t156922 [(4,t156923),(7,t156924)])
theorem t119827_ok : checkTreeNode 11 72 11 [1,6,9,4,0,2,10,0,5,3] [] [] t119827 = true := by
  dsimp only [t119827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156922_ok,t156923_ok,t156924_ok]
  decide +kernel
def t119826 : CertTree := (.conflictDup 0 3 3 6)
theorem t119826_ok : checkTreeNode 11 72 11 [1,6,9,4,10,2,0,0,5,3] [] [] t119826 = true := by
  decide +kernel
def t119825 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t119825_ok : checkTreeNode 11 72 11 [1,6,9,4,0,2,0,0,5,3] [10] [] t119825 = true := by
  decide +kernel
def t119824 : CertTree := (.branch false t156918 [(2,t156919),(4,t156920),(6,t156921)])
theorem t119824_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,0,10,5,3] [9] [] t119824 = true := by
  dsimp only [t119824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156918_ok,t156919_ok,t156920_ok,t156921_ok]
  decide +kernel
def t119823 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t119823_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,10,0,5,3] [9] [] t119823 = true := by
  decide +kernel
def t119822 : CertTree := (.dual 5 [(1,p 0xa9e39cc24318818c2),(1,p 0x133c739818c6)] [])
theorem t119822_ok : checkTreeNode 11 72 11 [1,6,0,4,10,2,0,0,5,3] [9] [] t119822 = true := by
  decide +kernel
def t119821 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t119821_ok : checkTreeNode 11 72 11 [1,6,10,4,0,2,0,0,5,3] [9] [] t119821 = true := by
  decide +kernel
def t119820 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119820_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,0,0,5,3] [10,9] [] t119820 = true := by
  decide +kernel
def t81510 : CertTree := (.advance 7 9 t119986)
theorem t81510_ok : checkTreeNode 11 72 10 [1,7,0,5,0,2,0,4,6,3] [] [] t81510 = true := by
  dsimp only [t81510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119986_ok]
  decide +kernel
def t81509 : CertTree := (.conflictDup 5 7 8 10)
theorem t81509_ok : checkTreeNode 11 72 10 [1,6,0,5,0,2,9,4,8,3] [] [] t81509 = true := by
  decide +kernel
def t81508 : CertTree := (.conflictDup 4 6 8 10)
theorem t81508_ok : checkTreeNode 11 72 10 [1,6,0,5,9,2,0,4,8,3] [] [] t81508 = true := by
  decide +kernel
def t81507 : CertTree := (.conflictDup 1 3 7 10)
theorem t81507_ok : checkTreeNode 11 72 10 [1,6,9,5,0,2,0,4,8,3] [] [] t81507 = true := by
  decide +kernel
def t81506 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t81506_ok : checkTreeNode 11 72 10 [1,6,0,5,0,2,0,4,8,3] [9] [] t81506 = true := by
  decide +kernel
def t81505 : CertTree := (.conflictDup 6 8 8 10)
theorem t81505_ok : checkTreeNode 11 72 10 [1,6,0,5,0,2,8,4,9,3] [] [] t81505 = true := by
  decide +kernel
def t81504 : CertTree := (.conflictDup 3 5 5 8)
theorem t81504_ok : checkTreeNode 11 72 10 [1,6,0,5,9,2,8,4,0,3] [] [] t81504 = true := by
  decide +kernel
def t81503 : CertTree := (.conflictDup 2 4 5 8)
theorem t81503_ok : checkTreeNode 11 72 10 [1,6,9,5,0,2,8,4,0,3] [] [] t81503 = true := by
  decide +kernel
def t81502 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t81502_ok : checkTreeNode 11 72 10 [1,6,0,5,0,2,8,4,0,3] [9] [] t81502 = true := by
  decide +kernel
def t81501 : CertTree := (.conflictDup 3 5 7 9)
theorem t81501_ok : checkTreeNode 11 72 10 [1,6,0,5,8,2,0,4,9,3] [] [] t81501 = true := by
  decide +kernel
def t81500 : CertTree := (.conflictDup 3 5 6 8)
theorem t81500_ok : checkTreeNode 11 72 10 [1,6,0,5,8,2,9,4,0,3] [] [] t81500 = true := by
  decide +kernel
def t81499 : CertTree := (.conflictDup 1 3 3 6)
theorem t81499_ok : checkTreeNode 11 72 10 [1,6,9,5,8,2,0,4,0,3] [] [] t81499 = true := by
  decide +kernel
def t81498 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t81498_ok : checkTreeNode 11 72 10 [1,6,0,5,8,2,0,4,0,3] [9] [] t81498 = true := by
  decide +kernel
def t81497 : CertTree := (.conflictDup 2 4 7 9)
theorem t81497_ok : checkTreeNode 11 72 10 [1,6,8,5,0,2,0,4,9,3] [] [] t81497 = true := by
  decide +kernel
def t81496 : CertTree := (.conflictDup 2 4 6 8)
theorem t81496_ok : checkTreeNode 11 72 10 [1,6,8,5,0,2,9,4,0,3] [] [] t81496 = true := by
  decide +kernel
def t81495 : CertTree := (.conflictDup 1 3 3 5)
theorem t81495_ok : checkTreeNode 11 72 10 [1,6,8,5,9,2,0,4,0,3] [] [] t81495 = true := by
  decide +kernel
def t81494 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t81494_ok : checkTreeNode 11 72 10 [1,6,8,5,0,2,0,4,0,3] [9] [] t81494 = true := by
  decide +kernel
def t81493 : CertTree := (.conflictDup 5 7 7 9)
theorem t81493_ok : checkTreeNode 11 72 10 [1,0,5,0,6,2,9,4,7,3] [] [] t81493 = true := by
  decide +kernel
def t81492 : CertTree := (.conflictDup 2 4 7 10)
theorem t81492_ok : checkTreeNode 11 72 10 [1,0,5,9,6,2,0,4,7,3] [] [] t81492 = true := by
  decide +kernel
def t81491 : CertTree := (.conflictDup 0 2 8 10)
theorem t81491_ok : checkTreeNode 11 72 10 [1,9,5,0,6,2,0,4,7,3] [] [] t81491 = true := by
  decide +kernel
def t81490 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t81490_ok : checkTreeNode 11 72 10 [1,0,5,0,6,2,0,4,7,3] [9] [] t81490 = true := by
  decide +kernel
def t81489 : CertTree := (.conflictDup 0 3 8 10)
theorem t81489_ok : checkTreeNode 11 72 10 [1,6,5,0,8,2,0,4,9,3] [] [] t81489 = true := by
  decide +kernel
def t81488 : CertTree := (.conflictDup 1 3 5 7)
theorem t81488_ok : checkTreeNode 11 72 10 [1,6,5,0,8,2,9,4,0,3] [] [] t81488 = true := by
  decide +kernel
def t81487 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t81487_ok : checkTreeNode 11 72 10 [1,6,5,9,8,2,0,4,0,3] [] [] t81487 = true := by
  decide +kernel
def t81486 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730839478c41852082902),(2143,p 0x14948739c2108)] [])
theorem t81486_ok : checkTreeNode 11 72 10 [1,6,5,0,8,2,0,4,0,3] [9] [] t81486 = true := by
  decide +kernel
def t81485 : CertTree := (.conflictDup 0 3 8 10)
theorem t81485_ok : checkTreeNode 11 72 10 [1,6,5,8,0,2,0,4,9,3] [] [] t81485 = true := by
  decide +kernel
def t81484 : CertTree := (.conflictDup 2 4 6 8)
theorem t81484_ok : checkTreeNode 11 72 10 [1,6,5,8,0,2,9,4,0,3] [] [] t81484 = true := by
  decide +kernel
def t81483 : CertTree := (.conflictDup 1 3 4 6)
theorem t81483_ok : checkTreeNode 11 72 10 [1,6,5,8,9,2,0,4,0,3] [] [] t81483 = true := by
  decide +kernel
def t81482 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t81482_ok : checkTreeNode 11 72 10 [1,6,5,8,0,2,0,4,0,3] [9] [] t81482 = true := by
  decide +kernel
def t81481 : CertTree := (.conflictDup 5 7 7 9)
theorem t81481_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,9,4,7,3] [] [] t81481 = true := by
  decide +kernel
def t81480 : CertTree := (.conflictDup 4 6 7 9)
theorem t81480_ok : checkTreeNode 11 72 10 [1,5,0,8,9,2,0,4,7,3] [] [] t81480 = true := by
  decide +kernel
def t81479 : CertTree := (.conflictDup 1 3 7 10)
theorem t81479_ok : checkTreeNode 11 72 10 [1,5,9,8,0,2,0,4,7,3] [] [] t81479 = true := by
  decide +kernel
def t81478 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t81478_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,0,4,7,3] [9] [] t81478 = true := by
  decide +kernel
def t81477 : CertTree := (.branch false t119982 [(2,t119983),(4,t119984),(8,t119985)])
theorem t81477_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,7,4,0,3] [] [] t81477 = true := by
  dsimp only [t81477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119982_ok,t119983_ok,t119984_ok,t119985_ok]
  decide +kernel
def t81476 : CertTree := (.branch false t119978 [(2,t119979),(3,t119980),(6,t119981)])
theorem t81476_ok : checkTreeNode 11 72 10 [1,5,0,0,7,2,0,4,8,3] [] [] t81476 = true := by
  dsimp only [t81476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119978_ok,t119979_ok,t119980_ok,t119981_ok]
  decide +kernel
def t81475 : CertTree := (.branch false t119974 [(2,t119975),(6,t119976),(8,t119977)])
theorem t81475_ok : checkTreeNode 11 72 10 [1,5,0,8,7,2,0,4,0,3] [] [] t81475 = true := by
  dsimp only [t81475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119974_ok,t119975_ok,t119976_ok,t119977_ok]
  decide +kernel
def t81474 : CertTree := (.branch false t119970 [(3,t119971),(6,t119972),(8,t119973)])
theorem t81474_ok : checkTreeNode 11 72 10 [1,5,8,0,7,2,0,4,0,3] [] [] t81474 = true := by
  dsimp only [t81474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119970_ok,t119971_ok,t119972_ok,t119973_ok]
  decide +kernel
def t81473 : CertTree := (.conflictDup 5 7 8 10)
theorem t81473_ok : checkTreeNode 11 72 10 [1,5,0,7,0,2,9,4,8,3] [] [] t81473 = true := by
  decide +kernel
def t81472 : CertTree := (.conflictDup 4 6 8 10)
theorem t81472_ok : checkTreeNode 11 72 10 [1,5,0,7,9,2,0,4,8,3] [] [] t81472 = true := by
  decide +kernel
def t81471 : CertTree := (.conflictDup 0 3 7 10)
theorem t81471_ok : checkTreeNode 11 72 10 [1,5,9,7,0,2,0,4,8,3] [] [] t81471 = true := by
  decide +kernel
def t81470 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t81470_ok : checkTreeNode 11 72 10 [1,5,0,7,0,2,0,4,8,3] [9] [] t81470 = true := by
  decide +kernel
def t81469 : CertTree := (.conflictDup 6 8 8 10)
theorem t81469_ok : checkTreeNode 11 72 10 [1,5,0,7,0,2,8,4,9,3] [] [] t81469 = true := by
  decide +kernel
def t81468 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c34418820c2)] [])
theorem t81468_ok : checkTreeNode 11 72 10 [1,5,0,7,9,2,8,4,0,3] [] [] t81468 = true := by
  decide +kernel
def t81467 : CertTree := (.conflictDup 1 3 5 8)
theorem t81467_ok : checkTreeNode 11 72 10 [1,5,9,7,0,2,8,4,0,3] [] [] t81467 = true := by
  decide +kernel
def t81466 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t81466_ok : checkTreeNode 11 72 10 [1,5,0,7,0,2,8,4,0,3] [9] [] t81466 = true := by
  decide +kernel
def t81465 : CertTree := (.advance 4 6 t119969)
theorem t81465_ok : checkTreeNode 11 72 10 [1,5,0,7,8,2,0,4,9,3] [] [] t81465 = true := by
  dsimp only [t81465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119969_ok]
  decide +kernel
def t81464 : CertTree := (.conflictDup 3 5 5 8)
theorem t81464_ok : checkTreeNode 11 72 10 [1,5,0,7,8,2,9,4,0,3] [] [] t81464 = true := by
  decide +kernel
def t81463 : CertTree := (.conflictDup 0 3 3 5)
theorem t81463_ok : checkTreeNode 11 72 10 [1,5,9,7,8,2,0,4,0,3] [] [] t81463 = true := by
  decide +kernel
def t81462 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t81462_ok : checkTreeNode 11 72 10 [1,5,0,7,8,2,0,4,0,3] [9] [] t81462 = true := by
  decide +kernel
def t81461 : CertTree := (.conflictDup 1 3 7 9)
theorem t81461_ok : checkTreeNode 11 72 10 [1,5,8,7,0,2,0,4,9,3] [] [] t81461 = true := by
  decide +kernel
def t81460 : CertTree := (.conflictDup 1 3 6 8)
theorem t81460_ok : checkTreeNode 11 72 10 [1,5,8,7,0,2,9,4,0,3] [] [] t81460 = true := by
  decide +kernel
def t81459 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t81459_ok : checkTreeNode 11 72 10 [1,5,8,7,9,2,0,4,0,3] [] [] t81459 = true := by
  decide +kernel
def t81458 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t81458_ok : checkTreeNode 11 72 10 [1,5,8,7,0,2,0,4,0,3] [9] [] t81458 = true := by
  decide +kernel
def t81457 : CertTree := (.conflictDup 1 3 8 10)
theorem t81457_ok : checkTreeNode 11 72 10 [1,5,7,0,8,2,0,4,9,3] [] [] t81457 = true := by
  decide +kernel
def t81456 : CertTree := (.conflictDup 0 3 6 8)
theorem t81456_ok : checkTreeNode 11 72 10 [1,5,7,0,8,2,9,4,0,3] [] [] t81456 = true := by
  decide +kernel
def t81455 : CertTree := (.advance 4 6 t119968)
theorem t81455_ok : checkTreeNode 11 72 10 [1,5,7,9,8,2,0,4,0,3] [] [] t81455 = true := by
  dsimp only [t81455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119968_ok]
  decide +kernel
def t81454 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2906),(833,p 0xa94940839c2908)] [])
theorem t81454_ok : checkTreeNode 11 72 10 [1,5,7,0,8,2,0,4,0,3] [9] [] t81454 = true := by
  decide +kernel
def t81453 : CertTree := (.conflictDup 1 3 8 10)
theorem t81453_ok : checkTreeNode 11 72 10 [1,5,7,8,0,2,0,4,9,3] [] [] t81453 = true := by
  decide +kernel
def t81452 : CertTree := (.conflictDup 0 3 6 8)
theorem t81452_ok : checkTreeNode 11 72 10 [1,5,7,8,0,2,9,4,0,3] [] [] t81452 = true := by
  decide +kernel
def t81451 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t81451_ok : checkTreeNode 11 72 10 [1,5,7,8,9,2,0,4,0,3] [] [] t81451 = true := by
  decide +kernel
def t81450 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t81450_ok : checkTreeNode 11 72 10 [1,5,7,8,0,2,0,4,0,3] [9] [] t81450 = true := by
  decide +kernel
def t81352 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t81352_ok : checkTreeNode 11 72 10 [1,0,6,4,0,2,9,7,5,3] [] [] t81352 = true := by
  decide +kernel
def t81351 : CertTree := (.conflictDup 3 6 7 10)
theorem t81351_ok : checkTreeNode 11 72 10 [1,0,6,4,9,2,0,7,5,3] [] [] t81351 = true := by
  decide +kernel
def t81350 : CertTree := (.conflictDup 1 3 7 10)
theorem t81350_ok : checkTreeNode 11 72 10 [1,9,6,4,0,2,0,7,5,3] [] [] t81350 = true := by
  decide +kernel
def t81349 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t81349_ok : checkTreeNode 11 72 10 [1,0,6,4,0,2,0,7,5,3] [9] [] t81349 = true := by
  decide +kernel
def t81348 : CertTree := (.advance 2 4 t119841)
theorem t81348_ok : checkTreeNode 11 72 10 [1,0,6,4,0,2,7,0,5,3] [] [] t81348 = true := by
  dsimp only [t81348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119841_ok]
  decide +kernel
def t81347 : CertTree := (.branch false t119837 [(2,t119838),(4,t119839),(6,t119840)])
theorem t81347_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,0,9,5,3] [] [] t81347 = true := by
  dsimp only [t81347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119837_ok,t119838_ok,t119839_ok,t119840_ok]
  decide +kernel
def t81346 : CertTree := (.branch false t119833 [(2,t119834),(4,t119835),(7,t119836)])
theorem t81346_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,9,0,5,3] [] [] t81346 = true := by
  dsimp only [t81346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119833_ok,t119834_ok,t119835_ok,t119836_ok]
  decide +kernel
def t81345 : CertTree := (.branch false t119829 [(2,t119830),(6,t119831),(7,t119832)])
theorem t81345_ok : checkTreeNode 11 72 10 [1,6,0,4,9,2,0,0,5,3] [] [] t81345 = true := by
  dsimp only [t81345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119829_ok,t119830_ok,t119831_ok,t119832_ok]
  decide +kernel
def t81344 : CertTree := (.branch false t119825 [(4,t119826),(6,t119827),(7,t119828)])
theorem t81344_ok : checkTreeNode 11 72 10 [1,6,9,4,0,2,0,0,5,3] [] [] t81344 = true := by
  dsimp only [t81344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119825_ok,t119826_ok,t119827_ok,t119828_ok]
  decide +kernel
def t81343 : CertTree := (.branch false t119820 [(2,t119821),(4,t119822),(6,t119823),(7,t119824)])
theorem t81343_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,0,0,5,3] [9] [] t81343 = true := by
  dsimp only [t81343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119820_ok,t119821_ok,t119822_ok,t119823_ok,t119824_ok]
  decide +kernel
def t47681 : CertTree := (.conflictDup 5 7 7 9)
theorem t47681_ok : checkTreeNode 11 72 9 [1,0,7,5,0,2,8,4,6,3] [] [] t47681 = true := by
  decide +kernel
def t47680 : CertTree := (.conflictDup 3 5 7 10)
theorem t47680_ok : checkTreeNode 11 72 9 [1,0,7,5,8,2,0,4,6,3] [] [] t47680 = true := by
  decide +kernel
def t47679 : CertTree := (.conflictDup 0 2 8 10)
theorem t47679_ok : checkTreeNode 11 72 9 [1,8,7,5,0,2,0,4,6,3] [] [] t47679 = true := by
  decide +kernel
def t47678 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47678_ok : checkTreeNode 11 72 9 [1,0,7,5,0,2,0,4,6,3] [8] [] t47678 = true := by
  decide +kernel
def t47677 : CertTree := (.advance 8 10 t81510)
theorem t47677_ok : checkTreeNode 11 72 9 [1,7,0,5,0,2,0,4,6,3] [] [] t47677 = true := by
  dsimp only [t47677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81510_ok]
  decide +kernel
def t47676 : CertTree := (.branch false t81506 [(2,t81507),(4,t81508),(6,t81509)])
theorem t47676_ok : checkTreeNode 11 72 9 [1,6,0,5,0,2,0,4,8,3] [] [] t47676 = true := by
  dsimp only [t47676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81506_ok,t81507_ok,t81508_ok,t81509_ok]
  decide +kernel
def t47675 : CertTree := (.branch false t81502 [(2,t81503),(4,t81504),(8,t81505)])
theorem t47675_ok : checkTreeNode 11 72 9 [1,6,0,5,0,2,8,4,0,3] [] [] t47675 = true := by
  dsimp only [t47675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81502_ok,t81503_ok,t81504_ok,t81505_ok]
  decide +kernel
def t47674 : CertTree := (.branch false t81498 [(2,t81499),(6,t81500),(8,t81501)])
theorem t47674_ok : checkTreeNode 11 72 9 [1,6,0,5,8,2,0,4,0,3] [] [] t47674 = true := by
  dsimp only [t47674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81498_ok,t81499_ok,t81500_ok,t81501_ok]
  decide +kernel
def t47673 : CertTree := (.branch false t81494 [(4,t81495),(6,t81496),(8,t81497)])
theorem t47673_ok : checkTreeNode 11 72 9 [1,6,8,5,0,2,0,4,0,3] [] [] t47673 = true := by
  dsimp only [t47673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81494_ok,t81495_ok,t81496_ok,t81497_ok]
  decide +kernel
def t47672 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t47672_ok : checkTreeNode 11 72 9 [1,6,0,5,0,2,0,4,0,3] [8] [] t47672 = true := by
  decide +kernel
def t47671 : CertTree := (.conflictDup 5 7 7 9)
theorem t47671_ok : checkTreeNode 11 72 9 [1,0,5,7,0,2,8,4,6,3] [] [] t47671 = true := by
  decide +kernel
def t47670 : CertTree := (.conflictDup 4 6 7 9)
theorem t47670_ok : checkTreeNode 11 72 9 [1,0,5,7,8,2,0,4,6,3] [] [] t47670 = true := by
  decide +kernel
def t47669 : CertTree := (.conflictDup 0 2 8 10)
theorem t47669_ok : checkTreeNode 11 72 9 [1,8,5,7,0,2,0,4,6,3] [] [] t47669 = true := by
  decide +kernel
def t47668 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47668_ok : checkTreeNode 11 72 9 [1,0,5,7,0,2,0,4,6,3] [8] [] t47668 = true := by
  decide +kernel
def t47667 : CertTree := (.branch false t81490 [(1,t81491),(3,t81492),(6,t81493)])
theorem t47667_ok : checkTreeNode 11 72 9 [1,0,5,0,6,2,0,4,7,3] [] [] t47667 = true := by
  dsimp only [t47667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81490_ok,t81491_ok,t81492_ok,t81493_ok]
  decide +kernel
def t47666 : CertTree := (.conflictDup 1 3 8 10)
theorem t47666_ok : checkTreeNode 11 72 9 [1,6,5,0,0,2,0,4,8,3] [] [] t47666 = true := by
  decide +kernel
def t47665 : CertTree := (.conflictDup 0 3 6 8)
theorem t47665_ok : checkTreeNode 11 72 9 [1,6,5,0,0,2,8,4,0,3] [] [] t47665 = true := by
  decide +kernel
def t47664 : CertTree := (.branch false t81486 [(3,t81487),(6,t81488),(8,t81489)])
theorem t47664_ok : checkTreeNode 11 72 9 [1,6,5,0,8,2,0,4,0,3] [] [] t47664 = true := by
  dsimp only [t47664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81486_ok,t81487_ok,t81488_ok,t81489_ok]
  decide +kernel
def t47663 : CertTree := (.branch false t81482 [(4,t81483),(6,t81484),(8,t81485)])
theorem t47663_ok : checkTreeNode 11 72 9 [1,6,5,8,0,2,0,4,0,3] [] [] t47663 = true := by
  dsimp only [t47663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81482_ok,t81483_ok,t81484_ok,t81485_ok]
  decide +kernel
def t47662 : CertTree := (.dual 10001 [(909,p 0xa94941120e61e68841842082102),(1364,p 0x2a52504483986962106),(454,p 0x29291a2108)] [])
theorem t47662_ok : checkTreeNode 11 72 9 [1,6,5,0,0,2,0,4,0,3] [8] [] t47662 = true := by
  decide +kernel
def t47661 : CertTree := (.conflictDup 5 7 8 10)
theorem t47661_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,8,4,7,3] [] [] t47661 = true := by
  decide +kernel
def t47660 : CertTree := (.conflictDup 4 6 8 10)
theorem t47660_ok : checkTreeNode 11 72 9 [1,5,0,0,8,2,0,4,7,3] [] [] t47660 = true := by
  decide +kernel
def t47659 : CertTree := (.branch false t81478 [(2,t81479),(4,t81480),(6,t81481)])
theorem t47659_ok : checkTreeNode 11 72 9 [1,5,0,8,0,2,0,4,7,3] [] [] t47659 = true := by
  dsimp only [t47659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81478_ok,t81479_ok,t81480_ok,t81481_ok]
  decide +kernel
def t47658 : CertTree := (.conflictDup 0 3 7 10)
theorem t47658_ok : checkTreeNode 11 72 9 [1,5,8,0,0,2,0,4,7,3] [] [] t47658 = true := by
  decide +kernel
def t47657 : CertTree := (.dual 10002 [(286,p 0x2a51cc3cd24418820c2),(1143,p 0x1e39cc34b1c318818c2),(1142,p 0x1e39cc3491c318818c2),(1429,p 0x3c739869218c6)] [])
theorem t47657_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,0,4,7,3] [8] [] t47657 = true := by
  decide +kernel
def t47656 : CertTree := (.conflictDup 6 8 8 10)
theorem t47656_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,7,4,8,3] [] [] t47656 = true := by
  decide +kernel
def t47655 : CertTree := (.dual 4 [(1,p 0xa94940d24318818c2)] [])
theorem t47655_ok : checkTreeNode 11 72 9 [1,5,0,0,8,2,7,4,0,3] [] [] t47655 = true := by
  decide +kernel
def t47654 : CertTree := (.advance 5 7 t81477)
theorem t47654_ok : checkTreeNode 11 72 9 [1,5,0,8,0,2,7,4,0,3] [] [] t47654 = true := by
  dsimp only [t47654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81477_ok]
  decide +kernel
def t47653 : CertTree := (.conflictDup 1 3 5 8)
theorem t47653_ok : checkTreeNode 11 72 9 [1,5,8,0,0,2,7,4,0,3] [] [] t47653 = true := by
  decide +kernel
def t47652 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t47652_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,7,4,0,3] [8] [] t47652 = true := by
  decide +kernel
def t47651 : CertTree := (.advance 4 6 t81476)
theorem t47651_ok : checkTreeNode 11 72 9 [1,5,0,0,7,2,0,4,8,3] [] [] t47651 = true := by
  dsimp only [t47651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81476_ok]
  decide +kernel
def t47650 : CertTree := (.dual 4 [(1,p 0xa94940d24318818c2)] [])
theorem t47650_ok : checkTreeNode 11 72 9 [1,5,0,0,7,2,8,4,0,3] [] [] t47650 = true := by
  decide +kernel
def t47649 : CertTree := (.advance 4 6 t81475)
theorem t47649_ok : checkTreeNode 11 72 9 [1,5,0,8,7,2,0,4,0,3] [] [] t47649 = true := by
  dsimp only [t47649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81475_ok]
  decide +kernel
def t47648 : CertTree := (.advance 4 6 t81474)
theorem t47648_ok : checkTreeNode 11 72 9 [1,5,8,0,7,2,0,4,0,3] [] [] t47648 = true := by
  dsimp only [t47648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81474_ok]
  decide +kernel
def t47647 : CertTree := (.dual 10005 [(556,p 0xa94941528e614728f34618830c2),(555,p 0xa94940f1ce60e728d1c318818c2),(556,p 0x54a4a078e730b1c318818c2)] [])
theorem t47647_ok : checkTreeNode 11 72 9 [1,5,0,0,7,2,0,4,0,3] [8] [] t47647 = true := by
  decide +kernel
def t47646 : CertTree := (.branch false t81470 [(2,t81471),(4,t81472),(6,t81473)])
theorem t47646_ok : checkTreeNode 11 72 9 [1,5,0,7,0,2,0,4,8,3] [] [] t47646 = true := by
  dsimp only [t47646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81470_ok,t81471_ok,t81472_ok,t81473_ok]
  decide +kernel
def t47645 : CertTree := (.branch false t81466 [(2,t81467),(4,t81468),(8,t81469)])
theorem t47645_ok : checkTreeNode 11 72 9 [1,5,0,7,0,2,8,4,0,3] [] [] t47645 = true := by
  dsimp only [t47645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81466_ok,t81467_ok,t81468_ok,t81469_ok]
  decide +kernel
def t47644 : CertTree := (.branch false t81462 [(2,t81463),(6,t81464),(8,t81465)])
theorem t47644_ok : checkTreeNode 11 72 9 [1,5,0,7,8,2,0,4,0,3] [] [] t47644 = true := by
  dsimp only [t47644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81462_ok,t81463_ok,t81464_ok,t81465_ok]
  decide +kernel
def t47643 : CertTree := (.branch false t81458 [(4,t81459),(6,t81460),(8,t81461)])
theorem t47643_ok : checkTreeNode 11 72 9 [1,5,8,7,0,2,0,4,0,3] [] [] t47643 = true := by
  dsimp only [t47643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81458_ok,t81459_ok,t81460_ok,t81461_ok]
  decide +kernel
def t47642 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t47642_ok : checkTreeNode 11 72 9 [1,5,0,7,0,2,0,4,0,3] [8] [] t47642 = true := by
  decide +kernel
def t47641 : CertTree := (.conflictDup 1 3 7 9)
theorem t47641_ok : checkTreeNode 11 72 9 [1,5,7,0,0,2,0,4,8,3] [] [] t47641 = true := by
  decide +kernel
def t47640 : CertTree := (.conflictDup 1 3 6 8)
theorem t47640_ok : checkTreeNode 11 72 9 [1,5,7,0,0,2,8,4,0,3] [] [] t47640 = true := by
  decide +kernel
def t47639 : CertTree := (.branch false t81454 [(3,t81455),(6,t81456),(8,t81457)])
theorem t47639_ok : checkTreeNode 11 72 9 [1,5,7,0,8,2,0,4,0,3] [] [] t47639 = true := by
  dsimp only [t47639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81454_ok,t81455_ok,t81456_ok,t81457_ok]
  decide +kernel
def t47638 : CertTree := (.branch false t81450 [(4,t81451),(6,t81452),(8,t81453)])
theorem t47638_ok : checkTreeNode 11 72 9 [1,5,7,8,0,2,0,4,0,3] [] [] t47638 = true := by
  dsimp only [t47638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81450_ok,t81451_ok,t81452_ok,t81453_ok]
  decide +kernel
def t47637 : CertTree := (.dual 10001 [(909,p 0xa94941120e61e68841842082102),(1364,p 0x2a52504483986962106),(454,p 0x29291a2108)] [])
theorem t47637_ok : checkTreeNode 11 72 9 [1,5,7,0,0,2,0,4,0,3] [8] [] t47637 = true := by
  decide +kernel
def t47566 : CertTree := (.branch false t81349 [(1,t81350),(4,t81351),(6,t81352)])
theorem t47566_ok : checkTreeNode 11 72 9 [1,0,6,4,0,2,0,7,5,3] [] [] t47566 = true := by
  dsimp only [t47566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81349_ok,t81350_ok,t81351_ok,t81352_ok]
  decide +kernel
def t47565 : CertTree := (.advance 5 7 t81348)
theorem t47565_ok : checkTreeNode 11 72 9 [1,0,6,4,0,2,7,0,5,3] [] [] t47565 = true := by
  dsimp only [t47565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81348_ok]
  decide +kernel
def t47564 : CertTree := (.branch false t81343 [(2,t81344),(4,t81345),(6,t81346),(7,t81347)])
theorem t47564_ok : checkTreeNode 11 72 9 [1,6,0,4,0,2,0,0,5,3] [] [] t47564 = true := by
  dsimp only [t47564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81343_ok,t81344_ok,t81345_ok,t81346_ok,t81347_ok]
  decide +kernel
def t23982 : CertTree := (.conflictDup 5 7 8 10)
theorem t23982_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,7,4,6,3] [] [] t23982 = true := by
  decide +kernel
def t23981 : CertTree := (.conflictDup 4 6 8 10)
theorem t23981_ok : checkTreeNode 11 72 8 [1,0,0,5,7,2,0,4,6,3] [] [] t23981 = true := by
  decide +kernel
def t23980 : CertTree := (.branch false t47678 [(1,t47679),(4,t47680),(6,t47681)])
theorem t23980_ok : checkTreeNode 11 72 8 [1,0,7,5,0,2,0,4,6,3] [] [] t23980 = true := by
  dsimp only [t23980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47678_ok,t47679_ok,t47680_ok,t47681_ok]
  decide +kernel
def t23979 : CertTree := (.advance 0 2 t47677)
theorem t23979_ok : checkTreeNode 11 72 8 [1,7,0,5,0,2,0,4,6,3] [] [] t23979 = true := by
  dsimp only [t23979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47677_ok]
  decide +kernel
def t23978 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t23978_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,0,4,6,3] [7] [] t23978 = true := by
  decide +kernel
def t23977 : CertTree := (.conflictDup 3 5 7 9)
theorem t23977_ok : checkTreeNode 11 72 8 [1,0,0,5,6,2,0,4,7,3] [] [] t23977 = true := by
  decide +kernel
def t23976 : CertTree := (.conflictDup 3 5 6 8)
theorem t23976_ok : checkTreeNode 11 72 8 [1,0,0,5,6,2,7,4,0,3] [] [] t23976 = true := by
  decide +kernel
def t23975 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t23975_ok : checkTreeNode 11 72 8 [1,0,7,5,6,2,0,4,0,3] [] [] t23975 = true := by
  decide +kernel
def t23974 : CertTree := (.conflictDup 0 2 4 6)
theorem t23974_ok : checkTreeNode 11 72 8 [1,7,0,5,6,2,0,4,0,3] [] [] t23974 = true := by
  decide +kernel
def t23973 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t23973_ok : checkTreeNode 11 72 8 [1,0,0,5,6,2,0,4,0,3] [7] [] t23973 = true := by
  decide +kernel
def t23972 : CertTree := (.conflictDup 2 4 7 9)
theorem t23972_ok : checkTreeNode 11 72 8 [1,0,6,5,0,2,0,4,7,3] [] [] t23972 = true := by
  decide +kernel
def t23971 : CertTree := (.conflictDup 2 4 6 8)
theorem t23971_ok : checkTreeNode 11 72 8 [1,0,6,5,0,2,7,4,0,3] [] [] t23971 = true := by
  decide +kernel
def t23970 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t23970_ok : checkTreeNode 11 72 8 [1,0,6,5,7,2,0,4,0,3] [] [] t23970 = true := by
  decide +kernel
def t23969 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t23969_ok : checkTreeNode 11 72 8 [1,7,6,5,0,2,0,4,0,3] [] [] t23969 = true := by
  decide +kernel
def t23968 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23968_ok : checkTreeNode 11 72 8 [1,0,6,5,0,2,0,4,0,3] [7] [] t23968 = true := by
  decide +kernel
def t23967 : CertTree := (.branch false t47672 [(2,t47673),(4,t47674),(6,t47675),(8,t47676)])
theorem t23967_ok : checkTreeNode 11 72 8 [1,6,0,5,0,2,0,4,0,3] [] [] t23967 = true := by
  dsimp only [t23967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47672_ok,t47673_ok,t47674_ok,t47675_ok,t47676_ok]
  decide +kernel
def t23966 : CertTree := (.conflictDup 5 7 8 10)
theorem t23966_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,7,4,6,3] [] [] t23966 = true := by
  decide +kernel
def t23965 : CertTree := (.conflictDup 4 6 8 10)
theorem t23965_ok : checkTreeNode 11 72 8 [1,0,5,0,7,2,0,4,6,3] [] [] t23965 = true := by
  decide +kernel
def t23964 : CertTree := (.branch false t47668 [(1,t47669),(4,t47670),(6,t47671)])
theorem t23964_ok : checkTreeNode 11 72 8 [1,0,5,7,0,2,0,4,6,3] [] [] t23964 = true := by
  dsimp only [t23964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47668_ok,t47669_ok,t47670_ok,t47671_ok]
  decide +kernel
def t23963 : CertTree := (.conflictDup 0 3 7 10)
theorem t23963_ok : checkTreeNode 11 72 8 [1,7,5,0,0,2,0,4,6,3] [] [] t23963 = true := by
  decide +kernel
def t23962 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23962_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,0,4,6,3] [7] [] t23962 = true := by
  decide +kernel
def t23961 : CertTree := (.conflictDup 6 8 8 10)
theorem t23961_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,6,4,7,3] [] [] t23961 = true := by
  decide +kernel
def t23960 : CertTree := (.dual 5002 [(80,p 0x54a4a0524e292614928f1c831e3882),(319,p 0x54a4a0524e292612928f1c83122082),(532,p 0x525210840e1882)] [])
theorem t23960_ok : checkTreeNode 11 72 8 [1,0,5,0,7,2,6,4,0,3] [] [] t23960 = true := by
  decide +kernel
def t23959 : CertTree := (.conflictDup 2 4 5 8)
theorem t23959_ok : checkTreeNode 11 72 8 [1,0,5,7,0,2,6,4,0,3] [] [] t23959 = true := by
  decide +kernel
def t23958 : CertTree := (.conflictDup 1 3 5 8)
theorem t23958_ok : checkTreeNode 11 72 8 [1,7,5,0,0,2,6,4,0,3] [] [] t23958 = true := by
  decide +kernel
def t23957 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t23957_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,6,4,0,3] [7] [] t23957 = true := by
  decide +kernel
def t23956 : CertTree := (.advance 4 6 t47667)
theorem t23956_ok : checkTreeNode 11 72 8 [1,0,5,0,6,2,0,4,7,3] [] [] t23956 = true := by
  dsimp only [t23956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47667_ok]
  decide +kernel
def t23955 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t23955_ok : checkTreeNode 11 72 8 [1,0,5,0,6,2,7,4,0,3] [] [] t23955 = true := by
  decide +kernel
def t23954 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t23954_ok : checkTreeNode 11 72 8 [1,0,5,7,6,2,0,4,0,3] [] [] t23954 = true := by
  decide +kernel
def t23953 : CertTree := (.conflictDup 0 2 4 6)
theorem t23953_ok : checkTreeNode 11 72 8 [1,7,5,0,6,2,0,4,0,3] [] [] t23953 = true := by
  decide +kernel
def t23952 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23952_ok : checkTreeNode 11 72 8 [1,0,5,0,6,2,0,4,0,3] [7] [] t23952 = true := by
  decide +kernel
def t23951 : CertTree := (.conflictDup 2 4 7 9)
theorem t23951_ok : checkTreeNode 11 72 8 [1,0,5,6,0,2,0,4,7,3] [] [] t23951 = true := by
  decide +kernel
def t23950 : CertTree := (.conflictDup 2 4 6 8)
theorem t23950_ok : checkTreeNode 11 72 8 [1,0,5,6,0,2,7,4,0,3] [] [] t23950 = true := by
  decide +kernel
def t23949 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t23949_ok : checkTreeNode 11 72 8 [1,0,5,6,7,2,0,4,0,3] [] [] t23949 = true := by
  decide +kernel
def t23948 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t23948_ok : checkTreeNode 11 72 8 [1,7,5,6,0,2,0,4,0,3] [] [] t23948 = true := by
  decide +kernel
def t23947 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23947_ok : checkTreeNode 11 72 8 [1,0,5,6,0,2,0,4,0,3] [7] [] t23947 = true := by
  decide +kernel
def t23946 : CertTree := (.branch false t47662 [(3,t47663),(4,t47664),(6,t47665),(8,t47666)])
theorem t23946_ok : checkTreeNode 11 72 8 [1,6,5,0,0,2,0,4,0,3] [] [] t23946 = true := by
  dsimp only [t23946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47662_ok,t47663_ok,t47664_ok,t47665_ok,t47666_ok]
  decide +kernel
def t23945 : CertTree := (.branch false t47657 [(2,t47658),(3,t47659),(4,t47660),(6,t47661)])
theorem t23945_ok : checkTreeNode 11 72 8 [1,5,0,0,0,2,0,4,7,3] [] [] t23945 = true := by
  dsimp only [t23945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47657_ok,t47658_ok,t47659_ok,t47660_ok,t47661_ok]
  decide +kernel
def t23944 : CertTree := (.branch false t47652 [(2,t47653),(3,t47654),(4,t47655),(8,t47656)])
theorem t23944_ok : checkTreeNode 11 72 8 [1,5,0,0,0,2,7,4,0,3] [] [] t23944 = true := by
  dsimp only [t23944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47652_ok,t47653_ok,t47654_ok,t47655_ok,t47656_ok]
  decide +kernel
def t23943 : CertTree := (.branch false t47647 [(2,t47648),(3,t47649),(6,t47650),(8,t47651)])
theorem t23943_ok : checkTreeNode 11 72 8 [1,5,0,0,7,2,0,4,0,3] [] [] t23943 = true := by
  dsimp only [t23943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47647_ok,t47648_ok,t47649_ok,t47650_ok,t47651_ok]
  decide +kernel
def t23942 : CertTree := (.branch false t47642 [(2,t47643),(4,t47644),(6,t47645),(8,t47646)])
theorem t23942_ok : checkTreeNode 11 72 8 [1,5,0,7,0,2,0,4,0,3] [] [] t23942 = true := by
  dsimp only [t23942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47642_ok,t47643_ok,t47644_ok,t47645_ok,t47646_ok]
  decide +kernel
def t23941 : CertTree := (.branch false t47637 [(3,t47638),(4,t47639),(6,t47640),(8,t47641)])
theorem t23941_ok : checkTreeNode 11 72 8 [1,5,7,0,0,2,0,4,0,3] [] [] t23941 = true := by
  dsimp only [t23941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47637_ok,t47638_ok,t47639_ok,t47640_ok,t47641_ok]
  decide +kernel
def t23940 : CertTree := (.dual 9 [(1,p 0x1529282641cc3cd24418820c2),(1,p 0x1529282239cc34d1c318818c2)] [])
theorem t23940_ok : checkTreeNode 11 72 8 [1,5,0,0,0,2,0,4,0,3] [7] [] t23940 = true := by
  decide +kernel
def t23903 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t23903_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,7,6,5,3] [] [] t23903 = true := by
  decide +kernel
def t23902 : CertTree := (.conflictDup 3 5 7 9)
theorem t23902_ok : checkTreeNode 11 72 8 [1,0,0,4,7,2,0,6,5,3] [] [] t23902 = true := by
  decide +kernel
def t23901 : CertTree := (.conflictDup 2 4 7 9)
theorem t23901_ok : checkTreeNode 11 72 8 [1,0,7,4,0,2,0,6,5,3] [] [] t23901 = true := by
  decide +kernel
def t23900 : CertTree := (.conflictDup 0 2 8 10)
theorem t23900_ok : checkTreeNode 11 72 8 [1,7,0,4,0,2,0,6,5,3] [] [] t23900 = true := by
  decide +kernel
def t23899 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t23899_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,0,6,5,3] [7] [] t23899 = true := by
  decide +kernel
def t23898 : CertTree := (.advance 8 10 t47566)
theorem t23898_ok : checkTreeNode 11 72 8 [1,0,6,4,0,2,0,7,5,3] [] [] t23898 = true := by
  dsimp only [t23898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47566_ok]
  decide +kernel
def t23897 : CertTree := (.advance 8 10 t47565)
theorem t23897_ok : checkTreeNode 11 72 8 [1,0,6,4,0,2,7,0,5,3] [] [] t23897 = true := by
  dsimp only [t23897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47565_ok]
  decide +kernel
def t23896 : CertTree := (.dual 10004 [(385,p 0x2aa94730939441c81ce31a3082),(1538,p 0xa9e39cc1ce50e1882),(769,p 0x4210)] [])
theorem t23896_ok : checkTreeNode 11 72 8 [1,0,6,4,7,2,0,0,5,3] [] [] t23896 = true := by
  decide +kernel
def t23895 : CertTree := (.conflictDup 0 2 8 10)
theorem t23895_ok : checkTreeNode 11 72 8 [1,7,6,4,0,2,0,0,5,3] [] [] t23895 = true := by
  decide +kernel
def t23894 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23894_ok : checkTreeNode 11 72 8 [1,0,6,4,0,2,0,0,5,3] [7] [] t23894 = true := by
  decide +kernel
def t23893 : CertTree := (.advance 8 10 t47564)
theorem t23893_ok : checkTreeNode 11 72 8 [1,6,0,4,0,2,0,0,5,3] [] [] t23893 = true := by
  dsimp only [t23893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47564_ok]
  decide +kernel
def t9436 : CertTree := (.branch false t23978 [(1,t23979),(2,t23980),(4,t23981),(6,t23982)])
theorem t9436_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,4,6,3] [] [] t9436 = true := by
  dsimp only [t9436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23978_ok,t23979_ok,t23980_ok,t23981_ok,t23982_ok]
  decide +kernel
def t9435 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t9435_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,6,4,0,3] [] [] t9435 = true := by
  decide +kernel
def t9434 : CertTree := (.branch false t23973 [(1,t23974),(2,t23975),(6,t23976),(8,t23977)])
theorem t9434_ok : checkTreeNode 11 72 7 [1,0,0,5,6,2,0,4,0,3] [] [] t9434 = true := by
  dsimp only [t9434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23973_ok,t23974_ok,t23975_ok,t23976_ok,t23977_ok]
  decide +kernel
def t9433 : CertTree := (.branch false t23968 [(1,t23969),(4,t23970),(6,t23971),(8,t23972)])
theorem t9433_ok : checkTreeNode 11 72 7 [1,0,6,5,0,2,0,4,0,3] [] [] t9433 = true := by
  dsimp only [t9433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23968_ok,t23969_ok,t23970_ok,t23971_ok,t23972_ok]
  decide +kernel
def t9432 : CertTree := (.advance 0 2 t23967)
theorem t9432_ok : checkTreeNode 11 72 7 [1,6,0,5,0,2,0,4,0,3] [] [] t9432 = true := by
  dsimp only [t9432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23967_ok]
  decide +kernel
def t9431 : CertTree := (.dual 50 [(2,p 0x1529282a51cc4472906962882),(4,p 0x1529282a41cc3c62905922082),(1,p 0x2a525034629048a1082)] [])
theorem t9431_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,4,0,3] [6] [] t9431 = true := by
  decide +kernel
def t9430 : CertTree := (.branch false t23962 [(1,t23963),(3,t23964),(4,t23965),(6,t23966)])
theorem t9430_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,4,6,3] [] [] t9430 = true := by
  dsimp only [t9430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23962_ok,t23963_ok,t23964_ok,t23965_ok,t23966_ok]
  decide +kernel
def t9429 : CertTree := (.branch false t23957 [(1,t23958),(3,t23959),(4,t23960),(8,t23961)])
theorem t9429_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,6,4,0,3] [] [] t9429 = true := by
  dsimp only [t9429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23957_ok,t23958_ok,t23959_ok,t23960_ok,t23961_ok]
  decide +kernel
def t9428 : CertTree := (.branch false t23952 [(1,t23953),(3,t23954),(6,t23955),(8,t23956)])
theorem t9428_ok : checkTreeNode 11 72 7 [1,0,5,0,6,2,0,4,0,3] [] [] t9428 = true := by
  dsimp only [t9428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23952_ok,t23953_ok,t23954_ok,t23955_ok,t23956_ok]
  decide +kernel
def t9427 : CertTree := (.branch false t23947 [(1,t23948),(4,t23949),(6,t23950),(8,t23951)])
theorem t9427_ok : checkTreeNode 11 72 7 [1,0,5,6,0,2,0,4,0,3] [] [] t9427 = true := by
  dsimp only [t9427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23947_ok,t23948_ok,t23949_ok,t23950_ok,t23951_ok]
  decide +kernel
def t9426 : CertTree := (.advance 0 2 t23946)
theorem t9426_ok : checkTreeNode 11 72 7 [1,6,5,0,0,2,0,4,0,3] [] [] t9426 = true := by
  dsimp only [t9426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23946_ok]
  decide +kernel
def t9425 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t9425_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,4,0,3] [6] [] t9425 = true := by
  decide +kernel
def t9424 : CertTree := (.branch false t23940 [(2,t23941),(3,t23942),(4,t23943),(6,t23944),(8,t23945)])
theorem t9424_ok : checkTreeNode 11 72 7 [1,5,0,0,0,2,0,4,0,3] [] [] t9424 = true := by
  dsimp only [t9424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23940_ok,t23941_ok,t23942_ok,t23943_ok,t23944_ok,t23945_ok]
  decide +kernel
def t9417 : CertTree := (.branch false t23899 [(1,t23900),(2,t23901),(4,t23902),(6,t23903)])
theorem t9417_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,6,5,3] [] [] t9417 = true := by
  dsimp only [t9417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23899_ok,t23900_ok,t23901_ok,t23902_ok,t23903_ok]
  decide +kernel
def t9416 : CertTree := (.conflictDup 5 7 8 10)
theorem t9416_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,6,0,5,3] [] [] t9416 = true := by
  decide +kernel
def t9415 : CertTree := (.conflictDup 4 6 8 10)
theorem t9415_ok : checkTreeNode 11 72 7 [1,0,0,4,6,2,0,0,5,3] [] [] t9415 = true := by
  decide +kernel
def t9414 : CertTree := (.branch false t23894 [(1,t23895),(4,t23896),(6,t23897),(7,t23898)])
theorem t9414_ok : checkTreeNode 11 72 7 [1,0,6,4,0,2,0,0,5,3] [] [] t9414 = true := by
  dsimp only [t9414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23894_ok,t23895_ok,t23896_ok,t23897_ok,t23898_ok]
  decide +kernel
def t9413 : CertTree := (.advance 0 2 t23893)
theorem t9413_ok : checkTreeNode 11 72 7 [1,6,0,4,0,2,0,0,5,3] [] [] t9413 = true := by
  dsimp only [t9413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23893_ok]
  decide +kernel
def t9412 : CertTree := (.dual 20 [(2,p 0xaaa49cc3c72906922082),(1,p 0xa9e39cc34629048e1882),(2,p 0xa1082)] [])
theorem t9412_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,0,5,3] [6] [] t9412 = true := by
  decide +kernel
def t2888 : CertTree := (.branch false t9431 [(1,t9432),(2,t9433),(4,t9434),(6,t9435),(8,t9436)])
theorem t2888_ok : checkTreeNode 11 72 6 [1,0,0,5,0,2,0,4,0,3] [] [] t2888 = true := by
  dsimp only [t2888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9431_ok,t9432_ok,t9433_ok,t9434_ok,t9435_ok,t9436_ok]
  decide +kernel
def t2887 : CertTree := (.branch false t9425 [(1,t9426),(3,t9427),(4,t9428),(6,t9429),(8,t9430)])
theorem t2887_ok : checkTreeNode 11 72 6 [1,0,5,0,0,2,0,4,0,3] [] [] t2887 = true := by
  dsimp only [t2887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9425_ok,t9426_ok,t9427_ok,t9428_ok,t9429_ok,t9430_ok]
  decide +kernel
def t2886 : CertTree := (.advance 0 2 t9424)
theorem t2886_ok : checkTreeNode 11 72 6 [1,5,0,0,0,2,0,4,0,3] [] [] t2886 = true := by
  dsimp only [t2886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9424_ok]
  decide +kernel
def t2885 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e6962882),(2,p 0x2a525054839879a5922082),(2,p 0x2a52503c739869638e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t2885_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,4,0,3] [5] [] t2885 = true := by
  decide +kernel
def t2870 : CertTree := (.branch false t9412 [(1,t9413),(2,t9414),(4,t9415),(6,t9416),(7,t9417)])
theorem t2870_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,0,0,5,3] [] [] t2870 = true := by
  dsimp only [t2870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9412_ok,t9413_ok,t9414_ok,t9415_ok,t9416_ok,t9417_ok]
  decide +kernel
end Pure11L72
