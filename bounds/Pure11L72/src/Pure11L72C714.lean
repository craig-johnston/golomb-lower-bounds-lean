import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228945 : CertTree := (.conflictDup 0 4 6 10)
theorem t228945_ok : checkTreeNode 11 72 17 [1,7,16,4,6,9,11,12,2,3] [13] [] t228945 = true := by
  decide +kernel
def t228944 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228944_ok : checkTreeNode 11 72 17 [1,7,0,4,6,9,11,12,2,3] [16,13] [] t228944 = true := by
  decide +kernel
def t228943 : CertTree := (.conflictDup 0 4 6 10)
theorem t228943_ok : checkTreeNode 11 72 17 [1,16,6,4,8,7,13,9,2,3] [] [] t228943 = true := by
  decide +kernel
def t228942 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t228942_ok : checkTreeNode 11 72 17 [1,0,6,4,8,7,13,9,2,3] [16] [] t228942 = true := by
  decide +kernel
def t226662 : CertTree := (.branch false t228944 [(2,t228945)])
theorem t226662_ok : checkTreeNode 11 72 16 [1,7,0,4,6,9,11,12,2,3] [13] [] t226662 = true := by
  dsimp only [t226662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228944_ok,t228945_ok]
  decide +kernel
def t226661 : CertTree := (.branch false t228942 [(1,t228943)])
theorem t226661_ok : checkTreeNode 11 72 16 [1,0,6,4,8,7,13,9,2,3] [] [] t226661 = true := by
  dsimp only [t226661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228942_ok,t228943_ok]
  decide +kernel
def t226660 : CertTree := (.conflictDup 5 7 7 10)
theorem t226660_ok : checkTreeNode 11 72 16 [1,7,6,4,12,11,9,15,2,3] [] [] t226660 = true := by
  decide +kernel
def t226659 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t226659_ok : checkTreeNode 11 72 16 [1,7,6,4,12,11,9,0,2,3] [15] [] t226659 = true := by
  decide +kernel
def t222222 : CertTree := (.conflictDup 4 6 6 9)
theorem t222222_ok : checkTreeNode 11 72 15 [1,8,0,4,6,14,7,11,2,3] [12] [] t222222 = true := by
  decide +kernel
def t222221 : CertTree := (.conflictDup 0 3 6 10)
theorem t222221_ok : checkTreeNode 11 72 15 [1,8,14,4,6,0,7,11,2,3] [12] [] t222221 = true := by
  decide +kernel
def t222220 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t222220_ok : checkTreeNode 11 72 15 [1,8,0,4,6,0,7,11,2,3] [14,12] [] t222220 = true := by
  decide +kernel
def t222219 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t222219_ok : checkTreeNode 11 72 15 [1,8,0,4,6,7,11,14,2,3] [12] [] t222219 = true := by
  decide +kernel
def t222218 : CertTree := (.conflictDup 2 4 5 7)
theorem t222218_ok : checkTreeNode 11 72 15 [1,8,14,4,6,7,11,0,2,3] [12] [] t222218 = true := by
  decide +kernel
def t222217 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222217_ok : checkTreeNode 11 72 15 [1,8,0,4,6,7,11,0,2,3] [14,12] [] t222217 = true := by
  decide +kernel
def t222216 : CertTree := (.conflictDup 2 4 7 10)
theorem t222216_ok : checkTreeNode 11 72 15 [1,7,14,4,6,11,9,13,2,3] [12] [] t222216 = true := by
  decide +kernel
def t222215 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222215_ok : checkTreeNode 11 72 15 [1,7,0,4,6,11,9,13,2,3] [14,12] [] t222215 = true := by
  decide +kernel
def t222214 : CertTree := (.conflictDup 1 4 6 9)
theorem t222214_ok : checkTreeNode 11 72 15 [1,7,14,4,6,9,12,11,2,3] [] [] t222214 = true := by
  decide +kernel
def t222213 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222213_ok : checkTreeNode 11 72 15 [1,7,0,4,6,9,12,11,2,3] [14] [] t222213 = true := by
  decide +kernel
def t222212 : CertTree := (.advance 4 6 t226662)
theorem t222212_ok : checkTreeNode 11 72 15 [1,7,0,4,6,9,11,12,2,3] [13] [] t222212 = true := by
  dsimp only [t222212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226662_ok]
  decide +kernel
def t222211 : CertTree := (.conflictDup 2 5 7 10)
theorem t222211_ok : checkTreeNode 11 72 15 [1,7,9,4,6,12,11,14,2,3] [] [] t222211 = true := by
  decide +kernel
def t222210 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222210_ok : checkTreeNode 11 72 15 [1,7,9,4,6,12,11,0,2,3] [14] [] t222210 = true := by
  decide +kernel
def t222209 : CertTree := (.conflictDup 2 5 7 10)
theorem t222209_ok : checkTreeNode 11 72 15 [1,11,6,4,9,7,8,14,2,3] [] [] t222209 = true := by
  decide +kernel
def t222208 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222208_ok : checkTreeNode 11 72 15 [1,11,6,4,9,7,8,0,2,3] [14] [] t222208 = true := by
  decide +kernel
def t222207 : CertTree := (.advance 4 6 t226661)
theorem t222207_ok : checkTreeNode 11 72 15 [1,0,6,4,8,7,13,9,2,3] [] [] t222207 = true := by
  dsimp only [t222207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226661_ok]
  decide +kernel
def t222206 : CertTree := (.branch false t226659 [(7,t226660)])
theorem t222206_ok : checkTreeNode 11 72 15 [1,7,6,4,12,11,9,0,2,3] [] [] t222206 = true := by
  dsimp only [t222206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226659_ok,t226660_ok]
  decide +kernel
def t211880 : CertTree := (.conflictDup 2 5 5 7)
theorem t211880_ok : checkTreeNode 11 72 14 [1,0,11,4,6,8,13,7,2,3] [] [] t211880 = true := by
  decide +kernel
def t211879 : CertTree := (.conflictDup 0 2 4 6)
theorem t211879_ok : checkTreeNode 11 72 14 [1,13,11,4,6,8,0,7,2,3] [] [] t211879 = true := by
  decide +kernel
def t211878 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211878_ok : checkTreeNode 11 72 14 [1,0,11,4,6,8,0,7,2,3] [13] [] t211878 = true := by
  decide +kernel
def t211877 : CertTree := (.branch false t222220 [(2,t222221),(5,t222222)])
theorem t211877_ok : checkTreeNode 11 72 14 [1,8,0,4,6,0,7,11,2,3] [12] [] t211877 = true := by
  dsimp only [t211877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222220_ok,t222221_ok,t222222_ok]
  decide +kernel
def t211876 : CertTree := (.conflictDup 5 7 7 10)
theorem t211876_ok : checkTreeNode 11 72 14 [1,8,0,4,6,11,7,13,2,3] [12] [] t211876 = true := by
  decide +kernel
def t211875 : CertTree := (.conflictDup 2 4 4 6)
theorem t211875_ok : checkTreeNode 11 72 14 [1,8,13,4,6,11,7,0,2,3] [12] [] t211875 = true := by
  decide +kernel
def t211874 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211874_ok : checkTreeNode 11 72 14 [1,8,0,4,6,11,7,0,2,3] [13,12] [] t211874 = true := by
  decide +kernel
def t211873 : CertTree := (.conflictDup 4 6 6 8)
theorem t211873_ok : checkTreeNode 11 72 14 [1,8,0,4,6,13,7,12,2,3] [11] [] t211873 = true := by
  decide +kernel
def t211872 : CertTree := (.conflictDup 2 4 7 10)
theorem t211872_ok : checkTreeNode 11 72 14 [1,8,13,4,6,0,7,12,2,3] [11] [] t211872 = true := by
  decide +kernel
def t211871 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t211871_ok : checkTreeNode 11 72 14 [1,8,0,4,6,0,7,12,2,3] [13,11] [] t211871 = true := by
  decide +kernel
def t211870 : CertTree := (.conflictDup 4 6 7 10)
theorem t211870_ok : checkTreeNode 11 72 14 [1,8,0,4,6,12,7,13,2,3] [11] [] t211870 = true := by
  decide +kernel
def t211869 : CertTree := (.conflictDup 1 4 4 7)
theorem t211869_ok : checkTreeNode 11 72 14 [1,8,13,4,6,12,7,0,2,3] [11] [] t211869 = true := by
  decide +kernel
def t211868 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211868_ok : checkTreeNode 11 72 14 [1,8,0,4,6,12,7,0,2,3] [13,11] [] t211868 = true := by
  decide +kernel
def t211867 : CertTree := (.branch false t222217 [(2,t222218),(7,t222219)])
theorem t211867_ok : checkTreeNode 11 72 14 [1,8,0,4,6,7,11,0,2,3] [12] [] t211867 = true := by
  dsimp only [t211867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222217_ok,t222218_ok,t222219_ok]
  decide +kernel
def t211866 : CertTree := (.branch false t222215 [(2,t222216)])
theorem t211866_ok : checkTreeNode 11 72 14 [1,7,0,4,6,11,9,13,2,3] [12] [] t211866 = true := by
  dsimp only [t211866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222215_ok,t222216_ok]
  decide +kernel
def t211865 : CertTree := (.conflictDup 1 3 5 7)
theorem t211865_ok : checkTreeNode 11 72 14 [1,7,13,4,6,11,9,0,2,3] [12] [] t211865 = true := by
  decide +kernel
def t211864 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211864_ok : checkTreeNode 11 72 14 [1,7,0,4,6,11,9,0,2,3] [13,12] [] t211864 = true := by
  decide +kernel
def t211863 : CertTree := (.conflictDup 4 6 7 10)
theorem t211863_ok : checkTreeNode 11 72 14 [1,7,0,4,6,12,9,13,2,3] [11] [] t211863 = true := by
  decide +kernel
def t211862 : CertTree := (.conflictDup 0 3 5 7)
theorem t211862_ok : checkTreeNode 11 72 14 [1,7,13,4,6,12,9,0,2,3] [11] [] t211862 = true := by
  decide +kernel
def t211861 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211861_ok : checkTreeNode 11 72 14 [1,7,0,4,6,12,9,0,2,3] [13,11] [] t211861 = true := by
  decide +kernel
def t211860 : CertTree := (.branch false t222213 [(2,t222214)])
theorem t211860_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,12,11,2,3] [] [] t211860 = true := by
  dsimp only [t211860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222213_ok,t222214_ok]
  decide +kernel
def t211859 : CertTree := (.conflictDup 2 4 7 10)
theorem t211859_ok : checkTreeNode 11 72 14 [1,7,13,4,6,9,11,12,2,3] [] [] t211859 = true := by
  decide +kernel
def t211858 : CertTree := (.advance 7 9 t222212)
theorem t211858_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,11,12,2,3] [13] [] t211858 = true := by
  dsimp only [t211858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222212_ok]
  decide +kernel
def t211857 : CertTree := (.conflictDup 4 6 7 9)
theorem t211857_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,11,13,2,3] [12] [] t211857 = true := by
  decide +kernel
def t211856 : CertTree := (.conflictDup 1 3 5 7)
theorem t211856_ok : checkTreeNode 11 72 14 [1,7,13,4,6,9,11,0,2,3] [12] [] t211856 = true := by
  decide +kernel
def t211855 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211855_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,11,0,2,3] [13,12] [] t211855 = true := by
  decide +kernel
def t211854 : CertTree := (.conflictDup 4 6 7 9)
theorem t211854_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,12,13,2,3] [11] [] t211854 = true := by
  decide +kernel
def t211853 : CertTree := (.conflictDup 0 3 5 7)
theorem t211853_ok : checkTreeNode 11 72 14 [1,7,13,4,6,9,12,0,2,3] [11] [] t211853 = true := by
  decide +kernel
def t211852 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211852_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,12,0,2,3] [13,11] [] t211852 = true := by
  decide +kernel
def t211851 : CertTree := (.branch false t222210 [(7,t222211)])
theorem t211851_ok : checkTreeNode 11 72 14 [1,7,9,4,6,12,11,0,2,3] [] [] t211851 = true := by
  dsimp only [t211851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222210_ok,t222211_ok]
  decide +kernel
def t211850 : CertTree := (.conflictDup 3 5 6 9)
theorem t211850_ok : checkTreeNode 11 72 14 [1,0,6,4,13,11,8,7,2,3] [] [] t211850 = true := by
  decide +kernel
def t211849 : CertTree := (.conflictDup 0 3 6 10)
theorem t211849_ok : checkTreeNode 11 72 14 [1,13,6,4,0,11,8,7,2,3] [] [] t211849 = true := by
  decide +kernel
def t211848 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t211848_ok : checkTreeNode 11 72 14 [1,0,6,4,0,11,8,7,2,3] [13] [] t211848 = true := by
  decide +kernel
def t211847 : CertTree := (.conflictDup 2 5 6 10)
theorem t211847_ok : checkTreeNode 11 72 14 [1,0,6,4,13,8,11,7,2,3] [] [] t211847 = true := by
  decide +kernel
def t211846 : CertTree := (.conflictDup 1 4 6 10)
theorem t211846_ok : checkTreeNode 11 72 14 [1,13,6,4,0,8,11,7,2,3] [] [] t211846 = true := by
  decide +kernel
def t211845 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t211845_ok : checkTreeNode 11 72 14 [1,0,6,4,0,8,11,7,2,3] [13] [] t211845 = true := by
  decide +kernel
def t211844 : CertTree := (.conflictDup 2 5 5 7)
theorem t211844_ok : checkTreeNode 11 72 14 [1,0,6,4,11,8,13,7,2,3] [] [] t211844 = true := by
  decide +kernel
def t211843 : CertTree := (.conflictDup 1 3 4 6)
theorem t211843_ok : checkTreeNode 11 72 14 [1,13,6,4,11,8,0,7,2,3] [] [] t211843 = true := by
  decide +kernel
def t211842 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211842_ok : checkTreeNode 11 72 14 [1,0,6,4,11,8,0,7,2,3] [13] [] t211842 = true := by
  decide +kernel
def t211841 : CertTree := (.branch false t222208 [(7,t222209)])
theorem t211841_ok : checkTreeNode 11 72 14 [1,11,6,4,9,7,8,0,2,3] [] [] t211841 = true := by
  dsimp only [t211841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222208_ok,t222209_ok]
  decide +kernel
def t211840 : CertTree := (.advance 7 10 t222207)
theorem t211840_ok : checkTreeNode 11 72 14 [1,0,6,4,8,7,13,9,2,3] [] [] t211840 = true := by
  dsimp only [t211840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222207_ok]
  decide +kernel
def t211839 : CertTree := (.conflictDup 0 2 7 10)
theorem t211839_ok : checkTreeNode 11 72 14 [1,13,6,4,8,7,0,9,2,3] [] [] t211839 = true := by
  decide +kernel
def t211838 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211838_ok : checkTreeNode 11 72 14 [1,0,6,4,8,7,0,9,2,3] [13] [] t211838 = true := by
  decide +kernel
def t211837 : CertTree := (.advance 0 3 t222206)
theorem t211837_ok : checkTreeNode 11 72 14 [1,7,6,4,12,11,9,0,2,3] [] [] t211837 = true := by
  dsimp only [t211837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222206_ok]
  decide +kernel
def t191399 : CertTree := (.branch false t211878 [(1,t211879),(6,t211880)])
theorem t191399_ok : checkTreeNode 11 72 13 [1,0,11,4,6,8,0,7,2,3] [] [] t191399 = true := by
  dsimp only [t191399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211878_ok,t211879_ok,t211880_ok]
  decide +kernel
def t191398 : CertTree := (.conflictDup 4 6 6 8)
theorem t191398_ok : checkTreeNode 11 72 13 [1,8,0,4,6,12,7,11,2,3] [] [] t191398 = true := by
  decide +kernel
def t191397 : CertTree := (.conflictDup 2 4 7 10)
theorem t191397_ok : checkTreeNode 11 72 13 [1,8,12,4,6,0,7,11,2,3] [] [] t191397 = true := by
  decide +kernel
def t191396 : CertTree := (.advance 7 9 t211877)
theorem t191396_ok : checkTreeNode 11 72 13 [1,8,0,4,6,0,7,11,2,3] [12] [] t191396 = true := by
  dsimp only [t191396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211877_ok]
  decide +kernel
def t191395 : CertTree := (.conflictDup 4 6 7 10)
theorem t191395_ok : checkTreeNode 11 72 13 [1,8,0,4,6,11,7,12,2,3] [] [] t191395 = true := by
  decide +kernel
def t191394 : CertTree := (.conflictDup 1 4 4 7)
theorem t191394_ok : checkTreeNode 11 72 13 [1,8,12,4,6,11,7,0,2,3] [] [] t191394 = true := by
  decide +kernel
def t191393 : CertTree := (.branch false t211874 [(2,t211875),(7,t211876)])
theorem t191393_ok : checkTreeNode 11 72 13 [1,8,0,4,6,11,7,0,2,3] [12] [] t191393 = true := by
  dsimp only [t191393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211874_ok,t211875_ok,t211876_ok]
  decide +kernel
def t191392 : CertTree := (.conflictDup 0 4 6 10)
theorem t191392_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,7,12,2,3] [] [] t191392 = true := by
  decide +kernel
def t191391 : CertTree := (.conflictDup 1 3 5 7)
theorem t191391_ok : checkTreeNode 11 72 13 [1,8,11,4,6,12,7,0,2,3] [] [] t191391 = true := by
  decide +kernel
def t191390 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t191390_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,7,0,2,3] [12] [] t191390 = true := by
  decide +kernel
def t191389 : CertTree := (.branch false t211871 [(2,t211872),(5,t211873)])
theorem t191389_ok : checkTreeNode 11 72 13 [1,8,0,4,6,0,7,12,2,3] [11] [] t191389 = true := by
  dsimp only [t191389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211871_ok,t211872_ok,t211873_ok]
  decide +kernel
def t191388 : CertTree := (.branch false t211868 [(2,t211869),(7,t211870)])
theorem t191388_ok : checkTreeNode 11 72 13 [1,8,0,4,6,12,7,0,2,3] [11] [] t191388 = true := by
  dsimp only [t191388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211868_ok,t211869_ok,t211870_ok]
  decide +kernel
def t191387 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t191387_ok : checkTreeNode 11 72 13 [1,8,12,4,6,0,7,0,2,3] [11] [] t191387 = true := by
  decide +kernel
def t191386 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t191386_ok : checkTreeNode 11 72 13 [1,8,0,4,6,0,7,0,2,3] [12,11] [] t191386 = true := by
  decide +kernel
def t191385 : CertTree := (.conflictDup 3 6 7 10)
theorem t191385_ok : checkTreeNode 11 72 13 [1,8,0,4,6,7,11,12,2,3] [] [] t191385 = true := by
  decide +kernel
def t191384 : CertTree := (.conflictDup 1 4 4 7)
theorem t191384_ok : checkTreeNode 11 72 13 [1,8,12,4,6,7,11,0,2,3] [] [] t191384 = true := by
  decide +kernel
def t191383 : CertTree := (.advance 4 6 t211867)
theorem t191383_ok : checkTreeNode 11 72 13 [1,8,0,4,6,7,11,0,2,3] [12] [] t191383 = true := by
  dsimp only [t191383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211867_ok]
  decide +kernel
def t191382 : CertTree := (.conflictDup 3 6 7 10)
theorem t191382_ok : checkTreeNode 11 72 13 [1,8,11,4,6,7,0,12,2,3] [] [] t191382 = true := by
  decide +kernel
def t191381 : CertTree := (.conflictDup 1 3 5 7)
theorem t191381_ok : checkTreeNode 11 72 13 [1,8,11,4,6,7,12,0,2,3] [] [] t191381 = true := by
  decide +kernel
def t191380 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t191380_ok : checkTreeNode 11 72 13 [1,8,11,4,6,7,0,0,2,3] [12] [] t191380 = true := by
  decide +kernel
def t191379 : CertTree := (.conflictDup 3 6 6 9)
theorem t191379_ok : checkTreeNode 11 72 13 [1,7,0,4,6,12,9,11,2,3] [] [] t191379 = true := by
  decide +kernel
def t191378 : CertTree := (.conflictDup 2 4 7 10)
theorem t191378_ok : checkTreeNode 11 72 13 [1,7,12,4,6,0,9,11,2,3] [] [] t191378 = true := by
  decide +kernel
def t191377 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t191377_ok : checkTreeNode 11 72 13 [1,7,0,4,6,0,9,11,2,3] [12] [] t191377 = true := by
  decide +kernel
def t191376 : CertTree := (.conflictDup 4 6 7 10)
theorem t191376_ok : checkTreeNode 11 72 13 [1,7,0,4,6,11,9,12,2,3] [] [] t191376 = true := by
  decide +kernel
def t191375 : CertTree := (.conflictDup 0 3 5 7)
theorem t191375_ok : checkTreeNode 11 72 13 [1,7,12,4,6,11,9,0,2,3] [] [] t191375 = true := by
  decide +kernel
def t191374 : CertTree := (.branch false t211864 [(2,t211865),(7,t211866)])
theorem t191374_ok : checkTreeNode 11 72 13 [1,7,0,4,6,11,9,0,2,3] [12] [] t191374 = true := by
  dsimp only [t191374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211864_ok,t211865_ok,t211866_ok]
  decide +kernel
def t191373 : CertTree := (.conflictDup 0 4 6 9)
theorem t191373_ok : checkTreeNode 11 72 13 [1,7,11,4,6,0,9,12,2,3] [] [] t191373 = true := by
  decide +kernel
def t191372 : CertTree := (.conflictDup 2 5 5 7)
theorem t191372_ok : checkTreeNode 11 72 13 [1,7,11,4,6,12,9,0,2,3] [] [] t191372 = true := by
  decide +kernel
def t191371 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t191371_ok : checkTreeNode 11 72 13 [1,7,11,4,6,0,9,0,2,3] [12] [] t191371 = true := by
  decide +kernel
def t191370 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t191370_ok : checkTreeNode 11 72 13 [1,7,0,4,6,0,9,12,2,3] [11] [] t191370 = true := by
  decide +kernel
def t191369 : CertTree := (.branch false t211861 [(2,t211862),(7,t211863)])
theorem t191369_ok : checkTreeNode 11 72 13 [1,7,0,4,6,12,9,0,2,3] [11] [] t191369 = true := by
  dsimp only [t191369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211861_ok,t211862_ok,t211863_ok]
  decide +kernel
def t191368 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c63143188),(3333,p 0x318c)] [])
theorem t191368_ok : checkTreeNode 11 72 13 [1,7,12,4,6,0,9,0,2,3] [11] [] t191368 = true := by
  decide +kernel
def t191367 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t191367_ok : checkTreeNode 11 72 13 [1,7,0,4,6,0,9,0,2,3] [12,11] [] t191367 = true := by
  decide +kernel
def t191366 : CertTree := (.advance 7 9 t211860)
theorem t191366_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,12,11,2,3] [] [] t191366 = true := by
  dsimp only [t191366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211860_ok]
  decide +kernel
def t191365 : CertTree := (.conflictDup 2 4 7 10)
theorem t191365_ok : checkTreeNode 11 72 13 [1,7,12,4,6,9,0,11,2,3] [] [] t191365 = true := by
  decide +kernel
def t191364 : CertTree := (.dual 2 [(1,p 0x739c20c6)] [])
theorem t191364_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,0,11,2,3] [12] [] t191364 = true := by
  decide +kernel
def t191363 : CertTree := (.branch false t211858 [(2,t211859)])
theorem t191363_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,11,12,2,3] [] [] t191363 = true := by
  dsimp only [t191363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211858_ok,t211859_ok]
  decide +kernel
def t191362 : CertTree := (.conflictDup 0 3 5 7)
theorem t191362_ok : checkTreeNode 11 72 13 [1,7,12,4,6,9,11,0,2,3] [] [] t191362 = true := by
  decide +kernel
def t191361 : CertTree := (.branch false t211855 [(2,t211856),(7,t211857)])
theorem t191361_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,11,0,2,3] [12] [] t191361 = true := by
  dsimp only [t191361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211855_ok,t211856_ok,t211857_ok]
  decide +kernel
def t191360 : CertTree := (.dual 2 [(1,p 0x739c20c6)] [])
theorem t191360_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,0,12,2,3] [11] [] t191360 = true := by
  decide +kernel
def t191359 : CertTree := (.branch false t211852 [(2,t211853),(7,t211854)])
theorem t191359_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,12,0,2,3] [11] [] t191359 = true := by
  dsimp only [t191359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211852_ok,t211853_ok,t211854_ok]
  decide +kernel
def t191358 : CertTree := (.conflictDup 1 3 3 6)
theorem t191358_ok : checkTreeNode 11 72 13 [1,7,12,4,6,9,0,0,2,3] [11] [] t191358 = true := by
  decide +kernel
def t191357 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t191357_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,0,0,2,3] [12,11] [] t191357 = true := by
  decide +kernel
def t191356 : CertTree := (.conflictDup 0 3 7 10)
theorem t191356_ok : checkTreeNode 11 72 13 [1,7,9,4,6,0,11,12,2,3] [] [] t191356 = true := by
  decide +kernel
def t191355 : CertTree := (.advance 2 4 t211851)
theorem t191355_ok : checkTreeNode 11 72 13 [1,7,9,4,6,12,11,0,2,3] [] [] t191355 = true := by
  dsimp only [t191355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211851_ok]
  decide +kernel
def t191354 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191354_ok : checkTreeNode 11 72 13 [1,7,9,4,6,0,11,0,2,3] [12] [] t191354 = true := by
  decide +kernel
def t191353 : CertTree := (.branch false t211848 [(1,t211849),(4,t211850)])
theorem t191353_ok : checkTreeNode 11 72 13 [1,0,6,4,0,11,8,7,2,3] [] [] t191353 = true := by
  dsimp only [t191353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211848_ok,t211849_ok,t211850_ok]
  decide +kernel
def t191352 : CertTree := (.branch false t211845 [(1,t211846),(4,t211847)])
theorem t191352_ok : checkTreeNode 11 72 13 [1,0,6,4,0,8,11,7,2,3] [] [] t191352 = true := by
  dsimp only [t191352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211845_ok,t211846_ok,t211847_ok]
  decide +kernel
def t191351 : CertTree := (.branch false t211842 [(1,t211843),(6,t211844)])
theorem t191351_ok : checkTreeNode 11 72 13 [1,0,6,4,11,8,0,7,2,3] [] [] t191351 = true := by
  dsimp only [t191351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211842_ok,t211843_ok,t211844_ok]
  decide +kernel
def t191350 : CertTree := (.conflictDup 3 5 6 8)
theorem t191350_ok : checkTreeNode 11 72 13 [1,0,6,4,12,8,7,9,2,3] [] [] t191350 = true := by
  decide +kernel
def t191349 : CertTree := (.conflictDup 1 3 6 9)
theorem t191349_ok : checkTreeNode 11 72 13 [1,12,6,4,0,8,7,9,2,3] [] [] t191349 = true := by
  decide +kernel
def t191348 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191348_ok : checkTreeNode 11 72 13 [1,0,6,4,0,8,7,9,2,3] [12] [] t191348 = true := by
  decide +kernel
def t191347 : CertTree := (.conflictDup 2 5 6 10)
theorem t191347_ok : checkTreeNode 11 72 13 [1,0,6,4,12,7,8,9,2,3] [] [] t191347 = true := by
  decide +kernel
def t191346 : CertTree := (.conflictDup 1 4 6 10)
theorem t191346_ok : checkTreeNode 11 72 13 [1,12,6,4,0,7,8,9,2,3] [] [] t191346 = true := by
  decide +kernel
def t191345 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191345_ok : checkTreeNode 11 72 13 [1,0,6,4,0,7,8,9,2,3] [12] [] t191345 = true := by
  decide +kernel
def t191344 : CertTree := (.advance 3 5 t211841)
theorem t191344_ok : checkTreeNode 11 72 13 [1,11,6,4,9,7,8,0,2,3] [] [] t191344 = true := by
  dsimp only [t191344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211841_ok]
  decide +kernel
def t191343 : CertTree := (.branch false t211838 [(1,t211839),(6,t211840)])
theorem t191343_ok : checkTreeNode 11 72 13 [1,0,6,4,8,7,0,9,2,3] [] [] t191343 = true := by
  dsimp only [t191343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211838_ok,t211839_ok,t211840_ok]
  decide +kernel
def t191342 : CertTree := (.conflictDup 1 4 7 10)
theorem t191342_ok : checkTreeNode 11 72 13 [1,7,6,4,0,11,9,12,2,3] [] [] t191342 = true := by
  decide +kernel
def t191341 : CertTree := (.advance 1 3 t211837)
theorem t191341_ok : checkTreeNode 11 72 13 [1,7,6,4,12,11,9,0,2,3] [] [] t191341 = true := by
  dsimp only [t191341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211837_ok]
  decide +kernel
def t191340 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191340_ok : checkTreeNode 11 72 13 [1,7,6,4,0,11,9,0,2,3] [12] [] t191340 = true := by
  decide +kernel
def t161928 : CertTree := (.conflictDup 4 6 6 9)
theorem t161928_ok : checkTreeNode 11 72 12 [1,0,0,4,6,11,8,7,2,3] [] [] t161928 = true := by
  decide +kernel
def t161927 : CertTree := (.conflictDup 2 4 6 8)
theorem t161927_ok : checkTreeNode 11 72 12 [1,0,11,4,6,0,8,7,2,3] [] [] t161927 = true := by
  decide +kernel
def t161926 : CertTree := (.conflictDup 0 2 7 10)
theorem t161926_ok : checkTreeNode 11 72 12 [1,11,0,4,6,0,8,7,2,3] [] [] t161926 = true := by
  decide +kernel
def t161925 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t161925_ok : checkTreeNode 11 72 12 [1,0,0,4,6,0,8,7,2,3] [11] [] t161925 = true := by
  decide +kernel
def t161924 : CertTree := (.conflictDup 3 6 6 8)
theorem t161924_ok : checkTreeNode 11 72 12 [1,0,0,4,6,8,11,7,2,3] [] [] t161924 = true := by
  decide +kernel
def t161923 : CertTree := (.advance 7 10 t191399)
theorem t161923_ok : checkTreeNode 11 72 12 [1,0,11,4,6,8,0,7,2,3] [] [] t161923 = true := by
  dsimp only [t161923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191399_ok]
  decide +kernel
def t161922 : CertTree := (.conflictDup 0 2 7 10)
theorem t161922_ok : checkTreeNode 11 72 12 [1,11,0,4,6,8,0,7,2,3] [] [] t161922 = true := by
  decide +kernel
def t161921 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t161921_ok : checkTreeNode 11 72 12 [1,0,0,4,6,8,0,7,2,3] [11] [] t161921 = true := by
  decide +kernel
def t161920 : CertTree := (.conflictDup 2 4 7 9)
theorem t161920_ok : checkTreeNode 11 72 12 [1,0,9,4,6,8,7,11,2,3] [] [] t161920 = true := by
  decide +kernel
def t161919 : CertTree := (.conflictDup 0 3 4 7)
theorem t161919_ok : checkTreeNode 11 72 12 [1,11,9,4,6,8,7,0,2,3] [] [] t161919 = true := by
  decide +kernel
def t161918 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161918_ok : checkTreeNode 11 72 12 [1,0,9,4,6,8,7,0,2,3] [11] [] t161918 = true := by
  decide +kernel
def t161917 : CertTree := (.conflictDup 5 7 7 10)
theorem t161917_ok : checkTreeNode 11 72 12 [1,0,8,4,6,9,7,11,2,3] [] [] t161917 = true := by
  decide +kernel
def t161916 : CertTree := (.conflictDup 1 3 3 6)
theorem t161916_ok : checkTreeNode 11 72 12 [1,11,8,4,6,9,7,0,2,3] [] [] t161916 = true := by
  decide +kernel
def t161915 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161915_ok : checkTreeNode 11 72 12 [1,0,8,4,6,9,7,0,2,3] [11] [] t161915 = true := by
  decide +kernel
def t161914 : CertTree := (.branch false t191396 [(2,t191397),(5,t191398)])
theorem t161914_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,7,11,2,3] [] [] t161914 = true := by
  dsimp only [t161914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191396_ok,t191397_ok,t191398_ok]
  decide +kernel
def t161913 : CertTree := (.branch false t191393 [(2,t191394),(7,t191395)])
theorem t161913_ok : checkTreeNode 11 72 12 [1,8,0,4,6,11,7,0,2,3] [] [] t161913 = true := by
  dsimp only [t161913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191393_ok,t191394_ok,t191395_ok]
  decide +kernel
def t161912 : CertTree := (.branch false t191390 [(5,t191391),(7,t191392)])
theorem t161912_ok : checkTreeNode 11 72 12 [1,8,11,4,6,0,7,0,2,3] [] [] t161912 = true := by
  dsimp only [t161912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191390_ok,t191391_ok,t191392_ok]
  decide +kernel
def t161911 : CertTree := (.branch false t191386 [(2,t191387),(5,t191388),(7,t191389)])
theorem t161911_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,7,0,2,3] [11] [] t161911 = true := by
  dsimp only [t161911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191386_ok,t191387_ok,t191388_ok,t191389_ok]
  decide +kernel
def t161910 : CertTree := (.conflictDup 5 7 7 10)
theorem t161910_ok : checkTreeNode 11 72 12 [1,0,8,4,6,7,9,11,2,3] [] [] t161910 = true := by
  decide +kernel
def t161909 : CertTree := (.conflictDup 0 2 2 4)
theorem t161909_ok : checkTreeNode 11 72 12 [1,11,8,4,6,7,9,0,2,3] [] [] t161909 = true := by
  decide +kernel
def t161908 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161908_ok : checkTreeNode 11 72 12 [1,0,8,4,6,7,9,0,2,3] [11] [] t161908 = true := by
  decide +kernel
def t161907 : CertTree := (.conflictDup 4 6 7 9)
theorem t161907_ok : checkTreeNode 11 72 12 [1,8,0,4,6,7,0,11,2,3] [] [] t161907 = true := by
  decide +kernel
def t161906 : CertTree := (.branch false t191383 [(2,t191384),(7,t191385)])
theorem t161906_ok : checkTreeNode 11 72 12 [1,8,0,4,6,7,11,0,2,3] [] [] t161906 = true := by
  dsimp only [t161906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191383_ok,t191384_ok,t191385_ok]
  decide +kernel
def t161905 : CertTree := (.branch false t191380 [(6,t191381),(7,t191382)])
theorem t161905_ok : checkTreeNode 11 72 12 [1,8,11,4,6,7,0,0,2,3] [] [] t161905 = true := by
  dsimp only [t161905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191380_ok,t191381_ok,t191382_ok]
  decide +kernel
def t161904 : CertTree := (.dual 9 [(1,p 0xa9e39cc2c318818c2),(2,p 0x54739c20c6)] [])
theorem t161904_ok : checkTreeNode 11 72 12 [1,8,0,4,6,7,0,0,2,3] [11] [] t161904 = true := by
  decide +kernel
def t161903 : CertTree := (.branch false t191377 [(2,t191378),(5,t191379)])
theorem t161903_ok : checkTreeNode 11 72 12 [1,7,0,4,6,0,9,11,2,3] [] [] t161903 = true := by
  dsimp only [t161903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191377_ok,t191378_ok,t191379_ok]
  decide +kernel
def t161902 : CertTree := (.branch false t191374 [(2,t191375),(7,t191376)])
theorem t161902_ok : checkTreeNode 11 72 12 [1,7,0,4,6,11,9,0,2,3] [] [] t161902 = true := by
  dsimp only [t161902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191374_ok,t191375_ok,t191376_ok]
  decide +kernel
def t161901 : CertTree := (.branch false t191371 [(5,t191372),(7,t191373)])
theorem t161901_ok : checkTreeNode 11 72 12 [1,7,11,4,6,0,9,0,2,3] [] [] t161901 = true := by
  dsimp only [t161901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191371_ok,t191372_ok,t191373_ok]
  decide +kernel
def t161900 : CertTree := (.branch false t191367 [(2,t191368),(5,t191369),(7,t191370)])
theorem t161900_ok : checkTreeNode 11 72 12 [1,7,0,4,6,0,9,0,2,3] [11] [] t161900 = true := by
  dsimp only [t161900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191367_ok,t191368_ok,t191369_ok,t191370_ok]
  decide +kernel
def t161899 : CertTree := (.branch false t191364 [(2,t191365),(6,t191366)])
theorem t161899_ok : checkTreeNode 11 72 12 [1,7,0,4,6,9,0,11,2,3] [] [] t161899 = true := by
  dsimp only [t161899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191364_ok,t191365_ok,t191366_ok]
  decide +kernel
def t161898 : CertTree := (.branch false t191361 [(2,t191362),(7,t191363)])
theorem t161898_ok : checkTreeNode 11 72 12 [1,7,0,4,6,9,11,0,2,3] [] [] t161898 = true := by
  dsimp only [t161898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191361_ok,t191362_ok,t191363_ok]
  decide +kernel
def t161897 : CertTree := (.conflictDup 2 4 4 6)
theorem t161897_ok : checkTreeNode 11 72 12 [1,7,11,4,6,9,0,0,2,3] [] [] t161897 = true := by
  decide +kernel
def t161896 : CertTree := (.branch false t191357 [(2,t191358),(6,t191359),(7,t191360)])
theorem t161896_ok : checkTreeNode 11 72 12 [1,7,0,4,6,9,0,0,2,3] [11] [] t161896 = true := by
  dsimp only [t161896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191357_ok,t191358_ok,t191359_ok,t191360_ok]
  decide +kernel
def t161895 : CertTree := (.conflictDup 1 3 7 10)
theorem t161895_ok : checkTreeNode 11 72 12 [1,7,9,4,6,0,0,11,2,3] [] [] t161895 = true := by
  decide +kernel
def t161894 : CertTree := (.branch false t191354 [(5,t191355),(7,t191356)])
theorem t161894_ok : checkTreeNode 11 72 12 [1,7,9,4,6,0,11,0,2,3] [] [] t161894 = true := by
  dsimp only [t161894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191354_ok,t191355_ok,t191356_ok]
  decide +kernel
def t161893 : CertTree := (.conflictDup 0 3 4 6)
theorem t161893_ok : checkTreeNode 11 72 12 [1,7,9,4,6,11,0,0,2,3] [] [] t161893 = true := by
  decide +kernel
def t161892 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t161892_ok : checkTreeNode 11 72 12 [1,7,9,4,6,0,0,0,2,3] [11] [] t161892 = true := by
  decide +kernel
def t161891 : CertTree := (.advance 7 10 t191353)
theorem t161891_ok : checkTreeNode 11 72 12 [1,0,6,4,0,11,8,7,2,3] [] [] t161891 = true := by
  dsimp only [t161891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191353_ok]
  decide +kernel
def t161890 : CertTree := (.conflictDup 3 5 6 8)
theorem t161890_ok : checkTreeNode 11 72 12 [1,0,6,4,11,0,8,7,2,3] [] [] t161890 = true := by
  decide +kernel
def t161889 : CertTree := (.conflictDup 0 2 7 10)
theorem t161889_ok : checkTreeNode 11 72 12 [1,11,6,4,0,0,8,7,2,3] [] [] t161889 = true := by
  decide +kernel
def t161888 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t161888_ok : checkTreeNode 11 72 12 [1,0,6,4,0,0,8,7,2,3] [11] [] t161888 = true := by
  decide +kernel
def t161887 : CertTree := (.advance 7 10 t191352)
theorem t161887_ok : checkTreeNode 11 72 12 [1,0,6,4,0,8,11,7,2,3] [] [] t161887 = true := by
  dsimp only [t161887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191352_ok]
  decide +kernel
def t161886 : CertTree := (.advance 7 10 t191351)
theorem t161886_ok : checkTreeNode 11 72 12 [1,0,6,4,11,8,0,7,2,3] [] [] t161886 = true := by
  dsimp only [t161886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191351_ok]
  decide +kernel
def t161885 : CertTree := (.conflictDup 0 2 7 10)
theorem t161885_ok : checkTreeNode 11 72 12 [1,11,6,4,0,8,0,7,2,3] [] [] t161885 = true := by
  decide +kernel
def t161884 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t161884_ok : checkTreeNode 11 72 12 [1,0,6,4,0,8,0,7,2,3] [11] [] t161884 = true := by
  decide +kernel
def t161883 : CertTree := (.branch false t191348 [(1,t191349),(4,t191350)])
theorem t161883_ok : checkTreeNode 11 72 12 [1,0,6,4,0,8,7,9,2,3] [] [] t161883 = true := by
  dsimp only [t161883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191348_ok,t191349_ok,t191350_ok]
  decide +kernel
def t161882 : CertTree := (.conflictDup 3 5 7 9)
theorem t161882_ok : checkTreeNode 11 72 12 [1,0,6,4,9,8,7,11,2,3] [] [] t161882 = true := by
  decide +kernel
def t161881 : CertTree := (.conflictDup 1 3 4 6)
theorem t161881_ok : checkTreeNode 11 72 12 [1,11,6,4,9,8,7,0,2,3] [] [] t161881 = true := by
  decide +kernel
def t161880 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161880_ok : checkTreeNode 11 72 12 [1,0,6,4,9,8,7,0,2,3] [11] [] t161880 = true := by
  decide +kernel
def t161879 : CertTree := (.conflictDup 5 7 7 10)
theorem t161879_ok : checkTreeNode 11 72 12 [1,0,6,4,8,9,7,11,2,3] [] [] t161879 = true := by
  decide +kernel
def t161878 : CertTree := (.conflictDup 1 3 4 6)
theorem t161878_ok : checkTreeNode 11 72 12 [1,11,6,4,8,9,7,0,2,3] [] [] t161878 = true := by
  decide +kernel
def t161877 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161877_ok : checkTreeNode 11 72 12 [1,0,6,4,8,9,7,0,2,3] [11] [] t161877 = true := by
  decide +kernel
def t161876 : CertTree := (.conflictDup 1 4 6 8)
theorem t161876_ok : checkTreeNode 11 72 12 [1,8,6,4,0,0,7,11,2,3] [] [] t161876 = true := by
  decide +kernel
def t161875 : CertTree := (.conflictDup 1 4 5 7)
theorem t161875_ok : checkTreeNode 11 72 12 [1,8,6,4,0,11,7,0,2,3] [] [] t161875 = true := by
  decide +kernel
def t161874 : CertTree := (.conflictDup 0 3 3 5)
theorem t161874_ok : checkTreeNode 11 72 12 [1,8,6,4,11,0,7,0,2,3] [] [] t161874 = true := by
  decide +kernel
def t161873 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t161873_ok : checkTreeNode 11 72 12 [1,8,6,4,0,0,7,0,2,3] [11] [] t161873 = true := by
  decide +kernel
def t161872 : CertTree := (.branch false t191345 [(1,t191346),(4,t191347)])
theorem t161872_ok : checkTreeNode 11 72 12 [1,0,6,4,0,7,8,9,2,3] [] [] t161872 = true := by
  dsimp only [t161872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191345_ok,t191346_ok,t191347_ok]
  decide +kernel
def t161871 : CertTree := (.conflictDup 4 6 7 10)
theorem t161871_ok : checkTreeNode 11 72 12 [1,0,6,4,9,7,8,11,2,3] [] [] t161871 = true := by
  decide +kernel
def t161870 : CertTree := (.advance 0 2 t191344)
theorem t161870_ok : checkTreeNode 11 72 12 [1,11,6,4,9,7,8,0,2,3] [] [] t161870 = true := by
  dsimp only [t161870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191344_ok]
  decide +kernel
def t161869 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161869_ok : checkTreeNode 11 72 12 [1,0,6,4,9,7,8,0,2,3] [11] [] t161869 = true := by
  decide +kernel
def t161868 : CertTree := (.advance 3 5 t191343)
theorem t161868_ok : checkTreeNode 11 72 12 [1,0,6,4,8,7,0,9,2,3] [] [] t161868 = true := by
  dsimp only [t161868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191343_ok]
  decide +kernel
def t161867 : CertTree := (.conflictDup 5 7 7 10)
theorem t161867_ok : checkTreeNode 11 72 12 [1,0,6,4,8,7,9,11,2,3] [] [] t161867 = true := by
  decide +kernel
def t161866 : CertTree := (.conflictDup 0 2 3 5)
theorem t161866_ok : checkTreeNode 11 72 12 [1,11,6,4,8,7,9,0,2,3] [] [] t161866 = true := by
  decide +kernel
def t161865 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161865_ok : checkTreeNode 11 72 12 [1,0,6,4,8,7,9,0,2,3] [11] [] t161865 = true := by
  decide +kernel
def t161864 : CertTree := (.dual 2 [(1,p 0xf1ce6162948)] [])
theorem t161864_ok : checkTreeNode 11 72 12 [1,8,6,4,0,7,0,11,2,3] [] [] t161864 = true := by
  decide +kernel
def t161863 : CertTree := (.conflictDup 1 4 5 7)
theorem t161863_ok : checkTreeNode 11 72 12 [1,8,6,4,0,7,11,0,2,3] [] [] t161863 = true := by
  decide +kernel
def t161862 : CertTree := (.conflictDup 1 4 4 6)
theorem t161862_ok : checkTreeNode 11 72 12 [1,8,6,4,11,7,0,0,2,3] [] [] t161862 = true := by
  decide +kernel
def t161861 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t161861_ok : checkTreeNode 11 72 12 [1,8,6,4,0,7,0,0,2,3] [11] [] t161861 = true := by
  decide +kernel
def t161860 : CertTree := (.conflictDup 1 3 7 9)
theorem t161860_ok : checkTreeNode 11 72 12 [1,7,6,4,0,0,9,11,2,3] [] [] t161860 = true := by
  decide +kernel
def t161859 : CertTree := (.branch false t191340 [(4,t191341),(7,t191342)])
theorem t161859_ok : checkTreeNode 11 72 12 [1,7,6,4,0,11,9,0,2,3] [] [] t161859 = true := by
  dsimp only [t161859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191340_ok,t191341_ok,t191342_ok]
  decide +kernel
def t161858 : CertTree := (.dual 3 [(1,p 0x29081e318a)] [])
theorem t161858_ok : checkTreeNode 11 72 12 [1,7,6,4,11,0,9,0,2,3] [] [] t161858 = true := by
  decide +kernel
def t161857 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t161857_ok : checkTreeNode 11 72 12 [1,7,6,4,0,0,9,0,2,3] [11] [] t161857 = true := by
  decide +kernel
def t125610 : CertTree := (.branch false t161925 [(1,t161926),(2,t161927),(5,t161928)])
theorem t125610_ok : checkTreeNode 11 72 11 [1,0,0,4,6,0,8,7,2,3] [] [] t125610 = true := by
  dsimp only [t125610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161925_ok,t161926_ok,t161927_ok,t161928_ok]
  decide +kernel
def t125609 : CertTree := (.branch false t161921 [(1,t161922),(2,t161923),(6,t161924)])
theorem t125609_ok : checkTreeNode 11 72 11 [1,0,0,4,6,8,0,7,2,3] [] [] t125609 = true := by
  dsimp only [t125609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161921_ok,t161922_ok,t161923_ok,t161924_ok]
  decide +kernel
def t125608 : CertTree := (.branch false t161918 [(1,t161919),(7,t161920)])
theorem t125608_ok : checkTreeNode 11 72 11 [1,0,9,4,6,8,7,0,2,3] [] [] t125608 = true := by
  dsimp only [t125608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161918_ok,t161919_ok,t161920_ok]
  decide +kernel
def t125607 : CertTree := (.branch false t161915 [(1,t161916),(7,t161917)])
theorem t125607_ok : checkTreeNode 11 72 11 [1,0,8,4,6,9,7,0,2,3] [] [] t125607 = true := by
  dsimp only [t125607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161915_ok,t161916_ok,t161917_ok]
  decide +kernel
def t125606 : CertTree := (.branch false t161911 [(2,t161912),(5,t161913),(7,t161914)])
theorem t125606_ok : checkTreeNode 11 72 11 [1,8,0,4,6,0,7,0,2,3] [] [] t125606 = true := by
  dsimp only [t125606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161911_ok,t161912_ok,t161913_ok,t161914_ok]
  decide +kernel
def t125605 : CertTree := (.branch false t161908 [(1,t161909),(7,t161910)])
theorem t125605_ok : checkTreeNode 11 72 11 [1,0,8,4,6,7,9,0,2,3] [] [] t125605 = true := by
  dsimp only [t125605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161908_ok,t161909_ok,t161910_ok]
  decide +kernel
def t125604 : CertTree := (.branch false t161904 [(2,t161905),(6,t161906),(7,t161907)])
theorem t125604_ok : checkTreeNode 11 72 11 [1,8,0,4,6,7,0,0,2,3] [] [] t125604 = true := by
  dsimp only [t125604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161904_ok,t161905_ok,t161906_ok,t161907_ok]
  decide +kernel
def t125603 : CertTree := (.branch false t161900 [(2,t161901),(5,t161902),(7,t161903)])
theorem t125603_ok : checkTreeNode 11 72 11 [1,7,0,4,6,0,9,0,2,3] [] [] t125603 = true := by
  dsimp only [t125603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161900_ok,t161901_ok,t161902_ok,t161903_ok]
  decide +kernel
def t125602 : CertTree := (.branch false t161896 [(2,t161897),(6,t161898),(7,t161899)])
theorem t125602_ok : checkTreeNode 11 72 11 [1,7,0,4,6,9,0,0,2,3] [] [] t125602 = true := by
  dsimp only [t125602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161896_ok,t161897_ok,t161898_ok,t161899_ok]
  decide +kernel
def t125601 : CertTree := (.branch false t161892 [(5,t161893),(6,t161894),(7,t161895)])
theorem t125601_ok : checkTreeNode 11 72 11 [1,7,9,4,6,0,0,0,2,3] [] [] t125601 = true := by
  dsimp only [t125601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161892_ok,t161893_ok,t161894_ok,t161895_ok]
  decide +kernel
def t125600 : CertTree := (.branch false t161888 [(1,t161889),(4,t161890),(5,t161891)])
theorem t125600_ok : checkTreeNode 11 72 11 [1,0,6,4,0,0,8,7,2,3] [] [] t125600 = true := by
  dsimp only [t125600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161888_ok,t161889_ok,t161890_ok,t161891_ok]
  decide +kernel
def t125599 : CertTree := (.branch false t161884 [(1,t161885),(4,t161886),(6,t161887)])
theorem t125599_ok : checkTreeNode 11 72 11 [1,0,6,4,0,8,0,7,2,3] [] [] t125599 = true := by
  dsimp only [t125599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161884_ok,t161885_ok,t161886_ok,t161887_ok]
  decide +kernel
def t125598 : CertTree := (.advance 7 9 t161883)
theorem t125598_ok : checkTreeNode 11 72 11 [1,0,6,4,0,8,7,9,2,3] [] [] t125598 = true := by
  dsimp only [t125598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161883_ok]
  decide +kernel
def t125597 : CertTree := (.branch false t161880 [(1,t161881),(7,t161882)])
theorem t125597_ok : checkTreeNode 11 72 11 [1,0,6,4,9,8,7,0,2,3] [] [] t125597 = true := by
  dsimp only [t125597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161880_ok,t161881_ok,t161882_ok]
  decide +kernel
def t125596 : CertTree := (.branch false t161877 [(1,t161878),(7,t161879)])
theorem t125596_ok : checkTreeNode 11 72 11 [1,0,6,4,8,9,7,0,2,3] [] [] t125596 = true := by
  dsimp only [t125596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161877_ok,t161878_ok,t161879_ok]
  decide +kernel
def t125595 : CertTree := (.branch false t161873 [(4,t161874),(5,t161875),(7,t161876)])
theorem t125595_ok : checkTreeNode 11 72 11 [1,8,6,4,0,0,7,0,2,3] [] [] t125595 = true := by
  dsimp only [t125595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161873_ok,t161874_ok,t161875_ok,t161876_ok]
  decide +kernel
def t125594 : CertTree := (.advance 7 9 t161872)
theorem t125594_ok : checkTreeNode 11 72 11 [1,0,6,4,0,7,8,9,2,3] [] [] t125594 = true := by
  dsimp only [t125594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161872_ok]
  decide +kernel
def t125593 : CertTree := (.branch false t161869 [(1,t161870),(7,t161871)])
theorem t125593_ok : checkTreeNode 11 72 11 [1,0,6,4,9,7,8,0,2,3] [] [] t125593 = true := by
  dsimp only [t125593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161869_ok,t161870_ok,t161871_ok]
  decide +kernel
def t125592 : CertTree := (.advance 7 9 t161868)
theorem t125592_ok : checkTreeNode 11 72 11 [1,0,6,4,8,7,0,9,2,3] [] [] t125592 = true := by
  dsimp only [t125592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161868_ok]
  decide +kernel
def t125591 : CertTree := (.branch false t161865 [(1,t161866),(7,t161867)])
theorem t125591_ok : checkTreeNode 11 72 11 [1,0,6,4,8,7,9,0,2,3] [] [] t125591 = true := by
  dsimp only [t125591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161865_ok,t161866_ok,t161867_ok]
  decide +kernel
def t125590 : CertTree := (.branch false t161861 [(4,t161862),(6,t161863),(7,t161864)])
theorem t125590_ok : checkTreeNode 11 72 11 [1,8,6,4,0,7,0,0,2,3] [] [] t125590 = true := by
  dsimp only [t125590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161861_ok,t161862_ok,t161863_ok,t161864_ok]
  decide +kernel
def t125589 : CertTree := (.branch false t161857 [(4,t161858),(5,t161859),(7,t161860)])
theorem t125589_ok : checkTreeNode 11 72 11 [1,7,6,4,0,0,9,0,2,3] [] [] t125589 = true := by
  dsimp only [t125589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161857_ok,t161858_ok,t161859_ok,t161860_ok]
  decide +kernel
def t86665 : CertTree := (.advance 3 5 t125610)
theorem t86665_ok : checkTreeNode 11 72 10 [1,0,0,4,6,0,8,7,2,3] [] [] t86665 = true := by
  dsimp only [t86665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125610_ok]
  decide +kernel
def t86664 : CertTree := (.advance 3 5 t125609)
theorem t86664_ok : checkTreeNode 11 72 10 [1,0,0,4,6,8,0,7,2,3] [] [] t86664 = true := by
  dsimp only [t86664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125609_ok]
  decide +kernel
def t86663 : CertTree := (.conflictDup 4 6 7 10)
theorem t86663_ok : checkTreeNode 11 72 10 [1,0,0,4,6,8,7,9,2,3] [] [] t86663 = true := by
  decide +kernel
def t86662 : CertTree := (.advance 3 5 t125608)
theorem t86662_ok : checkTreeNode 11 72 10 [1,0,9,4,6,8,7,0,2,3] [] [] t86662 = true := by
  dsimp only [t86662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125608_ok]
  decide +kernel
def t86661 : CertTree := (.conflictDup 0 2 3 5)
theorem t86661_ok : checkTreeNode 11 72 10 [1,9,0,4,6,8,7,0,2,3] [] [] t86661 = true := by
  decide +kernel
def t86660 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t86660_ok : checkTreeNode 11 72 10 [1,0,0,4,6,8,7,0,2,3] [9] [] t86660 = true := by
  decide +kernel
def t86659 : CertTree := (.conflictDup 2 5 6 9)
theorem t86659_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,7,9,2,3] [] [] t86659 = true := by
  decide +kernel
def t86658 : CertTree := (.advance 3 5 t125607)
theorem t86658_ok : checkTreeNode 11 72 10 [1,0,8,4,6,9,7,0,2,3] [] [] t86658 = true := by
  dsimp only [t86658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125607_ok]
  decide +kernel
def t86657 : CertTree := (.conflictDup 0 2 3 5)
theorem t86657_ok : checkTreeNode 11 72 10 [1,9,8,4,6,0,7,0,2,3] [] [] t86657 = true := by
  decide +kernel
def t86656 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86656_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,7,0,2,3] [9] [] t86656 = true := by
  decide +kernel
def t86655 : CertTree := (.advance 3 5 t125606)
theorem t86655_ok : checkTreeNode 11 72 10 [1,8,0,4,6,0,7,0,2,3] [] [] t86655 = true := by
  dsimp only [t86655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125606_ok]
  decide +kernel
def t86654 : CertTree := (.conflictDup 3 6 6 8)
theorem t86654_ok : checkTreeNode 11 72 10 [1,0,0,4,6,7,8,9,2,3] [] [] t86654 = true := by
  decide +kernel
def t86653 : CertTree := (.conflictDup 2 4 4 6)
theorem t86653_ok : checkTreeNode 11 72 10 [1,0,9,4,6,7,8,0,2,3] [] [] t86653 = true := by
  decide +kernel
def t86652 : CertTree := (.conflictDup 0 2 3 5)
theorem t86652_ok : checkTreeNode 11 72 10 [1,9,0,4,6,7,8,0,2,3] [] [] t86652 = true := by
  decide +kernel
def t86651 : CertTree := (.dual 9998 [(417,p 0x2a520e290614828941079a3082),(416,p 0x1529071283094147962882)] [])
theorem t86651_ok : checkTreeNode 11 72 10 [1,0,0,4,6,7,8,0,2,3] [9] [] t86651 = true := by
  decide +kernel
def t86650 : CertTree := (.dual 2 [(1,p 0x1ce70a1082),(1,p 0x39ce)] [])
theorem t86650_ok : checkTreeNode 11 72 10 [1,0,8,4,6,7,0,9,2,3] [] [] t86650 = true := by
  decide +kernel
def t86649 : CertTree := (.advance 3 5 t125605)
theorem t86649_ok : checkTreeNode 11 72 10 [1,0,8,4,6,7,9,0,2,3] [] [] t86649 = true := by
  dsimp only [t86649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125605_ok]
  decide +kernel
def t86648 : CertTree := (.conflictDup 1 3 3 6)
theorem t86648_ok : checkTreeNode 11 72 10 [1,9,8,4,6,7,0,0,2,3] [] [] t86648 = true := by
  decide +kernel
def t86647 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86647_ok : checkTreeNode 11 72 10 [1,0,8,4,6,7,0,0,2,3] [9] [] t86647 = true := by
  decide +kernel
def t86646 : CertTree := (.advance 3 5 t125604)
theorem t86646_ok : checkTreeNode 11 72 10 [1,8,0,4,6,7,0,0,2,3] [] [] t86646 = true := by
  dsimp only [t86646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125604_ok]
  decide +kernel
def t86645 : CertTree := (.conflictDup 2 4 7 9)
theorem t86645_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,8,9,2,3] [] [] t86645 = true := by
  decide +kernel
def t86644 : CertTree := (.conflictDup 2 5 5 7)
theorem t86644_ok : checkTreeNode 11 72 10 [1,0,7,4,6,9,8,0,2,3] [] [] t86644 = true := by
  decide +kernel
def t86643 : CertTree := (.conflictDup 0 2 3 5)
theorem t86643_ok : checkTreeNode 11 72 10 [1,9,7,4,6,0,8,0,2,3] [] [] t86643 = true := by
  decide +kernel
def t86642 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86642_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,8,0,2,3] [9] [] t86642 = true := by
  decide +kernel
def t86641 : CertTree := (.conflictDup 4 6 7 10)
theorem t86641_ok : checkTreeNode 11 72 10 [1,0,7,4,6,8,0,9,2,3] [] [] t86641 = true := by
  decide +kernel
def t86640 : CertTree := (.conflictDup 2 5 5 7)
theorem t86640_ok : checkTreeNode 11 72 10 [1,0,7,4,6,8,9,0,2,3] [] [] t86640 = true := by
  decide +kernel
def t86639 : CertTree := (.conflictDup 0 2 3 5)
theorem t86639_ok : checkTreeNode 11 72 10 [1,9,7,4,6,8,0,0,2,3] [] [] t86639 = true := by
  decide +kernel
def t86638 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86638_ok : checkTreeNode 11 72 10 [1,0,7,4,6,8,0,0,2,3] [9] [] t86638 = true := by
  decide +kernel
def t86637 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t86637_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,0,9,2,3] [] [] t86637 = true := by
  decide +kernel
def t86636 : CertTree := (.advance 3 5 t125603)
theorem t86636_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,9,0,2,3] [] [] t86636 = true := by
  dsimp only [t86636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125603_ok]
  decide +kernel
def t86635 : CertTree := (.advance 3 5 t125602)
theorem t86635_ok : checkTreeNode 11 72 10 [1,7,0,4,6,9,0,0,2,3] [] [] t86635 = true := by
  dsimp only [t86635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125602_ok]
  decide +kernel
def t86634 : CertTree := (.advance 3 5 t125601)
theorem t86634_ok : checkTreeNode 11 72 10 [1,7,9,4,6,0,0,0,2,3] [] [] t86634 = true := by
  dsimp only [t86634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125601_ok]
  decide +kernel
def t86633 : CertTree := (.dual 10002 [(1429,p 0x5533c6314318824418820c2),(1428,p 0x133c631818c6),(2857,p 0x1e318c)] [])
theorem t86633_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,0,0,2,3] [9] [] t86633 = true := by
  decide +kernel
def t86632 : CertTree := (.advance 2 4 t125600)
theorem t86632_ok : checkTreeNode 11 72 10 [1,0,6,4,0,0,8,7,2,3] [] [] t86632 = true := by
  dsimp only [t86632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125600_ok]
  decide +kernel
def t86631 : CertTree := (.advance 2 4 t125599)
theorem t86631_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,0,7,2,3] [] [] t86631 = true := by
  dsimp only [t86631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125599_ok]
  decide +kernel
def t86630 : CertTree := (.advance 2 4 t125598)
theorem t86630_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,7,9,2,3] [] [] t86630 = true := by
  dsimp only [t86630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125598_ok]
  decide +kernel
def t86629 : CertTree := (.advance 2 4 t125597)
theorem t86629_ok : checkTreeNode 11 72 10 [1,0,6,4,9,8,7,0,2,3] [] [] t86629 = true := by
  dsimp only [t86629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125597_ok]
  decide +kernel
def t86628 : CertTree := (.conflictDup 1 3 5 7)
theorem t86628_ok : checkTreeNode 11 72 10 [1,9,6,4,0,8,7,0,2,3] [] [] t86628 = true := by
  decide +kernel
def t86627 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86627_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,7,0,2,3] [9] [] t86627 = true := by
  decide +kernel
def t86626 : CertTree := (.conflictDup 2 5 6 9)
theorem t86626_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,7,9,2,3] [] [] t86626 = true := by
  decide +kernel
def t86625 : CertTree := (.advance 2 4 t125596)
theorem t86625_ok : checkTreeNode 11 72 10 [1,0,6,4,8,9,7,0,2,3] [] [] t86625 = true := by
  dsimp only [t86625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125596_ok]
  decide +kernel
def t86624 : CertTree := (.conflictDup 0 2 2 4)
theorem t86624_ok : checkTreeNode 11 72 10 [1,9,6,4,8,0,7,0,2,3] [] [] t86624 = true := by
  decide +kernel
def t86623 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86623_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,7,0,2,3] [9] [] t86623 = true := by
  decide +kernel
def t86622 : CertTree := (.advance 2 4 t125595)
theorem t86622_ok : checkTreeNode 11 72 10 [1,8,6,4,0,0,7,0,2,3] [] [] t86622 = true := by
  dsimp only [t86622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125595_ok]
  decide +kernel
def t86621 : CertTree := (.advance 2 4 t125594)
theorem t86621_ok : checkTreeNode 11 72 10 [1,0,6,4,0,7,8,9,2,3] [] [] t86621 = true := by
  dsimp only [t86621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125594_ok]
  decide +kernel
def t86620 : CertTree := (.advance 2 4 t125593)
theorem t86620_ok : checkTreeNode 11 72 10 [1,0,6,4,9,7,8,0,2,3] [] [] t86620 = true := by
  dsimp only [t86620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125593_ok]
  decide +kernel
def t86619 : CertTree := (.conflictDup 1 3 5 7)
theorem t86619_ok : checkTreeNode 11 72 10 [1,9,6,4,0,7,8,0,2,3] [] [] t86619 = true := by
  decide +kernel
def t86618 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86618_ok : checkTreeNode 11 72 10 [1,0,6,4,0,7,8,0,2,3] [9] [] t86618 = true := by
  decide +kernel
def t86617 : CertTree := (.advance 2 4 t125592)
theorem t86617_ok : checkTreeNode 11 72 10 [1,0,6,4,8,7,0,9,2,3] [] [] t86617 = true := by
  dsimp only [t86617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125592_ok]
  decide +kernel
def t86616 : CertTree := (.advance 2 4 t125591)
theorem t86616_ok : checkTreeNode 11 72 10 [1,0,6,4,8,7,9,0,2,3] [] [] t86616 = true := by
  dsimp only [t86616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125591_ok]
  decide +kernel
def t86615 : CertTree := (.conflictDup 1 3 4 6)
theorem t86615_ok : checkTreeNode 11 72 10 [1,9,6,4,8,7,0,0,2,3] [] [] t86615 = true := by
  decide +kernel
def t86614 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86614_ok : checkTreeNode 11 72 10 [1,0,6,4,8,7,0,0,2,3] [9] [] t86614 = true := by
  decide +kernel
def t86613 : CertTree := (.advance 2 4 t125590)
theorem t86613_ok : checkTreeNode 11 72 10 [1,8,6,4,0,7,0,0,2,3] [] [] t86613 = true := by
  dsimp only [t86613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125590_ok]
  decide +kernel
def t86612 : CertTree := (.conflictDup 3 5 7 9)
theorem t86612_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,8,9,2,3] [] [] t86612 = true := by
  decide +kernel
def t86611 : CertTree := (.conflictDup 2 5 5 7)
theorem t86611_ok : checkTreeNode 11 72 10 [1,0,6,4,7,9,8,0,2,3] [] [] t86611 = true := by
  decide +kernel
def t86610 : CertTree := (.conflictDup 0 2 2 4)
theorem t86610_ok : checkTreeNode 11 72 10 [1,9,6,4,7,0,8,0,2,3] [] [] t86610 = true := by
  decide +kernel
def t86609 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86609_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,8,0,2,3] [9] [] t86609 = true := by
  decide +kernel
def t86608 : CertTree := (.conflictDup 3 5 7 9)
theorem t86608_ok : checkTreeNode 11 72 10 [1,0,6,4,7,8,0,9,2,3] [] [] t86608 = true := by
  decide +kernel
def t86607 : CertTree := (.conflictDup 2 5 5 7)
theorem t86607_ok : checkTreeNode 11 72 10 [1,0,6,4,7,8,9,0,2,3] [] [] t86607 = true := by
  decide +kernel
def t86606 : CertTree := (.conflictDup 1 3 4 6)
theorem t86606_ok : checkTreeNode 11 72 10 [1,9,6,4,7,8,0,0,2,3] [] [] t86606 = true := by
  decide +kernel
def t86605 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86605_ok : checkTreeNode 11 72 10 [1,0,6,4,7,8,0,0,2,3] [9] [] t86605 = true := by
  decide +kernel
def t86604 : CertTree := (.conflictDup 0 3 7 10)
theorem t86604_ok : checkTreeNode 11 72 10 [1,7,6,4,0,0,0,9,2,3] [] [] t86604 = true := by
  decide +kernel
def t86603 : CertTree := (.advance 2 4 t125589)
theorem t86603_ok : checkTreeNode 11 72 10 [1,7,6,4,0,0,9,0,2,3] [] [] t86603 = true := by
  dsimp only [t86603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125589_ok]
  decide +kernel
def t86602 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t86602_ok : checkTreeNode 11 72 10 [1,7,6,4,0,9,0,0,2,3] [] [] t86602 = true := by
  decide +kernel
def t86601 : CertTree := (.conflictDup 1 3 3 5)
theorem t86601_ok : checkTreeNode 11 72 10 [1,7,6,4,9,0,0,0,2,3] [] [] t86601 = true := by
  decide +kernel
def t86600 : CertTree := (.dual 30 [(1,p 0x5555511ca40c51852882942),(2,p 0x155513c62902946),(2,p 0xa9e79a2948),(1,p 0x79a294a)] [])
theorem t86600_ok : checkTreeNode 11 72 10 [1,7,6,4,0,0,0,0,2,3] [9] [] t86600 = true := by
  decide +kernel
def t52073 : CertTree := (.advance 7 9 t86665)
theorem t52073_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,8,7,2,3] [] [] t52073 = true := by
  dsimp only [t52073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86665_ok]
  decide +kernel
def t52072 : CertTree := (.advance 7 9 t86664)
theorem t52072_ok : checkTreeNode 11 72 9 [1,0,0,4,6,8,0,7,2,3] [] [] t52072 = true := by
  dsimp only [t52072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86664_ok]
  decide +kernel
def t52071 : CertTree := (.conflictDup 2 4 7 10)
theorem t52071_ok : checkTreeNode 11 72 9 [1,0,8,4,6,0,0,7,2,3] [] [] t52071 = true := by
  decide +kernel
def t52070 : CertTree := (.conflictDup 0 2 7 9)
theorem t52070_ok : checkTreeNode 11 72 9 [1,8,0,4,6,0,0,7,2,3] [] [] t52070 = true := by
  decide +kernel
def t52069 : CertTree := (.dual 2 [(1,p 0x44631838a1082),(1,p 0x631818c6)] [])
theorem t52069_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,0,7,2,3] [8] [] t52069 = true := by
  decide +kernel
def t52068 : CertTree := (.conflictDup 3 5 7 9)
theorem t52068_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,7,8,2,3] [] [] t52068 = true := by
  decide +kernel
def t52067 : CertTree := (.branch false t86660 [(1,t86661),(2,t86662),(7,t86663)])
theorem t52067_ok : checkTreeNode 11 72 9 [1,0,0,4,6,8,7,0,2,3] [] [] t52067 = true := by
  dsimp only [t52067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86660_ok,t86661_ok,t86662_ok,t86663_ok]
  decide +kernel
def t52066 : CertTree := (.branch false t86656 [(1,t86657),(5,t86658),(7,t86659)])
theorem t52066_ok : checkTreeNode 11 72 9 [1,0,8,4,6,0,7,0,2,3] [] [] t52066 = true := by
  dsimp only [t52066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86656_ok,t86657_ok,t86658_ok,t86659_ok]
  decide +kernel
def t52065 : CertTree := (.advance 0 2 t86655)
theorem t52065_ok : checkTreeNode 11 72 9 [1,8,0,4,6,0,7,0,2,3] [] [] t52065 = true := by
  dsimp only [t52065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86655_ok]
  decide +kernel
def t52064 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t52064_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,7,0,2,3] [8] [] t52064 = true := by
  decide +kernel
def t52063 : CertTree := (.conflictDup 4 6 7 10)
theorem t52063_ok : checkTreeNode 11 72 9 [1,0,0,4,6,7,0,8,2,3] [] [] t52063 = true := by
  decide +kernel
def t52062 : CertTree := (.branch false t86651 [(1,t86652),(2,t86653),(7,t86654)])
theorem t52062_ok : checkTreeNode 11 72 9 [1,0,0,4,6,7,8,0,2,3] [] [] t52062 = true := by
  dsimp only [t52062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86651_ok,t86652_ok,t86653_ok,t86654_ok]
  decide +kernel
def t52061 : CertTree := (.branch false t86647 [(1,t86648),(6,t86649),(7,t86650)])
theorem t52061_ok : checkTreeNode 11 72 9 [1,0,8,4,6,7,0,0,2,3] [] [] t52061 = true := by
  dsimp only [t52061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86647_ok,t86648_ok,t86649_ok,t86650_ok]
  decide +kernel
def t52060 : CertTree := (.advance 0 2 t86646)
theorem t52060_ok : checkTreeNode 11 72 9 [1,8,0,4,6,7,0,0,2,3] [] [] t52060 = true := by
  dsimp only [t52060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86646_ok]
  decide +kernel
def t52059 : CertTree := (.dual 10000 [(417,p 0x55528e61072873906962882),(416,p 0x55524e60e72873906962882),(834,p 0x54739c48a1082),(833,p 0x1ce70a1082)] [])
theorem t52059_ok : checkTreeNode 11 72 9 [1,0,0,4,6,7,0,0,2,3] [8] [] t52059 = true := by
  decide +kernel
def t52058 : CertTree := (.conflictDup 3 5 7 9)
theorem t52058_ok : checkTreeNode 11 72 9 [1,0,7,4,6,0,0,8,2,3] [] [] t52058 = true := by
  decide +kernel
def t52057 : CertTree := (.branch false t86642 [(1,t86643),(5,t86644),(7,t86645)])
theorem t52057_ok : checkTreeNode 11 72 9 [1,0,7,4,6,0,8,0,2,3] [] [] t52057 = true := by
  dsimp only [t52057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86642_ok,t86643_ok,t86644_ok,t86645_ok]
  decide +kernel
def t52056 : CertTree := (.branch false t86638 [(1,t86639),(6,t86640),(7,t86641)])
theorem t52056_ok : checkTreeNode 11 72 9 [1,0,7,4,6,8,0,0,2,3] [] [] t52056 = true := by
  dsimp only [t52056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86638_ok,t86639_ok,t86640_ok,t86641_ok]
  decide +kernel
def t52055 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c),(3333,p 0x39ce)] [])
theorem t52055_ok : checkTreeNode 11 72 9 [1,8,7,4,6,0,0,0,2,3] [] [] t52055 = true := by
  decide +kernel
def t52054 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t52054_ok : checkTreeNode 11 72 9 [1,0,7,4,6,0,0,0,2,3] [8] [] t52054 = true := by
  decide +kernel
def t52053 : CertTree := (.branch false t86633 [(2,t86634),(5,t86635),(6,t86636),(7,t86637)])
theorem t52053_ok : checkTreeNode 11 72 9 [1,7,0,4,6,0,0,0,2,3] [] [] t52053 = true := by
  dsimp only [t52053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86633_ok,t86634_ok,t86635_ok,t86636_ok,t86637_ok]
  decide +kernel
def t52052 : CertTree := (.advance 7 9 t86632)
theorem t52052_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,8,7,2,3] [] [] t52052 = true := by
  dsimp only [t52052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86632_ok]
  decide +kernel
def t52051 : CertTree := (.advance 7 9 t86631)
theorem t52051_ok : checkTreeNode 11 72 9 [1,0,6,4,0,8,0,7,2,3] [] [] t52051 = true := by
  dsimp only [t52051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86631_ok]
  decide +kernel
def t52050 : CertTree := (.conflictDup 3 5 7 10)
theorem t52050_ok : checkTreeNode 11 72 9 [1,0,6,4,8,0,0,7,2,3] [] [] t52050 = true := by
  decide +kernel
def t52049 : CertTree := (.conflictDup 0 2 7 9)
theorem t52049_ok : checkTreeNode 11 72 9 [1,8,6,4,0,0,0,7,2,3] [] [] t52049 = true := by
  decide +kernel
def t52048 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t52048_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,0,7,2,3] [8] [] t52048 = true := by
  decide +kernel
def t52047 : CertTree := (.conflictDup 2 4 7 9)
theorem t52047_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,7,8,2,3] [] [] t52047 = true := by
  decide +kernel
def t52046 : CertTree := (.branch false t86627 [(1,t86628),(4,t86629),(7,t86630)])
theorem t52046_ok : checkTreeNode 11 72 9 [1,0,6,4,0,8,7,0,2,3] [] [] t52046 = true := by
  dsimp only [t52046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86627_ok,t86628_ok,t86629_ok,t86630_ok]
  decide +kernel
def t52045 : CertTree := (.branch false t86623 [(1,t86624),(5,t86625),(7,t86626)])
theorem t52045_ok : checkTreeNode 11 72 9 [1,0,6,4,8,0,7,0,2,3] [] [] t52045 = true := by
  dsimp only [t52045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86623_ok,t86624_ok,t86625_ok,t86626_ok]
  decide +kernel
def t52044 : CertTree := (.advance 0 2 t86622)
theorem t52044_ok : checkTreeNode 11 72 9 [1,8,6,4,0,0,7,0,2,3] [] [] t52044 = true := by
  dsimp only [t52044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86622_ok]
  decide +kernel
def t52043 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t52043_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,7,0,2,3] [8] [] t52043 = true := by
  decide +kernel
def t52042 : CertTree := (.conflictDup 2 4 7 9)
theorem t52042_ok : checkTreeNode 11 72 9 [1,0,6,4,0,7,0,8,2,3] [] [] t52042 = true := by
  decide +kernel
def t52041 : CertTree := (.branch false t86618 [(1,t86619),(4,t86620),(7,t86621)])
theorem t52041_ok : checkTreeNode 11 72 9 [1,0,6,4,0,7,8,0,2,3] [] [] t52041 = true := by
  dsimp only [t52041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86618_ok,t86619_ok,t86620_ok,t86621_ok]
  decide +kernel
def t52040 : CertTree := (.branch false t86614 [(1,t86615),(6,t86616),(7,t86617)])
theorem t52040_ok : checkTreeNode 11 72 9 [1,0,6,4,8,7,0,0,2,3] [] [] t52040 = true := by
  dsimp only [t52040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86614_ok,t86615_ok,t86616_ok,t86617_ok]
  decide +kernel
def t52039 : CertTree := (.advance 0 2 t86613)
theorem t52039_ok : checkTreeNode 11 72 9 [1,8,6,4,0,7,0,0,2,3] [] [] t52039 = true := by
  dsimp only [t52039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86613_ok]
  decide +kernel
def t52038 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52038_ok : checkTreeNode 11 72 9 [1,0,6,4,0,7,0,0,2,3] [8] [] t52038 = true := by
  decide +kernel
def t52037 : CertTree := (.conflictDup 2 4 7 9)
theorem t52037_ok : checkTreeNode 11 72 9 [1,0,6,4,7,0,0,8,2,3] [] [] t52037 = true := by
  decide +kernel
def t52036 : CertTree := (.branch false t86609 [(1,t86610),(5,t86611),(7,t86612)])
theorem t52036_ok : checkTreeNode 11 72 9 [1,0,6,4,7,0,8,0,2,3] [] [] t52036 = true := by
  dsimp only [t52036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86609_ok,t86610_ok,t86611_ok,t86612_ok]
  decide +kernel
def t52035 : CertTree := (.branch false t86605 [(1,t86606),(6,t86607),(7,t86608)])
theorem t52035_ok : checkTreeNode 11 72 9 [1,0,6,4,7,8,0,0,2,3] [] [] t52035 = true := by
  dsimp only [t52035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86605_ok,t86606_ok,t86607_ok,t86608_ok]
  decide +kernel
def t52034 : CertTree := (.dual 3 [(1,p 0x2a79e318a)] [])
theorem t52034_ok : checkTreeNode 11 72 9 [1,8,6,4,7,0,0,0,2,3] [] [] t52034 = true := by
  decide +kernel
def t52033 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t52033_ok : checkTreeNode 11 72 9 [1,0,6,4,7,0,0,0,2,3] [8] [] t52033 = true := by
  decide +kernel
def t52032 : CertTree := (.branch false t86600 [(4,t86601),(5,t86602),(6,t86603),(7,t86604)])
theorem t52032_ok : checkTreeNode 11 72 9 [1,7,6,4,0,0,0,0,2,3] [] [] t52032 = true := by
  dsimp only [t52032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86600_ok,t86601_ok,t86602_ok,t86603_ok,t86604_ok]
  decide +kernel
def t26722 : CertTree := (.branch false t52069 [(1,t52070),(2,t52071),(5,t52072),(6,t52073)])
theorem t26722_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,0,7,2,3] [] [] t26722 = true := by
  dsimp only [t26722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52069_ok,t52070_ok,t52071_ok,t52072_ok,t52073_ok]
  decide +kernel
def t26721 : CertTree := (.branch false t52064 [(1,t52065),(2,t52066),(5,t52067),(7,t52068)])
theorem t26721_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,7,0,2,3] [] [] t26721 = true := by
  dsimp only [t26721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52064_ok,t52065_ok,t52066_ok,t52067_ok,t52068_ok]
  decide +kernel
def t26720 : CertTree := (.branch false t52059 [(1,t52060),(2,t52061),(6,t52062),(7,t52063)])
theorem t26720_ok : checkTreeNode 11 72 8 [1,0,0,4,6,7,0,0,2,3] [] [] t26720 = true := by
  dsimp only [t26720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52059_ok,t52060_ok,t52061_ok,t52062_ok,t52063_ok]
  decide +kernel
def t26719 : CertTree := (.branch false t52054 [(1,t52055),(5,t52056),(6,t52057),(7,t52058)])
theorem t26719_ok : checkTreeNode 11 72 8 [1,0,7,4,6,0,0,0,2,3] [] [] t26719 = true := by
  dsimp only [t26719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52054_ok,t52055_ok,t52056_ok,t52057_ok,t52058_ok]
  decide +kernel
def t26718 : CertTree := (.advance 0 2 t52053)
theorem t26718_ok : checkTreeNode 11 72 8 [1,7,0,4,6,0,0,0,2,3] [] [] t26718 = true := by
  dsimp only [t26718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52053_ok]
  decide +kernel
def t26717 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t26717_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,0,0,2,3] [7] [] t26717 = true := by
  decide +kernel
def t26716 : CertTree := (.branch false t52048 [(1,t52049),(4,t52050),(5,t52051),(6,t52052)])
theorem t26716_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,0,7,2,3] [] [] t26716 = true := by
  dsimp only [t26716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52048_ok,t52049_ok,t52050_ok,t52051_ok,t52052_ok]
  decide +kernel
def t26715 : CertTree := (.branch false t52043 [(1,t52044),(4,t52045),(5,t52046),(7,t52047)])
theorem t26715_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,7,0,2,3] [] [] t26715 = true := by
  dsimp only [t26715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52043_ok,t52044_ok,t52045_ok,t52046_ok,t52047_ok]
  decide +kernel
def t26714 : CertTree := (.branch false t52038 [(1,t52039),(4,t52040),(6,t52041),(7,t52042)])
theorem t26714_ok : checkTreeNode 11 72 8 [1,0,6,4,0,7,0,0,2,3] [] [] t26714 = true := by
  dsimp only [t26714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52038_ok,t52039_ok,t52040_ok,t52041_ok,t52042_ok]
  decide +kernel
def t26713 : CertTree := (.branch false t52033 [(1,t52034),(5,t52035),(6,t52036),(7,t52037)])
theorem t26713_ok : checkTreeNode 11 72 8 [1,0,6,4,7,0,0,0,2,3] [] [] t26713 = true := by
  dsimp only [t26713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52033_ok,t52034_ok,t52035_ok,t52036_ok,t52037_ok]
  decide +kernel
def t26712 : CertTree := (.advance 0 2 t52032)
theorem t26712_ok : checkTreeNode 11 72 8 [1,7,6,4,0,0,0,0,2,3] [] [] t26712 = true := by
  dsimp only [t26712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52032_ok]
  decide +kernel
def t26711 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t26711_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,0,0,2,3] [7] [] t26711 = true := by
  decide +kernel
def t11025 : CertTree := (.branch false t26717 [(1,t26718),(2,t26719),(5,t26720),(6,t26721),(7,t26722)])
theorem t11025_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,0,0,2,3] [] [] t11025 = true := by
  dsimp only [t11025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26717_ok,t26718_ok,t26719_ok,t26720_ok,t26721_ok,t26722_ok]
  decide +kernel
def t11024 : CertTree := (.branch false t26711 [(1,t26712),(4,t26713),(5,t26714),(6,t26715),(7,t26716)])
theorem t11024_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,0,0,2,3] [] [] t11024 = true := by
  dsimp only [t11024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26711_ok,t26712_ok,t26713_ok,t26714_ok,t26715_ok,t26716_ok]
  decide +kernel
end Pure11L72
