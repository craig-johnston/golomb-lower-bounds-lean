import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229613 : CertTree := (.conflictDup 0 4 7 10)
theorem t229613_ok : checkTreeNode 11 72 17 [3,10,1,8,15,5,7,16,4,2] [] [] t229613 = true := by
  decide +kernel
def t229612 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t229612_ok : checkTreeNode 11 72 17 [3,10,1,8,15,5,7,0,4,2] [16] [] t229612 = true := by
  decide +kernel
def t228034 : CertTree := (.conflictDup 1 4 7 9)
theorem t228034_ok : checkTreeNode 11 72 16 [3,10,1,8,0,5,7,15,4,2] [] [] t228034 = true := by
  decide +kernel
def t228033 : CertTree := (.branch false t229612 [(7,t229613)])
theorem t228033_ok : checkTreeNode 11 72 16 [3,10,1,8,15,5,7,0,4,2] [] [] t228033 = true := by
  dsimp only [t228033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229612_ok,t229613_ok]
  decide +kernel
def t228032 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c62902946)] [])
theorem t228032_ok : checkTreeNode 11 72 16 [3,10,1,8,0,5,7,0,4,2] [15] [] t228032 = true := by
  decide +kernel
def t228031 : CertTree := (.conflictDup 2 4 7 10)
theorem t228031_ok : checkTreeNode 11 72 16 [3,8,1,15,5,13,7,10,4,2] [] [] t228031 = true := by
  decide +kernel
def t228030 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228030_ok : checkTreeNode 11 72 16 [3,8,1,0,5,13,7,10,4,2] [15] [] t228030 = true := by
  decide +kernel
def t228029 : CertTree := (.conflictDup 0 5 6 10)
theorem t228029_ok : checkTreeNode 11 72 16 [3,7,1,15,5,9,12,13,4,2] [] [] t228029 = true := by
  decide +kernel
def t228028 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228028_ok : checkTreeNode 11 72 16 [3,7,1,0,5,9,12,13,4,2] [15] [] t228028 = true := by
  decide +kernel
def t224937 : CertTree := (.branch false t228032 [(4,t228033),(7,t228034)])
theorem t224937_ok : checkTreeNode 11 72 15 [3,10,1,8,0,5,7,0,4,2] [] [] t224937 = true := by
  dsimp only [t224937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228032_ok,t228033_ok,t228034_ok]
  decide +kernel
def t224936 : CertTree := (.conflictDup 0 4 7 10)
theorem t224936_ok : checkTreeNode 11 72 15 [3,9,1,7,0,5,11,14,4,2] [] [] t224936 = true := by
  decide +kernel
def t224935 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t224935_ok : checkTreeNode 11 72 15 [3,9,1,7,14,5,11,0,4,2] [] [] t224935 = true := by
  decide +kernel
def t224934 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t224934_ok : checkTreeNode 11 72 15 [3,9,1,7,0,5,11,0,4,2] [14] [] t224934 = true := by
  decide +kernel
def t224933 : CertTree := (.branch false t228030 [(3,t228031)])
theorem t224933_ok : checkTreeNode 11 72 15 [3,8,1,0,5,13,7,10,4,2] [] [] t224933 = true := by
  dsimp only [t224933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228030_ok,t228031_ok]
  decide +kernel
def t224932 : CertTree := (.branch false t228028 [(3,t228029)])
theorem t224932_ok : checkTreeNode 11 72 15 [3,7,1,0,5,9,12,13,4,2] [] [] t224932 = true := by
  dsimp only [t224932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228028_ok,t228029_ok]
  decide +kernel
def t224927 : CertTree := (.conflictDup 4 6 7 10)
theorem t224927_ok : checkTreeNode 11 72 15 [3,8,1,0,14,6,4,13,5,2] [] [] t224927 = true := by
  decide +kernel
def t224926 : CertTree := (.conflictDup 1 4 5 8)
theorem t224926_ok : checkTreeNode 11 72 15 [3,8,1,14,0,6,4,13,5,2] [] [] t224926 = true := by
  decide +kernel
def t224925 : CertTree := (.dual 1 [] [])
theorem t224925_ok : checkTreeNode 11 72 15 [3,8,1,0,0,6,4,13,5,2] [14] [] t224925 = true := by
  decide +kernel
def t224924 : CertTree := (.conflictDup 4 6 7 9)
theorem t224924_ok : checkTreeNode 11 72 15 [3,8,1,0,13,6,4,14,5,2] [] [] t224924 = true := by
  decide +kernel
def t224923 : CertTree := (.conflictDup 1 4 4 7)
theorem t224923_ok : checkTreeNode 11 72 15 [3,8,1,14,13,6,4,0,5,2] [] [] t224923 = true := by
  decide +kernel
def t224922 : CertTree := (.dual 1 [(1,p 0x84202106)] [])
theorem t224922_ok : checkTreeNode 11 72 15 [3,8,1,0,13,6,4,0,5,2] [14] [] t224922 = true := by
  decide +kernel
def t218066 : CertTree := (.advance 0 3 t224937)
theorem t218066_ok : checkTreeNode 11 72 14 [3,10,1,8,0,5,7,0,4,2] [] [] t218066 = true := by
  dsimp only [t218066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224937_ok]
  decide +kernel
def t218065 : CertTree := (.branch false t224934 [(4,t224935),(7,t224936)])
theorem t218065_ok : checkTreeNode 11 72 14 [3,9,1,7,0,5,11,0,4,2] [] [] t218065 = true := by
  dsimp only [t218065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224934_ok,t224935_ok,t224936_ok]
  decide +kernel
def t218064 : CertTree := (.advance 7 9 t224933)
theorem t218064_ok : checkTreeNode 11 72 14 [3,8,1,0,5,13,7,10,4,2] [] [] t218064 = true := by
  dsimp only [t218064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224933_ok]
  decide +kernel
def t218063 : CertTree := (.conflictDup 2 4 7 9)
theorem t218063_ok : checkTreeNode 11 72 14 [3,8,1,13,5,0,7,10,4,2] [] [] t218063 = true := by
  decide +kernel
def t218062 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t218062_ok : checkTreeNode 11 72 14 [3,8,1,0,5,0,7,10,4,2] [13] [] t218062 = true := by
  decide +kernel
def t218061 : CertTree := (.conflictDup 5 7 7 9)
theorem t218061_ok : checkTreeNode 11 72 14 [3,8,1,0,5,10,7,13,4,2] [] [] t218061 = true := by
  decide +kernel
def t218060 : CertTree := (.conflictDup 1 4 4 7)
theorem t218060_ok : checkTreeNode 11 72 14 [3,8,1,13,5,10,7,0,4,2] [] [] t218060 = true := by
  decide +kernel
def t218059 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t218059_ok : checkTreeNode 11 72 14 [3,8,1,0,5,10,7,0,4,2] [13] [] t218059 = true := by
  decide +kernel
def t218058 : CertTree := (.conflictDup 4 6 7 10)
theorem t218058_ok : checkTreeNode 11 72 14 [3,7,1,0,5,13,9,12,4,2] [] [] t218058 = true := by
  decide +kernel
def t218057 : CertTree := (.conflictDup 3 5 7 10)
theorem t218057_ok : checkTreeNode 11 72 14 [3,7,1,13,5,0,9,12,4,2] [] [] t218057 = true := by
  decide +kernel
def t218056 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t218056_ok : checkTreeNode 11 72 14 [3,7,1,0,5,0,9,12,4,2] [13] [] t218056 = true := by
  decide +kernel
def t218055 : CertTree := (.conflictDup 4 6 7 9)
theorem t218055_ok : checkTreeNode 11 72 14 [3,7,1,0,5,12,9,13,4,2] [] [] t218055 = true := by
  decide +kernel
def t218054 : CertTree := (.conflictDup 1 4 5 7)
theorem t218054_ok : checkTreeNode 11 72 14 [3,7,1,13,5,12,9,0,4,2] [] [] t218054 = true := by
  decide +kernel
def t218053 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t218053_ok : checkTreeNode 11 72 14 [3,7,1,0,5,12,9,0,4,2] [13] [] t218053 = true := by
  decide +kernel
def t218052 : CertTree := (.advance 4 6 t224932)
theorem t218052_ok : checkTreeNode 11 72 14 [3,7,1,0,5,9,12,13,4,2] [] [] t218052 = true := by
  dsimp only [t218052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224932_ok]
  decide +kernel
def t218051 : CertTree := (.conflictDup 1 4 5 7)
theorem t218051_ok : checkTreeNode 11 72 14 [3,7,1,13,5,9,12,0,4,2] [] [] t218051 = true := by
  decide +kernel
def t218050 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t218050_ok : checkTreeNode 11 72 14 [3,7,1,0,5,9,12,0,4,2] [13] [] t218050 = true := by
  decide +kernel
def t218036 : CertTree := (.conflictDup 1 4 7 10)
theorem t218036_ok : checkTreeNode 11 72 14 [3,11,1,8,0,6,4,13,5,2] [] [] t218036 = true := by
  decide +kernel
def t218035 : CertTree := (.conflictDup 0 4 4 7)
theorem t218035_ok : checkTreeNode 11 72 14 [3,11,1,8,13,6,4,0,5,2] [] [] t218035 = true := by
  decide +kernel
def t218034 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218034_ok : checkTreeNode 11 72 14 [3,11,1,8,0,6,4,0,5,2] [13] [] t218034 = true := by
  decide +kernel
def t218033 : CertTree := (.branch false t224925 [(3,t224926),(4,t224927)])
theorem t218033_ok : checkTreeNode 11 72 14 [3,8,1,0,0,6,4,13,5,2] [] [] t218033 = true := by
  dsimp only [t218033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224925_ok,t224926_ok,t224927_ok]
  decide +kernel
def t218032 : CertTree := (.branch false t224922 [(3,t224923),(7,t224924)])
theorem t218032_ok : checkTreeNode 11 72 14 [3,8,1,0,13,6,4,0,5,2] [] [] t218032 = true := by
  dsimp only [t218032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224922_ok,t224923_ok,t224924_ok]
  decide +kernel
def t218031 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t218031_ok : checkTreeNode 11 72 14 [3,8,1,13,0,6,4,0,5,2] [] [] t218031 = true := by
  decide +kernel
def t218030 : CertTree := (.dual 2 [(1,p 0x5922106)] [])
theorem t218030_ok : checkTreeNode 11 72 14 [3,8,1,0,0,6,4,0,5,2] [13] [] t218030 = true := by
  decide +kernel
def t218029 : CertTree := (.conflictDup 5 7 7 10)
theorem t218029_ok : checkTreeNode 11 72 14 [3,8,1,0,6,13,4,10,5,2] [] [] t218029 = true := by
  decide +kernel
def t218028 : CertTree := (.conflictDup 3 5 6 9)
theorem t218028_ok : checkTreeNode 11 72 14 [3,8,1,13,6,0,4,10,5,2] [] [] t218028 = true := by
  decide +kernel
def t218027 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t218027_ok : checkTreeNode 11 72 14 [3,8,1,0,6,0,4,10,5,2] [13] [] t218027 = true := by
  decide +kernel
def t218026 : CertTree := (.conflictDup 4 7 7 10)
theorem t218026_ok : checkTreeNode 11 72 14 [3,8,1,0,6,10,4,13,5,2] [] [] t218026 = true := by
  decide +kernel
def t218025 : CertTree := (.conflictDup 2 4 5 7)
theorem t218025_ok : checkTreeNode 11 72 14 [3,8,1,13,6,10,4,0,5,2] [] [] t218025 = true := by
  decide +kernel
def t218024 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t218024_ok : checkTreeNode 11 72 14 [3,8,1,0,6,10,4,0,5,2] [13] [] t218024 = true := by
  decide +kernel
def t203705 : CertTree := (.conflictDup 3 6 6 9)
theorem t203705_ok : checkTreeNode 11 72 13 [3,0,1,8,10,5,12,7,4,2] [] [] t203705 = true := by
  decide +kernel
def t203704 : CertTree := (.conflictDup 1 3 7 10)
theorem t203704_ok : checkTreeNode 11 72 13 [3,12,1,8,10,5,0,7,4,2] [] [] t203704 = true := by
  decide +kernel
def t203703 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t203703_ok : checkTreeNode 11 72 13 [3,0,1,8,10,5,0,7,4,2] [12] [] t203703 = true := by
  decide +kernel
def t203702 : CertTree := (.advance 0 2 t218066)
theorem t203702_ok : checkTreeNode 11 72 13 [3,10,1,8,0,5,7,0,4,2] [] [] t203702 = true := by
  dsimp only [t203702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218066_ok]
  decide +kernel
def t203701 : CertTree := (.advance 0 3 t218065)
theorem t203701_ok : checkTreeNode 11 72 13 [3,9,1,7,0,5,11,0,4,2] [] [] t203701 = true := by
  dsimp only [t203701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218065_ok]
  decide +kernel
def t203700 : CertTree := (.branch false t218062 [(3,t218063),(5,t218064)])
theorem t203700_ok : checkTreeNode 11 72 13 [3,8,1,0,5,0,7,10,4,2] [] [] t203700 = true := by
  dsimp only [t203700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218062_ok,t218063_ok,t218064_ok]
  decide +kernel
def t203699 : CertTree := (.branch false t218059 [(3,t218060),(7,t218061)])
theorem t203699_ok : checkTreeNode 11 72 13 [3,8,1,0,5,10,7,0,4,2] [] [] t203699 = true := by
  dsimp only [t203699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218059_ok,t218060_ok,t218061_ok]
  decide +kernel
def t203698 : CertTree := (.branch false t218056 [(3,t218057),(5,t218058)])
theorem t203698_ok : checkTreeNode 11 72 13 [3,7,1,0,5,0,9,12,4,2] [] [] t203698 = true := by
  dsimp only [t203698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218056_ok,t218057_ok,t218058_ok]
  decide +kernel
def t203697 : CertTree := (.branch false t218053 [(3,t218054),(7,t218055)])
theorem t203697_ok : checkTreeNode 11 72 13 [3,7,1,0,5,12,9,0,4,2] [] [] t203697 = true := by
  dsimp only [t203697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218053_ok,t218054_ok,t218055_ok]
  decide +kernel
def t203696 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t203696_ok : checkTreeNode 11 72 13 [3,7,1,12,5,0,9,0,4,2] [] [] t203696 = true := by
  decide +kernel
def t203695 : CertTree := (.dual 2 [(1,p 0x4a1018c6122106)] [])
theorem t203695_ok : checkTreeNode 11 72 13 [3,7,1,0,5,0,9,0,4,2] [12] [] t203695 = true := by
  decide +kernel
def t203694 : CertTree := (.dual 2 [(1,p 0x1ce7122106)] [])
theorem t203694_ok : checkTreeNode 11 72 13 [3,7,1,0,5,9,0,12,4,2] [] [] t203694 = true := by
  decide +kernel
def t203693 : CertTree := (.branch false t218050 [(3,t218051),(7,t218052)])
theorem t203693_ok : checkTreeNode 11 72 13 [3,7,1,0,5,9,12,0,4,2] [] [] t203693 = true := by
  dsimp only [t203693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218050_ok,t218051_ok,t218052_ok]
  decide +kernel
def t203692 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t203692_ok : checkTreeNode 11 72 13 [3,7,1,12,5,9,0,0,4,2] [] [] t203692 = true := by
  decide +kernel
def t203691 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t203691_ok : checkTreeNode 11 72 13 [3,7,1,0,5,9,0,0,4,2] [12] [] t203691 = true := by
  decide +kernel
def t203666 : CertTree := (.conflictDup 3 5 7 10)
theorem t203666_ok : checkTreeNode 11 72 13 [3,0,1,8,11,6,4,12,5,2] [] [] t203666 = true := by
  decide +kernel
def t203665 : CertTree := (.conflictDup 1 4 4 7)
theorem t203665_ok : checkTreeNode 11 72 13 [3,12,1,8,11,6,4,0,5,2] [] [] t203665 = true := by
  decide +kernel
def t203664 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t203664_ok : checkTreeNode 11 72 13 [3,0,1,8,11,6,4,0,5,2] [12] [] t203664 = true := by
  decide +kernel
def t203663 : CertTree := (.branch false t218034 [(4,t218035),(7,t218036)])
theorem t203663_ok : checkTreeNode 11 72 13 [3,11,1,8,0,6,4,0,5,2] [] [] t203663 = true := by
  dsimp only [t203663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218034_ok,t218035_ok,t218036_ok]
  decide +kernel
def t203662 : CertTree := (.branch false t218030 [(3,t218031),(4,t218032),(7,t218033)])
theorem t203662_ok : checkTreeNode 11 72 13 [3,8,1,0,0,6,4,0,5,2] [] [] t203662 = true := by
  dsimp only [t203662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218030_ok,t218031_ok,t218032_ok,t218033_ok]
  decide +kernel
def t203661 : CertTree := (.branch false t218027 [(3,t218028),(5,t218029)])
theorem t203661_ok : checkTreeNode 11 72 13 [3,8,1,0,6,0,4,10,5,2] [] [] t203661 = true := by
  dsimp only [t203661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218027_ok,t218028_ok,t218029_ok]
  decide +kernel
def t203660 : CertTree := (.branch false t218024 [(3,t218025),(7,t218026)])
theorem t203660_ok : checkTreeNode 11 72 13 [3,8,1,0,6,10,4,0,5,2] [] [] t203660 = true := by
  dsimp only [t203660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218024_ok,t218025_ok,t218026_ok]
  decide +kernel
def t177794 : CertTree := (.branch false t203703 [(1,t203704),(6,t203705)])
theorem t177794_ok : checkTreeNode 11 72 12 [3,0,1,8,10,5,0,7,4,2] [] [] t177794 = true := by
  dsimp only [t177794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203703_ok,t203704_ok,t203705_ok]
  decide +kernel
def t177793 : CertTree := (.conflictDup 3 5 7 10)
theorem t177793_ok : checkTreeNode 11 72 12 [3,0,1,9,8,5,7,11,4,2] [] [] t177793 = true := by
  decide +kernel
def t177792 : CertTree := (.conflictDup 1 3 5 7)
theorem t177792_ok : checkTreeNode 11 72 12 [3,11,1,9,8,5,7,0,4,2] [] [] t177792 = true := by
  decide +kernel
def t177791 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177791_ok : checkTreeNode 11 72 12 [3,0,1,9,8,5,7,0,4,2] [11] [] t177791 = true := by
  decide +kernel
def t177790 : CertTree := (.conflictDup 4 6 7 10)
theorem t177790_ok : checkTreeNode 11 72 12 [3,0,1,8,11,5,7,10,4,2] [] [] t177790 = true := by
  decide +kernel
def t177789 : CertTree := (.conflictDup 0 2 7 9)
theorem t177789_ok : checkTreeNode 11 72 12 [3,11,1,8,0,5,7,10,4,2] [] [] t177789 = true := by
  decide +kernel
def t177788 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177788_ok : checkTreeNode 11 72 12 [3,0,1,8,0,5,7,10,4,2] [11] [] t177788 = true := by
  decide +kernel
def t177787 : CertTree := (.conflictDup 4 6 7 9)
theorem t177787_ok : checkTreeNode 11 72 12 [3,0,1,8,10,5,7,11,4,2] [] [] t177787 = true := by
  decide +kernel
def t177786 : CertTree := (.conflictDup 1 3 5 7)
theorem t177786_ok : checkTreeNode 11 72 12 [3,11,1,8,10,5,7,0,4,2] [] [] t177786 = true := by
  decide +kernel
def t177785 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177785_ok : checkTreeNode 11 72 12 [3,0,1,8,10,5,7,0,4,2] [11] [] t177785 = true := by
  decide +kernel
def t177784 : CertTree := (.advance 5 7 t203702)
theorem t177784_ok : checkTreeNode 11 72 12 [3,10,1,8,0,5,7,0,4,2] [] [] t177784 = true := by
  dsimp only [t177784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203702_ok]
  decide +kernel
def t177783 : CertTree := (.conflictDup 2 5 7 10)
theorem t177783_ok : checkTreeNode 11 72 12 [3,0,1,9,7,5,8,11,4,2] [] [] t177783 = true := by
  decide +kernel
def t177782 : CertTree := (.conflictDup 1 3 4 6)
theorem t177782_ok : checkTreeNode 11 72 12 [3,11,1,9,7,5,8,0,4,2] [] [] t177782 = true := by
  decide +kernel
def t177781 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177781_ok : checkTreeNode 11 72 12 [3,0,1,9,7,5,8,0,4,2] [11] [] t177781 = true := by
  decide +kernel
def t177780 : CertTree := (.conflictDup 3 5 7 10)
theorem t177780_ok : checkTreeNode 11 72 12 [3,0,1,7,10,5,9,11,4,2] [] [] t177780 = true := by
  decide +kernel
def t177779 : CertTree := (.conflictDup 0 2 5 7)
theorem t177779_ok : checkTreeNode 11 72 12 [3,11,1,7,10,5,9,0,4,2] [] [] t177779 = true := by
  decide +kernel
def t177778 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177778_ok : checkTreeNode 11 72 12 [3,0,1,7,10,5,9,0,4,2] [11] [] t177778 = true := by
  decide +kernel
def t177777 : CertTree := (.conflictDup 2 5 7 10)
theorem t177777_ok : checkTreeNode 11 72 12 [3,0,1,7,9,5,10,11,4,2] [] [] t177777 = true := by
  decide +kernel
def t177776 : CertTree := (.conflictDup 0 3 5 7)
theorem t177776_ok : checkTreeNode 11 72 12 [3,11,1,7,9,5,10,0,4,2] [] [] t177776 = true := by
  decide +kernel
def t177775 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177775_ok : checkTreeNode 11 72 12 [3,0,1,7,9,5,10,0,4,2] [11] [] t177775 = true := by
  decide +kernel
def t177774 : CertTree := (.conflictDup 1 4 7 10)
theorem t177774_ok : checkTreeNode 11 72 12 [3,9,1,7,0,5,0,11,4,2] [] [] t177774 = true := by
  decide +kernel
def t177773 : CertTree := (.advance 0 2 t203701)
theorem t177773_ok : checkTreeNode 11 72 12 [3,9,1,7,0,5,11,0,4,2] [] [] t177773 = true := by
  dsimp only [t177773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203701_ok]
  decide +kernel
def t177772 : CertTree := (.dual 2 [(1,p 0x89e39cc),(1,p 0x4210)] [])
theorem t177772_ok : checkTreeNode 11 72 12 [3,9,1,7,11,5,0,0,4,2] [] [] t177772 = true := by
  decide +kernel
def t177771 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t177771_ok : checkTreeNode 11 72 12 [3,9,1,7,0,5,0,0,4,2] [11] [] t177771 = true := by
  decide +kernel
def t177770 : CertTree := (.conflictDup 5 7 7 10)
theorem t177770_ok : checkTreeNode 11 72 12 [3,0,1,8,5,10,7,11,4,2] [] [] t177770 = true := by
  decide +kernel
def t177769 : CertTree := (.conflictDup 0 3 4 6)
theorem t177769_ok : checkTreeNode 11 72 12 [3,11,1,8,5,10,7,0,4,2] [] [] t177769 = true := by
  decide +kernel
def t177768 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177768_ok : checkTreeNode 11 72 12 [3,0,1,8,5,10,7,0,4,2] [11] [] t177768 = true := by
  decide +kernel
def t177767 : CertTree := (.advance 0 3 t203700)
theorem t177767_ok : checkTreeNode 11 72 12 [3,8,1,0,5,0,7,10,4,2] [] [] t177767 = true := by
  dsimp only [t177767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203700_ok]
  decide +kernel
def t177766 : CertTree := (.advance 0 3 t203699)
theorem t177766_ok : checkTreeNode 11 72 12 [3,8,1,0,5,10,7,0,4,2] [] [] t177766 = true := by
  dsimp only [t177766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203699_ok]
  decide +kernel
def t177765 : CertTree := (.conflictDup 5 7 7 10)
theorem t177765_ok : checkTreeNode 11 72 12 [3,0,1,8,5,7,10,11,4,2] [] [] t177765 = true := by
  decide +kernel
def t177764 : CertTree := (.conflictDup 1 3 4 6)
theorem t177764_ok : checkTreeNode 11 72 12 [3,11,1,8,5,7,10,0,4,2] [] [] t177764 = true := by
  decide +kernel
def t177763 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177763_ok : checkTreeNode 11 72 12 [3,0,1,8,5,7,10,0,4,2] [11] [] t177763 = true := by
  decide +kernel
def t177762 : CertTree := (.conflictDup 4 6 7 10)
theorem t177762_ok : checkTreeNode 11 72 12 [3,0,1,7,5,11,9,10,4,2] [] [] t177762 = true := by
  decide +kernel
def t177761 : CertTree := (.conflictDup 0 2 7 9)
theorem t177761_ok : checkTreeNode 11 72 12 [3,11,1,7,5,0,9,10,4,2] [] [] t177761 = true := by
  decide +kernel
def t177760 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t177760_ok : checkTreeNode 11 72 12 [3,0,1,7,5,0,9,10,4,2] [11] [] t177760 = true := by
  decide +kernel
def t177759 : CertTree := (.conflictDup 4 6 7 9)
theorem t177759_ok : checkTreeNode 11 72 12 [3,0,1,7,5,10,9,11,4,2] [] [] t177759 = true := by
  decide +kernel
def t177758 : CertTree := (.conflictDup 1 4 5 7)
theorem t177758_ok : checkTreeNode 11 72 12 [3,11,1,7,5,10,9,0,4,2] [] [] t177758 = true := by
  decide +kernel
def t177757 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177757_ok : checkTreeNode 11 72 12 [3,0,1,7,5,10,9,0,4,2] [11] [] t177757 = true := by
  decide +kernel
def t177756 : CertTree := (.conflictDup 3 6 6 8)
theorem t177756_ok : checkTreeNode 11 72 12 [3,0,1,7,5,9,10,11,4,2] [] [] t177756 = true := by
  decide +kernel
def t177755 : CertTree := (.conflictDup 1 4 5 7)
theorem t177755_ok : checkTreeNode 11 72 12 [3,11,1,7,5,9,10,0,4,2] [] [] t177755 = true := by
  decide +kernel
def t177754 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177754_ok : checkTreeNode 11 72 12 [3,0,1,7,5,9,10,0,4,2] [11] [] t177754 = true := by
  decide +kernel
def t177753 : CertTree := (.branch false t203695 [(3,t203696),(5,t203697),(7,t203698)])
theorem t177753_ok : checkTreeNode 11 72 12 [3,7,1,0,5,0,9,0,4,2] [] [] t177753 = true := by
  dsimp only [t177753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203695_ok,t203696_ok,t203697_ok,t203698_ok]
  decide +kernel
def t177752 : CertTree := (.branch false t203691 [(3,t203692),(6,t203693),(7,t203694)])
theorem t177752_ok : checkTreeNode 11 72 12 [3,7,1,0,5,9,0,0,4,2] [] [] t177752 = true := by
  dsimp only [t177752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203691_ok,t203692_ok,t203693_ok,t203694_ok]
  decide +kernel
def t177722 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t177722_ok : checkTreeNode 11 72 12 [3,0,1,8,0,6,4,11,5,2] [] [] t177722 = true := by
  decide +kernel
def t177721 : CertTree := (.branch false t203664 [(1,t203665),(7,t203666)])
theorem t177721_ok : checkTreeNode 11 72 12 [3,0,1,8,11,6,4,0,5,2] [] [] t177721 = true := by
  dsimp only [t177721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203664_ok,t203665_ok,t203666_ok]
  decide +kernel
def t177720 : CertTree := (.advance 1 3 t203663)
theorem t177720_ok : checkTreeNode 11 72 12 [3,11,1,8,0,6,4,0,5,2] [] [] t177720 = true := by
  dsimp only [t177720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203663_ok]
  decide +kernel
def t177719 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177719_ok : checkTreeNode 11 72 12 [3,0,1,8,0,6,4,0,5,2] [11] [] t177719 = true := by
  decide +kernel
def t177718 : CertTree := (.advance 0 3 t203662)
theorem t177718_ok : checkTreeNode 11 72 12 [3,8,1,0,0,6,4,0,5,2] [] [] t177718 = true := by
  dsimp only [t177718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203662_ok]
  decide +kernel
def t177717 : CertTree := (.advance 0 3 t203661)
theorem t177717_ok : checkTreeNode 11 72 12 [3,8,1,0,6,0,4,10,5,2] [] [] t177717 = true := by
  dsimp only [t177717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203661_ok]
  decide +kernel
def t177716 : CertTree := (.advance 0 3 t203660)
theorem t177716_ok : checkTreeNode 11 72 12 [3,8,1,0,6,10,4,0,5,2] [] [] t177716 = true := by
  dsimp only [t177716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203660_ok]
  decide +kernel
def t143667 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t143667_ok : checkTreeNode 11 72 11 [3,0,1,8,0,5,10,7,4,2] [] [] t143667 = true := by
  decide +kernel
def t143666 : CertTree := (.advance 7 9 t177794)
theorem t143666_ok : checkTreeNode 11 72 11 [3,0,1,8,10,5,0,7,4,2] [] [] t143666 = true := by
  dsimp only [t143666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177794_ok]
  decide +kernel
def t143665 : CertTree := (.conflictDup 0 2 7 10)
theorem t143665_ok : checkTreeNode 11 72 11 [3,10,1,8,0,5,0,7,4,2] [] [] t143665 = true := by
  decide +kernel
def t143664 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143664_ok : checkTreeNode 11 72 11 [3,0,1,8,0,5,0,7,4,2] [10] [] t143664 = true := by
  decide +kernel
def t143663 : CertTree := (.branch false t177791 [(1,t177792),(7,t177793)])
theorem t143663_ok : checkTreeNode 11 72 11 [3,0,1,9,8,5,7,0,4,2] [] [] t143663 = true := by
  dsimp only [t143663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177791_ok,t177792_ok,t177793_ok]
  decide +kernel
def t143662 : CertTree := (.branch false t177788 [(1,t177789),(4,t177790)])
theorem t143662_ok : checkTreeNode 11 72 11 [3,0,1,8,0,5,7,10,4,2] [] [] t143662 = true := by
  dsimp only [t143662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177788_ok,t177789_ok,t177790_ok]
  decide +kernel
def t143661 : CertTree := (.branch false t177785 [(1,t177786),(7,t177787)])
theorem t143661_ok : checkTreeNode 11 72 11 [3,0,1,8,10,5,7,0,4,2] [] [] t143661 = true := by
  dsimp only [t143661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177785_ok,t177786_ok,t177787_ok]
  decide +kernel
def t143660 : CertTree := (.advance 1 3 t177784)
theorem t143660_ok : checkTreeNode 11 72 11 [3,10,1,8,0,5,7,0,4,2] [] [] t143660 = true := by
  dsimp only [t143660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177784_ok]
  decide +kernel
def t143659 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143659_ok : checkTreeNode 11 72 11 [3,0,1,8,0,5,7,0,4,2] [10] [] t143659 = true := by
  decide +kernel
def t143658 : CertTree := (.branch false t177781 [(1,t177782),(7,t177783)])
theorem t143658_ok : checkTreeNode 11 72 11 [3,0,1,9,7,5,8,0,4,2] [] [] t143658 = true := by
  dsimp only [t143658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177781_ok,t177782_ok,t177783_ok]
  decide +kernel
def t143657 : CertTree := (.conflictDup 2 5 7 10)
theorem t143657_ok : checkTreeNode 11 72 11 [3,0,1,8,7,5,0,10,4,2] [] [] t143657 = true := by
  decide +kernel
def t143656 : CertTree := (.conflictDup 3 5 5 7)
theorem t143656_ok : checkTreeNode 11 72 11 [3,0,1,8,7,5,10,0,4,2] [] [] t143656 = true := by
  decide +kernel
def t143655 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t143655_ok : checkTreeNode 11 72 11 [3,10,1,8,7,5,0,0,4,2] [] [] t143655 = true := by
  decide +kernel
def t143654 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143654_ok : checkTreeNode 11 72 11 [3,0,1,8,7,5,0,0,4,2] [10] [] t143654 = true := by
  decide +kernel
def t143653 : CertTree := (.conflictDup 5 7 7 10)
theorem t143653_ok : checkTreeNode 11 72 11 [3,0,1,7,0,5,10,9,4,2] [] [] t143653 = true := by
  decide +kernel
def t143652 : CertTree := (.conflictDup 4 6 7 10)
theorem t143652_ok : checkTreeNode 11 72 11 [3,0,1,7,10,5,0,9,4,2] [] [] t143652 = true := by
  decide +kernel
def t143651 : CertTree := (.conflictDup 0 2 7 9)
theorem t143651_ok : checkTreeNode 11 72 11 [3,10,1,7,0,5,0,9,4,2] [] [] t143651 = true := by
  decide +kernel
def t143650 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143650_ok : checkTreeNode 11 72 11 [3,0,1,7,0,5,0,9,4,2] [10] [] t143650 = true := by
  decide +kernel
def t143649 : CertTree := (.conflictDup 5 7 7 9)
theorem t143649_ok : checkTreeNode 11 72 11 [3,0,1,7,0,5,9,10,4,2] [] [] t143649 = true := by
  decide +kernel
def t143648 : CertTree := (.branch false t177778 [(1,t177779),(7,t177780)])
theorem t143648_ok : checkTreeNode 11 72 11 [3,0,1,7,10,5,9,0,4,2] [] [] t143648 = true := by
  dsimp only [t143648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177778_ok,t177779_ok,t177780_ok]
  decide +kernel
def t143647 : CertTree := (.conflictDup 0 3 5 7)
theorem t143647_ok : checkTreeNode 11 72 11 [3,10,1,7,0,5,9,0,4,2] [] [] t143647 = true := by
  decide +kernel
def t143646 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143646_ok : checkTreeNode 11 72 11 [3,0,1,7,0,5,9,0,4,2] [10] [] t143646 = true := by
  decide +kernel
def t143645 : CertTree := (.conflictDup 3 5 7 10)
theorem t143645_ok : checkTreeNode 11 72 11 [3,0,1,7,9,5,0,10,4,2] [] [] t143645 = true := by
  decide +kernel
def t143644 : CertTree := (.branch false t177775 [(1,t177776),(7,t177777)])
theorem t143644_ok : checkTreeNode 11 72 11 [3,0,1,7,9,5,10,0,4,2] [] [] t143644 = true := by
  dsimp only [t143644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177775_ok,t177776_ok,t177777_ok]
  decide +kernel
def t143643 : CertTree := (.conflictDup 0 3 4 6)
theorem t143643_ok : checkTreeNode 11 72 11 [3,10,1,7,9,5,0,0,4,2] [] [] t143643 = true := by
  decide +kernel
def t143642 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143642_ok : checkTreeNode 11 72 11 [3,0,1,7,9,5,0,0,4,2] [10] [] t143642 = true := by
  decide +kernel
def t143641 : CertTree := (.branch false t177771 [(4,t177772),(6,t177773),(7,t177774)])
theorem t143641_ok : checkTreeNode 11 72 11 [3,9,1,7,0,5,0,0,4,2] [] [] t143641 = true := by
  dsimp only [t143641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177771_ok,t177772_ok,t177773_ok,t177774_ok]
  decide +kernel
def t143640 : CertTree := (.conflictDup 2 5 7 9)
theorem t143640_ok : checkTreeNode 11 72 11 [3,0,1,8,5,0,7,10,4,2] [] [] t143640 = true := by
  decide +kernel
def t143639 : CertTree := (.branch false t177768 [(1,t177769),(7,t177770)])
theorem t143639_ok : checkTreeNode 11 72 11 [3,0,1,8,5,10,7,0,4,2] [] [] t143639 = true := by
  dsimp only [t143639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177768_ok,t177769_ok,t177770_ok]
  decide +kernel
def t143638 : CertTree := (.conflictDup 0 2 3 5)
theorem t143638_ok : checkTreeNode 11 72 11 [3,10,1,8,5,0,7,0,4,2] [] [] t143638 = true := by
  decide +kernel
def t143637 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143637_ok : checkTreeNode 11 72 11 [3,0,1,8,5,0,7,0,4,2] [10] [] t143637 = true := by
  decide +kernel
def t143636 : CertTree := (.advance 0 2 t177767)
theorem t143636_ok : checkTreeNode 11 72 11 [3,8,1,0,5,0,7,10,4,2] [] [] t143636 = true := by
  dsimp only [t143636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177767_ok]
  decide +kernel
def t143635 : CertTree := (.advance 0 2 t177766)
theorem t143635_ok : checkTreeNode 11 72 11 [3,8,1,0,5,10,7,0,4,2] [] [] t143635 = true := by
  dsimp only [t143635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177766_ok]
  decide +kernel
def t143634 : CertTree := (.conflictDup 0 2 2 4)
theorem t143634_ok : checkTreeNode 11 72 11 [3,8,1,10,5,0,7,0,4,2] [] [] t143634 = true := by
  decide +kernel
def t143633 : CertTree := (.dual 3 [(1,p 0x14840f18c5162106)] [])
theorem t143633_ok : checkTreeNode 11 72 11 [3,8,1,0,5,0,7,0,4,2] [10] [] t143633 = true := by
  decide +kernel
def t143632 : CertTree := (.conflictDup 2 5 7 9)
theorem t143632_ok : checkTreeNode 11 72 11 [3,0,1,8,5,7,0,10,4,2] [] [] t143632 = true := by
  decide +kernel
def t143631 : CertTree := (.branch false t177763 [(1,t177764),(7,t177765)])
theorem t143631_ok : checkTreeNode 11 72 11 [3,0,1,8,5,7,10,0,4,2] [] [] t143631 = true := by
  dsimp only [t143631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177763_ok,t177764_ok,t177765_ok]
  decide +kernel
def t143630 : CertTree := (.conflictDup 0 2 3 5)
theorem t143630_ok : checkTreeNode 11 72 11 [3,10,1,8,5,7,0,0,4,2] [] [] t143630 = true := by
  decide +kernel
def t143629 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143629_ok : checkTreeNode 11 72 11 [3,0,1,8,5,7,0,0,4,2] [10] [] t143629 = true := by
  decide +kernel
def t143628 : CertTree := (.branch false t177760 [(1,t177761),(5,t177762)])
theorem t143628_ok : checkTreeNode 11 72 11 [3,0,1,7,5,0,9,10,4,2] [] [] t143628 = true := by
  dsimp only [t143628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177760_ok,t177761_ok,t177762_ok]
  decide +kernel
def t143627 : CertTree := (.branch false t177757 [(1,t177758),(7,t177759)])
theorem t143627_ok : checkTreeNode 11 72 11 [3,0,1,7,5,10,9,0,4,2] [] [] t143627 = true := by
  dsimp only [t143627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177757_ok,t177758_ok,t177759_ok]
  decide +kernel
def t143626 : CertTree := (.conflictDup 0 2 2 5)
theorem t143626_ok : checkTreeNode 11 72 11 [3,10,1,7,5,0,9,0,4,2] [] [] t143626 = true := by
  decide +kernel
def t143625 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143625_ok : checkTreeNode 11 72 11 [3,0,1,7,5,0,9,0,4,2] [10] [] t143625 = true := by
  decide +kernel
def t143624 : CertTree := (.conflictDup 4 6 7 9)
theorem t143624_ok : checkTreeNode 11 72 11 [3,0,1,7,5,9,0,10,4,2] [] [] t143624 = true := by
  decide +kernel
def t143623 : CertTree := (.branch false t177754 [(1,t177755),(7,t177756)])
theorem t143623_ok : checkTreeNode 11 72 11 [3,0,1,7,5,9,10,0,4,2] [] [] t143623 = true := by
  dsimp only [t143623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177754_ok,t177755_ok,t177756_ok]
  decide +kernel
def t143622 : CertTree := (.conflictDup 0 3 4 6)
theorem t143622_ok : checkTreeNode 11 72 11 [3,10,1,7,5,9,0,0,4,2] [] [] t143622 = true := by
  decide +kernel
def t143621 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143621_ok : checkTreeNode 11 72 11 [3,0,1,7,5,9,0,0,4,2] [10] [] t143621 = true := by
  decide +kernel
def t143620 : CertTree := (.advance 0 3 t177753)
theorem t143620_ok : checkTreeNode 11 72 11 [3,7,1,0,5,0,9,0,4,2] [] [] t143620 = true := by
  dsimp only [t143620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177753_ok]
  decide +kernel
def t143619 : CertTree := (.advance 0 3 t177752)
theorem t143619_ok : checkTreeNode 11 72 11 [3,7,1,0,5,9,0,0,4,2] [] [] t143619 = true := by
  dsimp only [t143619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177752_ok]
  decide +kernel
def t143596 : CertTree := (.branch false t177719 [(1,t177720),(4,t177721),(7,t177722)])
theorem t143596_ok : checkTreeNode 11 72 11 [3,0,1,8,0,6,4,0,5,2] [] [] t143596 = true := by
  dsimp only [t143596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177719_ok,t177720_ok,t177721_ok,t177722_ok]
  decide +kernel
def t143595 : CertTree := (.advance 0 2 t177718)
theorem t143595_ok : checkTreeNode 11 72 11 [3,8,1,0,0,6,4,0,5,2] [] [] t143595 = true := by
  dsimp only [t143595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177718_ok]
  decide +kernel
def t143594 : CertTree := (.conflictDup 2 5 7 9)
theorem t143594_ok : checkTreeNode 11 72 11 [3,0,1,8,6,0,4,10,5,2] [] [] t143594 = true := by
  decide +kernel
def t143593 : CertTree := (.conflictDup 3 5 5 7)
theorem t143593_ok : checkTreeNode 11 72 11 [3,0,1,8,6,10,4,0,5,2] [] [] t143593 = true := by
  decide +kernel
def t143592 : CertTree := (.conflictDup 0 3 3 5)
theorem t143592_ok : checkTreeNode 11 72 11 [3,10,1,8,6,0,4,0,5,2] [] [] t143592 = true := by
  decide +kernel
def t143591 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143591_ok : checkTreeNode 11 72 11 [3,0,1,8,6,0,4,0,5,2] [10] [] t143591 = true := by
  decide +kernel
def t143590 : CertTree := (.advance 0 2 t177717)
theorem t143590_ok : checkTreeNode 11 72 11 [3,8,1,0,6,0,4,10,5,2] [] [] t143590 = true := by
  dsimp only [t143590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177717_ok]
  decide +kernel
def t143589 : CertTree := (.advance 0 2 t177716)
theorem t143589_ok : checkTreeNode 11 72 11 [3,8,1,0,6,10,4,0,5,2] [] [] t143589 = true := by
  dsimp only [t143589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177716_ok]
  decide +kernel
def t143588 : CertTree := (.conflictDup 0 2 2 4)
theorem t143588_ok : checkTreeNode 11 72 11 [3,8,1,10,6,0,4,0,5,2] [] [] t143588 = true := by
  decide +kernel
def t143587 : CertTree := (.dual 10000 [(294,p 0x2a520e3c731458a41852082102),(1471,p 0x1521071e398a2c420c2104),(588,p 0x29081e318a24420c2104),(294,p 0x1284063182108),(882,p 0x318c)] [])
theorem t143587_ok : checkTreeNode 11 72 11 [3,8,1,0,6,0,4,0,5,2] [10] [] t143587 = true := by
  decide +kernel
def t104266 : CertTree := (.branch false t143664 [(1,t143665),(4,t143666),(6,t143667)])
theorem t104266_ok : checkTreeNode 11 72 10 [3,0,1,8,0,5,0,7,4,2] [] [] t104266 = true := by
  dsimp only [t104266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143664_ok,t143665_ok,t143666_ok,t143667_ok]
  decide +kernel
def t104265 : CertTree := (.conflictDup 4 6 7 9)
theorem t104265_ok : checkTreeNode 11 72 10 [3,0,1,0,8,5,7,9,4,2] [] [] t104265 = true := by
  decide +kernel
def t104264 : CertTree := (.advance 2 4 t143663)
theorem t104264_ok : checkTreeNode 11 72 10 [3,0,1,9,8,5,7,0,4,2] [] [] t104264 = true := by
  dsimp only [t104264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143663_ok]
  decide +kernel
def t104263 : CertTree := (.conflictDup 0 2 5 7)
theorem t104263_ok : checkTreeNode 11 72 10 [3,9,1,0,8,5,7,0,4,2] [] [] t104263 = true := by
  decide +kernel
def t104262 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104262_ok : checkTreeNode 11 72 10 [3,0,1,0,8,5,7,0,4,2] [9] [] t104262 = true := by
  decide +kernel
def t104261 : CertTree := (.branch false t143659 [(1,t143660),(4,t143661),(7,t143662)])
theorem t104261_ok : checkTreeNode 11 72 10 [3,0,1,8,0,5,7,0,4,2] [] [] t104261 = true := by
  dsimp only [t104261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143659_ok,t143660_ok,t143661_ok,t143662_ok]
  decide +kernel
def t104260 : CertTree := (.conflictDup 5 7 7 9)
theorem t104260_ok : checkTreeNode 11 72 10 [3,0,1,0,7,5,8,9,4,2] [] [] t104260 = true := by
  decide +kernel
def t104259 : CertTree := (.advance 2 4 t143658)
theorem t104259_ok : checkTreeNode 11 72 10 [3,0,1,9,7,5,8,0,4,2] [] [] t104259 = true := by
  dsimp only [t104259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143658_ok]
  decide +kernel
def t104258 : CertTree := (.conflictDup 0 3 5 7)
theorem t104258_ok : checkTreeNode 11 72 10 [3,9,1,0,7,5,8,0,4,2] [] [] t104258 = true := by
  decide +kernel
def t104257 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x84201884)] [])
theorem t104257_ok : checkTreeNode 11 72 10 [3,0,1,0,7,5,8,0,4,2] [9] [] t104257 = true := by
  decide +kernel
def t104256 : CertTree := (.branch false t143654 [(1,t143655),(6,t143656),(7,t143657)])
theorem t104256_ok : checkTreeNode 11 72 10 [3,0,1,8,7,5,0,0,4,2] [] [] t104256 = true := by
  dsimp only [t104256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143654_ok,t143655_ok,t143656_ok,t143657_ok]
  decide +kernel
def t104255 : CertTree := (.branch false t143650 [(1,t143651),(4,t143652),(6,t143653)])
theorem t104255_ok : checkTreeNode 11 72 10 [3,0,1,7,0,5,0,9,4,2] [] [] t104255 = true := by
  dsimp only [t104255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143650_ok,t143651_ok,t143652_ok,t143653_ok]
  decide +kernel
def t104254 : CertTree := (.branch false t143646 [(1,t143647),(4,t143648),(7,t143649)])
theorem t104254_ok : checkTreeNode 11 72 10 [3,0,1,7,0,5,9,0,4,2] [] [] t104254 = true := by
  dsimp only [t104254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143646_ok,t143647_ok,t143648_ok,t143649_ok]
  decide +kernel
def t104253 : CertTree := (.branch false t143642 [(1,t143643),(6,t143644),(7,t143645)])
theorem t104253_ok : checkTreeNode 11 72 10 [3,0,1,7,9,5,0,0,4,2] [] [] t104253 = true := by
  dsimp only [t104253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143642_ok,t143643_ok,t143644_ok,t143645_ok]
  decide +kernel
def t104252 : CertTree := (.advance 1 3 t143641)
theorem t104252_ok : checkTreeNode 11 72 10 [3,9,1,7,0,5,0,0,4,2] [] [] t104252 = true := by
  dsimp only [t104252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143641_ok]
  decide +kernel
def t104251 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t104251_ok : checkTreeNode 11 72 10 [3,0,1,7,0,5,0,0,4,2] [9] [] t104251 = true := by
  decide +kernel
def t104250 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t104250_ok : checkTreeNode 11 72 10 [3,0,1,0,5,9,8,7,4,2] [] [] t104250 = true := by
  decide +kernel
def t104249 : CertTree := (.conflictDup 2 5 6 8)
theorem t104249_ok : checkTreeNode 11 72 10 [3,0,1,9,5,0,8,7,4,2] [] [] t104249 = true := by
  decide +kernel
def t104248 : CertTree := (.conflictDup 0 3 7 10)
theorem t104248_ok : checkTreeNode 11 72 10 [3,9,1,0,5,0,8,7,4,2] [] [] t104248 = true := by
  decide +kernel
def t104247 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104247_ok : checkTreeNode 11 72 10 [3,0,1,0,5,0,8,7,4,2] [9] [] t104247 = true := by
  decide +kernel
def t104246 : CertTree := (.conflictDup 4 6 7 10)
theorem t104246_ok : checkTreeNode 11 72 10 [3,0,1,0,5,9,7,8,4,2] [] [] t104246 = true := by
  decide +kernel
def t104245 : CertTree := (.conflictDup 3 5 7 10)
theorem t104245_ok : checkTreeNode 11 72 10 [3,0,1,9,5,0,7,8,4,2] [] [] t104245 = true := by
  decide +kernel
def t104244 : CertTree := (.conflictDup 0 2 7 9)
theorem t104244_ok : checkTreeNode 11 72 10 [3,9,1,0,5,0,7,8,4,2] [] [] t104244 = true := by
  decide +kernel
def t104243 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104243_ok : checkTreeNode 11 72 10 [3,0,1,0,5,0,7,8,4,2] [9] [] t104243 = true := by
  decide +kernel
def t104242 : CertTree := (.conflictDup 5 7 7 10)
theorem t104242_ok : checkTreeNode 11 72 10 [3,0,1,0,5,8,7,9,4,2] [] [] t104242 = true := by
  decide +kernel
def t104241 : CertTree := (.conflictDup 2 5 5 7)
theorem t104241_ok : checkTreeNode 11 72 10 [3,0,1,9,5,8,7,0,4,2] [] [] t104241 = true := by
  decide +kernel
def t104240 : CertTree := (.conflictDup 0 3 4 6)
theorem t104240_ok : checkTreeNode 11 72 10 [3,9,1,0,5,8,7,0,4,2] [] [] t104240 = true := by
  decide +kernel
def t104239 : CertTree := (.dual 7 [(1,p 0x15290710830d1483122082)] [])
theorem t104239_ok : checkTreeNode 11 72 10 [3,0,1,0,5,8,7,0,4,2] [9] [] t104239 = true := by
  decide +kernel
def t104238 : CertTree := (.branch false t143637 [(1,t143638),(5,t143639),(7,t143640)])
theorem t104238_ok : checkTreeNode 11 72 10 [3,0,1,8,5,0,7,0,4,2] [] [] t104238 = true := by
  dsimp only [t104238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143637_ok,t143638_ok,t143639_ok,t143640_ok]
  decide +kernel
def t104237 : CertTree := (.branch false t143633 [(3,t143634),(5,t143635),(7,t143636)])
theorem t104237_ok : checkTreeNode 11 72 10 [3,8,1,0,5,0,7,0,4,2] [] [] t104237 = true := by
  dsimp only [t104237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143633_ok,t143634_ok,t143635_ok,t143636_ok]
  decide +kernel
def t104236 : CertTree := (.conflictDup 5 7 7 10)
theorem t104236_ok : checkTreeNode 11 72 10 [3,0,1,0,5,7,8,9,4,2] [] [] t104236 = true := by
  decide +kernel
def t104235 : CertTree := (.conflictDup 2 5 5 7)
theorem t104235_ok : checkTreeNode 11 72 10 [3,0,1,9,5,7,8,0,4,2] [] [] t104235 = true := by
  decide +kernel
def t104234 : CertTree := (.conflictDup 0 2 4 6)
theorem t104234_ok : checkTreeNode 11 72 10 [3,9,1,0,5,7,8,0,4,2] [] [] t104234 = true := by
  decide +kernel
def t104233 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x84201884)] [])
theorem t104233_ok : checkTreeNode 11 72 10 [3,0,1,0,5,7,8,0,4,2] [9] [] t104233 = true := by
  decide +kernel
def t104232 : CertTree := (.branch false t143629 [(1,t143630),(6,t143631),(7,t143632)])
theorem t104232_ok : checkTreeNode 11 72 10 [3,0,1,8,5,7,0,0,4,2] [] [] t104232 = true := by
  dsimp only [t104232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143629_ok,t143630_ok,t143631_ok,t143632_ok]
  decide +kernel
def t104231 : CertTree := (.conflictDup 2 5 7 9)
theorem t104231_ok : checkTreeNode 11 72 10 [3,0,1,7,5,0,0,9,4,2] [] [] t104231 = true := by
  decide +kernel
def t104230 : CertTree := (.branch false t143625 [(1,t143626),(5,t143627),(7,t143628)])
theorem t104230_ok : checkTreeNode 11 72 10 [3,0,1,7,5,0,9,0,4,2] [] [] t104230 = true := by
  dsimp only [t104230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143625_ok,t143626_ok,t143627_ok,t143628_ok]
  decide +kernel
def t104229 : CertTree := (.branch false t143621 [(1,t143622),(6,t143623),(7,t143624)])
theorem t104229_ok : checkTreeNode 11 72 10 [3,0,1,7,5,9,0,0,4,2] [] [] t104229 = true := by
  dsimp only [t104229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143621_ok,t143622_ok,t143623_ok,t143624_ok]
  decide +kernel
def t104228 : CertTree := (.conflictDup 0 2 3 5)
theorem t104228_ok : checkTreeNode 11 72 10 [3,9,1,7,5,0,0,0,4,2] [] [] t104228 = true := by
  decide +kernel
def t104227 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t104227_ok : checkTreeNode 11 72 10 [3,0,1,7,5,0,0,0,4,2] [9] [] t104227 = true := by
  decide +kernel
def t104226 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t104226_ok : checkTreeNode 11 72 10 [3,7,1,0,5,0,0,9,4,2] [] [] t104226 = true := by
  decide +kernel
def t104225 : CertTree := (.advance 0 2 t143620)
theorem t104225_ok : checkTreeNode 11 72 10 [3,7,1,0,5,0,9,0,4,2] [] [] t104225 = true := by
  dsimp only [t104225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143620_ok]
  decide +kernel
def t104224 : CertTree := (.advance 0 2 t143619)
theorem t104224_ok : checkTreeNode 11 72 10 [3,7,1,0,5,9,0,0,4,2] [] [] t104224 = true := by
  dsimp only [t104224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143619_ok]
  decide +kernel
def t104223 : CertTree := (.conflictDup 0 2 2 4)
theorem t104223_ok : checkTreeNode 11 72 10 [3,7,1,9,5,0,0,0,4,2] [] [] t104223 = true := by
  decide +kernel
def t104222 : CertTree := (.dual 10001 [(667,p 0x55544831468a41852082902),(666,p 0x2a99e398a2c520c2904),(1334,p 0x2279a318a)] [])
theorem t104222_ok : checkTreeNode 11 72 10 [3,7,1,0,5,0,0,0,4,2] [9] [] t104222 = true := by
  decide +kernel
def t104213 : CertTree := (.conflictDup 4 6 7 9)
theorem t104213_ok : checkTreeNode 11 72 10 [3,0,1,0,8,6,4,9,5,2] [] [] t104213 = true := by
  decide +kernel
def t104212 : CertTree := (.conflictDup 2 4 5 7)
theorem t104212_ok : checkTreeNode 11 72 10 [3,0,1,9,8,6,4,0,5,2] [] [] t104212 = true := by
  decide +kernel
def t104211 : CertTree := (.conflictDup 1 3 5 7)
theorem t104211_ok : checkTreeNode 11 72 10 [3,9,1,0,8,6,4,0,5,2] [] [] t104211 = true := by
  decide +kernel
def t104210 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104210_ok : checkTreeNode 11 72 10 [3,0,1,0,8,6,4,0,5,2] [9] [] t104210 = true := by
  decide +kernel
def t104209 : CertTree := (.advance 5 7 t143596)
theorem t104209_ok : checkTreeNode 11 72 10 [3,0,1,8,0,6,4,0,5,2] [] [] t104209 = true := by
  dsimp only [t104209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143596_ok]
  decide +kernel
def t104208 : CertTree := (.advance 5 7 t143595)
theorem t104208_ok : checkTreeNode 11 72 10 [3,8,1,0,0,6,4,0,5,2] [] [] t104208 = true := by
  dsimp only [t104208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143595_ok]
  decide +kernel
def t104207 : CertTree := (.conflictDup 4 6 7 9)
theorem t104207_ok : checkTreeNode 11 72 10 [3,0,1,0,6,8,4,9,5,2] [] [] t104207 = true := by
  decide +kernel
def t104206 : CertTree := (.dual 10001 [(417,p 0x54a41c520c2105162882),(833,p 0x2a520e2106162882)] [])
theorem t104206_ok : checkTreeNode 11 72 10 [3,0,1,9,6,8,4,0,5,2] [] [] t104206 = true := by
  decide +kernel
def t104205 : CertTree := (.conflictDup 0 2 5 7)
theorem t104205_ok : checkTreeNode 11 72 10 [3,9,1,0,6,8,4,0,5,2] [] [] t104205 = true := by
  decide +kernel
def t104204 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104204_ok : checkTreeNode 11 72 10 [3,0,1,0,6,8,4,0,5,2] [9] [] t104204 = true := by
  decide +kernel
def t104203 : CertTree := (.branch false t143591 [(1,t143592),(5,t143593),(7,t143594)])
theorem t104203_ok : checkTreeNode 11 72 10 [3,0,1,8,6,0,4,0,5,2] [] [] t104203 = true := by
  dsimp only [t104203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143591_ok,t143592_ok,t143593_ok,t143594_ok]
  decide +kernel
def t104202 : CertTree := (.branch false t143587 [(3,t143588),(5,t143589),(7,t143590)])
theorem t104202_ok : checkTreeNode 11 72 10 [3,8,1,0,6,0,4,0,5,2] [] [] t104202 = true := by
  dsimp only [t104202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143587_ok,t143588_ok,t143589_ok,t143590_ok]
  decide +kernel
def t65258 : CertTree := (.conflictDup 5 7 7 10)
theorem t65258_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,8,7,4,2] [] [] t65258 = true := by
  decide +kernel
def t65257 : CertTree := (.conflictDup 4 6 7 10)
theorem t65257_ok : checkTreeNode 11 72 9 [3,0,1,0,8,5,0,7,4,2] [] [] t65257 = true := by
  decide +kernel
def t65256 : CertTree := (.advance 2 4 t104266)
theorem t65256_ok : checkTreeNode 11 72 9 [3,0,1,8,0,5,0,7,4,2] [] [] t65256 = true := by
  dsimp only [t65256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104266_ok]
  decide +kernel
def t65255 : CertTree := (.conflictDup 0 2 7 9)
theorem t65255_ok : checkTreeNode 11 72 9 [3,8,1,0,0,5,0,7,4,2] [] [] t65255 = true := by
  decide +kernel
def t65254 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65254_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,0,7,4,2] [8] [] t65254 = true := by
  decide +kernel
def t65253 : CertTree := (.conflictDup 5 7 7 9)
theorem t65253_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,7,8,4,2] [] [] t65253 = true := by
  decide +kernel
def t65252 : CertTree := (.branch false t104262 [(1,t104263),(3,t104264),(7,t104265)])
theorem t65252_ok : checkTreeNode 11 72 9 [3,0,1,0,8,5,7,0,4,2] [] [] t65252 = true := by
  dsimp only [t65252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104262_ok,t104263_ok,t104264_ok,t104265_ok]
  decide +kernel
def t65251 : CertTree := (.advance 2 4 t104261)
theorem t65251_ok : checkTreeNode 11 72 9 [3,0,1,8,0,5,7,0,4,2] [] [] t65251 = true := by
  dsimp only [t65251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104261_ok]
  decide +kernel
def t65250 : CertTree := (.conflictDup 0 3 5 7)
theorem t65250_ok : checkTreeNode 11 72 9 [3,8,1,0,0,5,7,0,4,2] [] [] t65250 = true := by
  decide +kernel
def t65249 : CertTree := (.dual 7 [(1,p 0x54a41c420c3cd1483122082)] [])
theorem t65249_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,7,0,4,2] [8] [] t65249 = true := by
  decide +kernel
def t65248 : CertTree := (.conflictDup 4 6 7 9)
theorem t65248_ok : checkTreeNode 11 72 9 [3,0,1,0,7,5,0,8,4,2] [] [] t65248 = true := by
  decide +kernel
def t65247 : CertTree := (.branch false t104257 [(1,t104258),(3,t104259),(7,t104260)])
theorem t65247_ok : checkTreeNode 11 72 9 [3,0,1,0,7,5,8,0,4,2] [] [] t65247 = true := by
  dsimp only [t65247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104257_ok,t104258_ok,t104259_ok,t104260_ok]
  decide +kernel
def t65246 : CertTree := (.advance 2 4 t104256)
theorem t65246_ok : checkTreeNode 11 72 9 [3,0,1,8,7,5,0,0,4,2] [] [] t65246 = true := by
  dsimp only [t65246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104256_ok]
  decide +kernel
def t65245 : CertTree := (.conflictDup 0 3 4 6)
theorem t65245_ok : checkTreeNode 11 72 9 [3,8,1,0,7,5,0,0,4,2] [] [] t65245 = true := by
  decide +kernel
def t65244 : CertTree := (.dual 20 [(2,p 0x55520e60e728d1483122082),(1,p 0x54f1ce60e728b14830e1882),(1,p 0xa9e39cc14840e1882)] [])
theorem t65244_ok : checkTreeNode 11 72 9 [3,0,1,0,7,5,0,0,4,2] [8] [] t65244 = true := by
  decide +kernel
def t65243 : CertTree := (.branch false t104251 [(1,t104252),(4,t104253),(6,t104254),(7,t104255)])
theorem t65243_ok : checkTreeNode 11 72 9 [3,0,1,7,0,5,0,0,4,2] [] [] t65243 = true := by
  dsimp only [t65243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104251_ok,t104252_ok,t104253_ok,t104254_ok,t104255_ok]
  decide +kernel
def t65242 : CertTree := (.branch false t104247 [(1,t104248),(3,t104249),(5,t104250)])
theorem t65242_ok : checkTreeNode 11 72 9 [3,0,1,0,5,0,8,7,4,2] [] [] t65242 = true := by
  dsimp only [t65242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104247_ok,t104248_ok,t104249_ok,t104250_ok]
  decide +kernel
def t65241 : CertTree := (.conflictDup 4 6 7 10)
theorem t65241_ok : checkTreeNode 11 72 9 [3,0,1,0,5,8,0,7,4,2] [] [] t65241 = true := by
  decide +kernel
def t65240 : CertTree := (.conflictDup 3 5 7 10)
theorem t65240_ok : checkTreeNode 11 72 9 [3,0,1,8,5,0,0,7,4,2] [] [] t65240 = true := by
  decide +kernel
def t65239 : CertTree := (.conflictDup 0 2 7 9)
theorem t65239_ok : checkTreeNode 11 72 9 [3,8,1,0,5,0,0,7,4,2] [] [] t65239 = true := by
  decide +kernel
def t65238 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65238_ok : checkTreeNode 11 72 9 [3,0,1,0,5,0,0,7,4,2] [8] [] t65238 = true := by
  decide +kernel
def t65237 : CertTree := (.branch false t104243 [(1,t104244),(3,t104245),(5,t104246)])
theorem t65237_ok : checkTreeNode 11 72 9 [3,0,1,0,5,0,7,8,4,2] [] [] t65237 = true := by
  dsimp only [t65237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104243_ok,t104244_ok,t104245_ok,t104246_ok]
  decide +kernel
def t65236 : CertTree := (.branch false t104239 [(1,t104240),(3,t104241),(7,t104242)])
theorem t65236_ok : checkTreeNode 11 72 9 [3,0,1,0,5,8,7,0,4,2] [] [] t65236 = true := by
  dsimp only [t65236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104239_ok,t104240_ok,t104241_ok,t104242_ok]
  decide +kernel
def t65235 : CertTree := (.advance 2 4 t104238)
theorem t65235_ok : checkTreeNode 11 72 9 [3,0,1,8,5,0,7,0,4,2] [] [] t65235 = true := by
  dsimp only [t65235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104238_ok]
  decide +kernel
def t65234 : CertTree := (.advance 1 3 t104237)
theorem t65234_ok : checkTreeNode 11 72 9 [3,8,1,0,5,0,7,0,4,2] [] [] t65234 = true := by
  dsimp only [t65234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104237_ok]
  decide +kernel
def t65233 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d1483122082)] [])
theorem t65233_ok : checkTreeNode 11 72 9 [3,0,1,0,5,0,7,0,4,2] [8] [] t65233 = true := by
  decide +kernel
def t65232 : CertTree := (.conflictDup 4 6 7 9)
theorem t65232_ok : checkTreeNode 11 72 9 [3,0,1,0,5,7,0,8,4,2] [] [] t65232 = true := by
  decide +kernel
def t65231 : CertTree := (.branch false t104233 [(1,t104234),(3,t104235),(7,t104236)])
theorem t65231_ok : checkTreeNode 11 72 9 [3,0,1,0,5,7,8,0,4,2] [] [] t65231 = true := by
  dsimp only [t65231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104233_ok,t104234_ok,t104235_ok,t104236_ok]
  decide +kernel
def t65230 : CertTree := (.advance 2 4 t104232)
theorem t65230_ok : checkTreeNode 11 72 9 [3,0,1,8,5,7,0,0,4,2] [] [] t65230 = true := by
  dsimp only [t65230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104232_ok]
  decide +kernel
def t65229 : CertTree := (.conflictDup 0 3 4 6)
theorem t65229_ok : checkTreeNode 11 72 9 [3,8,1,0,5,7,0,0,4,2] [] [] t65229 = true := by
  decide +kernel
def t65228 : CertTree := (.dual 20 [(2,p 0x55520e60e728d1483122082),(1,p 0x54f1ce60e728b14830e1882),(1,p 0xa9e39cc14840e1882)] [])
theorem t65228_ok : checkTreeNode 11 72 9 [3,0,1,0,5,7,0,0,4,2] [8] [] t65228 = true := by
  decide +kernel
def t65227 : CertTree := (.branch false t104227 [(1,t104228),(5,t104229),(6,t104230),(7,t104231)])
theorem t65227_ok : checkTreeNode 11 72 9 [3,0,1,7,5,0,0,0,4,2] [] [] t65227 = true := by
  dsimp only [t65227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104227_ok,t104228_ok,t104229_ok,t104230_ok,t104231_ok]
  decide +kernel
def t65226 : CertTree := (.branch false t104222 [(3,t104223),(5,t104224),(6,t104225),(7,t104226)])
theorem t65226_ok : checkTreeNode 11 72 9 [3,7,1,0,5,0,0,0,4,2] [] [] t65226 = true := by
  dsimp only [t65226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104222_ok,t104223_ok,t104224_ok,t104225_ok,t104226_ok]
  decide +kernel
def t65202 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t65202_ok : checkTreeNode 11 72 9 [3,0,1,0,0,6,4,8,5,2] [] [] t65202 = true := by
  decide +kernel
def t65201 : CertTree := (.branch false t104210 [(1,t104211),(3,t104212),(7,t104213)])
theorem t65201_ok : checkTreeNode 11 72 9 [3,0,1,0,8,6,4,0,5,2] [] [] t65201 = true := by
  dsimp only [t65201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104210_ok,t104211_ok,t104212_ok,t104213_ok]
  decide +kernel
def t65200 : CertTree := (.advance 2 4 t104209)
theorem t65200_ok : checkTreeNode 11 72 9 [3,0,1,8,0,6,4,0,5,2] [] [] t65200 = true := by
  dsimp only [t65200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104209_ok]
  decide +kernel
def t65199 : CertTree := (.advance 1 3 t104208)
theorem t65199_ok : checkTreeNode 11 72 9 [3,8,1,0,0,6,4,0,5,2] [] [] t65199 = true := by
  dsimp only [t65199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104208_ok]
  decide +kernel
def t65198 : CertTree := (.dual 10005 [(556,p 0x54a41c520c44f1c831a2082),(1111,p 0x4c841c420c3c91083121882)] [])
theorem t65198_ok : checkTreeNode 11 72 9 [3,0,1,0,0,6,4,0,5,2] [8] [] t65198 = true := by
  decide +kernel
def t65197 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65197_ok : checkTreeNode 11 72 9 [3,0,1,0,6,0,4,8,5,2] [] [] t65197 = true := by
  decide +kernel
def t65196 : CertTree := (.branch false t104204 [(1,t104205),(3,t104206),(7,t104207)])
theorem t65196_ok : checkTreeNode 11 72 9 [3,0,1,0,6,8,4,0,5,2] [] [] t65196 = true := by
  dsimp only [t65196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104204_ok,t104205_ok,t104206_ok,t104207_ok]
  decide +kernel
def t65195 : CertTree := (.advance 2 4 t104203)
theorem t65195_ok : checkTreeNode 11 72 9 [3,0,1,8,6,0,4,0,5,2] [] [] t65195 = true := by
  dsimp only [t65195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104203_ok]
  decide +kernel
def t65194 : CertTree := (.advance 1 3 t104202)
theorem t65194_ok : checkTreeNode 11 72 9 [3,8,1,0,6,0,4,0,5,2] [] [] t65194 = true := by
  dsimp only [t65194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104202_ok]
  decide +kernel
def t65193 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d1483122082)] [])
theorem t65193_ok : checkTreeNode 11 72 9 [3,0,1,0,6,0,4,0,5,2] [8] [] t65193 = true := by
  decide +kernel
def t34297 : CertTree := (.branch false t65254 [(1,t65255),(3,t65256),(4,t65257),(6,t65258)])
theorem t34297_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,0,7,4,2] [] [] t34297 = true := by
  dsimp only [t34297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65254_ok,t65255_ok,t65256_ok,t65257_ok,t65258_ok]
  decide +kernel
def t34296 : CertTree := (.branch false t65249 [(1,t65250),(3,t65251),(4,t65252),(7,t65253)])
theorem t34296_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,7,0,4,2] [] [] t34296 = true := by
  dsimp only [t34296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65249_ok,t65250_ok,t65251_ok,t65252_ok,t65253_ok]
  decide +kernel
def t34295 : CertTree := (.branch false t65244 [(1,t65245),(3,t65246),(6,t65247),(7,t65248)])
theorem t34295_ok : checkTreeNode 11 72 8 [3,0,1,0,7,5,0,0,4,2] [] [] t34295 = true := by
  dsimp only [t34295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65244_ok,t65245_ok,t65246_ok,t65247_ok,t65248_ok]
  decide +kernel
def t34294 : CertTree := (.advance 2 4 t65243)
theorem t34294_ok : checkTreeNode 11 72 8 [3,0,1,7,0,5,0,0,4,2] [] [] t34294 = true := by
  dsimp only [t34294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65243_ok]
  decide +kernel
def t34293 : CertTree := (.dual 4 [(1,p 0x153c73986922106),(1,p 0x113c73986922106)] [])
theorem t34293_ok : checkTreeNode 11 72 8 [3,7,1,0,0,5,0,0,4,2] [] [] t34293 = true := by
  decide +kernel
def t34292 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34292_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,0,0,4,2] [7] [] t34292 = true := by
  decide +kernel
def t34291 : CertTree := (.branch false t65238 [(1,t65239),(3,t65240),(5,t65241),(6,t65242)])
theorem t34291_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,0,7,4,2] [] [] t34291 = true := by
  dsimp only [t34291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65238_ok,t65239_ok,t65240_ok,t65241_ok,t65242_ok]
  decide +kernel
def t34290 : CertTree := (.branch false t65233 [(1,t65234),(3,t65235),(5,t65236),(7,t65237)])
theorem t34290_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,7,0,4,2] [] [] t34290 = true := by
  dsimp only [t34290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65233_ok,t65234_ok,t65235_ok,t65236_ok,t65237_ok]
  decide +kernel
def t34289 : CertTree := (.branch false t65228 [(1,t65229),(3,t65230),(6,t65231),(7,t65232)])
theorem t34289_ok : checkTreeNode 11 72 8 [3,0,1,0,5,7,0,0,4,2] [] [] t34289 = true := by
  dsimp only [t34289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65228_ok,t65229_ok,t65230_ok,t65231_ok,t65232_ok]
  decide +kernel
def t34288 : CertTree := (.advance 2 4 t65227)
theorem t34288_ok : checkTreeNode 11 72 8 [3,0,1,7,5,0,0,0,4,2] [] [] t34288 = true := by
  dsimp only [t34288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65227_ok]
  decide +kernel
def t34287 : CertTree := (.advance 1 3 t65226)
theorem t34287_ok : checkTreeNode 11 72 8 [3,7,1,0,5,0,0,0,4,2] [] [] t34287 = true := by
  dsimp only [t34287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65226_ok]
  decide +kernel
def t34286 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t34286_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,0,0,4,2] [7] [] t34286 = true := by
  decide +kernel
def t34235 : CertTree := (.branch false t65198 [(1,t65199),(3,t65200),(4,t65201),(7,t65202)])
theorem t34235_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,4,0,5,2] [] [] t34235 = true := by
  dsimp only [t34235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65198_ok,t65199_ok,t65200_ok,t65201_ok,t65202_ok]
  decide +kernel
def t34234 : CertTree := (.branch false t65193 [(1,t65194),(3,t65195),(5,t65196),(7,t65197)])
theorem t34234_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,4,0,5,2] [] [] t34234 = true := by
  dsimp only [t34234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65193_ok,t65194_ok,t65195_ok,t65196_ok,t65197_ok]
  decide +kernel
def t15190 : CertTree := (.branch false t34292 [(1,t34293),(3,t34294),(4,t34295),(6,t34296),(7,t34297)])
theorem t15190_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,0,0,4,2] [] [] t15190 = true := by
  dsimp only [t15190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34292_ok,t34293_ok,t34294_ok,t34295_ok,t34296_ok,t34297_ok]
  decide +kernel
def t15189 : CertTree := (.branch false t34286 [(1,t34287),(3,t34288),(5,t34289),(6,t34290),(7,t34291)])
theorem t15189_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,0,0,4,2] [] [] t15189 = true := by
  dsimp only [t15189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34286_ok,t34287_ok,t34288_ok,t34289_ok,t34290_ok,t34291_ok]
  decide +kernel
def t15163 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t15163_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,4,6,5,2] [] [] t15163 = true := by
  decide +kernel
def t15162 : CertTree := (.advance 8 10 t34235)
theorem t15162_ok : checkTreeNode 11 72 7 [3,0,1,0,0,6,4,0,5,2] [] [] t15162 = true := by
  dsimp only [t15162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34235_ok]
  decide +kernel
def t15161 : CertTree := (.advance 8 10 t34234)
theorem t15161_ok : checkTreeNode 11 72 7 [3,0,1,0,6,0,4,0,5,2] [] [] t15161 = true := by
  dsimp only [t15161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34234_ok]
  decide +kernel
def t15160 : CertTree := (.conflictDup 2 4 8 10)
theorem t15160_ok : checkTreeNode 11 72 7 [3,0,1,6,0,0,4,0,5,2] [] [] t15160 = true := by
  decide +kernel
def t15159 : CertTree := (.conflictDup 1 3 8 10)
theorem t15159_ok : checkTreeNode 11 72 7 [3,6,1,0,0,0,4,0,5,2] [] [] t15159 = true := by
  decide +kernel
def t15158 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t15158_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,4,0,5,2] [6] [] t15158 = true := by
  decide +kernel
def t5169 : CertTree := (.advance 8 10 t15190)
theorem t5169_ok : checkTreeNode 11 72 6 [3,0,1,0,0,5,0,0,4,2] [] [] t5169 = true := by
  dsimp only [t5169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15190_ok]
  decide +kernel
def t5168 : CertTree := (.advance 8 10 t15189)
theorem t5168_ok : checkTreeNode 11 72 6 [3,0,1,0,5,0,0,0,4,2] [] [] t5168 = true := by
  dsimp only [t5168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15189_ok]
  decide +kernel
def t5167 : CertTree := (.conflictDup 2 4 8 10)
theorem t5167_ok : checkTreeNode 11 72 6 [3,0,1,5,0,0,0,0,4,2] [] [] t5167 = true := by
  decide +kernel
def t5166 : CertTree := (.conflictDup 1 3 8 10)
theorem t5166_ok : checkTreeNode 11 72 6 [3,5,1,0,0,0,0,0,4,2] [] [] t5166 = true := by
  decide +kernel
def t5165 : CertTree := (.dual 30 [(1,p 0x1555544f1883162882),(2,p 0x155513cd1483122082),(2,p 0x54f3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t5165_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,0,4,2] [5] [] t5165 = true := by
  decide +kernel
def t5157 : CertTree := (.branch false t15158 [(1,t15159),(3,t15160),(4,t15161),(5,t15162),(7,t15163)])
theorem t5157_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,4,0,5,2] [] [] t5157 = true := by
  dsimp only [t5157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15158_ok,t15159_ok,t15160_ok,t15161_ok,t15162_ok,t15163_ok]
  decide +kernel
end Pure11L72
