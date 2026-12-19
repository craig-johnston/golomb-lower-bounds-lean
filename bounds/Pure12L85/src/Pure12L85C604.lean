import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206401 : CertTree := (.conflictDup 3 6 7 11)
theorem t206401_ok : checkTreeNode 12 85 15 [1,0,4,6,12,9,7,14,8,3,2] [] [] t206401 = true := by
  decide +kernel
def t206400 : CertTree := (.conflictDup 1 3 3 5)
theorem t206400_ok : checkTreeNode 12 85 15 [1,14,4,6,12,9,7,0,8,3,2] [] [] t206400 = true := by
  decide +kernel
def t206399 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206399_ok : checkTreeNode 12 85 15 [1,0,4,6,12,9,7,0,8,3,2] [14] [] t206399 = true := by
  decide +kernel
def t206398 : CertTree := (.conflictDup 3 6 7 10)
theorem t206398_ok : checkTreeNode 12 85 15 [1,0,4,6,12,7,9,14,8,3,2] [] [] t206398 = true := by
  decide +kernel
def t206397 : CertTree := (.conflictDup 0 3 4 6)
theorem t206397_ok : checkTreeNode 12 85 15 [1,14,4,6,12,7,9,0,8,3,2] [] [] t206397 = true := by
  decide +kernel
def t206396 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206396_ok : checkTreeNode 12 85 15 [1,0,4,6,12,7,9,0,8,3,2] [14] [] t206396 = true := by
  decide +kernel
def t196968 : CertTree := (.branch false t206399 [(1,t206400),(7,t206401)])
theorem t196968_ok : checkTreeNode 12 85 14 [1,0,4,6,12,9,7,0,8,3,2] [] [] t196968 = true := by
  dsimp only [t196968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206399_ok,t206400_ok,t206401_ok]
  decide +kernel
def t196967 : CertTree := (.conflictDup 3 6 7 10)
theorem t196967_ok : checkTreeNode 12 85 14 [1,0,4,6,11,8,7,13,9,3,2] [] [] t196967 = true := by
  decide +kernel
def t196966 : CertTree := (.conflictDup 0 2 8 11)
theorem t196966_ok : checkTreeNode 12 85 14 [1,13,4,6,11,8,7,0,9,3,2] [] [] t196966 = true := by
  decide +kernel
def t196965 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196965_ok : checkTreeNode 12 85 14 [1,0,4,6,11,8,7,0,9,3,2] [13] [] t196965 = true := by
  decide +kernel
def t196964 : CertTree := (.branch false t206396 [(1,t206397),(7,t206398)])
theorem t196964_ok : checkTreeNode 12 85 14 [1,0,4,6,12,7,9,0,8,3,2] [] [] t196964 = true := by
  dsimp only [t196964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206396_ok,t206397_ok,t206398_ok]
  decide +kernel
def t177016 : CertTree := (.dual 10000 [(60,p 0x1e39481ca3162882),(181,p 0x1e39481ca3122082),(1205,p 0x1e314814a3122082),(120,p 0xd14a4122082),(121,p 0x14a50e1882)] [])
theorem t177016_ok : checkTreeNode 12 85 13 [1,0,4,6,0,9,7,12,8,3,2] [] [] t177016 = true := by
  decide +kernel
def t177015 : CertTree := (.advance 8 11 t196968)
theorem t177015_ok : checkTreeNode 12 85 13 [1,0,4,6,12,9,7,0,8,3,2] [] [] t177015 = true := by
  dsimp only [t177015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196968_ok]
  decide +kernel
def t177014 : CertTree := (.conflictDup 0 2 8 11)
theorem t177014_ok : checkTreeNode 12 85 13 [1,12,4,6,0,9,7,0,8,3,2] [] [] t177014 = true := by
  decide +kernel
def t177013 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t177013_ok : checkTreeNode 12 85 13 [1,0,4,6,0,9,7,0,8,3,2] [12] [] t177013 = true := by
  decide +kernel
def t177012 : CertTree := (.branch false t196965 [(1,t196966),(7,t196967)])
theorem t177012_ok : checkTreeNode 12 85 13 [1,0,4,6,11,8,7,0,9,3,2] [] [] t177012 = true := by
  dsimp only [t177012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196965_ok,t196966_ok,t196967_ok]
  decide +kernel
def t177011 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t177011_ok : checkTreeNode 12 85 13 [1,0,4,6,0,7,9,12,8,3,2] [] [] t177011 = true := by
  decide +kernel
def t177010 : CertTree := (.advance 8 11 t196964)
theorem t177010_ok : checkTreeNode 12 85 13 [1,0,4,6,12,7,9,0,8,3,2] [] [] t177010 = true := by
  dsimp only [t177010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196964_ok]
  decide +kernel
def t177009 : CertTree := (.conflictDup 0 2 8 11)
theorem t177009_ok : checkTreeNode 12 85 13 [1,12,4,6,0,7,9,0,8,3,2] [] [] t177009 = true := by
  decide +kernel
def t177008 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t177008_ok : checkTreeNode 12 85 13 [1,0,4,6,0,7,9,0,8,3,2] [12] [] t177008 = true := by
  decide +kernel
def t143887 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143887_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,8,7,11,3,2] [] [] t143887 = true := by
  decide +kernel
def t143886 : CertTree := (.conflictDup 3 5 5 7)
theorem t143886_ok : checkTreeNode 12 85 12 [1,0,4,6,11,9,8,7,0,3,2] [] [] t143886 = true := by
  decide +kernel
def t143885 : CertTree := (.conflictDup 1 3 6 8)
theorem t143885_ok : checkTreeNode 12 85 12 [1,11,4,6,0,9,8,7,0,3,2] [] [] t143885 = true := by
  decide +kernel
def t143884 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143884_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,8,7,0,3,2] [11] [] t143884 = true := by
  decide +kernel
def t143883 : CertTree := (.conflictDup 6 8 8 11)
theorem t143883_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,9,7,11,3,2] [] [] t143883 = true := by
  decide +kernel
def t143882 : CertTree := (.conflictDup 3 5 5 7)
theorem t143882_ok : checkTreeNode 12 85 12 [1,0,4,6,11,8,9,7,0,3,2] [] [] t143882 = true := by
  decide +kernel
def t143881 : CertTree := (.conflictDup 0 3 6 8)
theorem t143881_ok : checkTreeNode 12 85 12 [1,11,4,6,0,8,9,7,0,3,2] [] [] t143881 = true := by
  decide +kernel
def t143880 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143880_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,9,7,0,3,2] [11] [] t143880 = true := by
  decide +kernel
def t143879 : CertTree := (.branch false t177013 [(1,t177014),(4,t177015),(7,t177016)])
theorem t143879_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,7,0,8,3,2] [] [] t143879 = true := by
  dsimp only [t143879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177013_ok,t177014_ok,t177015_ok,t177016_ok]
  decide +kernel
def t143878 : CertTree := (.conflictDup 5 7 8 11)
theorem t143878_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,7,8,11,3,2] [] [] t143878 = true := by
  decide +kernel
def t143877 : CertTree := (.dual 8 [(1,p 0x2e5a502927162882)] [])
theorem t143877_ok : checkTreeNode 12 85 12 [1,0,4,6,11,9,7,8,0,3,2] [] [] t143877 = true := by
  decide +kernel
def t143876 : CertTree := (.conflictDup 1 3 6 8)
theorem t143876_ok : checkTreeNode 12 85 12 [1,11,4,6,0,9,7,8,0,3,2] [] [] t143876 = true := by
  decide +kernel
def t143875 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143875_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,7,8,0,3,2] [11] [] t143875 = true := by
  decide +kernel
def t143874 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t143874_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,7,11,9,3,2] [] [] t143874 = true := by
  decide +kernel
def t143873 : CertTree := (.advance 8 10 t177012)
theorem t143873_ok : checkTreeNode 12 85 12 [1,0,4,6,11,8,7,0,9,3,2] [] [] t143873 = true := by
  dsimp only [t143873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177012_ok]
  decide +kernel
def t143872 : CertTree := (.conflictDup 0 2 8 10)
theorem t143872_ok : checkTreeNode 12 85 12 [1,11,4,6,0,8,7,0,9,3,2] [] [] t143872 = true := by
  decide +kernel
def t143871 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t143871_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,7,0,9,3,2] [11] [] t143871 = true := by
  decide +kernel
def t143870 : CertTree := (.conflictDup 6 8 8 11)
theorem t143870_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,7,9,11,3,2] [] [] t143870 = true := by
  decide +kernel
def t143869 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e25261a3082)] [])
theorem t143869_ok : checkTreeNode 12 85 12 [1,0,4,6,11,8,7,9,0,3,2] [] [] t143869 = true := by
  decide +kernel
def t143868 : CertTree := (.conflictDup 0 3 6 8)
theorem t143868_ok : checkTreeNode 12 85 12 [1,11,4,6,0,8,7,9,0,3,2] [] [] t143868 = true := by
  decide +kernel
def t143867 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143867_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,7,9,0,3,2] [11] [] t143867 = true := by
  decide +kernel
def t143866 : CertTree := (.branch false t177008 [(1,t177009),(4,t177010),(7,t177011)])
theorem t143866_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,9,0,8,3,2] [] [] t143866 = true := by
  dsimp only [t143866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177008_ok,t177009_ok,t177010_ok,t177011_ok]
  decide +kernel
def t143865 : CertTree := (.conflictDup 5 7 8 11)
theorem t143865_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,9,8,11,3,2] [] [] t143865 = true := by
  decide +kernel
def t143864 : CertTree := (.conflictDup 3 5 6 8)
theorem t143864_ok : checkTreeNode 12 85 12 [1,0,4,6,11,7,9,8,0,3,2] [] [] t143864 = true := by
  decide +kernel
def t143863 : CertTree := (.conflictDup 0 3 5 7)
theorem t143863_ok : checkTreeNode 12 85 12 [1,11,4,6,0,7,9,8,0,3,2] [] [] t143863 = true := by
  decide +kernel
def t143862 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143862_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,9,8,0,3,2] [11] [] t143862 = true := by
  decide +kernel
def t143861 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t143861_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,8,11,9,3,2] [] [] t143861 = true := by
  decide +kernel
def t143860 : CertTree := (.dual 6 [(1,p 0x2e420e2106122082)] [])
theorem t143860_ok : checkTreeNode 12 85 12 [1,0,4,6,11,7,8,0,9,3,2] [] [] t143860 = true := by
  decide +kernel
def t143859 : CertTree := (.conflictDup 0 2 8 10)
theorem t143859_ok : checkTreeNode 12 85 12 [1,11,4,6,0,7,8,0,9,3,2] [] [] t143859 = true := by
  decide +kernel
def t143858 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t143858_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,8,0,9,3,2] [11] [] t143858 = true := by
  decide +kernel
def t143857 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t143857_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,8,9,11,3,2] [] [] t143857 = true := by
  decide +kernel
def t143856 : CertTree := (.conflictDup 3 5 6 8)
theorem t143856_ok : checkTreeNode 12 85 12 [1,0,4,6,11,7,8,9,0,3,2] [] [] t143856 = true := by
  decide +kernel
def t143855 : CertTree := (.conflictDup 1 3 5 7)
theorem t143855_ok : checkTreeNode 12 85 12 [1,11,4,6,0,7,8,9,0,3,2] [] [] t143855 = true := by
  decide +kernel
def t143854 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143854_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,8,9,0,3,2] [11] [] t143854 = true := by
  decide +kernel
def t104863 : CertTree := (.branch false t143884 [(1,t143885),(4,t143886),(8,t143887)])
theorem t104863_ok : checkTreeNode 12 85 11 [1,0,4,6,0,9,8,7,0,3,2] [] [] t104863 = true := by
  dsimp only [t104863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143884_ok,t143885_ok,t143886_ok,t143887_ok]
  decide +kernel
def t104862 : CertTree := (.branch false t143880 [(1,t143881),(4,t143882),(8,t143883)])
theorem t104862_ok : checkTreeNode 12 85 11 [1,0,4,6,0,8,9,7,0,3,2] [] [] t104862 = true := by
  dsimp only [t104862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143880_ok,t143881_ok,t143882_ok,t143883_ok]
  decide +kernel
def t104861 : CertTree := (.advance 8 10 t143879)
theorem t104861_ok : checkTreeNode 12 85 11 [1,0,4,6,0,9,7,0,8,3,2] [] [] t104861 = true := by
  dsimp only [t104861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143879_ok]
  decide +kernel
def t104860 : CertTree := (.branch false t143875 [(1,t143876),(4,t143877),(8,t143878)])
theorem t104860_ok : checkTreeNode 12 85 11 [1,0,4,6,0,9,7,8,0,3,2] [] [] t104860 = true := by
  dsimp only [t104860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143875_ok,t143876_ok,t143877_ok,t143878_ok]
  decide +kernel
def t104859 : CertTree := (.branch false t143871 [(1,t143872),(4,t143873),(7,t143874)])
theorem t104859_ok : checkTreeNode 12 85 11 [1,0,4,6,0,8,7,0,9,3,2] [] [] t104859 = true := by
  dsimp only [t104859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143871_ok,t143872_ok,t143873_ok,t143874_ok]
  decide +kernel
def t104858 : CertTree := (.branch false t143867 [(1,t143868),(4,t143869),(8,t143870)])
theorem t104858_ok : checkTreeNode 12 85 11 [1,0,4,6,0,8,7,9,0,3,2] [] [] t104858 = true := by
  dsimp only [t104858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143867_ok,t143868_ok,t143869_ok,t143870_ok]
  decide +kernel
def t104857 : CertTree := (.advance 8 10 t143866)
theorem t104857_ok : checkTreeNode 12 85 11 [1,0,4,6,0,7,9,0,8,3,2] [] [] t104857 = true := by
  dsimp only [t104857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143866_ok]
  decide +kernel
def t104856 : CertTree := (.branch false t143862 [(1,t143863),(4,t143864),(8,t143865)])
theorem t104856_ok : checkTreeNode 12 85 11 [1,0,4,6,0,7,9,8,0,3,2] [] [] t104856 = true := by
  dsimp only [t104856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143862_ok,t143863_ok,t143864_ok,t143865_ok]
  decide +kernel
def t104855 : CertTree := (.branch false t143858 [(1,t143859),(4,t143860),(7,t143861)])
theorem t104855_ok : checkTreeNode 12 85 11 [1,0,4,6,0,7,8,0,9,3,2] [] [] t104855 = true := by
  dsimp only [t104855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143858_ok,t143859_ok,t143860_ok,t143861_ok]
  decide +kernel
def t104854 : CertTree := (.branch false t143854 [(1,t143855),(4,t143856),(8,t143857)])
theorem t104854_ok : checkTreeNode 12 85 11 [1,0,4,6,0,7,8,9,0,3,2] [] [] t104854 = true := by
  dsimp only [t104854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143854_ok,t143855_ok,t143856_ok,t143857_ok]
  decide +kernel
def t67077 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67077_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,8,7,9,3,2] [] [] t67077 = true := by
  decide +kernel
def t67076 : CertTree := (.advance 2 4 t104863)
theorem t67076_ok : checkTreeNode 12 85 10 [1,0,4,6,0,9,8,7,0,3,2] [] [] t67076 = true := by
  dsimp only [t67076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104863_ok]
  decide +kernel
def t67075 : CertTree := (.conflictDup 3 5 6 8)
theorem t67075_ok : checkTreeNode 12 85 10 [1,0,4,6,9,0,8,7,0,3,2] [] [] t67075 = true := by
  decide +kernel
def t67074 : CertTree := (.conflictDup 0 2 2 4)
theorem t67074_ok : checkTreeNode 12 85 10 [1,9,4,6,0,0,8,7,0,3,2] [] [] t67074 = true := by
  decide +kernel
def t67073 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67073_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,8,7,0,3,2] [9] [] t67073 = true := by
  decide +kernel
def t67072 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t67072_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,0,7,9,3,2] [] [] t67072 = true := by
  decide +kernel
def t67071 : CertTree := (.advance 2 4 t104862)
theorem t67071_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,9,7,0,3,2] [] [] t67071 = true := by
  dsimp only [t67071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104862_ok]
  decide +kernel
def t67070 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67070_ok : checkTreeNode 12 85 10 [1,0,4,6,9,8,0,7,0,3,2] [] [] t67070 = true := by
  decide +kernel
def t67069 : CertTree := (.conflictDup 0 2 2 4)
theorem t67069_ok : checkTreeNode 12 85 10 [1,9,4,6,0,8,0,7,0,3,2] [] [] t67069 = true := by
  decide +kernel
def t67068 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67068_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,0,7,0,3,2] [9] [] t67068 = true := by
  decide +kernel
def t67067 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67067_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,7,9,8,3,2] [] [] t67067 = true := by
  decide +kernel
def t67066 : CertTree := (.advance 2 4 t104861)
theorem t67066_ok : checkTreeNode 12 85 10 [1,0,4,6,0,9,7,0,8,3,2] [] [] t67066 = true := by
  dsimp only [t67066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104861_ok]
  decide +kernel
def t67065 : CertTree := (.dual 20 [(2,p 0x2e5a0e44731439881cc3162882),(1,p 0x22420e1cc60e1882)] [])
theorem t67065_ok : checkTreeNode 12 85 10 [1,0,4,6,9,0,7,0,8,3,2] [] [] t67065 = true := by
  decide +kernel
def t67064 : CertTree := (.conflictDup 1 3 8 11)
theorem t67064_ok : checkTreeNode 12 85 10 [1,9,4,6,0,0,7,0,8,3,2] [] [] t67064 = true := by
  decide +kernel
def t67063 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t67063_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,7,0,8,3,2] [9] [] t67063 = true := by
  decide +kernel
def t67062 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67062_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,7,8,9,3,2] [] [] t67062 = true := by
  decide +kernel
def t67061 : CertTree := (.advance 2 4 t104860)
theorem t67061_ok : checkTreeNode 12 85 10 [1,0,4,6,0,9,7,8,0,3,2] [] [] t67061 = true := by
  dsimp only [t67061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104860_ok]
  decide +kernel
def t67060 : CertTree := (.conflictDup 3 5 6 8)
theorem t67060_ok : checkTreeNode 12 85 10 [1,0,4,6,9,0,7,8,0,3,2] [] [] t67060 = true := by
  decide +kernel
def t67059 : CertTree := (.conflictDup 0 2 2 4)
theorem t67059_ok : checkTreeNode 12 85 10 [1,9,4,6,0,0,7,8,0,3,2] [] [] t67059 = true := by
  decide +kernel
def t67058 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67058_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,7,8,0,3,2] [9] [] t67058 = true := by
  decide +kernel
def t67057 : CertTree := (.advance 2 4 t104859)
theorem t67057_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,7,0,9,3,2] [] [] t67057 = true := by
  dsimp only [t67057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104859_ok]
  decide +kernel
def t67056 : CertTree := (.advance 2 4 t104858)
theorem t67056_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,7,9,0,3,2] [] [] t67056 = true := by
  dsimp only [t67056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104858_ok]
  decide +kernel
def t67055 : CertTree := (.conflictDup 3 5 5 7)
theorem t67055_ok : checkTreeNode 12 85 10 [1,0,4,6,9,8,7,0,0,3,2] [] [] t67055 = true := by
  decide +kernel
def t67054 : CertTree := (.conflictDup 0 2 2 4)
theorem t67054_ok : checkTreeNode 12 85 10 [1,9,4,6,0,8,7,0,0,3,2] [] [] t67054 = true := by
  decide +kernel
def t67053 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67053_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,7,0,0,3,2] [9] [] t67053 = true := by
  decide +kernel
def t67052 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t67052_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,0,9,8,3,2] [] [] t67052 = true := by
  decide +kernel
def t67051 : CertTree := (.advance 2 4 t104857)
theorem t67051_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,9,0,8,3,2] [] [] t67051 = true := by
  dsimp only [t67051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104857_ok]
  decide +kernel
def t67050 : CertTree := (.dual 10002 [(357,p 0x2e890730839439c81ce3122082),(357,p 0x1744839839ca1ce4122082),(715,p 0xba241cc1ce5122082),(357,p 0x9a239cc1ce50e1882)] [])
theorem t67050_ok : checkTreeNode 12 85 10 [1,0,4,6,9,7,0,0,8,3,2] [] [] t67050 = true := by
  decide +kernel
def t67049 : CertTree := (.conflictDup 1 3 8 11)
theorem t67049_ok : checkTreeNode 12 85 10 [1,9,4,6,0,7,0,0,8,3,2] [] [] t67049 = true := by
  decide +kernel
def t67048 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t67048_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,0,0,8,3,2] [9] [] t67048 = true := by
  decide +kernel
def t67047 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t67047_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,0,8,9,3,2] [] [] t67047 = true := by
  decide +kernel
def t67046 : CertTree := (.advance 2 4 t104856)
theorem t67046_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,9,8,0,3,2] [] [] t67046 = true := by
  dsimp only [t67046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104856_ok]
  decide +kernel
def t67045 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67045_ok : checkTreeNode 12 85 10 [1,0,4,6,9,7,0,8,0,3,2] [] [] t67045 = true := by
  decide +kernel
def t67044 : CertTree := (.conflictDup 0 2 2 4)
theorem t67044_ok : checkTreeNode 12 85 10 [1,9,4,6,0,7,0,8,0,3,2] [] [] t67044 = true := by
  decide +kernel
def t67043 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67043_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,0,8,0,3,2] [9] [] t67043 = true := by
  decide +kernel
def t67042 : CertTree := (.advance 2 4 t104855)
theorem t67042_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,8,0,9,3,2] [] [] t67042 = true := by
  dsimp only [t67042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104855_ok]
  decide +kernel
def t67041 : CertTree := (.advance 2 4 t104854)
theorem t67041_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,8,9,0,3,2] [] [] t67041 = true := by
  dsimp only [t67041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104854_ok]
  decide +kernel
def t67040 : CertTree := (.conflictDup 3 5 5 7)
theorem t67040_ok : checkTreeNode 12 85 10 [1,0,4,6,9,7,8,0,0,3,2] [] [] t67040 = true := by
  decide +kernel
def t67039 : CertTree := (.conflictDup 0 2 2 4)
theorem t67039_ok : checkTreeNode 12 85 10 [1,9,4,6,0,7,8,0,0,3,2] [] [] t67039 = true := by
  decide +kernel
def t67038 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67038_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,8,0,0,3,2] [9] [] t67038 = true := by
  decide +kernel
def t36114 : CertTree := (.dual 6 [(1,p 0x2689e314814a3122082)] [])
theorem t36114_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,0,7,8,3,2] [] [] t36114 = true := by
  decide +kernel
def t36113 : CertTree := (.branch false t67073 [(1,t67074),(4,t67075),(5,t67076),(8,t67077)])
theorem t36113_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,8,7,0,3,2] [] [] t36113 = true := by
  dsimp only [t36113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67073_ok,t67074_ok,t67075_ok,t67076_ok,t67077_ok]
  decide +kernel
def t36112 : CertTree := (.branch false t67068 [(1,t67069),(4,t67070),(6,t67071),(8,t67072)])
theorem t36112_ok : checkTreeNode 12 85 9 [1,0,4,6,0,8,0,7,0,3,2] [] [] t36112 = true := by
  dsimp only [t36112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67068_ok,t67069_ok,t67070_ok,t67071_ok,t67072_ok]
  decide +kernel
def t36111 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t36111_ok : checkTreeNode 12 85 9 [1,0,4,6,8,0,0,7,0,3,2] [] [] t36111 = true := by
  decide +kernel
def t36110 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513452902946),(3333,p 0x79a294a)] [])
theorem t36110_ok : checkTreeNode 12 85 9 [1,8,4,6,0,0,0,7,0,3,2] [] [] t36110 = true := by
  decide +kernel
def t36109 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t36109_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,0,7,0,3,2] [8] [] t36109 = true := by
  decide +kernel
def t36108 : CertTree := (.branch false t67063 [(1,t67064),(4,t67065),(5,t67066),(7,t67067)])
theorem t36108_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,7,0,8,3,2] [] [] t36108 = true := by
  dsimp only [t36108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67063_ok,t67064_ok,t67065_ok,t67066_ok,t67067_ok]
  decide +kernel
def t36107 : CertTree := (.branch false t67058 [(1,t67059),(4,t67060),(5,t67061),(8,t67062)])
theorem t36107_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,7,8,0,3,2] [] [] t36107 = true := by
  dsimp only [t36107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67058_ok,t67059_ok,t67060_ok,t67061_ok,t67062_ok]
  decide +kernel
def t36106 : CertTree := (.branch false t67053 [(1,t67054),(4,t67055),(7,t67056),(8,t67057)])
theorem t36106_ok : checkTreeNode 12 85 9 [1,0,4,6,0,8,7,0,0,3,2] [] [] t36106 = true := by
  dsimp only [t36106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67053_ok,t67054_ok,t67055_ok,t67056_ok,t67057_ok]
  decide +kernel
def t36105 : CertTree := (.dual 9999 [(333,p 0xbae5a0e44831439881cc3162882),(334,p 0xbae5a0e44731439881cc3162882),(333,p 0xbae5a0e447314398818c3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t36105_ok : checkTreeNode 12 85 9 [1,0,4,6,8,0,7,0,0,3,2] [] [] t36105 = true := by
  decide +kernel
def t36104 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t36104_ok : checkTreeNode 12 85 9 [1,8,4,6,0,0,7,0,0,3,2] [] [] t36104 = true := by
  decide +kernel
def t36103 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36103_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,7,0,0,3,2] [8] [] t36103 = true := by
  decide +kernel
def t36102 : CertTree := (.branch false t67048 [(1,t67049),(4,t67050),(6,t67051),(7,t67052)])
theorem t36102_ok : checkTreeNode 12 85 9 [1,0,4,6,0,7,0,0,8,3,2] [] [] t36102 = true := by
  dsimp only [t36102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67048_ok,t67049_ok,t67050_ok,t67051_ok,t67052_ok]
  decide +kernel
def t36101 : CertTree := (.branch false t67043 [(1,t67044),(4,t67045),(6,t67046),(8,t67047)])
theorem t36101_ok : checkTreeNode 12 85 9 [1,0,4,6,0,7,0,8,0,3,2] [] [] t36101 = true := by
  dsimp only [t36101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67043_ok,t67044_ok,t67045_ok,t67046_ok,t67047_ok]
  decide +kernel
def t36100 : CertTree := (.branch false t67038 [(1,t67039),(4,t67040),(7,t67041),(8,t67042)])
theorem t36100_ok : checkTreeNode 12 85 9 [1,0,4,6,0,7,8,0,0,3,2] [] [] t36100 = true := by
  dsimp only [t36100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67038_ok,t67039_ok,t67040_ok,t67041_ok,t67042_ok]
  decide +kernel
def t36099 : CertTree := (.dual 10001 [(60,p 0xbae990730739439c81ce3162882),(181,p 0xbae990730739439c81ce3122082),(964,p 0x2eba641cc1ce5122082),(60,p 0x2eaa641cc1ce5122082),(181,p 0x2e9a241cc1ce5122082),(120,p 0x174511ce6122082),(121,p 0x134511ce60e1882)] [])
theorem t36099_ok : checkTreeNode 12 85 9 [1,0,4,6,8,7,0,0,0,3,2] [] [] t36099 = true := by
  decide +kernel
def t36098 : CertTree := (.dual 4 [(1,p 0x174d120e61a3148)] [])
theorem t36098_ok : checkTreeNode 12 85 9 [1,8,4,6,0,7,0,0,0,3,2] [] [] t36098 = true := by
  decide +kernel
def t36097 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t36097_ok : checkTreeNode 12 85 9 [1,0,4,6,0,7,0,0,0,3,2] [8] [] t36097 = true := by
  decide +kernel
def t18372 : CertTree := (.conflictDup 2 4 8 10)
theorem t18372_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,0,0,7,3,2] [] [] t18372 = true := by
  decide +kernel
def t18371 : CertTree := (.branch false t36109 [(1,t36110),(4,t36111),(5,t36112),(6,t36113),(8,t36114)])
theorem t18371_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,0,7,0,3,2] [] [] t18371 = true := by
  dsimp only [t18371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36109_ok,t36110_ok,t36111_ok,t36112_ok,t36113_ok,t36114_ok]
  decide +kernel
def t18370 : CertTree := (.branch false t36103 [(1,t36104),(4,t36105),(5,t36106),(7,t36107),(8,t36108)])
theorem t18370_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,7,0,0,3,2] [] [] t18370 = true := by
  dsimp only [t18370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36103_ok,t36104_ok,t36105_ok,t36106_ok,t36107_ok,t36108_ok]
  decide +kernel
def t18369 : CertTree := (.branch false t36097 [(1,t36098),(4,t36099),(6,t36100),(7,t36101),(8,t36102)])
theorem t18369_ok : checkTreeNode 12 85 8 [1,0,4,6,0,7,0,0,0,3,2] [] [] t18369 = true := by
  dsimp only [t18369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36097_ok,t36098_ok,t36099_ok,t36100_ok,t36101_ok,t36102_ok]
  decide +kernel
def t18368 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t18368_ok : checkTreeNode 12 85 8 [1,0,4,6,7,0,0,0,0,3,2] [] [] t18368 = true := by
  decide +kernel
def t18367 : CertTree := (.dual 3 [(1,p 0x2e8a279a2948)] [])
theorem t18367_ok : checkTreeNode 12 85 8 [1,7,4,6,0,0,0,0,0,3,2] [] [] t18367 = true := by
  decide +kernel
def t18366 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394818a3162882),(1,p 0x2eba689e314814a3122082),(2,p 0x175d144f18a4122082),(3,p 0x174513cd14a40e1882),(1,p 0x113cd14a50a1082)] [])
theorem t18366_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,0,0,0,3,2] [7] [] t18366 = true := by
  decide +kernel
def t8606 : CertTree := (.branch false t18366 [(1,t18367),(4,t18368),(5,t18369),(6,t18370),(7,t18371),(8,t18372)])
theorem t8606_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,0,0,0,3,2] [] [] t8606 = true := by
  dsimp only [t8606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18366_ok,t18367_ok,t18368_ok,t18369_ok,t18370_ok,t18371_ok,t18372_ok]
  decide +kernel
end Pure12L85
