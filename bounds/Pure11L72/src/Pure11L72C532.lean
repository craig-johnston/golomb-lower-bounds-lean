import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t169636 : CertTree := (.conflictDup 0 3 8 10)
theorem t169636_ok : checkTreeNode 11 72 12 [2,1,11,4,9,7,5,10,8,6] [] [] t169636 = true := by
  decide +kernel
def t169635 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t169635_ok : checkTreeNode 11 72 12 [2,1,0,4,9,7,5,10,8,6] [11] [] t169635 = true := by
  decide +kernel
def t132877 : CertTree := (.conflictDup 3 6 7 10)
theorem t132877_ok : checkTreeNode 11 72 11 [2,1,0,4,8,10,5,9,7,6] [] [] t132877 = true := by
  decide +kernel
def t132876 : CertTree := (.conflictDup 0 3 8 10)
theorem t132876_ok : checkTreeNode 11 72 11 [2,1,10,4,8,0,5,9,7,6] [] [] t132876 = true := by
  decide +kernel
def t132875 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132875_ok : checkTreeNode 11 72 11 [2,1,0,4,8,0,5,9,7,6] [10] [] t132875 = true := by
  decide +kernel
def t132874 : CertTree := (.conflictDup 4 6 7 9)
theorem t132874_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,5,10,7,6] [] [] t132874 = true := by
  decide +kernel
def t132873 : CertTree := (.conflictDup 0 3 8 10)
theorem t132873_ok : checkTreeNode 11 72 11 [2,1,10,4,8,9,5,0,7,6] [] [] t132873 = true := by
  decide +kernel
def t132872 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132872_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,5,0,7,6] [10] [] t132872 = true := by
  decide +kernel
def t132871 : CertTree := (.conflictDup 5 7 7 9)
theorem t132871_ok : checkTreeNode 11 72 11 [2,1,0,4,9,10,5,7,8,6] [] [] t132871 = true := by
  decide +kernel
def t132870 : CertTree := (.conflictDup 2 4 8 10)
theorem t132870_ok : checkTreeNode 11 72 11 [2,1,10,4,9,0,5,7,8,6] [] [] t132870 = true := by
  decide +kernel
def t132869 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132869_ok : checkTreeNode 11 72 11 [2,1,0,4,9,0,5,7,8,6] [10] [] t132869 = true := by
  decide +kernel
def t132868 : CertTree := (.conflictDup 3 6 7 10)
theorem t132868_ok : checkTreeNode 11 72 11 [2,1,0,4,10,8,5,7,9,6] [] [] t132868 = true := by
  decide +kernel
def t132867 : CertTree := (.conflictDup 1 4 8 10)
theorem t132867_ok : checkTreeNode 11 72 11 [2,1,10,4,0,8,5,7,9,6] [] [] t132867 = true := by
  decide +kernel
def t132866 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132866_ok : checkTreeNode 11 72 11 [2,1,0,4,0,8,5,7,9,6] [10] [] t132866 = true := by
  decide +kernel
def t132865 : CertTree := (.branch false t169635 [(2,t169636)])
theorem t132865_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,5,10,8,6] [] [] t132865 = true := by
  dsimp only [t132865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169635_ok,t169636_ok]
  decide +kernel
def t132864 : CertTree := (.conflictDup 2 4 8 10)
theorem t132864_ok : checkTreeNode 11 72 11 [2,1,10,4,9,7,5,0,8,6] [] [] t132864 = true := by
  decide +kernel
def t132863 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132863_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,5,0,8,6] [10] [] t132863 = true := by
  decide +kernel
def t132862 : CertTree := (.conflictDup 4 6 7 9)
theorem t132862_ok : checkTreeNode 11 72 11 [2,1,0,4,10,7,5,8,9,6] [] [] t132862 = true := by
  decide +kernel
def t132861 : CertTree := (.conflictDup 1 4 8 10)
theorem t132861_ok : checkTreeNode 11 72 11 [2,1,10,4,0,7,5,8,9,6] [] [] t132861 = true := by
  decide +kernel
def t132860 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132860_ok : checkTreeNode 11 72 11 [2,1,0,4,0,7,5,8,9,6] [10] [] t132860 = true := by
  decide +kernel
def t132859 : CertTree := (.conflictDup 5 7 8 10)
theorem t132859_ok : checkTreeNode 11 72 11 [2,1,0,4,7,10,5,8,9,6] [] [] t132859 = true := by
  decide +kernel
def t132858 : CertTree := (.conflictDup 1 4 8 10)
theorem t132858_ok : checkTreeNode 11 72 11 [2,1,10,4,7,0,5,8,9,6] [] [] t132858 = true := by
  decide +kernel
def t132857 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132857_ok : checkTreeNode 11 72 11 [2,1,0,4,7,0,5,8,9,6] [10] [] t132857 = true := by
  decide +kernel
def t132856 : CertTree := (.conflictDup 3 6 7 10)
theorem t132856_ok : checkTreeNode 11 72 11 [2,1,0,4,8,10,5,9,6,7] [] [] t132856 = true := by
  decide +kernel
def t132855 : CertTree := (.conflictDup 0 3 8 10)
theorem t132855_ok : checkTreeNode 11 72 11 [2,1,10,4,8,0,5,9,6,7] [] [] t132855 = true := by
  decide +kernel
def t132854 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132854_ok : checkTreeNode 11 72 11 [2,1,0,4,8,0,5,9,6,7] [10] [] t132854 = true := by
  decide +kernel
def t132853 : CertTree := (.conflictDup 3 6 6 9)
theorem t132853_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,5,10,6,7] [] [] t132853 = true := by
  decide +kernel
def t132852 : CertTree := (.conflictDup 0 3 8 10)
theorem t132852_ok : checkTreeNode 11 72 11 [2,1,10,4,8,9,5,0,6,7] [] [] t132852 = true := by
  decide +kernel
def t132851 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132851_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,5,0,6,7] [10] [] t132851 = true := by
  decide +kernel
def t132850 : CertTree := (.conflictDup 4 6 7 9)
theorem t132850_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,5,10,6,8] [] [] t132850 = true := by
  decide +kernel
def t132849 : CertTree := (.conflictDup 2 4 8 10)
theorem t132849_ok : checkTreeNode 11 72 11 [2,1,10,4,9,7,5,0,6,8] [] [] t132849 = true := by
  decide +kernel
def t132848 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132848_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,5,0,6,8] [10] [] t132848 = true := by
  decide +kernel
def t132847 : CertTree := (.conflictDup 5 7 8 10)
theorem t132847_ok : checkTreeNode 11 72 11 [2,1,0,4,9,10,5,6,8,7] [] [] t132847 = true := by
  decide +kernel
def t132846 : CertTree := (.conflictDup 1 4 8 10)
theorem t132846_ok : checkTreeNode 11 72 11 [2,1,10,4,9,0,5,6,8,7] [] [] t132846 = true := by
  decide +kernel
def t132845 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132845_ok : checkTreeNode 11 72 11 [2,1,0,4,9,0,5,6,8,7] [10] [] t132845 = true := by
  decide +kernel
def t132844 : CertTree := (.conflictDup 3 5 6 8)
theorem t132844_ok : checkTreeNode 11 72 11 [2,1,0,4,10,6,5,9,8,7] [] [] t132844 = true := by
  decide +kernel
def t132843 : CertTree := (.conflictDup 1 4 8 10)
theorem t132843_ok : checkTreeNode 11 72 11 [2,1,10,4,0,6,5,9,8,7] [] [] t132843 = true := by
  decide +kernel
def t132842 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132842_ok : checkTreeNode 11 72 11 [2,1,0,4,0,6,5,9,8,7] [10] [] t132842 = true := by
  decide +kernel
def t93126 : CertTree := (.branch false t132875 [(2,t132876),(5,t132877)])
theorem t93126_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,5,9,7,6] [] [] t93126 = true := by
  dsimp only [t93126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132875_ok,t132876_ok,t132877_ok]
  decide +kernel
def t93125 : CertTree := (.branch false t132872 [(2,t132873),(7,t132874)])
theorem t93125_ok : checkTreeNode 11 72 10 [2,1,0,4,8,9,5,0,7,6] [] [] t93125 = true := by
  dsimp only [t93125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132872_ok,t132873_ok,t132874_ok]
  decide +kernel
def t93124 : CertTree := (.conflictDup 2 4 8 10)
theorem t93124_ok : checkTreeNode 11 72 10 [2,1,9,4,8,0,5,0,7,6] [] [] t93124 = true := by
  decide +kernel
def t93123 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93123_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,5,0,7,6] [9] [] t93123 = true := by
  decide +kernel
def t93122 : CertTree := (.conflictDup 5 7 8 10)
theorem t93122_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,5,7,8,6] [] [] t93122 = true := by
  decide +kernel
def t93121 : CertTree := (.branch false t132869 [(2,t132870),(5,t132871)])
theorem t93121_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,5,7,8,6] [] [] t93121 = true := by
  dsimp only [t93121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132869_ok,t132870_ok,t132871_ok]
  decide +kernel
def t93120 : CertTree := (.conflictDup 1 4 8 10)
theorem t93120_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,5,7,8,6] [] [] t93120 = true := by
  decide +kernel
def t93119 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93119_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,5,7,8,6] [9] [] t93119 = true := by
  decide +kernel
def t93118 : CertTree := (.branch false t132866 [(2,t132867),(4,t132868)])
theorem t93118_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,5,7,9,6] [] [] t93118 = true := by
  dsimp only [t93118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132866_ok,t132867_ok,t132868_ok]
  decide +kernel
def t93117 : CertTree := (.conflictDup 3 5 5 7)
theorem t93117_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,5,7,0,6] [] [] t93117 = true := by
  decide +kernel
def t93116 : CertTree := (.conflictDup 0 3 6 8)
theorem t93116_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,5,7,0,6] [] [] t93116 = true := by
  decide +kernel
def t93115 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93115_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,5,7,0,6] [9] [] t93115 = true := by
  decide +kernel
def t93114 : CertTree := (.conflictDup 6 8 8 10)
theorem t93114_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,5,9,8,6] [] [] t93114 = true := by
  decide +kernel
def t93113 : CertTree := (.branch false t132863 [(2,t132864),(7,t132865)])
theorem t93113_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,5,0,8,6] [] [] t93113 = true := by
  dsimp only [t93113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132863_ok,t132864_ok,t132865_ok]
  decide +kernel
def t93112 : CertTree := (.conflictDup 1 4 8 10)
theorem t93112_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,5,0,8,6] [] [] t93112 = true := by
  decide +kernel
def t93111 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93111_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,5,0,8,6] [9] [] t93111 = true := by
  decide +kernel
def t93110 : CertTree := (.branch false t132860 [(2,t132861),(4,t132862)])
theorem t93110_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,5,8,9,6] [] [] t93110 = true := by
  dsimp only [t93110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132860_ok,t132861_ok,t132862_ok]
  decide +kernel
def t93109 : CertTree := (.conflictDup 3 5 6 8)
theorem t93109_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,5,8,0,6] [] [] t93109 = true := by
  decide +kernel
def t93108 : CertTree := (.conflictDup 2 4 6 8)
theorem t93108_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,5,8,0,6] [] [] t93108 = true := by
  decide +kernel
def t93107 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93107_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,5,8,0,6] [9] [] t93107 = true := by
  decide +kernel
def t93106 : CertTree := (.conflictDup 6 8 8 10)
theorem t93106_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,5,9,8,6] [] [] t93106 = true := by
  decide +kernel
def t93105 : CertTree := (.conflictDup 5 7 8 10)
theorem t93105_ok : checkTreeNode 11 72 10 [2,1,0,4,7,9,5,0,8,6] [] [] t93105 = true := by
  decide +kernel
def t93104 : CertTree := (.conflictDup 1 4 8 10)
theorem t93104_ok : checkTreeNode 11 72 10 [2,1,9,4,7,0,5,0,8,6] [] [] t93104 = true := by
  decide +kernel
def t93103 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93103_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,5,0,8,6] [9] [] t93103 = true := by
  decide +kernel
def t93102 : CertTree := (.branch false t132857 [(2,t132858),(5,t132859)])
theorem t93102_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,5,8,9,6] [] [] t93102 = true := by
  dsimp only [t93102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132857_ok,t132858_ok,t132859_ok]
  decide +kernel
def t93101 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t93101_ok : checkTreeNode 11 72 10 [2,1,0,4,7,9,5,8,0,6] [] [] t93101 = true := by
  decide +kernel
def t93100 : CertTree := (.conflictDup 2 4 6 8)
theorem t93100_ok : checkTreeNode 11 72 10 [2,1,9,4,7,0,5,8,0,6] [] [] t93100 = true := by
  decide +kernel
def t93099 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93099_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,5,8,0,6] [9] [] t93099 = true := by
  decide +kernel
def t93098 : CertTree := (.conflictDup 4 6 8 10)
theorem t93098_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,5,0,9,6] [] [] t93098 = true := by
  decide +kernel
def t93097 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t93097_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,5,9,0,6] [] [] t93097 = true := by
  decide +kernel
def t93096 : CertTree := (.conflictDup 2 4 5 7)
theorem t93096_ok : checkTreeNode 11 72 10 [2,1,9,4,7,8,5,0,0,6] [] [] t93096 = true := by
  decide +kernel
def t93095 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93095_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,5,0,0,6] [9] [] t93095 = true := by
  decide +kernel
def t93094 : CertTree := (.branch false t132854 [(2,t132855),(5,t132856)])
theorem t93094_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,5,9,6,7] [] [] t93094 = true := by
  dsimp only [t93094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132854_ok,t132855_ok,t132856_ok]
  decide +kernel
def t93093 : CertTree := (.branch false t132851 [(2,t132852),(7,t132853)])
theorem t93093_ok : checkTreeNode 11 72 10 [2,1,0,4,8,9,5,0,6,7] [] [] t93093 = true := by
  dsimp only [t93093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132851_ok,t132852_ok,t132853_ok]
  decide +kernel
def t93092 : CertTree := (.conflictDup 2 4 8 10)
theorem t93092_ok : checkTreeNode 11 72 10 [2,1,9,4,8,0,5,0,6,7] [] [] t93092 = true := by
  decide +kernel
def t93091 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93091_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,5,0,6,7] [9] [] t93091 = true := by
  decide +kernel
def t93090 : CertTree := (.conflictDup 5 7 8 10)
theorem t93090_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,5,7,6,8] [] [] t93090 = true := by
  decide +kernel
def t93089 : CertTree := (.conflictDup 3 5 7 9)
theorem t93089_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,5,7,6,8] [] [] t93089 = true := by
  decide +kernel
def t93088 : CertTree := (.conflictDup 1 4 8 10)
theorem t93088_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,5,7,6,8] [] [] t93088 = true := by
  decide +kernel
def t93087 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93087_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,5,7,6,8] [9] [] t93087 = true := by
  decide +kernel
def t93086 : CertTree := (.conflictDup 6 8 8 10)
theorem t93086_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,5,9,6,8] [] [] t93086 = true := by
  decide +kernel
def t93085 : CertTree := (.branch false t132848 [(2,t132849),(7,t132850)])
theorem t93085_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,5,0,6,8] [] [] t93085 = true := by
  dsimp only [t93085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132848_ok,t132849_ok,t132850_ok]
  decide +kernel
def t93084 : CertTree := (.conflictDup 1 4 8 10)
theorem t93084_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,5,0,6,8] [] [] t93084 = true := by
  decide +kernel
def t93083 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93083_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,5,0,6,8] [9] [] t93083 = true := by
  decide +kernel
def t93082 : CertTree := (.conflictDup 5 7 7 9)
theorem t93082_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,5,6,8,7] [] [] t93082 = true := by
  decide +kernel
def t93081 : CertTree := (.branch false t132845 [(2,t132846),(5,t132847)])
theorem t93081_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,5,6,8,7] [] [] t93081 = true := by
  dsimp only [t93081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132845_ok,t132846_ok,t132847_ok]
  decide +kernel
def t93080 : CertTree := (.conflictDup 1 4 7 9)
theorem t93080_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,5,6,8,7] [] [] t93080 = true := by
  decide +kernel
def t93079 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93079_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,5,6,8,7] [9] [] t93079 = true := by
  decide +kernel
def t93078 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t93078_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,5,6,9,7] [] [] t93078 = true := by
  decide +kernel
def t93077 : CertTree := (.conflictDup 3 5 5 7)
theorem t93077_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,5,6,0,7] [] [] t93077 = true := by
  decide +kernel
def t93076 : CertTree := (.conflictDup 2 4 5 7)
theorem t93076_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,5,6,0,7] [] [] t93076 = true := by
  decide +kernel
def t93075 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93075_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,5,6,0,7] [9] [] t93075 = true := by
  decide +kernel
def t93074 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t93074_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,5,6,7,8] [] [] t93074 = true := by
  decide +kernel
def t93073 : CertTree := (.conflictDup 3 5 7 9)
theorem t93073_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,5,6,7,8] [] [] t93073 = true := by
  decide +kernel
def t93072 : CertTree := (.conflictDup 2 4 7 9)
theorem t93072_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,5,6,7,8] [] [] t93072 = true := by
  decide +kernel
def t93071 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93071_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,5,6,7,8] [9] [] t93071 = true := by
  decide +kernel
def t93070 : CertTree := (.branch false t132842 [(2,t132843),(4,t132844)])
theorem t93070_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,5,9,8,7] [] [] t93070 = true := by
  dsimp only [t93070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132842_ok,t132843_ok,t132844_ok]
  decide +kernel
def t93069 : CertTree := (.conflictDup 4 6 8 10)
theorem t93069_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,5,0,8,7] [] [] t93069 = true := by
  decide +kernel
def t93068 : CertTree := (.dual 10001 [(1667,p 0x22420e21061e2948),(1666,p 0x44841c294a),(1667,p 0x8420294a)] [])
theorem t93068_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,5,0,8,7] [] [] t93068 = true := by
  decide +kernel
def t93067 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93067_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,5,0,8,7] [9] [] t93067 = true := by
  decide +kernel
def t93066 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t93066_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,5,8,9,7] [] [] t93066 = true := by
  decide +kernel
def t93065 : CertTree := (.conflictDup 3 5 6 8)
theorem t93065_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,5,8,0,7] [] [] t93065 = true := by
  decide +kernel
def t93064 : CertTree := (.conflictDup 2 4 6 8)
theorem t93064_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,5,8,0,7] [] [] t93064 = true := by
  decide +kernel
def t93063 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93063_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,5,8,0,7] [9] [] t93063 = true := by
  decide +kernel
def t93062 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t93062_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,5,9,7,8] [] [] t93062 = true := by
  decide +kernel
def t93061 : CertTree := (.conflictDup 4 6 8 10)
theorem t93061_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,5,0,7,8] [] [] t93061 = true := by
  decide +kernel
def t93060 : CertTree := (.dual 10001 [(1667,p 0x22420e21061e2948),(1666,p 0x44841c294a),(1667,p 0x8420294a)] [])
theorem t93060_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,5,0,7,8] [] [] t93060 = true := by
  decide +kernel
def t93059 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93059_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,5,0,7,8] [9] [] t93059 = true := by
  decide +kernel
def t56359 : CertTree := (.conflictDup 6 8 8 10)
theorem t56359_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,8,7,6] [] [] t56359 = true := by
  decide +kernel
def t56358 : CertTree := (.conflictDup 5 7 8 10)
theorem t56358_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,5,0,7,6] [] [] t56358 = true := by
  decide +kernel
def t56357 : CertTree := (.branch false t93123 [(2,t93124),(5,t93125),(7,t93126)])
theorem t56357_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,5,0,7,6] [] [] t56357 = true := by
  dsimp only [t56357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93123_ok,t93124_ok,t93125_ok,t93126_ok]
  decide +kernel
def t56356 : CertTree := (.conflictDup 1 4 8 10)
theorem t56356_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,5,0,7,6] [] [] t56356 = true := by
  decide +kernel
def t56355 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t56355_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,0,7,6] [8] [] t56355 = true := by
  decide +kernel
def t56354 : CertTree := (.branch false t93119 [(2,t93120),(4,t93121),(5,t93122)])
theorem t56354_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,7,8,6] [] [] t56354 = true := by
  dsimp only [t56354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93119_ok,t93120_ok,t93121_ok,t93122_ok]
  decide +kernel
def t56353 : CertTree := (.branch false t93115 [(2,t93116),(4,t93117),(8,t93118)])
theorem t56353_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,5,7,0,6] [] [] t56353 = true := by
  dsimp only [t56353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93115_ok,t93116_ok,t93117_ok,t93118_ok]
  decide +kernel
def t56352 : CertTree := (.conflictDup 3 5 6 8)
theorem t56352_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,5,7,0,6] [] [] t56352 = true := by
  decide +kernel
def t56351 : CertTree := (.conflictDup 2 4 6 8)
theorem t56351_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,5,7,0,6] [] [] t56351 = true := by
  decide +kernel
def t56350 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t56350_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,7,0,6] [8] [] t56350 = true := by
  decide +kernel
def t56349 : CertTree := (.branch false t93111 [(2,t93112),(4,t93113),(7,t93114)])
theorem t56349_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,5,0,8,6] [] [] t56349 = true := by
  dsimp only [t56349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93111_ok,t93112_ok,t93113_ok,t93114_ok]
  decide +kernel
def t56348 : CertTree := (.branch false t93107 [(2,t93108),(4,t93109),(8,t93110)])
theorem t56348_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,5,8,0,6] [] [] t56348 = true := by
  dsimp only [t56348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93107_ok,t93108_ok,t93109_ok,t93110_ok]
  decide +kernel
def t56347 : CertTree := (.conflictDup 3 5 5 7)
theorem t56347_ok : checkTreeNode 11 72 9 [2,1,0,4,8,7,5,0,0,6] [] [] t56347 = true := by
  decide +kernel
def t56346 : CertTree := (.conflictDup 2 4 5 7)
theorem t56346_ok : checkTreeNode 11 72 9 [2,1,8,4,0,7,5,0,0,6] [] [] t56346 = true := by
  decide +kernel
def t56345 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t56345_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,5,0,0,6] [8] [] t56345 = true := by
  decide +kernel
def t56344 : CertTree := (.branch false t93103 [(2,t93104),(5,t93105),(7,t93106)])
theorem t56344_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,5,0,8,6] [] [] t56344 = true := by
  dsimp only [t56344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93103_ok,t93104_ok,t93105_ok,t93106_ok]
  decide +kernel
def t56343 : CertTree := (.branch false t93099 [(2,t93100),(5,t93101),(8,t93102)])
theorem t56343_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,5,8,0,6] [] [] t56343 = true := by
  dsimp only [t56343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93099_ok,t93100_ok,t93101_ok,t93102_ok]
  decide +kernel
def t56342 : CertTree := (.branch false t93095 [(2,t93096),(7,t93097),(8,t93098)])
theorem t56342_ok : checkTreeNode 11 72 9 [2,1,0,4,7,8,5,0,0,6] [] [] t56342 = true := by
  dsimp only [t56342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93095_ok,t93096_ok,t93097_ok,t93098_ok]
  decide +kernel
def t56341 : CertTree := (.conflictDup 0 3 3 5)
theorem t56341_ok : checkTreeNode 11 72 9 [2,1,8,4,7,0,5,0,0,6] [] [] t56341 = true := by
  decide +kernel
def t56340 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t56340_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,5,0,0,6] [8] [] t56340 = true := by
  decide +kernel
def t56339 : CertTree := (.conflictDup 6 8 8 10)
theorem t56339_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,8,6,7] [] [] t56339 = true := by
  decide +kernel
def t56338 : CertTree := (.conflictDup 5 7 8 10)
theorem t56338_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,5,0,6,7] [] [] t56338 = true := by
  decide +kernel
def t56337 : CertTree := (.branch false t93091 [(2,t93092),(5,t93093),(7,t93094)])
theorem t56337_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,5,0,6,7] [] [] t56337 = true := by
  dsimp only [t56337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93091_ok,t93092_ok,t93093_ok,t93094_ok]
  decide +kernel
def t56336 : CertTree := (.conflictDup 1 4 8 10)
theorem t56336_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,5,0,6,7] [] [] t56336 = true := by
  decide +kernel
def t56335 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t56335_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,0,6,7] [8] [] t56335 = true := by
  decide +kernel
def t56334 : CertTree := (.branch false t93087 [(2,t93088),(4,t93089),(5,t93090)])
theorem t56334_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,7,6,8] [] [] t56334 = true := by
  dsimp only [t56334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93087_ok,t93088_ok,t93089_ok,t93090_ok]
  decide +kernel
def t56333 : CertTree := (.conflictDup 5 7 7 9)
theorem t56333_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,5,7,6,0] [] [] t56333 = true := by
  decide +kernel
def t56332 : CertTree := (.conflictDup 3 5 6 8)
theorem t56332_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,5,7,6,0] [] [] t56332 = true := by
  decide +kernel
def t56331 : CertTree := (.conflictDup 1 4 7 9)
theorem t56331_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,5,7,6,0] [] [] t56331 = true := by
  decide +kernel
def t56330 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t56330_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,7,6,0] [8] [] t56330 = true := by
  decide +kernel
def t56329 : CertTree := (.branch false t93083 [(2,t93084),(4,t93085),(7,t93086)])
theorem t56329_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,5,0,6,8] [] [] t56329 = true := by
  dsimp only [t56329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93083_ok,t93084_ok,t93085_ok,t93086_ok]
  decide +kernel
def t56328 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t56328_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,5,8,6,0] [] [] t56328 = true := by
  decide +kernel
def t56327 : CertTree := (.conflictDup 3 5 5 7)
theorem t56327_ok : checkTreeNode 11 72 9 [2,1,0,4,8,7,5,0,6,0] [] [] t56327 = true := by
  decide +kernel
def t56326 : CertTree := (.conflictDup 2 4 5 7)
theorem t56326_ok : checkTreeNode 11 72 9 [2,1,8,4,0,7,5,0,6,0] [] [] t56326 = true := by
  decide +kernel
def t56325 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t56325_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,5,0,6,0] [8] [] t56325 = true := by
  decide +kernel
def t56324 : CertTree := (.branch false t93079 [(2,t93080),(4,t93081),(5,t93082)])
theorem t56324_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,6,8,7] [] [] t56324 = true := by
  dsimp only [t56324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93079_ok,t93080_ok,t93081_ok,t93082_ok]
  decide +kernel
def t56323 : CertTree := (.branch false t93075 [(2,t93076),(4,t93077),(8,t93078)])
theorem t56323_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,5,6,0,7] [] [] t56323 = true := by
  dsimp only [t56323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93075_ok,t93076_ok,t93077_ok,t93078_ok]
  decide +kernel
def t56322 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2)] [])
theorem t56322_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,5,6,0,7] [] [] t56322 = true := by
  decide +kernel
def t56321 : CertTree := (.conflictDup 0 3 6 8)
theorem t56321_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,5,6,0,7] [] [] t56321 = true := by
  decide +kernel
def t56320 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t56320_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,6,0,7] [8] [] t56320 = true := by
  decide +kernel
def t56319 : CertTree := (.branch false t93071 [(2,t93072),(4,t93073),(5,t93074)])
theorem t56319_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,6,7,8] [] [] t56319 = true := by
  dsimp only [t56319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93071_ok,t93072_ok,t93073_ok,t93074_ok]
  decide +kernel
def t56318 : CertTree := (.conflictDup 5 7 7 9)
theorem t56318_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,5,6,7,0] [] [] t56318 = true := by
  decide +kernel
def t56317 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e4c731439882c518820c2),(666,p 0xa94a48a520528e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t56317_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,5,6,7,0] [] [] t56317 = true := by
  decide +kernel
def t56316 : CertTree := (.conflictDup 1 4 7 9)
theorem t56316_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,5,6,7,0] [] [] t56316 = true := by
  decide +kernel
def t56315 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t56315_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,5,6,7,0] [8] [] t56315 = true := by
  decide +kernel
def t56314 : CertTree := (.branch false t93067 [(2,t93068),(4,t93069),(7,t93070)])
theorem t56314_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,5,0,8,7] [] [] t56314 = true := by
  dsimp only [t56314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93067_ok,t93068_ok,t93069_ok,t93070_ok]
  decide +kernel
def t56313 : CertTree := (.branch false t93063 [(2,t93064),(4,t93065),(8,t93066)])
theorem t56313_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,5,8,0,7] [] [] t56313 = true := by
  dsimp only [t56313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93063_ok,t93064_ok,t93065_ok,t93066_ok]
  decide +kernel
def t56312 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t56312_ok : checkTreeNode 11 72 9 [2,1,0,4,8,6,5,0,0,7] [] [] t56312 = true := by
  decide +kernel
def t56311 : CertTree := (.conflictDup 0 3 5 7)
theorem t56311_ok : checkTreeNode 11 72 9 [2,1,8,4,0,6,5,0,0,7] [] [] t56311 = true := by
  decide +kernel
def t56310 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t56310_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,5,0,0,7] [8] [] t56310 = true := by
  decide +kernel
def t56309 : CertTree := (.branch false t93059 [(2,t93060),(4,t93061),(7,t93062)])
theorem t56309_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,5,0,7,8] [] [] t56309 = true := by
  dsimp only [t56309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93059_ok,t93060_ok,t93061_ok,t93062_ok]
  decide +kernel
def t56308 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t56308_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,5,8,7,0] [] [] t56308 = true := by
  decide +kernel
def t56307 : CertTree := (.dual 10003 [(455,p 0xa94a495290714830a4144a083c718838c2),(454,p 0x2a529254a41c4a0c2c418820c2),(5455,p 0x5294)] [])
theorem t56307_ok : checkTreeNode 11 72 9 [2,1,0,4,8,6,5,0,7,0] [] [] t56307 = true := by
  decide +kernel
def t56306 : CertTree := (.conflictDup 0 3 5 7)
theorem t56306_ok : checkTreeNode 11 72 9 [2,1,8,4,0,6,5,0,7,0] [] [] t56306 = true := by
  decide +kernel
def t56305 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t56305_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,5,0,7,0] [8] [] t56305 = true := by
  decide +kernel
def t29033 : CertTree := (.branch false t56355 [(2,t56356),(4,t56357),(5,t56358),(7,t56359)])
theorem t29033_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,5,0,7,6] [] [] t29033 = true := by
  dsimp only [t29033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56355_ok,t56356_ok,t56357_ok,t56358_ok,t56359_ok]
  decide +kernel
def t29032 : CertTree := (.branch false t56350 [(2,t56351),(4,t56352),(5,t56353),(8,t56354)])
theorem t29032_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,5,7,0,6] [] [] t29032 = true := by
  dsimp only [t29032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56350_ok,t56351_ok,t56352_ok,t56353_ok,t56354_ok]
  decide +kernel
def t29031 : CertTree := (.branch false t56345 [(2,t56346),(4,t56347),(7,t56348),(8,t56349)])
theorem t29031_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,5,0,0,6] [] [] t29031 = true := by
  dsimp only [t29031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56345_ok,t56346_ok,t56347_ok,t56348_ok,t56349_ok]
  decide +kernel
def t29030 : CertTree := (.branch false t56340 [(2,t56341),(5,t56342),(7,t56343),(8,t56344)])
theorem t29030_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,5,0,0,6] [] [] t29030 = true := by
  dsimp only [t29030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56340_ok,t56341_ok,t56342_ok,t56343_ok,t56344_ok]
  decide +kernel
def t29029 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t29029_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,5,0,0,6] [] [] t29029 = true := by
  decide +kernel
def t29028 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t29028_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,5,0,0,6] [7] [] t29028 = true := by
  decide +kernel
def t29027 : CertTree := (.branch false t56335 [(2,t56336),(4,t56337),(5,t56338),(7,t56339)])
theorem t29027_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,5,0,6,7] [] [] t29027 = true := by
  dsimp only [t29027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56335_ok,t56336_ok,t56337_ok,t56338_ok,t56339_ok]
  decide +kernel
def t29026 : CertTree := (.branch false t56330 [(2,t56331),(4,t56332),(5,t56333),(9,t56334)])
theorem t29026_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,5,7,6,0] [] [] t29026 = true := by
  dsimp only [t29026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56330_ok,t56331_ok,t56332_ok,t56333_ok,t56334_ok]
  decide +kernel
def t29025 : CertTree := (.branch false t56325 [(2,t56326),(4,t56327),(7,t56328),(9,t56329)])
theorem t29025_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,5,0,6,0] [] [] t29025 = true := by
  dsimp only [t29025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56325_ok,t56326_ok,t56327_ok,t56328_ok,t56329_ok]
  decide +kernel
def t29024 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t29024_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,5,0,6,0] [] [] t29024 = true := by
  decide +kernel
def t29023 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t29023_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,5,0,6,0] [] [] t29023 = true := by
  decide +kernel
def t29022 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t29022_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,5,0,6,0] [7] [] t29022 = true := by
  decide +kernel
def t29021 : CertTree := (.branch false t56320 [(2,t56321),(4,t56322),(5,t56323),(8,t56324)])
theorem t29021_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,5,6,0,7] [] [] t29021 = true := by
  dsimp only [t29021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56320_ok,t56321_ok,t56322_ok,t56323_ok,t56324_ok]
  decide +kernel
def t29020 : CertTree := (.branch false t56315 [(2,t56316),(4,t56317),(5,t56318),(9,t56319)])
theorem t29020_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,5,6,7,0] [] [] t29020 = true := by
  dsimp only [t29020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56315_ok,t56316_ok,t56317_ok,t56318_ok,t56319_ok]
  decide +kernel
def t29019 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29019_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,5,6,0,0] [] [] t29019 = true := by
  decide +kernel
def t29018 : CertTree := (.conflictDup 3 5 6 8)
theorem t29018_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,5,6,0,0] [] [] t29018 = true := by
  decide +kernel
def t29017 : CertTree := (.conflictDup 2 4 6 8)
theorem t29017_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,5,6,0,0] [] [] t29017 = true := by
  decide +kernel
def t29016 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t29016_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,5,6,0,0] [7] [] t29016 = true := by
  decide +kernel
def t29015 : CertTree := (.branch false t56310 [(2,t56311),(4,t56312),(7,t56313),(8,t56314)])
theorem t29015_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,5,0,0,7] [] [] t29015 = true := by
  dsimp only [t29015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56310_ok,t56311_ok,t56312_ok,t56313_ok,t56314_ok]
  decide +kernel
def t29014 : CertTree := (.branch false t56305 [(2,t56306),(4,t56307),(7,t56308),(9,t56309)])
theorem t29014_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,5,0,7,0] [] [] t29014 = true := by
  dsimp only [t29014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56305_ok,t56306_ok,t56307_ok,t56308_ok,t56309_ok]
  decide +kernel
def t29013 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29013_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,5,7,0,0] [] [] t29013 = true := by
  decide +kernel
def t29012 : CertTree := (.conflictDup 3 5 5 7)
theorem t29012_ok : checkTreeNode 11 72 8 [2,1,0,4,7,6,5,0,0,0] [] [] t29012 = true := by
  decide +kernel
def t29011 : CertTree := (.conflictDup 2 4 5 7)
theorem t29011_ok : checkTreeNode 11 72 8 [2,1,7,4,0,6,5,0,0,0] [] [] t29011 = true := by
  decide +kernel
def t29010 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t29010_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,5,0,0,0] [7] [] t29010 = true := by
  decide +kernel
def t12108 : CertTree := (.branch false t29028 [(2,t29029),(4,t29030),(5,t29031),(7,t29032),(8,t29033)])
theorem t12108_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,5,0,0,6] [] [] t12108 = true := by
  dsimp only [t12108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29028_ok,t29029_ok,t29030_ok,t29031_ok,t29032_ok,t29033_ok]
  decide +kernel
def t12107 : CertTree := (.branch false t29022 [(2,t29023),(4,t29024),(5,t29025),(7,t29026),(9,t29027)])
theorem t12107_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,5,0,6,0] [] [] t12107 = true := by
  dsimp only [t12107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29022_ok,t29023_ok,t29024_ok,t29025_ok,t29026_ok,t29027_ok]
  decide +kernel
def t12106 : CertTree := (.branch false t29016 [(2,t29017),(4,t29018),(5,t29019),(8,t29020),(9,t29021)])
theorem t12106_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,5,6,0,0] [] [] t12106 = true := by
  dsimp only [t12106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29016_ok,t29017_ok,t29018_ok,t29019_ok,t29020_ok,t29021_ok]
  decide +kernel
def t12105 : CertTree := (.branch false t29010 [(2,t29011),(4,t29012),(7,t29013),(8,t29014),(9,t29015)])
theorem t12105_ok : checkTreeNode 11 72 7 [2,1,0,4,0,6,5,0,0,0] [] [] t12105 = true := by
  dsimp only [t12105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29010_ok,t29011_ok,t29012_ok,t29013_ok,t29014_ok,t29015_ok]
  decide +kernel
def t12104 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t12104_ok : checkTreeNode 11 72 7 [2,1,0,4,6,0,5,0,0,0] [] [] t12104 = true := by
  decide +kernel
def t12103 : CertTree := (.dual 30 [(1,p 0x2aaaa520e5511ca40c51852882942),(2,p 0xaaaa9483913c62902946),(2,p 0x1554a42079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t12103_ok : checkTreeNode 11 72 7 [2,1,6,4,0,0,5,0,0,0] [] [] t12103 = true := by
  decide +kernel
def t12102 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t12102_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,5,0,0,0] [6] [] t12102 = true := by
  decide +kernel
def t3806 : CertTree := (.branch false t12102 [(2,t12103),(4,t12104),(5,t12105),(7,t12106),(8,t12107),(9,t12108)])
theorem t3806_ok : checkTreeNode 11 72 6 [2,1,0,4,0,0,5,0,0,0] [] [] t3806 = true := by
  dsimp only [t3806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12102_ok,t12103_ok,t12104_ok,t12105_ok,t12106_ok,t12107_ok,t12108_ok]
  decide +kernel
end Pure11L72
