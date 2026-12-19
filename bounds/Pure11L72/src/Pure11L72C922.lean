import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t212190 : CertTree := (.conflictDup 1 3 5 7)
theorem t212190_ok : checkTreeNode 11 72 14 [1,13,10,7,8,11,12,4,2,3] [] [] t212190 = true := by
  decide +kernel
def t212189 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t212189_ok : checkTreeNode 11 72 14 [1,0,10,7,8,11,12,4,2,3] [13] [] t212189 = true := by
  decide +kernel
def t192137 : CertTree := (.conflictDup 2 4 6 10)
theorem t192137_ok : checkTreeNode 11 72 13 [1,0,11,10,8,7,12,4,2,3] [] [] t192137 = true := by
  decide +kernel
def t192136 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t192136_ok : checkTreeNode 11 72 13 [1,12,11,10,8,7,0,4,2,3] [] [] t192136 = true := by
  decide +kernel
def t192135 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192135_ok : checkTreeNode 11 72 13 [1,0,11,10,8,7,0,4,2,3] [12] [] t192135 = true := by
  decide +kernel
def t192134 : CertTree := (.conflictDup 2 4 6 10)
theorem t192134_ok : checkTreeNode 11 72 13 [1,0,10,11,8,7,12,4,2,3] [] [] t192134 = true := by
  decide +kernel
def t192133 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t192133_ok : checkTreeNode 11 72 13 [1,12,10,11,8,7,0,4,2,3] [] [] t192133 = true := by
  decide +kernel
def t192132 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192132_ok : checkTreeNode 11 72 13 [1,0,10,11,8,7,0,4,2,3] [12] [] t192132 = true := by
  decide +kernel
def t192131 : CertTree := (.conflictDup 3 5 6 9)
theorem t192131_ok : checkTreeNode 11 72 13 [1,0,11,8,10,7,12,4,2,3] [] [] t192131 = true := by
  decide +kernel
def t192130 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t192130_ok : checkTreeNode 11 72 13 [1,12,11,8,10,7,0,4,2,3] [] [] t192130 = true := by
  decide +kernel
def t192129 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192129_ok : checkTreeNode 11 72 13 [1,0,11,8,10,7,0,4,2,3] [12] [] t192129 = true := by
  decide +kernel
def t192128 : CertTree := (.conflictDup 3 5 6 10)
theorem t192128_ok : checkTreeNode 11 72 13 [1,0,8,11,10,7,12,4,2,3] [] [] t192128 = true := by
  decide +kernel
def t192127 : CertTree := (.conflictDup 0 3 3 5)
theorem t192127_ok : checkTreeNode 11 72 13 [1,12,8,11,10,7,0,4,2,3] [] [] t192127 = true := by
  decide +kernel
def t192126 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192126_ok : checkTreeNode 11 72 13 [1,0,8,11,10,7,0,4,2,3] [12] [] t192126 = true := by
  decide +kernel
def t192125 : CertTree := (.conflictDup 2 4 6 10)
theorem t192125_ok : checkTreeNode 11 72 13 [1,0,11,10,7,8,12,4,2,3] [] [] t192125 = true := by
  decide +kernel
def t192124 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t192124_ok : checkTreeNode 11 72 13 [1,12,11,10,7,8,0,4,2,3] [] [] t192124 = true := by
  decide +kernel
def t192123 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192123_ok : checkTreeNode 11 72 13 [1,0,11,10,7,8,0,4,2,3] [12] [] t192123 = true := by
  decide +kernel
def t192122 : CertTree := (.conflictDup 2 4 6 10)
theorem t192122_ok : checkTreeNode 11 72 13 [1,0,10,11,7,8,12,4,2,3] [] [] t192122 = true := by
  decide +kernel
def t192121 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t192121_ok : checkTreeNode 11 72 13 [1,12,10,11,7,8,0,4,2,3] [] [] t192121 = true := by
  decide +kernel
def t192120 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192120_ok : checkTreeNode 11 72 13 [1,0,10,11,7,8,0,4,2,3] [12] [] t192120 = true := by
  decide +kernel
def t192119 : CertTree := (.conflictDup 2 5 5 8)
theorem t192119_ok : checkTreeNode 11 72 13 [1,0,11,8,7,10,12,4,2,3] [] [] t192119 = true := by
  decide +kernel
def t192118 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t192118_ok : checkTreeNode 11 72 13 [1,12,11,8,7,10,0,4,2,3] [] [] t192118 = true := by
  decide +kernel
def t192117 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192117_ok : checkTreeNode 11 72 13 [1,0,11,8,7,10,0,4,2,3] [12] [] t192117 = true := by
  decide +kernel
def t192116 : CertTree := (.conflictDup 3 5 6 9)
theorem t192116_ok : checkTreeNode 11 72 13 [1,0,8,11,7,10,12,4,2,3] [] [] t192116 = true := by
  decide +kernel
def t192115 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t192115_ok : checkTreeNode 11 72 13 [1,12,8,11,7,10,0,4,2,3] [] [] t192115 = true := by
  decide +kernel
def t192114 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192114_ok : checkTreeNode 11 72 13 [1,0,8,11,7,10,0,4,2,3] [12] [] t192114 = true := by
  decide +kernel
def t192113 : CertTree := (.conflictDup 3 5 6 9)
theorem t192113_ok : checkTreeNode 11 72 13 [1,0,10,7,11,8,12,4,2,3] [] [] t192113 = true := by
  decide +kernel
def t192112 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t192112_ok : checkTreeNode 11 72 13 [1,12,10,7,11,8,0,4,2,3] [] [] t192112 = true := by
  decide +kernel
def t192111 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192111_ok : checkTreeNode 11 72 13 [1,0,10,7,11,8,0,4,2,3] [12] [] t192111 = true := by
  decide +kernel
def t192110 : CertTree := (.branch false t212189 [(1,t212190)])
theorem t192110_ok : checkTreeNode 11 72 13 [1,0,10,7,8,11,12,4,2,3] [] [] t192110 = true := by
  dsimp only [t192110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212189_ok,t212190_ok]
  decide +kernel
def t192109 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t192109_ok : checkTreeNode 11 72 13 [1,12,10,7,8,11,0,4,2,3] [] [] t192109 = true := by
  decide +kernel
def t192108 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192108_ok : checkTreeNode 11 72 13 [1,0,10,7,8,11,0,4,2,3] [12] [] t192108 = true := by
  decide +kernel
def t192107 : CertTree := (.conflictDup 4 6 6 10)
theorem t192107_ok : checkTreeNode 11 72 13 [1,0,8,7,11,10,12,4,2,3] [] [] t192107 = true := by
  decide +kernel
def t192106 : CertTree := (.conflictDup 0 3 4 6)
theorem t192106_ok : checkTreeNode 11 72 13 [1,12,8,7,11,10,0,4,2,3] [] [] t192106 = true := by
  decide +kernel
def t192105 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192105_ok : checkTreeNode 11 72 13 [1,0,8,7,11,10,0,4,2,3] [12] [] t192105 = true := by
  decide +kernel
def t192104 : CertTree := (.conflictDup 4 6 6 10)
theorem t192104_ok : checkTreeNode 11 72 13 [1,0,8,7,10,11,12,4,2,3] [] [] t192104 = true := by
  decide +kernel
def t192103 : CertTree := (.conflictDup 0 3 4 6)
theorem t192103_ok : checkTreeNode 11 72 13 [1,12,8,7,10,11,0,4,2,3] [] [] t192103 = true := by
  decide +kernel
def t192102 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t192102_ok : checkTreeNode 11 72 13 [1,0,8,7,10,11,0,4,2,3] [12] [] t192102 = true := by
  decide +kernel
def t162874 : CertTree := (.conflictDup 4 6 6 8)
theorem t162874_ok : checkTreeNode 11 72 12 [1,0,0,10,8,7,11,4,2,3] [] [] t162874 = true := by
  decide +kernel
def t162873 : CertTree := (.branch false t192135 [(1,t192136),(6,t192137)])
theorem t162873_ok : checkTreeNode 11 72 12 [1,0,11,10,8,7,0,4,2,3] [] [] t162873 = true := by
  dsimp only [t162873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192135_ok,t192136_ok,t192137_ok]
  decide +kernel
def t162872 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t162872_ok : checkTreeNode 11 72 12 [1,11,0,10,8,7,0,4,2,3] [] [] t162872 = true := by
  decide +kernel
def t162871 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162871_ok : checkTreeNode 11 72 12 [1,0,0,10,8,7,0,4,2,3] [11] [] t162871 = true := by
  decide +kernel
def t162870 : CertTree := (.conflictDup 4 6 6 8)
theorem t162870_ok : checkTreeNode 11 72 12 [1,0,10,0,8,7,11,4,2,3] [] [] t162870 = true := by
  decide +kernel
def t162869 : CertTree := (.branch false t192132 [(1,t192133),(6,t192134)])
theorem t162869_ok : checkTreeNode 11 72 12 [1,0,10,11,8,7,0,4,2,3] [] [] t162869 = true := by
  dsimp only [t162869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192132_ok,t192133_ok,t192134_ok]
  decide +kernel
def t162868 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t162868_ok : checkTreeNode 11 72 12 [1,11,10,0,8,7,0,4,2,3] [] [] t162868 = true := by
  decide +kernel
def t162867 : CertTree := (.dual 2 [(1,p 0x39ce10840a1082)] [])
theorem t162867_ok : checkTreeNode 11 72 12 [1,0,10,0,8,7,0,4,2,3] [11] [] t162867 = true := by
  decide +kernel
def t162866 : CertTree := (.conflictDup 4 6 6 9)
theorem t162866_ok : checkTreeNode 11 72 12 [1,0,0,8,10,7,11,4,2,3] [] [] t162866 = true := by
  decide +kernel
def t162865 : CertTree := (.branch false t192129 [(1,t192130),(6,t192131)])
theorem t162865_ok : checkTreeNode 11 72 12 [1,0,11,8,10,7,0,4,2,3] [] [] t162865 = true := by
  dsimp only [t162865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192129_ok,t192130_ok,t192131_ok]
  decide +kernel
def t162864 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t162864_ok : checkTreeNode 11 72 12 [1,11,0,8,10,7,0,4,2,3] [] [] t162864 = true := by
  decide +kernel
def t162863 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162863_ok : checkTreeNode 11 72 12 [1,0,0,8,10,7,0,4,2,3] [11] [] t162863 = true := by
  decide +kernel
def t162862 : CertTree := (.conflictDup 2 4 5 7)
theorem t162862_ok : checkTreeNode 11 72 12 [1,0,10,8,0,7,11,4,2,3] [] [] t162862 = true := by
  decide +kernel
def t162861 : CertTree := (.conflictDup 2 4 4 6)
theorem t162861_ok : checkTreeNode 11 72 12 [1,0,10,8,11,7,0,4,2,3] [] [] t162861 = true := by
  decide +kernel
def t162860 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t162860_ok : checkTreeNode 11 72 12 [1,11,10,8,0,7,0,4,2,3] [] [] t162860 = true := by
  decide +kernel
def t162859 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162859_ok : checkTreeNode 11 72 12 [1,0,10,8,0,7,0,4,2,3] [11] [] t162859 = true := by
  decide +kernel
def t162858 : CertTree := (.conflictDup 4 6 6 9)
theorem t162858_ok : checkTreeNode 11 72 12 [1,0,8,0,10,7,11,4,2,3] [] [] t162858 = true := by
  decide +kernel
def t162857 : CertTree := (.branch false t192126 [(1,t192127),(6,t192128)])
theorem t162857_ok : checkTreeNode 11 72 12 [1,0,8,11,10,7,0,4,2,3] [] [] t162857 = true := by
  dsimp only [t162857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192126_ok,t192127_ok,t192128_ok]
  decide +kernel
def t162856 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t162856_ok : checkTreeNode 11 72 12 [1,11,8,0,10,7,0,4,2,3] [] [] t162856 = true := by
  decide +kernel
def t162855 : CertTree := (.dual 2 [(1,p 0x39ce10840a1082)] [])
theorem t162855_ok : checkTreeNode 11 72 12 [1,0,8,0,10,7,0,4,2,3] [11] [] t162855 = true := by
  decide +kernel
def t162854 : CertTree := (.conflictDup 2 4 5 7)
theorem t162854_ok : checkTreeNode 11 72 12 [1,0,8,10,0,7,11,4,2,3] [] [] t162854 = true := by
  decide +kernel
def t162853 : CertTree := (.conflictDup 2 4 4 6)
theorem t162853_ok : checkTreeNode 11 72 12 [1,0,8,10,11,7,0,4,2,3] [] [] t162853 = true := by
  decide +kernel
def t162852 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t162852_ok : checkTreeNode 11 72 12 [1,11,8,10,0,7,0,4,2,3] [] [] t162852 = true := by
  decide +kernel
def t162851 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162851_ok : checkTreeNode 11 72 12 [1,0,8,10,0,7,0,4,2,3] [11] [] t162851 = true := by
  decide +kernel
def t162850 : CertTree := (.conflictDup 3 5 6 9)
theorem t162850_ok : checkTreeNode 11 72 12 [1,0,0,10,7,8,11,4,2,3] [] [] t162850 = true := by
  decide +kernel
def t162849 : CertTree := (.branch false t192123 [(1,t192124),(6,t192125)])
theorem t162849_ok : checkTreeNode 11 72 12 [1,0,11,10,7,8,0,4,2,3] [] [] t162849 = true := by
  dsimp only [t162849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192123_ok,t192124_ok,t192125_ok]
  decide +kernel
def t162848 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t162848_ok : checkTreeNode 11 72 12 [1,11,0,10,7,8,0,4,2,3] [] [] t162848 = true := by
  decide +kernel
def t162847 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162847_ok : checkTreeNode 11 72 12 [1,0,0,10,7,8,0,4,2,3] [11] [] t162847 = true := by
  decide +kernel
def t162846 : CertTree := (.conflictDup 4 6 6 8)
theorem t162846_ok : checkTreeNode 11 72 12 [1,0,10,0,7,8,11,4,2,3] [] [] t162846 = true := by
  decide +kernel
def t162845 : CertTree := (.branch false t192120 [(1,t192121),(6,t192122)])
theorem t162845_ok : checkTreeNode 11 72 12 [1,0,10,11,7,8,0,4,2,3] [] [] t162845 = true := by
  dsimp only [t162845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192120_ok,t192121_ok,t192122_ok]
  decide +kernel
def t162844 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t162844_ok : checkTreeNode 11 72 12 [1,11,10,0,7,8,0,4,2,3] [] [] t162844 = true := by
  decide +kernel
def t162843 : CertTree := (.dual 2 [(1,p 0x39ce10840a1082)] [])
theorem t162843_ok : checkTreeNode 11 72 12 [1,0,10,0,7,8,0,4,2,3] [11] [] t162843 = true := by
  decide +kernel
def t162842 : CertTree := (.conflictDup 4 6 6 9)
theorem t162842_ok : checkTreeNode 11 72 12 [1,0,0,8,7,10,11,4,2,3] [] [] t162842 = true := by
  decide +kernel
def t162841 : CertTree := (.branch false t192117 [(1,t192118),(6,t192119)])
theorem t162841_ok : checkTreeNode 11 72 12 [1,0,11,8,7,10,0,4,2,3] [] [] t162841 = true := by
  dsimp only [t162841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192117_ok,t192118_ok,t192119_ok]
  decide +kernel
def t162840 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t162840_ok : checkTreeNode 11 72 12 [1,11,0,8,7,10,0,4,2,3] [] [] t162840 = true := by
  decide +kernel
def t162839 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162839_ok : checkTreeNode 11 72 12 [1,0,0,8,7,10,0,4,2,3] [11] [] t162839 = true := by
  decide +kernel
def t162838 : CertTree := (.conflictDup 3 5 6 8)
theorem t162838_ok : checkTreeNode 11 72 12 [1,0,10,8,7,0,11,4,2,3] [] [] t162838 = true := by
  decide +kernel
def t162837 : CertTree := (.conflictDup 2 4 4 6)
theorem t162837_ok : checkTreeNode 11 72 12 [1,0,10,8,7,11,0,4,2,3] [] [] t162837 = true := by
  decide +kernel
def t162836 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t162836_ok : checkTreeNode 11 72 12 [1,11,10,8,7,0,0,4,2,3] [] [] t162836 = true := by
  decide +kernel
def t162835 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162835_ok : checkTreeNode 11 72 12 [1,0,10,8,7,0,0,4,2,3] [11] [] t162835 = true := by
  decide +kernel
def t162834 : CertTree := (.conflictDup 4 6 6 9)
theorem t162834_ok : checkTreeNode 11 72 12 [1,0,8,0,7,10,11,4,2,3] [] [] t162834 = true := by
  decide +kernel
def t162833 : CertTree := (.branch false t192114 [(1,t192115),(6,t192116)])
theorem t162833_ok : checkTreeNode 11 72 12 [1,0,8,11,7,10,0,4,2,3] [] [] t162833 = true := by
  dsimp only [t162833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192114_ok,t192115_ok,t192116_ok]
  decide +kernel
def t162832 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t162832_ok : checkTreeNode 11 72 12 [1,11,8,0,7,10,0,4,2,3] [] [] t162832 = true := by
  decide +kernel
def t162831 : CertTree := (.dual 2 [(1,p 0x39ce10840a1082)] [])
theorem t162831_ok : checkTreeNode 11 72 12 [1,0,8,0,7,10,0,4,2,3] [11] [] t162831 = true := by
  decide +kernel
def t162830 : CertTree := (.conflictDup 3 5 6 9)
theorem t162830_ok : checkTreeNode 11 72 12 [1,0,8,10,7,0,11,4,2,3] [] [] t162830 = true := by
  decide +kernel
def t162829 : CertTree := (.conflictDup 2 4 4 6)
theorem t162829_ok : checkTreeNode 11 72 12 [1,0,8,10,7,11,0,4,2,3] [] [] t162829 = true := by
  decide +kernel
def t162828 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t162828_ok : checkTreeNode 11 72 12 [1,11,8,10,7,0,0,4,2,3] [] [] t162828 = true := by
  decide +kernel
def t162827 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162827_ok : checkTreeNode 11 72 12 [1,0,8,10,7,0,0,4,2,3] [11] [] t162827 = true := by
  decide +kernel
def t162826 : CertTree := (.conflictDup 3 5 6 9)
theorem t162826_ok : checkTreeNode 11 72 12 [1,0,0,7,10,8,11,4,2,3] [] [] t162826 = true := by
  decide +kernel
def t162825 : CertTree := (.conflictDup 2 4 4 6)
theorem t162825_ok : checkTreeNode 11 72 12 [1,0,11,7,10,8,0,4,2,3] [] [] t162825 = true := by
  decide +kernel
def t162824 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t162824_ok : checkTreeNode 11 72 12 [1,11,0,7,10,8,0,4,2,3] [] [] t162824 = true := by
  decide +kernel
def t162823 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162823_ok : checkTreeNode 11 72 12 [1,0,0,7,10,8,0,4,2,3] [11] [] t162823 = true := by
  decide +kernel
def t162822 : CertTree := (.conflictDup 2 4 6 9)
theorem t162822_ok : checkTreeNode 11 72 12 [1,0,10,7,0,8,11,4,2,3] [] [] t162822 = true := by
  decide +kernel
def t162821 : CertTree := (.branch false t192111 [(1,t192112),(6,t192113)])
theorem t162821_ok : checkTreeNode 11 72 12 [1,0,10,7,11,8,0,4,2,3] [] [] t162821 = true := by
  dsimp only [t162821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192111_ok,t192112_ok,t192113_ok]
  decide +kernel
def t162820 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t162820_ok : checkTreeNode 11 72 12 [1,11,10,7,0,8,0,4,2,3] [] [] t162820 = true := by
  decide +kernel
def t162819 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162819_ok : checkTreeNode 11 72 12 [1,0,10,7,0,8,0,4,2,3] [11] [] t162819 = true := by
  decide +kernel
def t162818 : CertTree := (.conflictDup 3 5 6 8)
theorem t162818_ok : checkTreeNode 11 72 12 [1,0,0,7,8,10,11,4,2,3] [] [] t162818 = true := by
  decide +kernel
def t162817 : CertTree := (.conflictDup 2 4 4 6)
theorem t162817_ok : checkTreeNode 11 72 12 [1,0,11,7,8,10,0,4,2,3] [] [] t162817 = true := by
  decide +kernel
def t162816 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t162816_ok : checkTreeNode 11 72 12 [1,11,0,7,8,10,0,4,2,3] [] [] t162816 = true := by
  decide +kernel
def t162815 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162815_ok : checkTreeNode 11 72 12 [1,0,0,7,8,10,0,4,2,3] [11] [] t162815 = true := by
  decide +kernel
def t162814 : CertTree := (.conflictDup 2 4 6 9)
theorem t162814_ok : checkTreeNode 11 72 12 [1,0,10,7,8,0,11,4,2,3] [] [] t162814 = true := by
  decide +kernel
def t162813 : CertTree := (.branch false t192108 [(1,t192109),(6,t192110)])
theorem t162813_ok : checkTreeNode 11 72 12 [1,0,10,7,8,11,0,4,2,3] [] [] t162813 = true := by
  dsimp only [t162813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192108_ok,t192109_ok,t192110_ok]
  decide +kernel
def t162812 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t162812_ok : checkTreeNode 11 72 12 [1,11,10,7,8,0,0,4,2,3] [] [] t162812 = true := by
  decide +kernel
def t162811 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162811_ok : checkTreeNode 11 72 12 [1,0,10,7,8,0,0,4,2,3] [11] [] t162811 = true := by
  decide +kernel
def t162810 : CertTree := (.conflictDup 2 4 6 8)
theorem t162810_ok : checkTreeNode 11 72 12 [1,0,8,7,0,10,11,4,2,3] [] [] t162810 = true := by
  decide +kernel
def t162809 : CertTree := (.branch false t192105 [(1,t192106),(6,t192107)])
theorem t162809_ok : checkTreeNode 11 72 12 [1,0,8,7,11,10,0,4,2,3] [] [] t162809 = true := by
  dsimp only [t162809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192105_ok,t192106_ok,t192107_ok]
  decide +kernel
def t162808 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t162808_ok : checkTreeNode 11 72 12 [1,11,8,7,0,10,0,4,2,3] [] [] t162808 = true := by
  decide +kernel
def t162807 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162807_ok : checkTreeNode 11 72 12 [1,0,8,7,0,10,0,4,2,3] [11] [] t162807 = true := by
  decide +kernel
def t162806 : CertTree := (.conflictDup 3 5 6 9)
theorem t162806_ok : checkTreeNode 11 72 12 [1,0,8,7,10,0,11,4,2,3] [] [] t162806 = true := by
  decide +kernel
def t162805 : CertTree := (.branch false t192102 [(1,t192103),(6,t192104)])
theorem t162805_ok : checkTreeNode 11 72 12 [1,0,8,7,10,11,0,4,2,3] [] [] t162805 = true := by
  dsimp only [t162805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192102_ok,t192103_ok,t192104_ok]
  decide +kernel
def t162804 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t162804_ok : checkTreeNode 11 72 12 [1,11,8,7,10,0,0,4,2,3] [] [] t162804 = true := by
  decide +kernel
def t162803 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t162803_ok : checkTreeNode 11 72 12 [1,0,8,7,10,0,0,4,2,3] [11] [] t162803 = true := by
  decide +kernel
def t126354 : CertTree := (.dual 2 [(1,p 0x1638a1082)] [])
theorem t126354_ok : checkTreeNode 11 72 11 [1,0,0,0,8,7,10,4,2,3] [] [] t126354 = true := by
  decide +kernel
def t126353 : CertTree := (.branch false t162871 [(1,t162872),(2,t162873),(6,t162874)])
theorem t126353_ok : checkTreeNode 11 72 11 [1,0,0,10,8,7,0,4,2,3] [] [] t126353 = true := by
  dsimp only [t126353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162871_ok,t162872_ok,t162873_ok,t162874_ok]
  decide +kernel
def t126352 : CertTree := (.branch false t162867 [(1,t162868),(3,t162869),(6,t162870)])
theorem t126352_ok : checkTreeNode 11 72 11 [1,0,10,0,8,7,0,4,2,3] [] [] t126352 = true := by
  dsimp only [t126352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162867_ok,t162868_ok,t162869_ok,t162870_ok]
  decide +kernel
def t126351 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t126351_ok : checkTreeNode 11 72 11 [1,10,0,0,8,7,0,4,2,3] [] [] t126351 = true := by
  decide +kernel
def t126350 : CertTree := (.dual 8 [(1,p 0x2a41cc1ce51a5922082),(1,p 0x1ce71238a1082)] [])
theorem t126350_ok : checkTreeNode 11 72 11 [1,0,0,0,8,7,0,4,2,3] [10] [] t126350 = true := by
  decide +kernel
def t126349 : CertTree := (.dual 4 [(1,p 0x34529048a1082),(1,p 0x529438a1082)] [])
theorem t126349_ok : checkTreeNode 11 72 11 [1,0,0,8,0,7,10,4,2,3] [] [] t126349 = true := by
  decide +kernel
def t126348 : CertTree := (.branch false t162863 [(1,t162864),(2,t162865),(6,t162866)])
theorem t126348_ok : checkTreeNode 11 72 11 [1,0,0,8,10,7,0,4,2,3] [] [] t126348 = true := by
  dsimp only [t126348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162863_ok,t162864_ok,t162865_ok,t162866_ok]
  decide +kernel
def t126347 : CertTree := (.branch false t162859 [(1,t162860),(4,t162861),(6,t162862)])
theorem t126347_ok : checkTreeNode 11 72 11 [1,0,10,8,0,7,0,4,2,3] [] [] t126347 = true := by
  dsimp only [t126347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162859_ok,t162860_ok,t162861_ok,t162862_ok]
  decide +kernel
def t126346 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t126346_ok : checkTreeNode 11 72 11 [1,10,0,8,0,7,0,4,2,3] [] [] t126346 = true := by
  decide +kernel
def t126345 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t126345_ok : checkTreeNode 11 72 11 [1,0,0,8,0,7,0,4,2,3] [10] [] t126345 = true := by
  decide +kernel
def t126344 : CertTree := (.dual 4 [(1,p 0x34b10830e1882),(1,p 0x162108)] [])
theorem t126344_ok : checkTreeNode 11 72 11 [1,0,8,0,0,7,10,4,2,3] [] [] t126344 = true := by
  decide +kernel
def t126343 : CertTree := (.branch false t162855 [(1,t162856),(3,t162857),(6,t162858)])
theorem t126343_ok : checkTreeNode 11 72 11 [1,0,8,0,10,7,0,4,2,3] [] [] t126343 = true := by
  dsimp only [t126343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162855_ok,t162856_ok,t162857_ok,t162858_ok]
  decide +kernel
def t126342 : CertTree := (.branch false t162851 [(1,t162852),(4,t162853),(6,t162854)])
theorem t126342_ok : checkTreeNode 11 72 11 [1,0,8,10,0,7,0,4,2,3] [] [] t126342 = true := by
  dsimp only [t126342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162851_ok,t162852_ok,t162853_ok,t162854_ok]
  decide +kernel
def t126341 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t126341_ok : checkTreeNode 11 72 11 [1,10,8,0,0,7,0,4,2,3] [] [] t126341 = true := by
  decide +kernel
def t126340 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t126340_ok : checkTreeNode 11 72 11 [1,0,8,0,0,7,0,4,2,3] [10] [] t126340 = true := by
  decide +kernel
def t126339 : CertTree := (.dual 2 [(1,p 0x1638a1082)] [])
theorem t126339_ok : checkTreeNode 11 72 11 [1,0,0,0,7,8,10,4,2,3] [] [] t126339 = true := by
  decide +kernel
def t126338 : CertTree := (.branch false t162847 [(1,t162848),(2,t162849),(6,t162850)])
theorem t126338_ok : checkTreeNode 11 72 11 [1,0,0,10,7,8,0,4,2,3] [] [] t126338 = true := by
  dsimp only [t126338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162847_ok,t162848_ok,t162849_ok,t162850_ok]
  decide +kernel
def t126337 : CertTree := (.branch false t162843 [(1,t162844),(3,t162845),(6,t162846)])
theorem t126337_ok : checkTreeNode 11 72 11 [1,0,10,0,7,8,0,4,2,3] [] [] t126337 = true := by
  dsimp only [t126337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162843_ok,t162844_ok,t162845_ok,t162846_ok]
  decide +kernel
def t126336 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t126336_ok : checkTreeNode 11 72 11 [1,10,0,0,7,8,0,4,2,3] [] [] t126336 = true := by
  decide +kernel
def t126335 : CertTree := (.dual 16 [(1,p 0x2a49cc24e51a6962882),(2,p 0x24e71638e1082),(1,p 0x1638a1082),(1,p 0x18c6)] [])
theorem t126335_ok : checkTreeNode 11 72 11 [1,0,0,0,7,8,0,4,2,3] [10] [] t126335 = true := by
  decide +kernel
def t126334 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t126334_ok : checkTreeNode 11 72 11 [1,0,0,8,7,0,10,4,2,3] [] [] t126334 = true := by
  decide +kernel
def t126333 : CertTree := (.branch false t162839 [(1,t162840),(2,t162841),(6,t162842)])
theorem t126333_ok : checkTreeNode 11 72 11 [1,0,0,8,7,10,0,4,2,3] [] [] t126333 = true := by
  dsimp only [t126333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162839_ok,t162840_ok,t162841_ok,t162842_ok]
  decide +kernel
def t126332 : CertTree := (.branch false t162835 [(1,t162836),(5,t162837),(6,t162838)])
theorem t126332_ok : checkTreeNode 11 72 11 [1,0,10,8,7,0,0,4,2,3] [] [] t126332 = true := by
  dsimp only [t126332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162835_ok,t162836_ok,t162837_ok,t162838_ok]
  decide +kernel
def t126331 : CertTree := (.dual 2 [(1,p 0x44631818c6)] [])
theorem t126331_ok : checkTreeNode 11 72 11 [1,10,0,8,7,0,0,4,2,3] [] [] t126331 = true := by
  decide +kernel
def t126330 : CertTree := (.dual 16 [(1,p 0x2a99262863106962882),(2,p 0x1334631438e1082),(1,p 0x34631438a1082),(1,p 0x18c6)] [])
theorem t126330_ok : checkTreeNode 11 72 11 [1,0,0,8,7,0,0,4,2,3] [10] [] t126330 = true := by
  decide +kernel
def t126329 : CertTree := (.dual 2 [(1,p 0x318c10840a1082),(1,p 0x63182108)] [])
theorem t126329_ok : checkTreeNode 11 72 11 [1,0,8,0,7,0,10,4,2,3] [] [] t126329 = true := by
  decide +kernel
def t126328 : CertTree := (.branch false t162831 [(1,t162832),(3,t162833),(6,t162834)])
theorem t126328_ok : checkTreeNode 11 72 11 [1,0,8,0,7,10,0,4,2,3] [] [] t126328 = true := by
  dsimp only [t126328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162831_ok,t162832_ok,t162833_ok,t162834_ok]
  decide +kernel
def t126327 : CertTree := (.branch false t162827 [(1,t162828),(5,t162829),(6,t162830)])
theorem t126327_ok : checkTreeNode 11 72 11 [1,0,8,10,7,0,0,4,2,3] [] [] t126327 = true := by
  dsimp only [t126327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162827_ok,t162828_ok,t162829_ok,t162830_ok]
  decide +kernel
def t126326 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t126326_ok : checkTreeNode 11 72 11 [1,10,8,0,7,0,0,4,2,3] [] [] t126326 = true := by
  decide +kernel
def t126325 : CertTree := (.dual 2 [(1,p 0x318c10840a1082),(1,p 0x63182108)] [])
theorem t126325_ok : checkTreeNode 11 72 11 [1,0,8,0,7,0,0,4,2,3] [10] [] t126325 = true := by
  decide +kernel
def t126324 : CertTree := (.dual 4 [(1,p 0x34529048a1082),(1,p 0x529438a1082)] [])
theorem t126324_ok : checkTreeNode 11 72 11 [1,0,0,7,0,8,10,4,2,3] [] [] t126324 = true := by
  decide +kernel
def t126323 : CertTree := (.branch false t162823 [(1,t162824),(2,t162825),(6,t162826)])
theorem t126323_ok : checkTreeNode 11 72 11 [1,0,0,7,10,8,0,4,2,3] [] [] t126323 = true := by
  dsimp only [t126323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162823_ok,t162824_ok,t162825_ok,t162826_ok]
  decide +kernel
def t126322 : CertTree := (.branch false t162819 [(1,t162820),(4,t162821),(6,t162822)])
theorem t126322_ok : checkTreeNode 11 72 11 [1,0,10,7,0,8,0,4,2,3] [] [] t126322 = true := by
  dsimp only [t126322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162819_ok,t162820_ok,t162821_ok,t162822_ok]
  decide +kernel
def t126321 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t126321_ok : checkTreeNode 11 72 11 [1,10,0,7,0,8,0,4,2,3] [] [] t126321 = true := by
  decide +kernel
def t126320 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t126320_ok : checkTreeNode 11 72 11 [1,0,0,7,0,8,0,4,2,3] [10] [] t126320 = true := by
  decide +kernel
def t126319 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t126319_ok : checkTreeNode 11 72 11 [1,0,0,7,8,0,10,4,2,3] [] [] t126319 = true := by
  decide +kernel
def t126318 : CertTree := (.branch false t162815 [(1,t162816),(2,t162817),(6,t162818)])
theorem t126318_ok : checkTreeNode 11 72 11 [1,0,0,7,8,10,0,4,2,3] [] [] t126318 = true := by
  dsimp only [t126318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162815_ok,t162816_ok,t162817_ok,t162818_ok]
  decide +kernel
def t126317 : CertTree := (.branch false t162811 [(1,t162812),(5,t162813),(6,t162814)])
theorem t126317_ok : checkTreeNode 11 72 11 [1,0,10,7,8,0,0,4,2,3] [] [] t126317 = true := by
  dsimp only [t126317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162811_ok,t162812_ok,t162813_ok,t162814_ok]
  decide +kernel
def t126316 : CertTree := (.dual 2 [(1,p 0x44631818c6)] [])
theorem t126316_ok : checkTreeNode 11 72 11 [1,10,0,7,8,0,0,4,2,3] [] [] t126316 = true := by
  decide +kernel
def t126315 : CertTree := (.dual 10004 [(78,p 0x2aa92628931069a2882),(310,p 0x2a98e62863105922082),(620,p 0x2a98c62863105922082),(310,p 0x2a88c62863105922082),(232,p 0x1e68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t126315_ok : checkTreeNode 11 72 11 [1,0,0,7,8,0,0,4,2,3] [10] [] t126315 = true := by
  decide +kernel
def t126314 : CertTree := (.dual 2 [(1,p 0xd14a50a1082)] [])
theorem t126314_ok : checkTreeNode 11 72 11 [1,0,8,7,0,0,10,4,2,3] [] [] t126314 = true := by
  decide +kernel
def t126313 : CertTree := (.branch false t162807 [(1,t162808),(4,t162809),(6,t162810)])
theorem t126313_ok : checkTreeNode 11 72 11 [1,0,8,7,0,10,0,4,2,3] [] [] t126313 = true := by
  dsimp only [t126313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162807_ok,t162808_ok,t162809_ok,t162810_ok]
  decide +kernel
def t126312 : CertTree := (.branch false t162803 [(1,t162804),(5,t162805),(6,t162806)])
theorem t126312_ok : checkTreeNode 11 72 11 [1,0,8,7,10,0,0,4,2,3] [] [] t126312 = true := by
  dsimp only [t126312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162803_ok,t162804_ok,t162805_ok,t162806_ok]
  decide +kernel
def t126311 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t126311_ok : checkTreeNode 11 72 11 [1,10,8,7,0,0,0,4,2,3] [] [] t126311 = true := by
  decide +kernel
def t126310 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t126310_ok : checkTreeNode 11 72 11 [1,0,8,7,0,0,0,4,2,3] [10] [] t126310 = true := by
  decide +kernel
def t87258 : CertTree := (.branch false t126350 [(1,t126351),(2,t126352),(3,t126353),(6,t126354)])
theorem t87258_ok : checkTreeNode 11 72 10 [1,0,0,0,8,7,0,4,2,3] [] [] t87258 = true := by
  dsimp only [t87258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126350_ok,t126351_ok,t126352_ok,t126353_ok,t126354_ok]
  decide +kernel
def t87257 : CertTree := (.branch false t126345 [(1,t126346),(2,t126347),(4,t126348),(6,t126349)])
theorem t87257_ok : checkTreeNode 11 72 10 [1,0,0,8,0,7,0,4,2,3] [] [] t87257 = true := by
  dsimp only [t87257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126345_ok,t126346_ok,t126347_ok,t126348_ok,t126349_ok]
  decide +kernel
def t87256 : CertTree := (.branch false t126340 [(1,t126341),(3,t126342),(4,t126343),(6,t126344)])
theorem t87256_ok : checkTreeNode 11 72 10 [1,0,8,0,0,7,0,4,2,3] [] [] t87256 = true := by
  dsimp only [t87256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126340_ok,t126341_ok,t126342_ok,t126343_ok,t126344_ok]
  decide +kernel
def t87255 : CertTree := (.branch false t126335 [(1,t126336),(2,t126337),(3,t126338),(6,t126339)])
theorem t87255_ok : checkTreeNode 11 72 10 [1,0,0,0,7,8,0,4,2,3] [] [] t87255 = true := by
  dsimp only [t87255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126335_ok,t126336_ok,t126337_ok,t126338_ok,t126339_ok]
  decide +kernel
def t87254 : CertTree := (.branch false t126330 [(1,t126331),(2,t126332),(5,t126333),(6,t126334)])
theorem t87254_ok : checkTreeNode 11 72 10 [1,0,0,8,7,0,0,4,2,3] [] [] t87254 = true := by
  dsimp only [t87254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126330_ok,t126331_ok,t126332_ok,t126333_ok,t126334_ok]
  decide +kernel
def t87253 : CertTree := (.branch false t126325 [(1,t126326),(3,t126327),(5,t126328),(6,t126329)])
theorem t87253_ok : checkTreeNode 11 72 10 [1,0,8,0,7,0,0,4,2,3] [] [] t87253 = true := by
  dsimp only [t87253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126325_ok,t126326_ok,t126327_ok,t126328_ok,t126329_ok]
  decide +kernel
def t87252 : CertTree := (.branch false t126320 [(1,t126321),(2,t126322),(4,t126323),(6,t126324)])
theorem t87252_ok : checkTreeNode 11 72 10 [1,0,0,7,0,8,0,4,2,3] [] [] t87252 = true := by
  dsimp only [t87252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126320_ok,t126321_ok,t126322_ok,t126323_ok,t126324_ok]
  decide +kernel
def t87251 : CertTree := (.branch false t126315 [(1,t126316),(2,t126317),(5,t126318),(6,t126319)])
theorem t87251_ok : checkTreeNode 11 72 10 [1,0,0,7,8,0,0,4,2,3] [] [] t87251 = true := by
  dsimp only [t87251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126315_ok,t126316_ok,t126317_ok,t126318_ok,t126319_ok]
  decide +kernel
def t87250 : CertTree := (.branch false t126310 [(1,t126311),(4,t126312),(5,t126313),(6,t126314)])
theorem t87250_ok : checkTreeNode 11 72 10 [1,0,8,7,0,0,0,4,2,3] [] [] t87250 = true := by
  dsimp only [t87250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126310_ok,t126311_ok,t126312_ok,t126313_ok,t126314_ok]
  decide +kernel
def t52389 : CertTree := (.dual 8 [(1,p 0x79a5922082),(1,p 0x69238a1082)] [])
theorem t52389_ok : checkTreeNode 11 72 9 [1,0,0,0,0,7,8,4,2,3] [] [] t52389 = true := by
  decide +kernel
def t52388 : CertTree := (.advance 7 10 t87258)
theorem t52388_ok : checkTreeNode 11 72 9 [1,0,0,0,8,7,0,4,2,3] [] [] t52388 = true := by
  dsimp only [t52388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87258_ok]
  decide +kernel
def t52387 : CertTree := (.advance 7 10 t87257)
theorem t52387_ok : checkTreeNode 11 72 9 [1,0,0,8,0,7,0,4,2,3] [] [] t52387 = true := by
  dsimp only [t52387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87257_ok]
  decide +kernel
def t52386 : CertTree := (.advance 7 10 t87256)
theorem t52386_ok : checkTreeNode 11 72 9 [1,0,8,0,0,7,0,4,2,3] [] [] t52386 = true := by
  dsimp only [t52386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87256_ok]
  decide +kernel
def t52385 : CertTree := (.conflictDup 0 2 7 10)
theorem t52385_ok : checkTreeNode 11 72 9 [1,8,0,0,0,7,0,4,2,3] [] [] t52385 = true := by
  decide +kernel
def t52384 : CertTree := (.dual 8 [(1,p 0x2a41cc34b10830e1882),(2,p 0xe738b10840a1082),(3,p 0x162108)] [])
theorem t52384_ok : checkTreeNode 11 72 9 [1,0,0,0,0,7,0,4,2,3] [8] [] t52384 = true := by
  decide +kernel
def t52383 : CertTree := (.dual 10000 [(294,p 0x1320c51a58e1882),(1177,p 0xf18c51648e1882),(882,p 0xd18c51648a1082),(1176,p 0xd18c51638a1082)] [])
theorem t52383_ok : checkTreeNode 11 72 9 [1,0,0,0,7,0,8,4,2,3] [] [] t52383 = true := by
  decide +kernel
def t52382 : CertTree := (.advance 7 10 t87255)
theorem t52382_ok : checkTreeNode 11 72 9 [1,0,0,0,7,8,0,4,2,3] [] [] t52382 = true := by
  dsimp only [t52382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87255_ok]
  decide +kernel
def t52381 : CertTree := (.advance 7 10 t87254)
theorem t52381_ok : checkTreeNode 11 72 9 [1,0,0,8,7,0,0,4,2,3] [] [] t52381 = true := by
  dsimp only [t52381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87254_ok]
  decide +kernel
def t52380 : CertTree := (.advance 7 10 t87253)
theorem t52380_ok : checkTreeNode 11 72 9 [1,0,8,0,7,0,0,4,2,3] [] [] t52380 = true := by
  dsimp only [t52380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87253_ok]
  decide +kernel
def t52379 : CertTree := (.conflictDup 0 2 7 10)
theorem t52379_ok : checkTreeNode 11 72 9 [1,8,0,0,7,0,0,4,2,3] [] [] t52379 = true := by
  decide +kernel
def t52378 : CertTree := (.dual 2 [(1,p 0x44631838a1082),(1,p 0x631818c6)] [])
theorem t52378_ok : checkTreeNode 11 72 9 [1,0,0,0,7,0,0,4,2,3] [8] [] t52378 = true := by
  decide +kernel
def t52377 : CertTree := (.dual 2 [(1,p 0xd2c529048a1082)] [])
theorem t52377_ok : checkTreeNode 11 72 9 [1,0,0,7,0,0,8,4,2,3] [] [] t52377 = true := by
  decide +kernel
def t52376 : CertTree := (.advance 7 10 t87252)
theorem t52376_ok : checkTreeNode 11 72 9 [1,0,0,7,0,8,0,4,2,3] [] [] t52376 = true := by
  dsimp only [t52376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87252_ok]
  decide +kernel
def t52375 : CertTree := (.advance 7 10 t87251)
theorem t52375_ok : checkTreeNode 11 72 9 [1,0,0,7,8,0,0,4,2,3] [] [] t52375 = true := by
  dsimp only [t52375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87251_ok]
  decide +kernel
def t52374 : CertTree := (.advance 7 10 t87250)
theorem t52374_ok : checkTreeNode 11 72 9 [1,0,8,7,0,0,0,4,2,3] [] [] t52374 = true := by
  dsimp only [t52374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87250_ok]
  decide +kernel
def t52373 : CertTree := (.conflictDup 0 2 7 10)
theorem t52373_ok : checkTreeNode 11 72 9 [1,8,0,7,0,0,0,4,2,3] [] [] t52373 = true := by
  decide +kernel
def t52372 : CertTree := (.dual 2 [(1,p 0x44631838a1082),(1,p 0x631818c6)] [])
theorem t52372_ok : checkTreeNode 11 72 9 [1,0,0,7,0,0,0,4,2,3] [8] [] t52372 = true := by
  decide +kernel
def t26834 : CertTree := (.dual 2 [(1,p 0x1a59238a1082),(1,p 0x6962108)] [])
theorem t26834_ok : checkTreeNode 11 72 8 [1,0,0,0,0,0,7,4,2,3] [] [] t26834 = true := by
  decide +kernel
def t26833 : CertTree := (.branch false t52384 [(1,t52385),(2,t52386),(3,t52387),(4,t52388),(6,t52389)])
theorem t26833_ok : checkTreeNode 11 72 8 [1,0,0,0,0,7,0,4,2,3] [] [] t26833 = true := by
  dsimp only [t26833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52384_ok,t52385_ok,t52386_ok,t52387_ok,t52388_ok,t52389_ok]
  decide +kernel
def t26832 : CertTree := (.branch false t52378 [(1,t52379),(2,t52380),(3,t52381),(5,t52382),(6,t52383)])
theorem t26832_ok : checkTreeNode 11 72 8 [1,0,0,0,7,0,0,4,2,3] [] [] t26832 = true := by
  dsimp only [t26832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52378_ok,t52379_ok,t52380_ok,t52381_ok,t52382_ok,t52383_ok]
  decide +kernel
def t26831 : CertTree := (.branch false t52372 [(1,t52373),(2,t52374),(4,t52375),(5,t52376),(6,t52377)])
theorem t26831_ok : checkTreeNode 11 72 8 [1,0,0,7,0,0,0,4,2,3] [] [] t26831 = true := by
  dsimp only [t26831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52372_ok,t52373_ok,t52374_ok,t52375_ok,t52376_ok,t52377_ok]
  decide +kernel
end Pure11L72
