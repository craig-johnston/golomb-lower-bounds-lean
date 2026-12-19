import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228477 : CertTree := (.conflictDup 0 3 7 10)
theorem t228477_ok : checkTreeNode 11 72 17 [1,2,16,6,7,8,12,10,4,5] [11] [] t228477 = true := by
  decide +kernel
def t228476 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228476_ok : checkTreeNode 11 72 17 [1,2,0,6,7,8,12,10,4,5] [16,11] [] t228476 = true := by
  decide +kernel
def t225854 : CertTree := (.conflictDup 1 4 6 9)
theorem t225854_ok : checkTreeNode 11 72 16 [1,2,15,6,8,10,12,7,4,5] [13] [] t225854 = true := by
  decide +kernel
def t225853 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225853_ok : checkTreeNode 11 72 16 [1,2,0,6,8,10,12,7,4,5] [15,13] [] t225853 = true := by
  decide +kernel
def t225852 : CertTree := (.branch false t228476 [(2,t228477)])
theorem t225852_ok : checkTreeNode 11 72 16 [1,2,0,6,7,8,12,10,4,5] [11] [] t225852 = true := by
  dsimp only [t225852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228476_ok,t228477_ok]
  decide +kernel
def t220411 : CertTree := (.branch false t225853 [(2,t225854)])
theorem t220411_ok : checkTreeNode 11 72 15 [1,2,0,6,8,10,12,7,4,5] [13] [] t220411 = true := by
  dsimp only [t220411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225853_ok,t225854_ok]
  decide +kernel
def t220410 : CertTree := (.conflictDup 1 3 7 9)
theorem t220410_ok : checkTreeNode 11 72 15 [1,2,14,6,7,10,8,12,4,5] [11] [] t220410 = true := by
  decide +kernel
def t220409 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220409_ok : checkTreeNode 11 72 15 [1,2,0,6,7,10,8,12,4,5] [14,11] [] t220409 = true := by
  decide +kernel
def t220408 : CertTree := (.advance 4 6 t225852)
theorem t220408_ok : checkTreeNode 11 72 15 [1,2,0,6,7,8,12,10,4,5] [11] [] t220408 = true := by
  dsimp only [t220408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225852_ok]
  decide +kernel
def t207873 : CertTree := (.conflictDup 1 3 7 9)
theorem t207873_ok : checkTreeNode 11 72 14 [1,2,13,8,6,10,7,11,4,5] [12] [] t207873 = true := by
  decide +kernel
def t207872 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207872_ok : checkTreeNode 11 72 14 [1,2,0,8,6,10,7,11,4,5] [13,12] [] t207872 = true := by
  decide +kernel
def t207871 : CertTree := (.conflictDup 2 4 7 10)
theorem t207871_ok : checkTreeNode 11 72 14 [1,2,13,8,6,11,7,12,4,5] [10] [] t207871 = true := by
  decide +kernel
def t207870 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207870_ok : checkTreeNode 11 72 14 [1,2,0,8,6,11,7,12,4,5] [13,10] [] t207870 = true := by
  decide +kernel
def t207869 : CertTree := (.conflictDup 0 3 7 10)
theorem t207869_ok : checkTreeNode 11 72 14 [1,2,13,6,8,10,12,7,4,5] [] [] t207869 = true := by
  decide +kernel
def t207868 : CertTree := (.advance 3 5 t220411)
theorem t207868_ok : checkTreeNode 11 72 14 [1,2,0,6,8,10,12,7,4,5] [13] [] t207868 = true := by
  dsimp only [t207868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220411_ok]
  decide +kernel
def t207867 : CertTree := (.conflictDup 2 4 6 9)
theorem t207867_ok : checkTreeNode 11 72 14 [1,2,13,6,10,11,7,8,4,5] [] [] t207867 = true := by
  decide +kernel
def t207866 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t207866_ok : checkTreeNode 11 72 14 [1,2,0,6,10,11,7,8,4,5] [13] [] t207866 = true := by
  decide +kernel
def t207865 : CertTree := (.conflictDup 1 4 7 10)
theorem t207865_ok : checkTreeNode 11 72 14 [1,2,13,6,8,10,7,12,4,5] [11] [] t207865 = true := by
  decide +kernel
def t207864 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207864_ok : checkTreeNode 11 72 14 [1,2,0,6,8,10,7,12,4,5] [13,11] [] t207864 = true := by
  decide +kernel
def t207863 : CertTree := (.branch false t220409 [(2,t220410)])
theorem t207863_ok : checkTreeNode 11 72 14 [1,2,0,6,7,10,8,12,4,5] [11] [] t207863 = true := by
  dsimp only [t207863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220409_ok,t220410_ok]
  decide +kernel
def t207862 : CertTree := (.advance 7 9 t220408)
theorem t207862_ok : checkTreeNode 11 72 14 [1,2,0,6,7,8,12,10,4,5] [11] [] t207862 = true := by
  dsimp only [t207862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220408_ok]
  decide +kernel
def t183924 : CertTree := (.conflictDup 3 6 6 10)
theorem t183924_ok : checkTreeNode 11 72 13 [1,2,0,12,6,8,10,7,4,5] [] [] t183924 = true := by
  decide +kernel
def t183923 : CertTree := (.conflictDup 1 3 4 6)
theorem t183923_ok : checkTreeNode 11 72 13 [1,2,12,0,6,8,10,7,4,5] [] [] t183923 = true := by
  decide +kernel
def t183922 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t183922_ok : checkTreeNode 11 72 13 [1,2,0,0,6,8,10,7,4,5] [12] [] t183922 = true := by
  decide +kernel
def t183921 : CertTree := (.conflictDup 3 6 6 10)
theorem t183921_ok : checkTreeNode 11 72 13 [1,2,0,8,6,12,10,7,4,5] [] [] t183921 = true := by
  decide +kernel
def t183920 : CertTree := (.conflictDup 2 5 6 10)
theorem t183920_ok : checkTreeNode 11 72 13 [1,2,12,8,6,0,10,7,4,5] [] [] t183920 = true := by
  decide +kernel
def t183919 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t183919_ok : checkTreeNode 11 72 13 [1,2,0,8,6,0,10,7,4,5] [12] [] t183919 = true := by
  decide +kernel
def t183918 : CertTree := (.conflictDup 4 7 7 10)
theorem t183918_ok : checkTreeNode 11 72 13 [1,2,0,10,6,8,7,12,4,5] [11] [] t183918 = true := by
  decide +kernel
def t183917 : CertTree := (.conflictDup 0 3 5 7)
theorem t183917_ok : checkTreeNode 11 72 13 [1,2,12,10,6,8,7,0,4,5] [11] [] t183917 = true := by
  decide +kernel
def t183916 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183916_ok : checkTreeNode 11 72 13 [1,2,0,10,6,8,7,0,4,5] [12,11] [] t183916 = true := by
  decide +kernel
def t183915 : CertTree := (.conflictDup 2 4 7 10)
theorem t183915_ok : checkTreeNode 11 72 13 [1,2,12,8,6,10,7,11,4,5] [] [] t183915 = true := by
  decide +kernel
def t183914 : CertTree := (.branch false t207872 [(2,t207873)])
theorem t183914_ok : checkTreeNode 11 72 13 [1,2,0,8,6,10,7,11,4,5] [12] [] t183914 = true := by
  dsimp only [t183914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207872_ok,t207873_ok]
  decide +kernel
def t183913 : CertTree := (.conflictDup 4 6 7 9)
theorem t183913_ok : checkTreeNode 11 72 13 [1,2,0,8,6,10,7,12,4,5] [11] [] t183913 = true := by
  decide +kernel
def t183912 : CertTree := (.conflictDup 0 4 4 7)
theorem t183912_ok : checkTreeNode 11 72 13 [1,2,12,8,6,10,7,0,4,5] [11] [] t183912 = true := by
  decide +kernel
def t183911 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183911_ok : checkTreeNode 11 72 13 [1,2,0,8,6,10,7,0,4,5] [12,11] [] t183911 = true := by
  decide +kernel
def t183910 : CertTree := (.conflictDup 4 6 6 8)
theorem t183910_ok : checkTreeNode 11 72 13 [1,2,0,8,6,12,7,11,4,5] [10] [] t183910 = true := by
  decide +kernel
def t183909 : CertTree := (.conflictDup 2 4 7 10)
theorem t183909_ok : checkTreeNode 11 72 13 [1,2,12,8,6,0,7,11,4,5] [10] [] t183909 = true := by
  decide +kernel
def t183908 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183908_ok : checkTreeNode 11 72 13 [1,2,0,8,6,0,7,11,4,5] [12,10] [] t183908 = true := by
  decide +kernel
def t183907 : CertTree := (.branch false t207870 [(2,t207871)])
theorem t183907_ok : checkTreeNode 11 72 13 [1,2,0,8,6,11,7,12,4,5] [10] [] t183907 = true := by
  dsimp only [t183907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207870_ok,t207871_ok]
  decide +kernel
def t183906 : CertTree := (.conflictDup 1 3 3 5)
theorem t183906_ok : checkTreeNode 11 72 13 [1,2,12,8,6,11,7,0,4,5] [10] [] t183906 = true := by
  decide +kernel
def t183905 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183905_ok : checkTreeNode 11 72 13 [1,2,0,8,6,11,7,0,4,5] [12,10] [] t183905 = true := by
  decide +kernel
def t183904 : CertTree := (.conflictDup 1 3 7 9)
theorem t183904_ok : checkTreeNode 11 72 13 [1,2,12,11,6,7,8,10,4,5] [] [] t183904 = true := by
  decide +kernel
def t183903 : CertTree := (.dual 5 [(1,p 0x1c318818c2),(1,p 0xe18c4)] [])
theorem t183903_ok : checkTreeNode 11 72 13 [1,2,0,11,6,7,8,10,4,5] [12] [] t183903 = true := by
  decide +kernel
def t183902 : CertTree := (.conflictDup 4 7 7 10)
theorem t183902_ok : checkTreeNode 11 72 13 [1,2,0,10,6,7,8,12,4,5] [11] [] t183902 = true := by
  decide +kernel
def t183901 : CertTree := (.conflictDup 0 3 5 7)
theorem t183901_ok : checkTreeNode 11 72 13 [1,2,12,10,6,7,8,0,4,5] [11] [] t183901 = true := by
  decide +kernel
def t183900 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183900_ok : checkTreeNode 11 72 13 [1,2,0,10,6,7,8,0,4,5] [12,11] [] t183900 = true := by
  decide +kernel
def t183899 : CertTree := (.conflictDup 3 6 7 10)
theorem t183899_ok : checkTreeNode 11 72 13 [1,2,0,8,6,7,10,12,4,5] [11] [] t183899 = true := by
  decide +kernel
def t183898 : CertTree := (.conflictDup 0 4 4 7)
theorem t183898_ok : checkTreeNode 11 72 13 [1,2,12,8,6,7,10,0,4,5] [11] [] t183898 = true := by
  decide +kernel
def t183897 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183897_ok : checkTreeNode 11 72 13 [1,2,0,8,6,7,10,0,4,5] [12,11] [] t183897 = true := by
  decide +kernel
def t183896 : CertTree := (.conflictDup 4 6 6 8)
theorem t183896_ok : checkTreeNode 11 72 13 [1,2,0,7,6,12,8,10,4,5] [11] [] t183896 = true := by
  decide +kernel
def t183895 : CertTree := (.conflictDup 2 4 7 10)
theorem t183895_ok : checkTreeNode 11 72 13 [1,2,12,7,6,0,8,10,4,5] [11] [] t183895 = true := by
  decide +kernel
def t183894 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183894_ok : checkTreeNode 11 72 13 [1,2,0,7,6,0,8,10,4,5] [12,11] [] t183894 = true := by
  decide +kernel
def t183893 : CertTree := (.conflictDup 4 6 7 9)
theorem t183893_ok : checkTreeNode 11 72 13 [1,2,0,7,6,10,8,12,4,5] [11] [] t183893 = true := by
  decide +kernel
def t183892 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t183892_ok : checkTreeNode 11 72 13 [1,2,12,7,6,10,8,0,4,5] [11] [] t183892 = true := by
  decide +kernel
def t183891 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183891_ok : checkTreeNode 11 72 13 [1,2,0,7,6,10,8,0,4,5] [12,11] [] t183891 = true := by
  decide +kernel
def t183890 : CertTree := (.conflictDup 3 6 7 10)
theorem t183890_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,10,12,4,5] [11] [] t183890 = true := by
  decide +kernel
def t183889 : CertTree := (.conflictDup 1 3 4 6)
theorem t183889_ok : checkTreeNode 11 72 13 [1,2,12,7,6,8,10,0,4,5] [11] [] t183889 = true := by
  decide +kernel
def t183888 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183888_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,10,0,4,5] [12,11] [] t183888 = true := by
  decide +kernel
def t183887 : CertTree := (.conflictDup 3 6 7 10)
theorem t183887_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,11,12,4,5] [10] [] t183887 = true := by
  decide +kernel
def t183886 : CertTree := (.conflictDup 2 4 5 7)
theorem t183886_ok : checkTreeNode 11 72 13 [1,2,12,7,6,8,11,0,4,5] [10] [] t183886 = true := by
  decide +kernel
def t183885 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183885_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,11,0,4,5] [12,10] [] t183885 = true := by
  decide +kernel
def t183884 : CertTree := (.conflictDup 3 5 5 7)
theorem t183884_ok : checkTreeNode 11 72 13 [1,2,0,6,12,10,8,7,4,5] [] [] t183884 = true := by
  decide +kernel
def t183883 : CertTree := (.conflictDup 0 3 6 8)
theorem t183883_ok : checkTreeNode 11 72 13 [1,2,12,6,0,10,8,7,4,5] [] [] t183883 = true := by
  decide +kernel
def t183882 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t183882_ok : checkTreeNode 11 72 13 [1,2,0,6,0,10,8,7,4,5] [12] [] t183882 = true := by
  decide +kernel
def t183881 : CertTree := (.conflictDup 3 6 6 10)
theorem t183881_ok : checkTreeNode 11 72 13 [1,2,0,6,12,8,10,7,4,5] [] [] t183881 = true := by
  decide +kernel
def t183880 : CertTree := (.conflictDup 0 4 6 9)
theorem t183880_ok : checkTreeNode 11 72 13 [1,2,12,6,0,8,10,7,4,5] [] [] t183880 = true := by
  decide +kernel
def t183879 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t183879_ok : checkTreeNode 11 72 13 [1,2,0,6,0,8,10,7,4,5] [12] [] t183879 = true := by
  decide +kernel
def t183878 : CertTree := (.conflictDup 3 6 6 10)
theorem t183878_ok : checkTreeNode 11 72 13 [1,2,0,6,8,12,10,7,4,5] [] [] t183878 = true := by
  decide +kernel
def t183877 : CertTree := (.conflictDup 2 5 6 10)
theorem t183877_ok : checkTreeNode 11 72 13 [1,2,12,6,8,0,10,7,4,5] [] [] t183877 = true := by
  decide +kernel
def t183876 : CertTree := (.dual 8 [(1,p 0x44631431882c518820c2)] [])
theorem t183876_ok : checkTreeNode 11 72 13 [1,2,0,6,8,0,10,7,4,5] [12] [] t183876 = true := by
  decide +kernel
def t183875 : CertTree := (.branch false t207868 [(2,t207869)])
theorem t183875_ok : checkTreeNode 11 72 13 [1,2,0,6,8,10,12,7,4,5] [] [] t183875 = true := by
  dsimp only [t183875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207868_ok,t207869_ok]
  decide +kernel
def t183874 : CertTree := (.conflictDup 2 4 4 6)
theorem t183874_ok : checkTreeNode 11 72 13 [1,2,12,6,8,10,0,7,4,5] [] [] t183874 = true := by
  decide +kernel
def t183873 : CertTree := (.dual 6 [(1,p 0x2639cc24418820c2)] [])
theorem t183873_ok : checkTreeNode 11 72 13 [1,2,0,6,8,10,0,7,4,5] [12] [] t183873 = true := by
  decide +kernel
def t183872 : CertTree := (.branch false t207866 [(2,t207867)])
theorem t183872_ok : checkTreeNode 11 72 13 [1,2,0,6,10,11,7,8,4,5] [] [] t183872 = true := by
  dsimp only [t183872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207866_ok,t207867_ok]
  decide +kernel
def t183871 : CertTree := (.conflictDup 3 5 7 9)
theorem t183871_ok : checkTreeNode 11 72 13 [1,2,11,6,10,8,7,12,4,5] [] [] t183871 = true := by
  decide +kernel
def t183870 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t183870_ok : checkTreeNode 11 72 13 [1,2,11,6,10,8,7,0,4,5] [12] [] t183870 = true := by
  decide +kernel
def t183869 : CertTree := (.conflictDup 3 5 7 9)
theorem t183869_ok : checkTreeNode 11 72 13 [1,2,0,6,10,8,7,12,4,5] [11] [] t183869 = true := by
  decide +kernel
def t183868 : CertTree := (.conflictDup 0 3 5 7)
theorem t183868_ok : checkTreeNode 11 72 13 [1,2,12,6,10,8,7,0,4,5] [11] [] t183868 = true := by
  decide +kernel
def t183867 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183867_ok : checkTreeNode 11 72 13 [1,2,0,6,10,8,7,0,4,5] [12,11] [] t183867 = true := by
  decide +kernel
def t183866 : CertTree := (.branch false t207864 [(2,t207865)])
theorem t183866_ok : checkTreeNode 11 72 13 [1,2,0,6,8,10,7,12,4,5] [11] [] t183866 = true := by
  dsimp only [t183866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207864_ok,t207865_ok]
  decide +kernel
def t183865 : CertTree := (.conflictDup 2 4 4 6)
theorem t183865_ok : checkTreeNode 11 72 13 [1,2,12,6,8,10,7,0,4,5] [11] [] t183865 = true := by
  decide +kernel
def t183864 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183864_ok : checkTreeNode 11 72 13 [1,2,0,6,8,10,7,0,4,5] [12,11] [] t183864 = true := by
  decide +kernel
def t183863 : CertTree := (.conflictDup 3 5 7 9)
theorem t183863_ok : checkTreeNode 11 72 13 [1,2,0,6,10,7,8,12,4,5] [11] [] t183863 = true := by
  decide +kernel
def t183862 : CertTree := (.conflictDup 0 3 5 7)
theorem t183862_ok : checkTreeNode 11 72 13 [1,2,12,6,10,7,8,0,4,5] [11] [] t183862 = true := by
  decide +kernel
def t183861 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183861_ok : checkTreeNode 11 72 13 [1,2,0,6,10,7,8,0,4,5] [12,11] [] t183861 = true := by
  decide +kernel
def t183860 : CertTree := (.conflictDup 3 6 7 10)
theorem t183860_ok : checkTreeNode 11 72 13 [1,2,0,6,8,7,10,12,4,5] [11] [] t183860 = true := by
  decide +kernel
def t183859 : CertTree := (.conflictDup 0 3 4 6)
theorem t183859_ok : checkTreeNode 11 72 13 [1,2,12,6,8,7,10,0,4,5] [11] [] t183859 = true := by
  decide +kernel
def t183858 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183858_ok : checkTreeNode 11 72 13 [1,2,0,6,8,7,10,0,4,5] [12,11] [] t183858 = true := by
  decide +kernel
def t183857 : CertTree := (.conflictDup 4 6 7 10)
theorem t183857_ok : checkTreeNode 11 72 13 [1,2,0,6,7,12,8,10,4,5] [11] [] t183857 = true := by
  decide +kernel
def t183856 : CertTree := (.conflictDup 1 3 7 9)
theorem t183856_ok : checkTreeNode 11 72 13 [1,2,12,6,7,0,8,10,4,5] [11] [] t183856 = true := by
  decide +kernel
def t183855 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183855_ok : checkTreeNode 11 72 13 [1,2,0,6,7,0,8,10,4,5] [12,11] [] t183855 = true := by
  decide +kernel
def t183854 : CertTree := (.advance 3 5 t207863)
theorem t183854_ok : checkTreeNode 11 72 13 [1,2,0,6,7,10,8,12,4,5] [11] [] t183854 = true := by
  dsimp only [t183854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207863_ok]
  decide +kernel
def t183853 : CertTree := (.conflictDup 2 4 5 7)
theorem t183853_ok : checkTreeNode 11 72 13 [1,2,12,6,7,10,8,0,4,5] [11] [] t183853 = true := by
  decide +kernel
def t183852 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183852_ok : checkTreeNode 11 72 13 [1,2,0,6,7,10,8,0,4,5] [12,11] [] t183852 = true := by
  decide +kernel
def t183851 : CertTree := (.advance 3 5 t207862)
theorem t183851_ok : checkTreeNode 11 72 13 [1,2,0,6,7,8,12,10,4,5] [11] [] t183851 = true := by
  dsimp only [t183851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207862_ok]
  decide +kernel
def t183850 : CertTree := (.conflictDup 1 3 7 9)
theorem t183850_ok : checkTreeNode 11 72 13 [1,2,12,6,7,8,0,10,4,5] [11] [] t183850 = true := by
  decide +kernel
def t183849 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t183849_ok : checkTreeNode 11 72 13 [1,2,0,6,7,8,0,10,4,5] [12,11] [] t183849 = true := by
  decide +kernel
def t183848 : CertTree := (.conflictDup 3 6 7 10)
theorem t183848_ok : checkTreeNode 11 72 13 [1,2,0,6,7,8,10,12,4,5] [11] [] t183848 = true := by
  decide +kernel
def t183847 : CertTree := (.conflictDup 2 4 5 7)
theorem t183847_ok : checkTreeNode 11 72 13 [1,2,12,6,7,8,10,0,4,5] [11] [] t183847 = true := by
  decide +kernel
def t183846 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183846_ok : checkTreeNode 11 72 13 [1,2,0,6,7,8,10,0,4,5] [12,11] [] t183846 = true := by
  decide +kernel
def t151785 : CertTree := (.branch false t183922 [(2,t183923),(3,t183924)])
theorem t151785_ok : checkTreeNode 11 72 12 [1,2,0,0,6,8,10,7,4,5] [] [] t151785 = true := by
  dsimp only [t151785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183922_ok,t183923_ok,t183924_ok]
  decide +kernel
def t151784 : CertTree := (.branch false t183919 [(2,t183920),(5,t183921)])
theorem t151784_ok : checkTreeNode 11 72 12 [1,2,0,8,6,0,10,7,4,5] [] [] t151784 = true := by
  dsimp only [t151784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183919_ok,t183920_ok,t183921_ok]
  decide +kernel
def t151783 : CertTree := (.conflictDup 4 6 7 10)
theorem t151783_ok : checkTreeNode 11 72 12 [1,2,0,10,6,11,7,8,4,5] [] [] t151783 = true := by
  decide +kernel
def t151782 : CertTree := (.conflictDup 0 4 6 10)
theorem t151782_ok : checkTreeNode 11 72 12 [1,2,11,10,6,0,7,8,4,5] [] [] t151782 = true := by
  decide +kernel
def t151781 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t151781_ok : checkTreeNode 11 72 12 [1,2,0,10,6,0,7,8,4,5] [11] [] t151781 = true := by
  decide +kernel
def t151780 : CertTree := (.conflictDup 5 7 7 9)
theorem t151780_ok : checkTreeNode 11 72 12 [1,2,0,10,6,8,7,11,4,5] [] [] t151780 = true := by
  decide +kernel
def t151779 : CertTree := (.conflictDup 2 4 4 7)
theorem t151779_ok : checkTreeNode 11 72 12 [1,2,11,10,6,8,7,0,4,5] [] [] t151779 = true := by
  decide +kernel
def t151778 : CertTree := (.branch false t183916 [(2,t183917),(7,t183918)])
theorem t151778_ok : checkTreeNode 11 72 12 [1,2,0,10,6,8,7,0,4,5] [11] [] t151778 = true := by
  dsimp only [t151778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183916_ok,t183917_ok,t183918_ok]
  decide +kernel
def t151777 : CertTree := (.conflictDup 5 7 7 9)
theorem t151777_ok : checkTreeNode 11 72 12 [1,2,10,0,6,8,7,11,4,5] [] [] t151777 = true := by
  decide +kernel
def t151776 : CertTree := (.conflictDup 2 4 4 7)
theorem t151776_ok : checkTreeNode 11 72 12 [1,2,10,11,6,8,7,0,4,5] [] [] t151776 = true := by
  decide +kernel
def t151775 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t151775_ok : checkTreeNode 11 72 12 [1,2,10,0,6,8,7,0,4,5] [11] [] t151775 = true := by
  decide +kernel
def t151774 : CertTree := (.branch false t183914 [(2,t183915)])
theorem t151774_ok : checkTreeNode 11 72 12 [1,2,0,8,6,10,7,11,4,5] [] [] t151774 = true := by
  dsimp only [t151774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183914_ok,t183915_ok]
  decide +kernel
def t151773 : CertTree := (.conflictDup 0 3 3 5)
theorem t151773_ok : checkTreeNode 11 72 12 [1,2,11,8,6,10,7,0,4,5] [] [] t151773 = true := by
  decide +kernel
def t151772 : CertTree := (.branch false t183911 [(2,t183912),(7,t183913)])
theorem t151772_ok : checkTreeNode 11 72 12 [1,2,0,8,6,10,7,0,4,5] [11] [] t151772 = true := by
  dsimp only [t151772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183911_ok,t183912_ok,t183913_ok]
  decide +kernel
def t151771 : CertTree := (.conflictDup 1 4 7 10)
theorem t151771_ok : checkTreeNode 11 72 12 [1,2,10,8,6,0,7,11,4,5] [] [] t151771 = true := by
  decide +kernel
def t151770 : CertTree := (.conflictDup 2 4 5 7)
theorem t151770_ok : checkTreeNode 11 72 12 [1,2,10,8,6,11,7,0,4,5] [] [] t151770 = true := by
  decide +kernel
def t151769 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t151769_ok : checkTreeNode 11 72 12 [1,2,10,8,6,0,7,0,4,5] [11] [] t151769 = true := by
  decide +kernel
def t151768 : CertTree := (.branch false t183908 [(2,t183909),(5,t183910)])
theorem t151768_ok : checkTreeNode 11 72 12 [1,2,0,8,6,0,7,11,4,5] [10] [] t151768 = true := by
  dsimp only [t151768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183908_ok,t183909_ok,t183910_ok]
  decide +kernel
def t151767 : CertTree := (.branch false t183905 [(2,t183906),(7,t183907)])
theorem t151767_ok : checkTreeNode 11 72 12 [1,2,0,8,6,11,7,0,4,5] [10] [] t151767 = true := by
  dsimp only [t151767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183905_ok,t183906_ok,t183907_ok]
  decide +kernel
def t151766 : CertTree := (.conflictDup 0 3 3 5)
theorem t151766_ok : checkTreeNode 11 72 12 [1,2,11,8,6,0,7,0,4,5] [10] [] t151766 = true := by
  decide +kernel
def t151765 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t151765_ok : checkTreeNode 11 72 12 [1,2,0,8,6,0,7,0,4,5] [11,10] [] t151765 = true := by
  decide +kernel
def t151764 : CertTree := (.conflictDup 3 6 6 9)
theorem t151764_ok : checkTreeNode 11 72 12 [1,2,0,10,6,7,11,8,4,5] [] [] t151764 = true := by
  decide +kernel
def t151763 : CertTree := (.conflictDup 1 3 4 6)
theorem t151763_ok : checkTreeNode 11 72 12 [1,2,11,10,6,7,0,8,4,5] [] [] t151763 = true := by
  decide +kernel
def t151762 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t151762_ok : checkTreeNode 11 72 12 [1,2,0,10,6,7,0,8,4,5] [11] [] t151762 = true := by
  decide +kernel
def t151761 : CertTree := (.branch false t183903 [(2,t183904)])
theorem t151761_ok : checkTreeNode 11 72 12 [1,2,0,11,6,7,8,10,4,5] [] [] t151761 = true := by
  dsimp only [t151761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183903_ok,t183904_ok]
  decide +kernel
def t151760 : CertTree := (.conflictDup 0 3 7 9)
theorem t151760_ok : checkTreeNode 11 72 12 [1,2,11,0,6,7,8,10,4,5] [] [] t151760 = true := by
  decide +kernel
def t151759 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t151759_ok : checkTreeNode 11 72 12 [1,2,0,0,6,7,8,10,4,5] [11] [] t151759 = true := by
  decide +kernel
def t151758 : CertTree := (.conflictDup 5 7 7 9)
theorem t151758_ok : checkTreeNode 11 72 12 [1,2,0,10,6,7,8,11,4,5] [] [] t151758 = true := by
  decide +kernel
def t151757 : CertTree := (.conflictDup 2 4 4 7)
theorem t151757_ok : checkTreeNode 11 72 12 [1,2,11,10,6,7,8,0,4,5] [] [] t151757 = true := by
  decide +kernel
def t151756 : CertTree := (.branch false t183900 [(2,t183901),(7,t183902)])
theorem t151756_ok : checkTreeNode 11 72 12 [1,2,0,10,6,7,8,0,4,5] [11] [] t151756 = true := by
  dsimp only [t151756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183900_ok,t183901_ok,t183902_ok]
  decide +kernel
def t151755 : CertTree := (.conflictDup 3 6 6 8)
theorem t151755_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,10,11,4,5] [] [] t151755 = true := by
  decide +kernel
def t151754 : CertTree := (.conflictDup 1 3 4 6)
theorem t151754_ok : checkTreeNode 11 72 12 [1,2,11,8,6,7,10,0,4,5] [] [] t151754 = true := by
  decide +kernel
def t151753 : CertTree := (.branch false t183897 [(2,t183898),(7,t183899)])
theorem t151753_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,10,0,4,5] [11] [] t151753 = true := by
  dsimp only [t151753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183897_ok,t183898_ok,t183899_ok]
  decide +kernel
def t151752 : CertTree := (.conflictDup 4 6 7 10)
theorem t151752_ok : checkTreeNode 11 72 12 [1,2,0,7,6,11,10,8,4,5] [] [] t151752 = true := by
  decide +kernel
def t151751 : CertTree := (.conflictDup 0 5 6 10)
theorem t151751_ok : checkTreeNode 11 72 12 [1,2,11,7,6,0,10,8,4,5] [] [] t151751 = true := by
  decide +kernel
def t151750 : CertTree := (.dual 8 [(1,p 0x3c731431882c518820c2),(2,p 0x318c)] [])
theorem t151750_ok : checkTreeNode 11 72 12 [1,2,0,7,6,0,10,8,4,5] [11] [] t151750 = true := by
  decide +kernel
def t151749 : CertTree := (.conflictDup 3 6 6 9)
theorem t151749_ok : checkTreeNode 11 72 12 [1,2,0,7,6,10,11,8,4,5] [] [] t151749 = true := by
  decide +kernel
def t151748 : CertTree := (.conflictDup 1 3 3 5)
theorem t151748_ok : checkTreeNode 11 72 12 [1,2,11,7,6,10,0,8,4,5] [] [] t151748 = true := by
  decide +kernel
def t151747 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t151747_ok : checkTreeNode 11 72 12 [1,2,0,7,6,10,0,8,4,5] [11] [] t151747 = true := by
  decide +kernel
def t151746 : CertTree := (.conflictDup 5 7 7 10)
theorem t151746_ok : checkTreeNode 11 72 12 [1,2,0,7,6,11,8,10,4,5] [] [] t151746 = true := by
  decide +kernel
def t151745 : CertTree := (.conflictDup 0 3 7 9)
theorem t151745_ok : checkTreeNode 11 72 12 [1,2,11,7,6,0,8,10,4,5] [] [] t151745 = true := by
  decide +kernel
def t151744 : CertTree := (.branch false t183894 [(2,t183895),(5,t183896)])
theorem t151744_ok : checkTreeNode 11 72 12 [1,2,0,7,6,0,8,10,4,5] [11] [] t151744 = true := by
  dsimp only [t151744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183894_ok,t183895_ok,t183896_ok]
  decide +kernel
def t151743 : CertTree := (.conflictDup 3 6 6 9)
theorem t151743_ok : checkTreeNode 11 72 12 [1,2,0,7,6,10,8,11,4,5] [] [] t151743 = true := by
  decide +kernel
def t151742 : CertTree := (.conflictDup 2 4 5 7)
theorem t151742_ok : checkTreeNode 11 72 12 [1,2,11,7,6,10,8,0,4,5] [] [] t151742 = true := by
  decide +kernel
def t151741 : CertTree := (.branch false t183891 [(2,t183892),(7,t183893)])
theorem t151741_ok : checkTreeNode 11 72 12 [1,2,0,7,6,10,8,0,4,5] [11] [] t151741 = true := by
  dsimp only [t151741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183891_ok,t183892_ok,t183893_ok]
  decide +kernel
def t151740 : CertTree := (.conflictDup 3 6 6 8)
theorem t151740_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,10,11,4,5] [] [] t151740 = true := by
  decide +kernel
def t151739 : CertTree := (.conflictDup 2 4 5 7)
theorem t151739_ok : checkTreeNode 11 72 12 [1,2,11,7,6,8,10,0,4,5] [] [] t151739 = true := by
  decide +kernel
def t151738 : CertTree := (.branch false t183888 [(2,t183889),(7,t183890)])
theorem t151738_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,10,0,4,5] [11] [] t151738 = true := by
  dsimp only [t151738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183888_ok,t183889_ok,t183890_ok]
  decide +kernel
def t151737 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t151737_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,0,11,4,5] [10] [] t151737 = true := by
  decide +kernel
def t151736 : CertTree := (.branch false t183885 [(2,t183886),(7,t183887)])
theorem t151736_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,11,0,4,5] [10] [] t151736 = true := by
  dsimp only [t151736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183885_ok,t183886_ok,t183887_ok]
  decide +kernel
def t151735 : CertTree := (.conflictDup 0 3 4 6)
theorem t151735_ok : checkTreeNode 11 72 12 [1,2,11,7,6,8,0,0,4,5] [10] [] t151735 = true := by
  decide +kernel
def t151734 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151734_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,0,0,4,5] [11,10] [] t151734 = true := by
  decide +kernel
def t151733 : CertTree := (.branch false t183882 [(2,t183883),(4,t183884)])
theorem t151733_ok : checkTreeNode 11 72 12 [1,2,0,6,0,10,8,7,4,5] [] [] t151733 = true := by
  dsimp only [t151733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183882_ok,t183883_ok,t183884_ok]
  decide +kernel
def t151732 : CertTree := (.branch false t183879 [(2,t183880),(4,t183881)])
theorem t151732_ok : checkTreeNode 11 72 12 [1,2,0,6,0,8,10,7,4,5] [] [] t151732 = true := by
  dsimp only [t151732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183879_ok,t183880_ok,t183881_ok]
  decide +kernel
def t151731 : CertTree := (.branch false t183876 [(2,t183877),(5,t183878)])
theorem t151731_ok : checkTreeNode 11 72 12 [1,2,0,6,8,0,10,7,4,5] [] [] t151731 = true := by
  dsimp only [t151731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183876_ok,t183877_ok,t183878_ok]
  decide +kernel
def t151730 : CertTree := (.branch false t183873 [(2,t183874),(6,t183875)])
theorem t151730_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,0,7,4,5] [] [] t151730 = true := by
  dsimp only [t151730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183873_ok,t183874_ok,t183875_ok]
  decide +kernel
def t151729 : CertTree := (.advance 7 9 t183872)
theorem t151729_ok : checkTreeNode 11 72 12 [1,2,0,6,10,11,7,8,4,5] [] [] t151729 = true := by
  dsimp only [t151729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183872_ok]
  decide +kernel
def t151728 : CertTree := (.conflictDup 2 4 7 10)
theorem t151728_ok : checkTreeNode 11 72 12 [1,2,11,6,10,0,7,8,4,5] [] [] t151728 = true := by
  decide +kernel
def t151727 : CertTree := (.dual 10001 [(263,p 0x548314398834518828c2),(1053,p 0x44731431882c418820c2),(789,p 0x318c)] [])
theorem t151727_ok : checkTreeNode 11 72 12 [1,2,0,6,10,0,7,8,4,5] [11] [] t151727 = true := by
  decide +kernel
def t151726 : CertTree := (.conflictDup 4 6 7 10)
theorem t151726_ok : checkTreeNode 11 72 12 [1,2,0,6,11,8,7,10,4,5] [] [] t151726 = true := by
  decide +kernel
def t151725 : CertTree := (.conflictDup 1 4 7 10)
theorem t151725_ok : checkTreeNode 11 72 12 [1,2,11,6,0,8,7,10,4,5] [] [] t151725 = true := by
  decide +kernel
def t151724 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t151724_ok : checkTreeNode 11 72 12 [1,2,0,6,0,8,7,10,4,5] [11] [] t151724 = true := by
  decide +kernel
def t151723 : CertTree := (.conflictDup 5 7 7 9)
theorem t151723_ok : checkTreeNode 11 72 12 [1,2,0,6,10,8,7,11,4,5] [] [] t151723 = true := by
  decide +kernel
def t151722 : CertTree := (.branch false t183870 [(7,t183871)])
theorem t151722_ok : checkTreeNode 11 72 12 [1,2,11,6,10,8,7,0,4,5] [] [] t151722 = true := by
  dsimp only [t151722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183870_ok,t183871_ok]
  decide +kernel
def t151721 : CertTree := (.branch false t183867 [(2,t183868),(7,t183869)])
theorem t151721_ok : checkTreeNode 11 72 12 [1,2,0,6,10,8,7,0,4,5] [11] [] t151721 = true := by
  dsimp only [t151721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183867_ok,t183868_ok,t183869_ok]
  decide +kernel
def t151720 : CertTree := (.conflictDup 5 7 7 9)
theorem t151720_ok : checkTreeNode 11 72 12 [1,2,10,6,0,8,7,11,4,5] [] [] t151720 = true := by
  decide +kernel
def t151719 : CertTree := (.conflictDup 0 4 4 6)
theorem t151719_ok : checkTreeNode 11 72 12 [1,2,10,6,11,8,7,0,4,5] [] [] t151719 = true := by
  decide +kernel
def t151718 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t151718_ok : checkTreeNode 11 72 12 [1,2,10,6,0,8,7,0,4,5] [11] [] t151718 = true := by
  decide +kernel
def t151717 : CertTree := (.conflictDup 4 6 6 8)
theorem t151717_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,7,11,4,5] [] [] t151717 = true := by
  decide +kernel
def t151716 : CertTree := (.conflictDup 2 4 5 7)
theorem t151716_ok : checkTreeNode 11 72 12 [1,2,11,6,8,10,7,0,4,5] [] [] t151716 = true := by
  decide +kernel
def t151715 : CertTree := (.branch false t183864 [(2,t183865),(7,t183866)])
theorem t151715_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,7,0,4,5] [11] [] t151715 = true := by
  dsimp only [t151715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183864_ok,t183865_ok,t183866_ok]
  decide +kernel
def t151714 : CertTree := (.conflictDup 0 5 6 10)
theorem t151714_ok : checkTreeNode 11 72 12 [1,2,10,6,8,0,7,11,4,5] [] [] t151714 = true := by
  decide +kernel
def t151713 : CertTree := (.conflictDup 1 4 5 7)
theorem t151713_ok : checkTreeNode 11 72 12 [1,2,10,6,8,11,7,0,4,5] [] [] t151713 = true := by
  decide +kernel
def t151712 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t151712_ok : checkTreeNode 11 72 12 [1,2,10,6,8,0,7,0,4,5] [11] [] t151712 = true := by
  decide +kernel
def t151711 : CertTree := (.conflictDup 4 6 6 8)
theorem t151711_ok : checkTreeNode 11 72 12 [1,2,0,6,11,7,8,10,4,5] [] [] t151711 = true := by
  decide +kernel
def t151710 : CertTree := (.conflictDup 1 4 7 10)
theorem t151710_ok : checkTreeNode 11 72 12 [1,2,11,6,0,7,8,10,4,5] [] [] t151710 = true := by
  decide +kernel
def t151709 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t151709_ok : checkTreeNode 11 72 12 [1,2,0,6,0,7,8,10,4,5] [11] [] t151709 = true := by
  decide +kernel
def t151708 : CertTree := (.conflictDup 5 7 7 9)
theorem t151708_ok : checkTreeNode 11 72 12 [1,2,0,6,10,7,8,11,4,5] [] [] t151708 = true := by
  decide +kernel
def t151707 : CertTree := (.conflictDup 2 4 4 6)
theorem t151707_ok : checkTreeNode 11 72 12 [1,2,11,6,10,7,8,0,4,5] [] [] t151707 = true := by
  decide +kernel
def t151706 : CertTree := (.branch false t183861 [(2,t183862),(7,t183863)])
theorem t151706_ok : checkTreeNode 11 72 12 [1,2,0,6,10,7,8,0,4,5] [11] [] t151706 = true := by
  dsimp only [t151706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183861_ok,t183862_ok,t183863_ok]
  decide +kernel
def t151705 : CertTree := (.conflictDup 5 7 7 9)
theorem t151705_ok : checkTreeNode 11 72 12 [1,2,10,6,0,7,8,11,4,5] [] [] t151705 = true := by
  decide +kernel
def t151704 : CertTree := (.conflictDup 1 4 4 6)
theorem t151704_ok : checkTreeNode 11 72 12 [1,2,10,6,11,7,8,0,4,5] [] [] t151704 = true := by
  decide +kernel
def t151703 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t151703_ok : checkTreeNode 11 72 12 [1,2,10,6,0,7,8,0,4,5] [11] [] t151703 = true := by
  decide +kernel
def t151702 : CertTree := (.conflictDup 4 6 7 9)
theorem t151702_ok : checkTreeNode 11 72 12 [1,2,0,6,8,7,10,11,4,5] [] [] t151702 = true := by
  decide +kernel
def t151701 : CertTree := (.conflictDup 2 4 5 7)
theorem t151701_ok : checkTreeNode 11 72 12 [1,2,11,6,8,7,10,0,4,5] [] [] t151701 = true := by
  decide +kernel
def t151700 : CertTree := (.branch false t183858 [(2,t183859),(7,t183860)])
theorem t151700_ok : checkTreeNode 11 72 12 [1,2,0,6,8,7,10,0,4,5] [11] [] t151700 = true := by
  dsimp only [t151700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183858_ok,t183859_ok,t183860_ok]
  decide +kernel
def t151699 : CertTree := (.conflictDup 4 6 6 8)
theorem t151699_ok : checkTreeNode 11 72 12 [1,2,0,6,7,11,10,8,4,5] [] [] t151699 = true := by
  decide +kernel
def t151698 : CertTree := (.conflictDup 2 4 7 10)
theorem t151698_ok : checkTreeNode 11 72 12 [1,2,11,6,7,0,10,8,4,5] [] [] t151698 = true := by
  decide +kernel
def t151697 : CertTree := (.dual 8 [(1,p 0x3c731431882c518820c2),(2,p 0x318c)] [])
theorem t151697_ok : checkTreeNode 11 72 12 [1,2,0,6,7,0,10,8,4,5] [11] [] t151697 = true := by
  decide +kernel
def t151696 : CertTree := (.conflictDup 5 7 7 10)
theorem t151696_ok : checkTreeNode 11 72 12 [1,2,0,6,7,11,8,10,4,5] [] [] t151696 = true := by
  decide +kernel
def t151695 : CertTree := (.conflictDup 1 4 7 10)
theorem t151695_ok : checkTreeNode 11 72 12 [1,2,11,6,7,0,8,10,4,5] [] [] t151695 = true := by
  decide +kernel
def t151694 : CertTree := (.branch false t183855 [(2,t183856),(5,t183857)])
theorem t151694_ok : checkTreeNode 11 72 12 [1,2,0,6,7,0,8,10,4,5] [11] [] t151694 = true := by
  dsimp only [t151694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183855_ok,t183856_ok,t183857_ok]
  decide +kernel
def t151693 : CertTree := (.conflictDup 3 6 6 9)
theorem t151693_ok : checkTreeNode 11 72 12 [1,2,0,6,7,10,8,11,4,5] [] [] t151693 = true := by
  decide +kernel
def t151692 : CertTree := (.conflictDup 2 4 4 6)
theorem t151692_ok : checkTreeNode 11 72 12 [1,2,11,6,7,10,8,0,4,5] [] [] t151692 = true := by
  decide +kernel
def t151691 : CertTree := (.branch false t183852 [(2,t183853),(7,t183854)])
theorem t151691_ok : checkTreeNode 11 72 12 [1,2,0,6,7,10,8,0,4,5] [11] [] t151691 = true := by
  dsimp only [t151691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183852_ok,t183853_ok,t183854_ok]
  decide +kernel
def t151690 : CertTree := (.conflictDup 5 7 7 10)
theorem t151690_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,11,10,4,5] [] [] t151690 = true := by
  decide +kernel
def t151689 : CertTree := (.conflictDup 1 4 7 10)
theorem t151689_ok : checkTreeNode 11 72 12 [1,2,11,6,7,8,0,10,4,5] [] [] t151689 = true := by
  decide +kernel
def t151688 : CertTree := (.branch false t183849 [(2,t183850),(6,t183851)])
theorem t151688_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,0,10,4,5] [11] [] t151688 = true := by
  dsimp only [t151688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183849_ok,t183850_ok,t183851_ok]
  decide +kernel
def t151687 : CertTree := (.conflictDup 4 6 7 9)
theorem t151687_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,10,11,4,5] [] [] t151687 = true := by
  decide +kernel
def t151686 : CertTree := (.conflictDup 1 3 3 5)
theorem t151686_ok : checkTreeNode 11 72 12 [1,2,11,6,7,8,10,0,4,5] [] [] t151686 = true := by
  decide +kernel
def t151685 : CertTree := (.branch false t183846 [(2,t183847),(7,t183848)])
theorem t151685_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,10,0,4,5] [11] [] t151685 = true := by
  dsimp only [t151685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183846_ok,t183847_ok,t183848_ok]
  decide +kernel
def t113524 : CertTree := (.conflictDup 4 6 7 10)
theorem t113524_ok : checkTreeNode 11 72 11 [1,2,0,0,6,10,8,7,4,5] [] [] t113524 = true := by
  decide +kernel
def t113523 : CertTree := (.conflictDup 3 5 7 10)
theorem t113523_ok : checkTreeNode 11 72 11 [1,2,0,10,6,0,8,7,4,5] [] [] t113523 = true := by
  decide +kernel
def t113522 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t113522_ok : checkTreeNode 11 72 11 [1,2,10,0,6,0,8,7,4,5] [] [] t113522 = true := by
  decide +kernel
def t113521 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113521_ok : checkTreeNode 11 72 11 [1,2,0,0,6,0,8,7,4,5] [10] [] t113521 = true := by
  decide +kernel
def t113520 : CertTree := (.advance 7 9 t151785)
theorem t113520_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,10,7,4,5] [] [] t113520 = true := by
  dsimp only [t113520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151785_ok]
  decide +kernel
def t113519 : CertTree := (.conflictDup 3 5 7 10)
theorem t113519_ok : checkTreeNode 11 72 11 [1,2,0,10,6,8,0,7,4,5] [] [] t113519 = true := by
  decide +kernel
def t113518 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t113518_ok : checkTreeNode 11 72 11 [1,2,10,0,6,8,0,7,4,5] [] [] t113518 = true := by
  decide +kernel
def t113517 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t113517_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,0,7,4,5] [10] [] t113517 = true := by
  decide +kernel
def t113516 : CertTree := (.advance 7 9 t151784)
theorem t113516_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,10,7,4,5] [] [] t113516 = true := by
  dsimp only [t113516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151784_ok]
  decide +kernel
def t113515 : CertTree := (.conflictDup 4 6 7 10)
theorem t113515_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,0,7,4,5] [] [] t113515 = true := by
  decide +kernel
def t113514 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t113514_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,0,7,4,5] [] [] t113514 = true := by
  decide +kernel
def t113513 : CertTree := (.dual 10 [(1,p 0x1544731431882c418820c2),(1,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113513_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,0,7,4,5] [10] [] t113513 = true := by
  decide +kernel
def t113512 : CertTree := (.conflictDup 5 7 7 10)
theorem t113512_ok : checkTreeNode 11 72 11 [1,2,0,0,6,10,7,8,4,5] [] [] t113512 = true := by
  decide +kernel
def t113511 : CertTree := (.branch false t151781 [(2,t151782),(5,t151783)])
theorem t113511_ok : checkTreeNode 11 72 11 [1,2,0,10,6,0,7,8,4,5] [] [] t113511 = true := by
  dsimp only [t113511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151781_ok,t151782_ok,t151783_ok]
  decide +kernel
def t113510 : CertTree := (.conflictDup 1 3 7 9)
theorem t113510_ok : checkTreeNode 11 72 11 [1,2,10,0,6,0,7,8,4,5] [] [] t113510 = true := by
  decide +kernel
def t113509 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113509_ok : checkTreeNode 11 72 11 [1,2,0,0,6,0,7,8,4,5] [10] [] t113509 = true := by
  decide +kernel
def t113508 : CertTree := (.conflictDup 4 6 7 9)
theorem t113508_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,7,10,4,5] [] [] t113508 = true := by
  decide +kernel
def t113507 : CertTree := (.branch false t151778 [(2,t151779),(7,t151780)])
theorem t113507_ok : checkTreeNode 11 72 11 [1,2,0,10,6,8,7,0,4,5] [] [] t113507 = true := by
  dsimp only [t113507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151778_ok,t151779_ok,t151780_ok]
  decide +kernel
def t113506 : CertTree := (.branch false t151775 [(3,t151776),(7,t151777)])
theorem t113506_ok : checkTreeNode 11 72 11 [1,2,10,0,6,8,7,0,4,5] [] [] t113506 = true := by
  dsimp only [t113506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151775_ok,t151776_ok,t151777_ok]
  decide +kernel
def t113505 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t113505_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,7,0,4,5] [10] [] t113505 = true := by
  decide +kernel
def t113504 : CertTree := (.conflictDup 3 5 7 9)
theorem t113504_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,7,10,4,5] [] [] t113504 = true := by
  decide +kernel
def t113503 : CertTree := (.branch false t151772 [(2,t151773),(7,t151774)])
theorem t113503_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,7,0,4,5] [] [] t113503 = true := by
  dsimp only [t113503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151772_ok,t151773_ok,t151774_ok]
  decide +kernel
def t113502 : CertTree := (.branch false t151769 [(5,t151770),(7,t151771)])
theorem t113502_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,7,0,4,5] [] [] t113502 = true := by
  dsimp only [t113502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151769_ok,t151770_ok,t151771_ok]
  decide +kernel
def t113501 : CertTree := (.branch false t151765 [(2,t151766),(5,t151767),(7,t151768)])
theorem t113501_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,7,0,4,5] [10] [] t113501 = true := by
  dsimp only [t113501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151765_ok,t151766_ok,t151767_ok,t151768_ok]
  decide +kernel
def t113500 : CertTree := (.conflictDup 5 7 7 10)
theorem t113500_ok : checkTreeNode 11 72 11 [1,2,0,0,6,7,10,8,4,5] [] [] t113500 = true := by
  decide +kernel
def t113499 : CertTree := (.branch false t151762 [(2,t151763),(6,t151764)])
theorem t113499_ok : checkTreeNode 11 72 11 [1,2,0,10,6,7,0,8,4,5] [] [] t113499 = true := by
  dsimp only [t113499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151762_ok,t151763_ok,t151764_ok]
  decide +kernel
def t113498 : CertTree := (.conflictDup 1 3 7 9)
theorem t113498_ok : checkTreeNode 11 72 11 [1,2,10,0,6,7,0,8,4,5] [] [] t113498 = true := by
  decide +kernel
def t113497 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t113497_ok : checkTreeNode 11 72 11 [1,2,0,0,6,7,0,8,4,5] [10] [] t113497 = true := by
  decide +kernel
def t113496 : CertTree := (.branch false t151759 [(2,t151760),(3,t151761)])
theorem t113496_ok : checkTreeNode 11 72 11 [1,2,0,0,6,7,8,10,4,5] [] [] t113496 = true := by
  dsimp only [t113496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151759_ok,t151760_ok,t151761_ok]
  decide +kernel
def t113495 : CertTree := (.branch false t151756 [(2,t151757),(7,t151758)])
theorem t113495_ok : checkTreeNode 11 72 11 [1,2,0,10,6,7,8,0,4,5] [] [] t113495 = true := by
  dsimp only [t113495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151756_ok,t151757_ok,t151758_ok]
  decide +kernel
def t113494 : CertTree := (.conflictDup 0 3 4 6)
theorem t113494_ok : checkTreeNode 11 72 11 [1,2,10,0,6,7,8,0,4,5] [] [] t113494 = true := by
  decide +kernel
def t113493 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t113493_ok : checkTreeNode 11 72 11 [1,2,0,0,6,7,8,0,4,5] [10] [] t113493 = true := by
  decide +kernel
def t113492 : CertTree := (.conflictDup 3 5 7 9)
theorem t113492_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,0,10,4,5] [] [] t113492 = true := by
  decide +kernel
def t113491 : CertTree := (.branch false t151753 [(2,t151754),(7,t151755)])
theorem t113491_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,10,0,4,5] [] [] t113491 = true := by
  dsimp only [t113491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151753_ok,t151754_ok,t151755_ok]
  decide +kernel
def t113490 : CertTree := (.conflictDup 0 3 4 6)
theorem t113490_ok : checkTreeNode 11 72 11 [1,2,10,8,6,7,0,0,4,5] [] [] t113490 = true := by
  decide +kernel
def t113489 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t113489_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,0,0,4,5] [10] [] t113489 = true := by
  decide +kernel
def t113488 : CertTree := (.branch false t151750 [(2,t151751),(5,t151752)])
theorem t113488_ok : checkTreeNode 11 72 11 [1,2,0,7,6,0,10,8,4,5] [] [] t113488 = true := by
  dsimp only [t113488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151750_ok,t151751_ok,t151752_ok]
  decide +kernel
def t113487 : CertTree := (.branch false t151747 [(2,t151748),(6,t151749)])
theorem t113487_ok : checkTreeNode 11 72 11 [1,2,0,7,6,10,0,8,4,5] [] [] t113487 = true := by
  dsimp only [t113487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151747_ok,t151748_ok,t151749_ok]
  decide +kernel
def t113486 : CertTree := (.conflictDup 2 4 7 10)
theorem t113486_ok : checkTreeNode 11 72 11 [1,2,10,7,6,0,0,8,4,5] [] [] t113486 = true := by
  decide +kernel
def t113485 : CertTree := (.dual 10 [(1,p 0x1544731431882c418820c2),(1,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113485_ok : checkTreeNode 11 72 11 [1,2,0,7,6,0,0,8,4,5] [10] [] t113485 = true := by
  decide +kernel
def t113484 : CertTree := (.branch false t151744 [(2,t151745),(5,t151746)])
theorem t113484_ok : checkTreeNode 11 72 11 [1,2,0,7,6,0,8,10,4,5] [] [] t113484 = true := by
  dsimp only [t113484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151744_ok,t151745_ok,t151746_ok]
  decide +kernel
def t113483 : CertTree := (.branch false t151741 [(2,t151742),(7,t151743)])
theorem t113483_ok : checkTreeNode 11 72 11 [1,2,0,7,6,10,8,0,4,5] [] [] t113483 = true := by
  dsimp only [t113483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151741_ok,t151742_ok,t151743_ok]
  decide +kernel
def t113482 : CertTree := (.conflictDup 0 3 3 5)
theorem t113482_ok : checkTreeNode 11 72 11 [1,2,10,7,6,0,8,0,4,5] [] [] t113482 = true := by
  decide +kernel
def t113481 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t113481_ok : checkTreeNode 11 72 11 [1,2,0,7,6,0,8,0,4,5] [10] [] t113481 = true := by
  decide +kernel
def t113480 : CertTree := (.conflictDup 4 6 7 9)
theorem t113480_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,0,10,4,5] [] [] t113480 = true := by
  decide +kernel
def t113479 : CertTree := (.branch false t151738 [(2,t151739),(7,t151740)])
theorem t113479_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,10,0,4,5] [] [] t113479 = true := by
  dsimp only [t113479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151738_ok,t151739_ok,t151740_ok]
  decide +kernel
def t113478 : CertTree := (.conflictDup 0 3 3 5)
theorem t113478_ok : checkTreeNode 11 72 11 [1,2,10,7,6,8,0,0,4,5] [] [] t113478 = true := by
  decide +kernel
def t113477 : CertTree := (.branch false t151734 [(2,t151735),(6,t151736),(7,t151737)])
theorem t113477_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,0,0,4,5] [10] [] t113477 = true := by
  dsimp only [t113477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151734_ok,t151735_ok,t151736_ok,t151737_ok]
  decide +kernel
def t113476 : CertTree := (.advance 7 9 t151733)
theorem t113476_ok : checkTreeNode 11 72 11 [1,2,0,6,0,10,8,7,4,5] [] [] t113476 = true := by
  dsimp only [t113476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151733_ok]
  decide +kernel
def t113475 : CertTree := (.conflictDup 3 5 7 10)
theorem t113475_ok : checkTreeNode 11 72 11 [1,2,0,6,10,0,8,7,4,5] [] [] t113475 = true := by
  decide +kernel
def t113474 : CertTree := (.conflictDup 2 4 7 10)
theorem t113474_ok : checkTreeNode 11 72 11 [1,2,10,6,0,0,8,7,4,5] [] [] t113474 = true := by
  decide +kernel
def t113473 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113473_ok : checkTreeNode 11 72 11 [1,2,0,6,0,0,8,7,4,5] [10] [] t113473 = true := by
  decide +kernel
def t113472 : CertTree := (.advance 7 9 t151732)
theorem t113472_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,10,7,4,5] [] [] t113472 = true := by
  dsimp only [t113472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151732_ok]
  decide +kernel
def t113471 : CertTree := (.conflictDup 3 5 7 10)
theorem t113471_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,0,7,4,5] [] [] t113471 = true := by
  decide +kernel
def t113470 : CertTree := (.conflictDup 2 4 7 10)
theorem t113470_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,0,7,4,5] [] [] t113470 = true := by
  decide +kernel
def t113469 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t113469_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,0,7,4,5] [10] [] t113469 = true := by
  decide +kernel
def t113468 : CertTree := (.advance 7 9 t151731)
theorem t113468_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,10,7,4,5] [] [] t113468 = true := by
  dsimp only [t113468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151731_ok]
  decide +kernel
def t113467 : CertTree := (.advance 7 9 t151730)
theorem t113467_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,0,7,4,5] [] [] t113467 = true := by
  dsimp only [t113467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151730_ok]
  decide +kernel
def t113466 : CertTree := (.conflictDup 2 4 7 10)
theorem t113466_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,0,7,4,5] [] [] t113466 = true := by
  decide +kernel
def t113465 : CertTree := (.dual 10 [(1,p 0x1544731431882c418820c2),(1,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113465_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,0,7,4,5] [10] [] t113465 = true := by
  decide +kernel
def t113464 : CertTree := (.conflictDup 5 7 7 10)
theorem t113464_ok : checkTreeNode 11 72 11 [1,2,0,6,0,10,7,8,4,5] [] [] t113464 = true := by
  decide +kernel
def t113463 : CertTree := (.branch false t151727 [(2,t151728),(5,t151729)])
theorem t113463_ok : checkTreeNode 11 72 11 [1,2,0,6,10,0,7,8,4,5] [] [] t113463 = true := by
  dsimp only [t113463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151727_ok,t151728_ok,t151729_ok]
  decide +kernel
def t113462 : CertTree := (.conflictDup 1 3 7 9)
theorem t113462_ok : checkTreeNode 11 72 11 [1,2,10,6,0,0,7,8,4,5] [] [] t113462 = true := by
  decide +kernel
def t113461 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113461_ok : checkTreeNode 11 72 11 [1,2,0,6,0,0,7,8,4,5] [10] [] t113461 = true := by
  decide +kernel
def t113460 : CertTree := (.branch false t151724 [(2,t151725),(4,t151726)])
theorem t113460_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,7,10,4,5] [] [] t113460 = true := by
  dsimp only [t113460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151724_ok,t151725_ok,t151726_ok]
  decide +kernel
def t113459 : CertTree := (.branch false t151721 [(2,t151722),(7,t151723)])
theorem t113459_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,7,0,4,5] [] [] t113459 = true := by
  dsimp only [t113459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151721_ok,t151722_ok,t151723_ok]
  decide +kernel
def t113458 : CertTree := (.branch false t151718 [(4,t151719),(7,t151720)])
theorem t113458_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,7,0,4,5] [] [] t113458 = true := by
  dsimp only [t113458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151718_ok,t151719_ok,t151720_ok]
  decide +kernel
def t113457 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t113457_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,7,0,4,5] [10] [] t113457 = true := by
  decide +kernel
def t113456 : CertTree := (.conflictDup 3 5 7 9)
theorem t113456_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,7,10,4,5] [] [] t113456 = true := by
  decide +kernel
def t113455 : CertTree := (.branch false t151715 [(2,t151716),(7,t151717)])
theorem t113455_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,7,0,4,5] [] [] t113455 = true := by
  dsimp only [t113455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151715_ok,t151716_ok,t151717_ok]
  decide +kernel
def t113454 : CertTree := (.branch false t151712 [(5,t151713),(7,t151714)])
theorem t113454_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,7,0,4,5] [] [] t113454 = true := by
  dsimp only [t113454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151712_ok,t151713_ok,t151714_ok]
  decide +kernel
def t113453 : CertTree := (.dual 8 [(1,p 0x2a520e44731439882c518820c2),(1,p 0x8420318c)] [])
theorem t113453_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,7,0,4,5] [10] [] t113453 = true := by
  decide +kernel
def t113452 : CertTree := (.conflictDup 5 7 7 10)
theorem t113452_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,10,8,4,5] [] [] t113452 = true := by
  decide +kernel
def t113451 : CertTree := (.conflictDup 4 6 7 10)
theorem t113451_ok : checkTreeNode 11 72 11 [1,2,0,6,10,7,0,8,4,5] [] [] t113451 = true := by
  decide +kernel
def t113450 : CertTree := (.conflictDup 1 3 7 9)
theorem t113450_ok : checkTreeNode 11 72 11 [1,2,10,6,0,7,0,8,4,5] [] [] t113450 = true := by
  decide +kernel
def t113449 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t113449_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,0,8,4,5] [10] [] t113449 = true := by
  decide +kernel
def t113448 : CertTree := (.branch false t151709 [(2,t151710),(4,t151711)])
theorem t113448_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,8,10,4,5] [] [] t113448 = true := by
  dsimp only [t113448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151709_ok,t151710_ok,t151711_ok]
  decide +kernel
def t113447 : CertTree := (.branch false t151706 [(2,t151707),(7,t151708)])
theorem t113447_ok : checkTreeNode 11 72 11 [1,2,0,6,10,7,8,0,4,5] [] [] t113447 = true := by
  dsimp only [t113447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151706_ok,t151707_ok,t151708_ok]
  decide +kernel
def t113446 : CertTree := (.branch false t151703 [(4,t151704),(7,t151705)])
theorem t113446_ok : checkTreeNode 11 72 11 [1,2,10,6,0,7,8,0,4,5] [] [] t113446 = true := by
  dsimp only [t113446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151703_ok,t151704_ok,t151705_ok]
  decide +kernel
def t113445 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t113445_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,8,0,4,5] [10] [] t113445 = true := by
  decide +kernel
def t113444 : CertTree := (.conflictDup 3 5 7 9)
theorem t113444_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,0,10,4,5] [] [] t113444 = true := by
  decide +kernel
def t113443 : CertTree := (.branch false t151700 [(2,t151701),(7,t151702)])
theorem t113443_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,10,0,4,5] [] [] t113443 = true := by
  dsimp only [t113443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151700_ok,t151701_ok,t151702_ok]
  decide +kernel
def t113442 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t113442_ok : checkTreeNode 11 72 11 [1,2,10,6,8,7,0,0,4,5] [] [] t113442 = true := by
  decide +kernel
def t113441 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t113441_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,0,0,4,5] [10] [] t113441 = true := by
  decide +kernel
def t113440 : CertTree := (.branch false t151697 [(2,t151698),(5,t151699)])
theorem t113440_ok : checkTreeNode 11 72 11 [1,2,0,6,7,0,10,8,4,5] [] [] t113440 = true := by
  dsimp only [t113440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151697_ok,t151698_ok,t151699_ok]
  decide +kernel
def t113439 : CertTree := (.conflictDup 4 6 7 10)
theorem t113439_ok : checkTreeNode 11 72 11 [1,2,0,6,7,10,0,8,4,5] [] [] t113439 = true := by
  decide +kernel
def t113438 : CertTree := (.conflictDup 1 3 7 9)
theorem t113438_ok : checkTreeNode 11 72 11 [1,2,10,6,7,0,0,8,4,5] [] [] t113438 = true := by
  decide +kernel
def t113437 : CertTree := (.dual 10 [(1,p 0x1544731431882c418820c2),(1,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113437_ok : checkTreeNode 11 72 11 [1,2,0,6,7,0,0,8,4,5] [10] [] t113437 = true := by
  decide +kernel
def t113436 : CertTree := (.branch false t151694 [(2,t151695),(5,t151696)])
theorem t113436_ok : checkTreeNode 11 72 11 [1,2,0,6,7,0,8,10,4,5] [] [] t113436 = true := by
  dsimp only [t113436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151694_ok,t151695_ok,t151696_ok]
  decide +kernel
def t113435 : CertTree := (.branch false t151691 [(2,t151692),(7,t151693)])
theorem t113435_ok : checkTreeNode 11 72 11 [1,2,0,6,7,10,8,0,4,5] [] [] t113435 = true := by
  dsimp only [t113435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151691_ok,t151692_ok,t151693_ok]
  decide +kernel
def t113434 : CertTree := (.conflictDup 0 3 3 5)
theorem t113434_ok : checkTreeNode 11 72 11 [1,2,10,6,7,0,8,0,4,5] [] [] t113434 = true := by
  decide +kernel
def t113433 : CertTree := (.dual 8 [(1,p 0x2a520e44731439882c518820c2),(1,p 0x8420318c)] [])
theorem t113433_ok : checkTreeNode 11 72 11 [1,2,0,6,7,0,8,0,4,5] [10] [] t113433 = true := by
  decide +kernel
def t113432 : CertTree := (.branch false t151688 [(2,t151689),(6,t151690)])
theorem t113432_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,0,10,4,5] [] [] t113432 = true := by
  dsimp only [t113432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151688_ok,t151689_ok,t151690_ok]
  decide +kernel
def t113431 : CertTree := (.branch false t151685 [(2,t151686),(7,t151687)])
theorem t113431_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,10,0,4,5] [] [] t113431 = true := by
  dsimp only [t113431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151685_ok,t151686_ok,t151687_ok]
  decide +kernel
def t113430 : CertTree := (.conflictDup 0 3 3 5)
theorem t113430_ok : checkTreeNode 11 72 11 [1,2,10,6,7,8,0,0,4,5] [] [] t113430 = true := by
  decide +kernel
def t113429 : CertTree := (.dual 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] [])
theorem t113429_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,0,0,4,5] [10] [] t113429 = true := by
  decide +kernel
def t74573 : CertTree := (.branch false t113521 [(2,t113522),(3,t113523),(5,t113524)])
theorem t74573_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,8,7,4,5] [] [] t74573 = true := by
  dsimp only [t74573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113521_ok,t113522_ok,t113523_ok,t113524_ok]
  decide +kernel
def t74572 : CertTree := (.branch false t113517 [(2,t113518),(3,t113519),(6,t113520)])
theorem t74572_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,0,7,4,5] [] [] t74572 = true := by
  dsimp only [t74572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113517_ok,t113518_ok,t113519_ok,t113520_ok]
  decide +kernel
def t74571 : CertTree := (.branch false t113513 [(2,t113514),(5,t113515),(6,t113516)])
theorem t74571_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,0,7,4,5] [] [] t74571 = true := by
  dsimp only [t74571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113513_ok,t113514_ok,t113515_ok,t113516_ok]
  decide +kernel
def t74570 : CertTree := (.branch false t113509 [(2,t113510),(3,t113511),(5,t113512)])
theorem t74570_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,7,8,4,5] [] [] t74570 = true := by
  dsimp only [t74570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113509_ok,t113510_ok,t113511_ok,t113512_ok]
  decide +kernel
def t74569 : CertTree := (.branch false t113505 [(2,t113506),(3,t113507),(7,t113508)])
theorem t74569_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,7,0,4,5] [] [] t74569 = true := by
  dsimp only [t74569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113505_ok,t113506_ok,t113507_ok,t113508_ok]
  decide +kernel
def t74568 : CertTree := (.branch false t113501 [(2,t113502),(5,t113503),(7,t113504)])
theorem t74568_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,7,0,4,5] [] [] t74568 = true := by
  dsimp only [t74568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113501_ok,t113502_ok,t113503_ok,t113504_ok]
  decide +kernel
def t74567 : CertTree := (.branch false t113497 [(2,t113498),(3,t113499),(6,t113500)])
theorem t74567_ok : checkTreeNode 11 72 10 [1,2,0,0,6,7,0,8,4,5] [] [] t74567 = true := by
  dsimp only [t74567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113497_ok,t113498_ok,t113499_ok,t113500_ok]
  decide +kernel
def t74566 : CertTree := (.branch false t113493 [(2,t113494),(3,t113495),(7,t113496)])
theorem t74566_ok : checkTreeNode 11 72 10 [1,2,0,0,6,7,8,0,4,5] [] [] t74566 = true := by
  dsimp only [t74566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113493_ok,t113494_ok,t113495_ok,t113496_ok]
  decide +kernel
def t74565 : CertTree := (.branch false t113489 [(2,t113490),(6,t113491),(7,t113492)])
theorem t74565_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,0,0,4,5] [] [] t74565 = true := by
  dsimp only [t74565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113489_ok,t113490_ok,t113491_ok,t113492_ok]
  decide +kernel
def t74564 : CertTree := (.branch false t113485 [(2,t113486),(5,t113487),(6,t113488)])
theorem t74564_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,0,8,4,5] [] [] t74564 = true := by
  dsimp only [t74564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113485_ok,t113486_ok,t113487_ok,t113488_ok]
  decide +kernel
def t74563 : CertTree := (.branch false t113481 [(2,t113482),(5,t113483),(7,t113484)])
theorem t74563_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,8,0,4,5] [] [] t74563 = true := by
  dsimp only [t74563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113481_ok,t113482_ok,t113483_ok,t113484_ok]
  decide +kernel
def t74562 : CertTree := (.branch false t113477 [(2,t113478),(6,t113479),(7,t113480)])
theorem t74562_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,0,0,4,5] [] [] t74562 = true := by
  dsimp only [t74562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113477_ok,t113478_ok,t113479_ok,t113480_ok]
  decide +kernel
def t74561 : CertTree := (.branch false t113473 [(2,t113474),(4,t113475),(5,t113476)])
theorem t74561_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,8,7,4,5] [] [] t74561 = true := by
  dsimp only [t74561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113473_ok,t113474_ok,t113475_ok,t113476_ok]
  decide +kernel
def t74560 : CertTree := (.branch false t113469 [(2,t113470),(4,t113471),(6,t113472)])
theorem t74560_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,0,7,4,5] [] [] t74560 = true := by
  dsimp only [t74560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113469_ok,t113470_ok,t113471_ok,t113472_ok]
  decide +kernel
def t74559 : CertTree := (.branch false t113465 [(2,t113466),(5,t113467),(6,t113468)])
theorem t74559_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,0,7,4,5] [] [] t74559 = true := by
  dsimp only [t74559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113465_ok,t113466_ok,t113467_ok,t113468_ok]
  decide +kernel
def t74558 : CertTree := (.branch false t113461 [(2,t113462),(4,t113463),(5,t113464)])
theorem t74558_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,7,8,4,5] [] [] t74558 = true := by
  dsimp only [t74558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113461_ok,t113462_ok,t113463_ok,t113464_ok]
  decide +kernel
def t74557 : CertTree := (.branch false t113457 [(2,t113458),(4,t113459),(7,t113460)])
theorem t74557_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,7,0,4,5] [] [] t74557 = true := by
  dsimp only [t74557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113457_ok,t113458_ok,t113459_ok,t113460_ok]
  decide +kernel
def t74556 : CertTree := (.branch false t113453 [(2,t113454),(5,t113455),(7,t113456)])
theorem t74556_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,7,0,4,5] [] [] t74556 = true := by
  dsimp only [t74556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113453_ok,t113454_ok,t113455_ok,t113456_ok]
  decide +kernel
def t74555 : CertTree := (.branch false t113449 [(2,t113450),(4,t113451),(6,t113452)])
theorem t74555_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,0,8,4,5] [] [] t74555 = true := by
  dsimp only [t74555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113449_ok,t113450_ok,t113451_ok,t113452_ok]
  decide +kernel
def t74554 : CertTree := (.branch false t113445 [(2,t113446),(4,t113447),(7,t113448)])
theorem t74554_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,8,0,4,5] [] [] t74554 = true := by
  dsimp only [t74554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113445_ok,t113446_ok,t113447_ok,t113448_ok]
  decide +kernel
def t74553 : CertTree := (.branch false t113441 [(2,t113442),(6,t113443),(7,t113444)])
theorem t74553_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,0,0,4,5] [] [] t74553 = true := by
  dsimp only [t74553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113441_ok,t113442_ok,t113443_ok,t113444_ok]
  decide +kernel
def t74552 : CertTree := (.branch false t113437 [(2,t113438),(5,t113439),(6,t113440)])
theorem t74552_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,0,8,4,5] [] [] t74552 = true := by
  dsimp only [t74552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113437_ok,t113438_ok,t113439_ok,t113440_ok]
  decide +kernel
def t74551 : CertTree := (.branch false t113433 [(2,t113434),(5,t113435),(7,t113436)])
theorem t74551_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,8,0,4,5] [] [] t74551 = true := by
  dsimp only [t74551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113433_ok,t113434_ok,t113435_ok,t113436_ok]
  decide +kernel
def t74550 : CertTree := (.branch false t113429 [(2,t113430),(6,t113431),(7,t113432)])
theorem t74550_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,0,0,4,5] [] [] t74550 = true := by
  dsimp only [t74550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113429_ok,t113430_ok,t113431_ok,t113432_ok]
  decide +kernel
def t41943 : CertTree := (.advance 8 10 t74573)
theorem t41943_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,8,7,4,5] [] [] t41943 = true := by
  dsimp only [t41943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74573_ok]
  decide +kernel
def t41942 : CertTree := (.advance 8 10 t74572)
theorem t41942_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,0,7,4,5] [] [] t41942 = true := by
  dsimp only [t41942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74572_ok]
  decide +kernel
def t41941 : CertTree := (.advance 8 10 t74571)
theorem t41941_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,0,7,4,5] [] [] t41941 = true := by
  dsimp only [t41941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74571_ok]
  decide +kernel
def t41940 : CertTree := (.conflictDup 0 3 7 9)
theorem t41940_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,0,7,4,5] [] [] t41940 = true := by
  decide +kernel
def t41939 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41939_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,0,7,4,5] [8] [] t41939 = true := by
  decide +kernel
def t41938 : CertTree := (.advance 8 10 t74570)
theorem t41938_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,8,4,5] [] [] t41938 = true := by
  dsimp only [t41938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74570_ok]
  decide +kernel
def t41937 : CertTree := (.advance 8 10 t74569)
theorem t41937_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,7,0,4,5] [] [] t41937 = true := by
  dsimp only [t41937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74569_ok]
  decide +kernel
def t41936 : CertTree := (.advance 8 10 t74568)
theorem t41936_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,7,0,4,5] [] [] t41936 = true := by
  dsimp only [t41936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74568_ok]
  decide +kernel
def t41935 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t41935_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,7,0,4,5] [] [] t41935 = true := by
  decide +kernel
def t41934 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d2c418820c2),(1,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t41934_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,0,4,5] [8] [] t41934 = true := by
  decide +kernel
def t41933 : CertTree := (.advance 8 10 t74567)
theorem t41933_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,8,4,5] [] [] t41933 = true := by
  dsimp only [t41933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74567_ok]
  decide +kernel
def t41932 : CertTree := (.advance 8 10 t74566)
theorem t41932_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,8,0,4,5] [] [] t41932 = true := by
  dsimp only [t41932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74566_ok]
  decide +kernel
def t41931 : CertTree := (.advance 8 10 t74565)
theorem t41931_ok : checkTreeNode 11 72 9 [1,2,0,8,6,7,0,0,4,5] [] [] t41931 = true := by
  dsimp only [t41931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74565_ok]
  decide +kernel
def t41930 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t41930_ok : checkTreeNode 11 72 9 [1,2,8,0,6,7,0,0,4,5] [] [] t41930 = true := by
  decide +kernel
def t41929 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t41929_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,0,4,5] [8] [] t41929 = true := by
  decide +kernel
def t41928 : CertTree := (.advance 8 10 t74564)
theorem t41928_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,8,4,5] [] [] t41928 = true := by
  dsimp only [t41928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74564_ok]
  decide +kernel
def t41927 : CertTree := (.advance 8 10 t74563)
theorem t41927_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,8,0,4,5] [] [] t41927 = true := by
  dsimp only [t41927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74563_ok]
  decide +kernel
def t41926 : CertTree := (.advance 8 10 t74562)
theorem t41926_ok : checkTreeNode 11 72 9 [1,2,0,7,6,8,0,0,4,5] [] [] t41926 = true := by
  dsimp only [t41926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74562_ok]
  decide +kernel
def t41925 : CertTree := (.dual 10 [(1,p 0x5554473143188),(1,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t41925_ok : checkTreeNode 11 72 9 [1,2,8,7,6,0,0,0,4,5] [] [] t41925 = true := by
  decide +kernel
def t41924 : CertTree := (.dual 10 [(1,p 0x55544731431882c418820c2),(1,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t41924_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,0,4,5] [8] [] t41924 = true := by
  decide +kernel
def t41923 : CertTree := (.advance 8 10 t74561)
theorem t41923_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,8,7,4,5] [] [] t41923 = true := by
  dsimp only [t41923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74561_ok]
  decide +kernel
def t41922 : CertTree := (.advance 8 10 t74560)
theorem t41922_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,0,7,4,5] [] [] t41922 = true := by
  dsimp only [t41922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74560_ok]
  decide +kernel
def t41921 : CertTree := (.advance 8 10 t74559)
theorem t41921_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,0,7,4,5] [] [] t41921 = true := by
  dsimp only [t41921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74559_ok]
  decide +kernel
def t41920 : CertTree := (.conflictDup 1 4 7 10)
theorem t41920_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,0,7,4,5] [] [] t41920 = true := by
  decide +kernel
def t41919 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41919_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,0,7,4,5] [8] [] t41919 = true := by
  decide +kernel
def t41918 : CertTree := (.advance 8 10 t74558)
theorem t41918_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,8,4,5] [] [] t41918 = true := by
  dsimp only [t41918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74558_ok]
  decide +kernel
def t41917 : CertTree := (.advance 8 10 t74557)
theorem t41917_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,7,0,4,5] [] [] t41917 = true := by
  dsimp only [t41917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74557_ok]
  decide +kernel
def t41916 : CertTree := (.advance 8 10 t74556)
theorem t41916_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,7,0,4,5] [] [] t41916 = true := by
  dsimp only [t41916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74556_ok]
  decide +kernel
def t41915 : CertTree := (.dual 3 [(1,p 0x4c841c79a2948)] [])
theorem t41915_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,7,0,4,5] [] [] t41915 = true := by
  decide +kernel
def t41914 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t41914_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,0,4,5] [8] [] t41914 = true := by
  decide +kernel
def t41913 : CertTree := (.advance 8 10 t74555)
theorem t41913_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,8,4,5] [] [] t41913 = true := by
  dsimp only [t41913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74555_ok]
  decide +kernel
def t41912 : CertTree := (.advance 8 10 t74554)
theorem t41912_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,8,0,4,5] [] [] t41912 = true := by
  dsimp only [t41912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74554_ok]
  decide +kernel
def t41911 : CertTree := (.advance 8 10 t74553)
theorem t41911_ok : checkTreeNode 11 72 9 [1,2,0,6,8,7,0,0,4,5] [] [] t41911 = true := by
  dsimp only [t41911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74553_ok]
  decide +kernel
def t41910 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t41910_ok : checkTreeNode 11 72 9 [1,2,8,6,0,7,0,0,4,5] [] [] t41910 = true := by
  decide +kernel
def t41909 : CertTree := (.dual 10 [(1,p 0x55520e61e31482c418820c2),(1,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t41909_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,0,4,5] [8] [] t41909 = true := by
  decide +kernel
def t41908 : CertTree := (.advance 8 10 t74552)
theorem t41908_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,8,4,5] [] [] t41908 = true := by
  dsimp only [t41908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74552_ok]
  decide +kernel
def t41907 : CertTree := (.advance 8 10 t74551)
theorem t41907_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,8,0,4,5] [] [] t41907 = true := by
  dsimp only [t41907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74551_ok]
  decide +kernel
def t41906 : CertTree := (.advance 8 10 t74550)
theorem t41906_ok : checkTreeNode 11 72 9 [1,2,0,6,7,8,0,0,4,5] [] [] t41906 = true := by
  dsimp only [t41906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74550_ok]
  decide +kernel
def t41905 : CertTree := (.dual 10 [(1,p 0x5554473143188),(1,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t41905_ok : checkTreeNode 11 72 9 [1,2,8,6,7,0,0,0,4,5] [] [] t41905 = true := by
  decide +kernel
def t41904 : CertTree := (.dual 10 [(1,p 0x55544731431882c418820c2),(1,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t41904_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,0,4,5] [8] [] t41904 = true := by
  decide +kernel
def t20027 : CertTree := (.branch false t41939 [(2,t41940),(3,t41941),(5,t41942),(6,t41943)])
theorem t20027_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,7,4,5] [] [] t20027 = true := by
  dsimp only [t20027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41939_ok,t41940_ok,t41941_ok,t41942_ok,t41943_ok]
  decide +kernel
def t20026 : CertTree := (.branch false t41934 [(2,t41935),(3,t41936),(5,t41937),(7,t41938)])
theorem t20026_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,7,0,4,5] [] [] t20026 = true := by
  dsimp only [t20026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41934_ok,t41935_ok,t41936_ok,t41937_ok,t41938_ok]
  decide +kernel
def t20025 : CertTree := (.branch false t41929 [(2,t41930),(3,t41931),(6,t41932),(7,t41933)])
theorem t20025_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,0,0,4,5] [] [] t20025 = true := by
  dsimp only [t20025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41929_ok,t41930_ok,t41931_ok,t41932_ok,t41933_ok]
  decide +kernel
def t20024 : CertTree := (.branch false t41924 [(2,t41925),(5,t41926),(6,t41927),(7,t41928)])
theorem t20024_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,0,0,4,5] [] [] t20024 = true := by
  dsimp only [t20024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41924_ok,t41925_ok,t41926_ok,t41927_ok,t41928_ok]
  decide +kernel
def t20023 : CertTree := (.conflictDup 1 3 8 10)
theorem t20023_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,0,0,4,5] [] [] t20023 = true := by
  decide +kernel
def t20022 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t20022_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,0,4,5] [7] [] t20022 = true := by
  decide +kernel
def t20021 : CertTree := (.branch false t41919 [(2,t41920),(4,t41921),(5,t41922),(6,t41923)])
theorem t20021_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,7,4,5] [] [] t20021 = true := by
  dsimp only [t20021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41919_ok,t41920_ok,t41921_ok,t41922_ok,t41923_ok]
  decide +kernel
def t20020 : CertTree := (.branch false t41914 [(2,t41915),(4,t41916),(5,t41917),(7,t41918)])
theorem t20020_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,7,0,4,5] [] [] t20020 = true := by
  dsimp only [t20020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41914_ok,t41915_ok,t41916_ok,t41917_ok,t41918_ok]
  decide +kernel
def t20019 : CertTree := (.branch false t41909 [(2,t41910),(4,t41911),(6,t41912),(7,t41913)])
theorem t20019_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,0,0,4,5] [] [] t20019 = true := by
  dsimp only [t20019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41909_ok,t41910_ok,t41911_ok,t41912_ok,t41913_ok]
  decide +kernel
def t20018 : CertTree := (.branch false t41904 [(2,t41905),(5,t41906),(6,t41907),(7,t41908)])
theorem t20018_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,0,0,4,5] [] [] t20018 = true := by
  dsimp only [t20018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41904_ok,t41905_ok,t41906_ok,t41907_ok,t41908_ok]
  decide +kernel
def t20017 : CertTree := (.conflictDup 1 3 8 10)
theorem t20017_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,0,0,4,5] [] [] t20017 = true := by
  decide +kernel
def t20016 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t20016_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,0,4,5] [7] [] t20016 = true := by
  decide +kernel
def t7167 : CertTree := (.branch false t20022 [(2,t20023),(3,t20024),(5,t20025),(6,t20026),(7,t20027)])
theorem t7167_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,0,0,4,5] [] [] t7167 = true := by
  dsimp only [t7167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20022_ok,t20023_ok,t20024_ok,t20025_ok,t20026_ok,t20027_ok]
  decide +kernel
def t7166 : CertTree := (.branch false t20016 [(2,t20017),(4,t20018),(5,t20019),(6,t20020),(7,t20021)])
theorem t7166_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,0,0,4,5] [] [] t7166 = true := by
  dsimp only [t7166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20016_ok,t20017_ok,t20018_ok,t20019_ok,t20020_ok,t20021_ok]
  decide +kernel
end Pure11L72
