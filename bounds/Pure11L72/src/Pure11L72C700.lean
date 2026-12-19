import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226500 : CertTree := (.conflictDup 2 4 6 8)
theorem t226500_ok : checkTreeNode 11 72 16 [1,3,15,6,8,10,12,9,2,5] [13] [] t226500 = true := by
  decide +kernel
def t226499 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226499_ok : checkTreeNode 11 72 16 [1,3,0,6,8,10,12,9,2,5] [15,13] [] t226499 = true := by
  decide +kernel
def t221875 : CertTree := (.branch false t226499 [(2,t226500)])
theorem t221875_ok : checkTreeNode 11 72 15 [1,3,0,6,8,10,12,9,2,5] [13] [] t221875 = true := by
  dsimp only [t221875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226499_ok,t226500_ok]
  decide +kernel
def t211034 : CertTree := (.conflictDup 2 4 6 9)
theorem t211034_ok : checkTreeNode 11 72 14 [1,3,13,6,12,11,9,8,2,5] [] [] t211034 = true := by
  decide +kernel
def t211033 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t211033_ok : checkTreeNode 11 72 14 [1,3,0,6,12,11,9,8,2,5] [13] [] t211033 = true := by
  decide +kernel
def t211032 : CertTree := (.conflictDup 2 4 7 10)
theorem t211032_ok : checkTreeNode 11 72 14 [1,3,13,6,10,8,9,12,2,5] [11] [] t211032 = true := by
  decide +kernel
def t211031 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211031_ok : checkTreeNode 11 72 14 [1,3,0,6,10,8,9,12,2,5] [13,11] [] t211031 = true := by
  decide +kernel
def t211030 : CertTree := (.conflictDup 2 4 7 10)
theorem t211030_ok : checkTreeNode 11 72 14 [1,3,13,6,9,8,10,12,2,5] [11] [] t211030 = true := by
  decide +kernel
def t211029 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211029_ok : checkTreeNode 11 72 14 [1,3,0,6,9,8,10,12,2,5] [13,11] [] t211029 = true := by
  decide +kernel
def t211028 : CertTree := (.conflictDup 1 3 7 10)
theorem t211028_ok : checkTreeNode 11 72 14 [1,3,13,6,8,10,12,9,2,5] [] [] t211028 = true := by
  decide +kernel
def t211027 : CertTree := (.advance 3 5 t221875)
theorem t211027_ok : checkTreeNode 11 72 14 [1,3,0,6,8,10,12,9,2,5] [13] [] t211027 = true := by
  dsimp only [t211027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221875_ok]
  decide +kernel
def t189928 : CertTree := (.branch false t211033 [(2,t211034)])
theorem t189928_ok : checkTreeNode 11 72 13 [1,3,0,6,12,11,9,8,2,5] [] [] t189928 = true := by
  dsimp only [t189928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211033_ok,t211034_ok]
  decide +kernel
def t189927 : CertTree := (.conflictDup 1 3 7 10)
theorem t189927_ok : checkTreeNode 11 72 13 [1,3,12,6,0,11,9,8,2,5] [] [] t189927 = true := by
  decide +kernel
def t189926 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t189926_ok : checkTreeNode 11 72 13 [1,3,0,6,0,11,9,8,2,5] [12] [] t189926 = true := by
  decide +kernel
def t189925 : CertTree := (.conflictDup 4 6 6 9)
theorem t189925_ok : checkTreeNode 11 72 13 [1,3,0,6,12,9,11,8,2,5] [] [] t189925 = true := by
  decide +kernel
def t189924 : CertTree := (.conflictDup 1 3 7 10)
theorem t189924_ok : checkTreeNode 11 72 13 [1,3,12,6,0,9,11,8,2,5] [] [] t189924 = true := by
  decide +kernel
def t189923 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t189923_ok : checkTreeNode 11 72 13 [1,3,0,6,0,9,11,8,2,5] [12] [] t189923 = true := by
  decide +kernel
def t189922 : CertTree := (.conflictDup 4 6 6 8)
theorem t189922_ok : checkTreeNode 11 72 13 [1,3,0,6,11,9,12,8,2,5] [] [] t189922 = true := by
  decide +kernel
def t189921 : CertTree := (.conflictDup 1 3 7 10)
theorem t189921_ok : checkTreeNode 11 72 13 [1,3,12,6,11,9,0,8,2,5] [] [] t189921 = true := by
  decide +kernel
def t189920 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189920_ok : checkTreeNode 11 72 13 [1,3,0,6,11,9,0,8,2,5] [12] [] t189920 = true := by
  decide +kernel
def t189919 : CertTree := (.conflictDup 3 5 5 7)
theorem t189919_ok : checkTreeNode 11 72 13 [1,3,0,6,12,10,8,9,2,5] [] [] t189919 = true := by
  decide +kernel
def t189918 : CertTree := (.conflictDup 0 3 7 10)
theorem t189918_ok : checkTreeNode 11 72 13 [1,3,12,6,0,10,8,9,2,5] [] [] t189918 = true := by
  decide +kernel
def t189917 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t189917_ok : checkTreeNode 11 72 13 [1,3,0,6,0,10,8,9,2,5] [12] [] t189917 = true := by
  decide +kernel
def t189916 : CertTree := (.conflictDup 4 6 7 10)
theorem t189916_ok : checkTreeNode 11 72 13 [1,3,0,6,10,9,8,12,2,5] [11] [] t189916 = true := by
  decide +kernel
def t189915 : CertTree := (.conflictDup 0 3 3 5)
theorem t189915_ok : checkTreeNode 11 72 13 [1,3,12,6,10,9,8,0,2,5] [11] [] t189915 = true := by
  decide +kernel
def t189914 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189914_ok : checkTreeNode 11 72 13 [1,3,0,6,10,9,8,0,2,5] [12,11] [] t189914 = true := by
  decide +kernel
def t189913 : CertTree := (.conflictDup 4 6 7 10)
theorem t189913_ok : checkTreeNode 11 72 13 [1,3,0,6,9,10,8,12,2,5] [11] [] t189913 = true := by
  decide +kernel
def t189912 : CertTree := (.conflictDup 2 4 5 7)
theorem t189912_ok : checkTreeNode 11 72 13 [1,3,12,6,9,10,8,0,2,5] [11] [] t189912 = true := by
  decide +kernel
def t189911 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189911_ok : checkTreeNode 11 72 13 [1,3,0,6,9,10,8,0,2,5] [12,11] [] t189911 = true := by
  decide +kernel
def t189910 : CertTree := (.conflictDup 3 6 6 10)
theorem t189910_ok : checkTreeNode 11 72 13 [1,3,0,6,12,8,10,9,2,5] [] [] t189910 = true := by
  decide +kernel
def t189909 : CertTree := (.conflictDup 0 3 7 10)
theorem t189909_ok : checkTreeNode 11 72 13 [1,3,12,6,0,8,10,9,2,5] [] [] t189909 = true := by
  decide +kernel
def t189908 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t189908_ok : checkTreeNode 11 72 13 [1,3,0,6,0,8,10,9,2,5] [12] [] t189908 = true := by
  decide +kernel
def t189907 : CertTree := (.branch false t211031 [(2,t211032)])
theorem t189907_ok : checkTreeNode 11 72 13 [1,3,0,6,10,8,9,12,2,5] [11] [] t189907 = true := by
  dsimp only [t189907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211031_ok,t211032_ok]
  decide +kernel
def t189906 : CertTree := (.conflictDup 2 4 4 6)
theorem t189906_ok : checkTreeNode 11 72 13 [1,3,12,6,10,8,9,0,2,5] [11] [] t189906 = true := by
  decide +kernel
def t189905 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189905_ok : checkTreeNode 11 72 13 [1,3,0,6,10,8,9,0,2,5] [12,11] [] t189905 = true := by
  decide +kernel
def t189904 : CertTree := (.branch false t211029 [(2,t211030)])
theorem t189904_ok : checkTreeNode 11 72 13 [1,3,0,6,9,8,10,12,2,5] [11] [] t189904 = true := by
  dsimp only [t189904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211029_ok,t211030_ok]
  decide +kernel
def t189903 : CertTree := (.conflictDup 2 4 5 7)
theorem t189903_ok : checkTreeNode 11 72 13 [1,3,12,6,9,8,10,0,2,5] [11] [] t189903 = true := by
  decide +kernel
def t189902 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189902_ok : checkTreeNode 11 72 13 [1,3,0,6,9,8,10,0,2,5] [12,11] [] t189902 = true := by
  decide +kernel
def t189901 : CertTree := (.conflictDup 3 6 6 10)
theorem t189901_ok : checkTreeNode 11 72 13 [1,3,0,6,8,12,10,9,2,5] [] [] t189901 = true := by
  decide +kernel
def t189900 : CertTree := (.conflictDup 0 3 7 10)
theorem t189900_ok : checkTreeNode 11 72 13 [1,3,12,6,8,0,10,9,2,5] [] [] t189900 = true := by
  decide +kernel
def t189899 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t189899_ok : checkTreeNode 11 72 13 [1,3,0,6,8,0,10,9,2,5] [12] [] t189899 = true := by
  decide +kernel
def t189898 : CertTree := (.branch false t211027 [(2,t211028)])
theorem t189898_ok : checkTreeNode 11 72 13 [1,3,0,6,8,10,12,9,2,5] [] [] t189898 = true := by
  dsimp only [t189898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211027_ok,t211028_ok]
  decide +kernel
def t189897 : CertTree := (.conflictDup 0 3 7 10)
theorem t189897_ok : checkTreeNode 11 72 13 [1,3,12,6,8,10,0,9,2,5] [] [] t189897 = true := by
  decide +kernel
def t189896 : CertTree := (.dual 6 [(1,p 0x2639cc24418820c2)] [])
theorem t189896_ok : checkTreeNode 11 72 13 [1,3,0,6,8,10,0,9,2,5] [12] [] t189896 = true := by
  decide +kernel
def t189895 : CertTree := (.conflictDup 5 7 7 10)
theorem t189895_ok : checkTreeNode 11 72 13 [1,3,0,6,8,10,9,12,2,5] [11] [] t189895 = true := by
  decide +kernel
def t189894 : CertTree := (.conflictDup 2 4 4 6)
theorem t189894_ok : checkTreeNode 11 72 13 [1,3,12,6,8,10,9,0,2,5] [11] [] t189894 = true := by
  decide +kernel
def t189893 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189893_ok : checkTreeNode 11 72 13 [1,3,0,6,8,10,9,0,2,5] [12,11] [] t189893 = true := by
  decide +kernel
def t189892 : CertTree := (.conflictDup 5 7 7 10)
theorem t189892_ok : checkTreeNode 11 72 13 [1,3,0,6,8,9,10,12,2,5] [11] [] t189892 = true := by
  decide +kernel
def t189891 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t189891_ok : checkTreeNode 11 72 13 [1,3,12,6,8,9,10,0,2,5] [11] [] t189891 = true := by
  decide +kernel
def t189890 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189890_ok : checkTreeNode 11 72 13 [1,3,0,6,8,9,10,0,2,5] [12,11] [] t189890 = true := by
  decide +kernel
def t160030 : CertTree := (.branch false t189926 [(2,t189927),(4,t189928)])
theorem t160030_ok : checkTreeNode 11 72 12 [1,3,0,6,0,11,9,8,2,5] [] [] t160030 = true := by
  dsimp only [t160030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189926_ok,t189927_ok,t189928_ok]
  decide +kernel
def t160029 : CertTree := (.conflictDup 3 5 6 8)
theorem t160029_ok : checkTreeNode 11 72 12 [1,3,0,6,11,0,9,8,2,5] [] [] t160029 = true := by
  decide +kernel
def t160028 : CertTree := (.conflictDup 0 3 7 10)
theorem t160028_ok : checkTreeNode 11 72 12 [1,3,11,6,0,0,9,8,2,5] [] [] t160028 = true := by
  decide +kernel
def t160027 : CertTree := (.dual 10001 [(263,p 0xaa2394834518828c2),(1053,p 0x89e31482c418820c2),(789,p 0x1a294a)] [])
theorem t160027_ok : checkTreeNode 11 72 12 [1,3,0,6,0,0,9,8,2,5] [11] [] t160027 = true := by
  decide +kernel
def t160026 : CertTree := (.branch false t189923 [(2,t189924),(4,t189925)])
theorem t160026_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,11,8,2,5] [] [] t160026 = true := by
  dsimp only [t160026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189923_ok,t189924_ok,t189925_ok]
  decide +kernel
def t160025 : CertTree := (.branch false t189920 [(2,t189921),(6,t189922)])
theorem t160025_ok : checkTreeNode 11 72 12 [1,3,0,6,11,9,0,8,2,5] [] [] t160025 = true := by
  dsimp only [t160025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189920_ok,t189921_ok,t189922_ok]
  decide +kernel
def t160024 : CertTree := (.conflictDup 0 3 7 10)
theorem t160024_ok : checkTreeNode 11 72 12 [1,3,11,6,0,9,0,8,2,5] [] [] t160024 = true := by
  decide +kernel
def t160023 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t160023_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,0,8,2,5] [11] [] t160023 = true := by
  decide +kernel
def t160022 : CertTree := (.branch false t189917 [(2,t189918),(4,t189919)])
theorem t160022_ok : checkTreeNode 11 72 12 [1,3,0,6,0,10,8,9,2,5] [] [] t160022 = true := by
  dsimp only [t160022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189917_ok,t189918_ok,t189919_ok]
  decide +kernel
def t160021 : CertTree := (.conflictDup 4 6 6 8)
theorem t160021_ok : checkTreeNode 11 72 12 [1,3,0,6,10,9,8,11,2,5] [] [] t160021 = true := by
  decide +kernel
def t160020 : CertTree := (.conflictDup 2 4 5 7)
theorem t160020_ok : checkTreeNode 11 72 12 [1,3,11,6,10,9,8,0,2,5] [] [] t160020 = true := by
  decide +kernel
def t160019 : CertTree := (.branch false t189914 [(2,t189915),(7,t189916)])
theorem t160019_ok : checkTreeNode 11 72 12 [1,3,0,6,10,9,8,0,2,5] [11] [] t160019 = true := by
  dsimp only [t160019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189914_ok,t189915_ok,t189916_ok]
  decide +kernel
def t160018 : CertTree := (.conflictDup 1 3 7 9)
theorem t160018_ok : checkTreeNode 11 72 12 [1,3,10,6,0,9,8,11,2,5] [] [] t160018 = true := by
  decide +kernel
def t160017 : CertTree := (.conflictDup 3 5 5 7)
theorem t160017_ok : checkTreeNode 11 72 12 [1,3,10,6,11,9,8,0,2,5] [] [] t160017 = true := by
  decide +kernel
def t160016 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t160016_ok : checkTreeNode 11 72 12 [1,3,10,6,0,9,8,0,2,5] [11] [] t160016 = true := by
  decide +kernel
def t160015 : CertTree := (.conflictDup 4 6 6 9)
theorem t160015_ok : checkTreeNode 11 72 12 [1,3,0,6,9,11,8,10,2,5] [] [] t160015 = true := by
  decide +kernel
def t160014 : CertTree := (.conflictDup 2 4 7 10)
theorem t160014_ok : checkTreeNode 11 72 12 [1,3,11,6,9,0,8,10,2,5] [] [] t160014 = true := by
  decide +kernel
def t160013 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t160013_ok : checkTreeNode 11 72 12 [1,3,0,6,9,0,8,10,2,5] [11] [] t160013 = true := by
  decide +kernel
def t160012 : CertTree := (.conflictDup 5 7 7 10)
theorem t160012_ok : checkTreeNode 11 72 12 [1,3,0,6,9,10,8,11,2,5] [] [] t160012 = true := by
  decide +kernel
def t160011 : CertTree := (.conflictDup 0 3 3 5)
theorem t160011_ok : checkTreeNode 11 72 12 [1,3,11,6,9,10,8,0,2,5] [] [] t160011 = true := by
  decide +kernel
def t160010 : CertTree := (.branch false t189911 [(2,t189912),(7,t189913)])
theorem t160010_ok : checkTreeNode 11 72 12 [1,3,0,6,9,10,8,0,2,5] [11] [] t160010 = true := by
  dsimp only [t160010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189911_ok,t189912_ok,t189913_ok]
  decide +kernel
def t160009 : CertTree := (.conflictDup 1 3 7 9)
theorem t160009_ok : checkTreeNode 11 72 12 [1,3,10,6,9,0,8,11,2,5] [] [] t160009 = true := by
  decide +kernel
def t160008 : CertTree := (.conflictDup 1 4 5 7)
theorem t160008_ok : checkTreeNode 11 72 12 [1,3,10,6,9,11,8,0,2,5] [] [] t160008 = true := by
  decide +kernel
def t160007 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t160007_ok : checkTreeNode 11 72 12 [1,3,10,6,9,0,8,0,2,5] [11] [] t160007 = true := by
  decide +kernel
def t160006 : CertTree := (.conflictDup 1 4 7 10)
theorem t160006_ok : checkTreeNode 11 72 12 [1,3,9,6,10,0,8,11,2,5] [] [] t160006 = true := by
  decide +kernel
def t160005 : CertTree := (.conflictDup 0 4 5 7)
theorem t160005_ok : checkTreeNode 11 72 12 [1,3,9,6,10,11,8,0,2,5] [] [] t160005 = true := by
  decide +kernel
def t160004 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t160004_ok : checkTreeNode 11 72 12 [1,3,9,6,10,0,8,0,2,5] [11] [] t160004 = true := by
  decide +kernel
def t160003 : CertTree := (.branch false t189908 [(2,t189909),(4,t189910)])
theorem t160003_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,10,9,2,5] [] [] t160003 = true := by
  dsimp only [t160003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189908_ok,t189909_ok,t189910_ok]
  decide +kernel
def t160002 : CertTree := (.conflictDup 4 6 7 10)
theorem t160002_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,9,11,2,5] [] [] t160002 = true := by
  decide +kernel
def t160001 : CertTree := (.conflictDup 2 4 5 7)
theorem t160001_ok : checkTreeNode 11 72 12 [1,3,11,6,10,8,9,0,2,5] [] [] t160001 = true := by
  decide +kernel
def t160000 : CertTree := (.branch false t189905 [(2,t189906),(7,t189907)])
theorem t160000_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,9,0,2,5] [11] [] t160000 = true := by
  dsimp only [t160000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189905_ok,t189906_ok,t189907_ok]
  decide +kernel
def t159999 : CertTree := (.conflictDup 1 3 7 9)
theorem t159999_ok : checkTreeNode 11 72 12 [1,3,10,6,0,8,9,11,2,5] [] [] t159999 = true := by
  decide +kernel
def t159998 : CertTree := (.conflictDup 3 5 5 7)
theorem t159998_ok : checkTreeNode 11 72 12 [1,3,10,6,11,8,9,0,2,5] [] [] t159998 = true := by
  decide +kernel
def t159997 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t159997_ok : checkTreeNode 11 72 12 [1,3,10,6,0,8,9,0,2,5] [11] [] t159997 = true := by
  decide +kernel
def t159996 : CertTree := (.conflictDup 5 7 7 10)
theorem t159996_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,10,11,2,5] [] [] t159996 = true := by
  decide +kernel
def t159995 : CertTree := (.conflictDup 2 4 4 6)
theorem t159995_ok : checkTreeNode 11 72 12 [1,3,11,6,9,8,10,0,2,5] [] [] t159995 = true := by
  decide +kernel
def t159994 : CertTree := (.branch false t189902 [(2,t189903),(7,t189904)])
theorem t159994_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,10,0,2,5] [11] [] t159994 = true := by
  dsimp only [t159994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189902_ok,t189903_ok,t189904_ok]
  decide +kernel
def t159993 : CertTree := (.conflictDup 1 3 7 9)
theorem t159993_ok : checkTreeNode 11 72 12 [1,3,10,6,9,8,0,11,2,5] [] [] t159993 = true := by
  decide +kernel
def t159992 : CertTree := (.conflictDup 1 4 5 7)
theorem t159992_ok : checkTreeNode 11 72 12 [1,3,10,6,9,8,11,0,2,5] [] [] t159992 = true := by
  decide +kernel
def t159991 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t159991_ok : checkTreeNode 11 72 12 [1,3,10,6,9,8,0,0,2,5] [11] [] t159991 = true := by
  decide +kernel
def t159990 : CertTree := (.branch false t189899 [(2,t189900),(5,t189901)])
theorem t159990_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,10,9,2,5] [] [] t159990 = true := by
  dsimp only [t159990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189899_ok,t189900_ok,t189901_ok]
  decide +kernel
def t159989 : CertTree := (.branch false t189896 [(2,t189897),(6,t189898)])
theorem t159989_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,0,9,2,5] [] [] t159989 = true := by
  dsimp only [t159989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189896_ok,t189897_ok,t189898_ok]
  decide +kernel
def t159988 : CertTree := (.conflictDup 4 6 6 8)
theorem t159988_ok : checkTreeNode 11 72 12 [1,3,0,6,8,11,9,10,2,5] [] [] t159988 = true := by
  decide +kernel
def t159987 : CertTree := (.conflictDup 2 4 7 10)
theorem t159987_ok : checkTreeNode 11 72 12 [1,3,11,6,8,0,9,10,2,5] [] [] t159987 = true := by
  decide +kernel
def t159986 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t159986_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,9,10,2,5] [11] [] t159986 = true := by
  decide +kernel
def t159985 : CertTree := (.conflictDup 4 6 7 10)
theorem t159985_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,9,11,2,5] [] [] t159985 = true := by
  decide +kernel
def t159984 : CertTree := (.conflictDup 1 3 3 5)
theorem t159984_ok : checkTreeNode 11 72 12 [1,3,11,6,8,10,9,0,2,5] [] [] t159984 = true := by
  decide +kernel
def t159983 : CertTree := (.branch false t189893 [(2,t189894),(7,t189895)])
theorem t159983_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,9,0,2,5] [11] [] t159983 = true := by
  dsimp only [t159983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189893_ok,t189894_ok,t189895_ok]
  decide +kernel
def t159982 : CertTree := (.conflictDup 3 6 6 9)
theorem t159982_ok : checkTreeNode 11 72 12 [1,3,0,6,8,9,10,11,2,5] [] [] t159982 = true := by
  decide +kernel
def t159981 : CertTree := (.conflictDup 2 4 4 6)
theorem t159981_ok : checkTreeNode 11 72 12 [1,3,11,6,8,9,10,0,2,5] [] [] t159981 = true := by
  decide +kernel
def t159980 : CertTree := (.branch false t189890 [(2,t189891),(7,t189892)])
theorem t159980_ok : checkTreeNode 11 72 12 [1,3,0,6,8,9,10,0,2,5] [11] [] t159980 = true := by
  dsimp only [t159980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189890_ok,t189891_ok,t189892_ok]
  decide +kernel
def t159979 : CertTree := (.conflictDup 1 4 7 10)
theorem t159979_ok : checkTreeNode 11 72 12 [1,3,9,6,8,0,10,11,2,5] [] [] t159979 = true := by
  decide +kernel
def t159978 : CertTree := (.conflictDup 0 4 4 6)
theorem t159978_ok : checkTreeNode 11 72 12 [1,3,9,6,8,11,10,0,2,5] [] [] t159978 = true := by
  decide +kernel
def t159977 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t159977_ok : checkTreeNode 11 72 12 [1,3,9,6,8,0,10,0,2,5] [11] [] t159977 = true := by
  decide +kernel
def t123701 : CertTree := (.branch false t160027 [(2,t160028),(4,t160029),(5,t160030)])
theorem t123701_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,9,8,2,5] [] [] t123701 = true := by
  dsimp only [t123701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160027_ok,t160028_ok,t160029_ok,t160030_ok]
  decide +kernel
def t123700 : CertTree := (.branch false t160023 [(2,t160024),(4,t160025),(6,t160026)])
theorem t123700_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,0,8,2,5] [] [] t123700 = true := by
  dsimp only [t123700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160023_ok,t160024_ok,t160025_ok,t160026_ok]
  decide +kernel
def t123699 : CertTree := (.advance 7 9 t160022)
theorem t123699_ok : checkTreeNode 11 72 11 [1,3,0,6,0,10,8,9,2,5] [] [] t123699 = true := by
  dsimp only [t123699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160022_ok]
  decide +kernel
def t123698 : CertTree := (.conflictDup 3 5 7 10)
theorem t123698_ok : checkTreeNode 11 72 11 [1,3,0,6,10,0,8,9,2,5] [] [] t123698 = true := by
  decide +kernel
def t123697 : CertTree := (.conflictDup 2 4 7 10)
theorem t123697_ok : checkTreeNode 11 72 11 [1,3,10,6,0,0,8,9,2,5] [] [] t123697 = true := by
  decide +kernel
def t123696 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t123696_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,8,9,2,5] [10] [] t123696 = true := by
  decide +kernel
def t123695 : CertTree := (.conflictDup 5 7 7 10)
theorem t123695_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,8,10,2,5] [] [] t123695 = true := by
  decide +kernel
def t123694 : CertTree := (.branch false t160019 [(2,t160020),(7,t160021)])
theorem t123694_ok : checkTreeNode 11 72 11 [1,3,0,6,10,9,8,0,2,5] [] [] t123694 = true := by
  dsimp only [t123694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160019_ok,t160020_ok,t160021_ok]
  decide +kernel
def t123693 : CertTree := (.branch false t160016 [(4,t160017),(7,t160018)])
theorem t123693_ok : checkTreeNode 11 72 11 [1,3,10,6,0,9,8,0,2,5] [] [] t123693 = true := by
  dsimp only [t123693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160016_ok,t160017_ok,t160018_ok]
  decide +kernel
def t123692 : CertTree := (.dual 6 [(1,p 0x1525071a314824418820c2)] [])
theorem t123692_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,8,0,2,5] [10] [] t123692 = true := by
  decide +kernel
def t123691 : CertTree := (.branch false t160013 [(2,t160014),(5,t160015)])
theorem t123691_ok : checkTreeNode 11 72 11 [1,3,0,6,9,0,8,10,2,5] [] [] t123691 = true := by
  dsimp only [t123691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160013_ok,t160014_ok,t160015_ok]
  decide +kernel
def t123690 : CertTree := (.branch false t160010 [(2,t160011),(7,t160012)])
theorem t123690_ok : checkTreeNode 11 72 11 [1,3,0,6,9,10,8,0,2,5] [] [] t123690 = true := by
  dsimp only [t123690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160010_ok,t160011_ok,t160012_ok]
  decide +kernel
def t123689 : CertTree := (.branch false t160007 [(5,t160008),(7,t160009)])
theorem t123689_ok : checkTreeNode 11 72 11 [1,3,10,6,9,0,8,0,2,5] [] [] t123689 = true := by
  dsimp only [t123689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160007_ok,t160008_ok,t160009_ok]
  decide +kernel
def t123688 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e3c6314318824418820c2),(1666,p 0x8420318c)] [])
theorem t123688_ok : checkTreeNode 11 72 11 [1,3,0,6,9,0,8,0,2,5] [10] [] t123688 = true := by
  decide +kernel
def t123687 : CertTree := (.conflictDup 1 3 7 9)
theorem t123687_ok : checkTreeNode 11 72 11 [1,3,9,6,0,0,8,10,2,5] [] [] t123687 = true := by
  decide +kernel
def t123686 : CertTree := (.conflictDup 1 4 5 7)
theorem t123686_ok : checkTreeNode 11 72 11 [1,3,9,6,0,10,8,0,2,5] [] [] t123686 = true := by
  decide +kernel
def t123685 : CertTree := (.branch false t160004 [(5,t160005),(7,t160006)])
theorem t123685_ok : checkTreeNode 11 72 11 [1,3,9,6,10,0,8,0,2,5] [] [] t123685 = true := by
  dsimp only [t123685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160004_ok,t160005_ok,t160006_ok]
  decide +kernel
def t123684 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t123684_ok : checkTreeNode 11 72 11 [1,3,9,6,0,0,8,0,2,5] [10] [] t123684 = true := by
  decide +kernel
def t123683 : CertTree := (.advance 7 9 t160003)
theorem t123683_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,10,9,2,5] [] [] t123683 = true := by
  dsimp only [t123683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160003_ok]
  decide +kernel
def t123682 : CertTree := (.conflictDup 3 5 7 10)
theorem t123682_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,0,9,2,5] [] [] t123682 = true := by
  decide +kernel
def t123681 : CertTree := (.conflictDup 2 4 7 10)
theorem t123681_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,0,9,2,5] [] [] t123681 = true := by
  decide +kernel
def t123680 : CertTree := (.dual 10 [(1,p 0x1520e61e31482c418820c2),(1,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123680_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,0,9,2,5] [10] [] t123680 = true := by
  decide +kernel
def t123679 : CertTree := (.conflictDup 5 7 7 10)
theorem t123679_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,9,10,2,5] [] [] t123679 = true := by
  decide +kernel
def t123678 : CertTree := (.branch false t160000 [(2,t160001),(7,t160002)])
theorem t123678_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,9,0,2,5] [] [] t123678 = true := by
  dsimp only [t123678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160000_ok,t160001_ok,t160002_ok]
  decide +kernel
def t123677 : CertTree := (.branch false t159997 [(4,t159998),(7,t159999)])
theorem t123677_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,9,0,2,5] [] [] t123677 = true := by
  dsimp only [t123677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159997_ok,t159998_ok,t159999_ok]
  decide +kernel
def t123676 : CertTree := (.dual 6 [(1,p 0x1525071a314824418820c2)] [])
theorem t123676_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,9,0,2,5] [10] [] t123676 = true := by
  decide +kernel
def t123675 : CertTree := (.conflictDup 4 6 7 10)
theorem t123675_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,0,10,2,5] [] [] t123675 = true := by
  decide +kernel
def t123674 : CertTree := (.branch false t159994 [(2,t159995),(7,t159996)])
theorem t123674_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,10,0,2,5] [] [] t123674 = true := by
  dsimp only [t123674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159994_ok,t159995_ok,t159996_ok]
  decide +kernel
def t123673 : CertTree := (.branch false t159991 [(6,t159992),(7,t159993)])
theorem t123673_ok : checkTreeNode 11 72 11 [1,3,10,6,9,8,0,0,2,5] [] [] t123673 = true := by
  dsimp only [t123673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159991_ok,t159992_ok,t159993_ok]
  decide +kernel
def t123672 : CertTree := (.dual 10002 [(1667,p 0xaa639cc24418820c2),(1666,p 0x2239ce)] [])
theorem t123672_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,0,0,2,5] [10] [] t123672 = true := by
  decide +kernel
def t123671 : CertTree := (.conflictDup 1 3 7 9)
theorem t123671_ok : checkTreeNode 11 72 11 [1,3,9,6,0,8,0,10,2,5] [] [] t123671 = true := by
  decide +kernel
def t123670 : CertTree := (.conflictDup 1 4 5 7)
theorem t123670_ok : checkTreeNode 11 72 11 [1,3,9,6,0,8,10,0,2,5] [] [] t123670 = true := by
  decide +kernel
def t123669 : CertTree := (.conflictDup 1 4 4 6)
theorem t123669_ok : checkTreeNode 11 72 11 [1,3,9,6,10,8,0,0,2,5] [] [] t123669 = true := by
  decide +kernel
def t123668 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t123668_ok : checkTreeNode 11 72 11 [1,3,9,6,0,8,0,0,2,5] [10] [] t123668 = true := by
  decide +kernel
def t123667 : CertTree := (.advance 7 9 t159990)
theorem t123667_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,10,9,2,5] [] [] t123667 = true := by
  dsimp only [t123667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159990_ok]
  decide +kernel
def t123666 : CertTree := (.advance 7 9 t159989)
theorem t123666_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,0,9,2,5] [] [] t123666 = true := by
  dsimp only [t123666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159989_ok]
  decide +kernel
def t123665 : CertTree := (.conflictDup 2 4 7 10)
theorem t123665_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,0,9,2,5] [] [] t123665 = true := by
  decide +kernel
def t123664 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t123664_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,0,9,2,5] [10] [] t123664 = true := by
  decide +kernel
def t123663 : CertTree := (.branch false t159986 [(2,t159987),(5,t159988)])
theorem t123663_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,9,10,2,5] [] [] t123663 = true := by
  dsimp only [t123663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159986_ok,t159987_ok,t159988_ok]
  decide +kernel
def t123662 : CertTree := (.branch false t159983 [(2,t159984),(7,t159985)])
theorem t123662_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,9,0,2,5] [] [] t123662 = true := by
  dsimp only [t123662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159983_ok,t159984_ok,t159985_ok]
  decide +kernel
def t123661 : CertTree := (.conflictDup 0 3 3 5)
theorem t123661_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,9,0,2,5] [] [] t123661 = true := by
  decide +kernel
def t123660 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e3c6314318824418820c2),(1666,p 0x8420318c)] [])
theorem t123660_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,9,0,2,5] [10] [] t123660 = true := by
  decide +kernel
def t123659 : CertTree := (.conflictDup 4 6 7 10)
theorem t123659_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,0,10,2,5] [] [] t123659 = true := by
  decide +kernel
def t123658 : CertTree := (.branch false t159980 [(2,t159981),(7,t159982)])
theorem t123658_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,10,0,2,5] [] [] t123658 = true := by
  dsimp only [t123658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159980_ok,t159981_ok,t159982_ok]
  decide +kernel
def t123657 : CertTree := (.conflictDup 0 3 3 5)
theorem t123657_ok : checkTreeNode 11 72 11 [1,3,10,6,8,9,0,0,2,5] [] [] t123657 = true := by
  decide +kernel
def t123656 : CertTree := (.dual 10002 [(1667,p 0xaa639cc24418820c2),(1666,p 0x2239ce)] [])
theorem t123656_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,0,0,2,5] [10] [] t123656 = true := by
  decide +kernel
def t123655 : CertTree := (.conflictDup 1 3 7 9)
theorem t123655_ok : checkTreeNode 11 72 11 [1,3,9,6,8,0,0,10,2,5] [] [] t123655 = true := by
  decide +kernel
def t123654 : CertTree := (.branch false t159977 [(5,t159978),(7,t159979)])
theorem t123654_ok : checkTreeNode 11 72 11 [1,3,9,6,8,0,10,0,2,5] [] [] t123654 = true := by
  dsimp only [t123654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159977_ok,t159978_ok,t159979_ok]
  decide +kernel
def t123653 : CertTree := (.conflictDup 1 4 4 6)
theorem t123653_ok : checkTreeNode 11 72 11 [1,3,9,6,8,10,0,0,2,5] [] [] t123653 = true := by
  decide +kernel
def t123652 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t123652_ok : checkTreeNode 11 72 11 [1,3,9,6,8,0,0,0,2,5] [10] [] t123652 = true := by
  decide +kernel
def t84915 : CertTree := (.advance 7 9 t123701)
theorem t84915_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,9,8,2,5] [] [] t84915 = true := by
  dsimp only [t84915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123701_ok]
  decide +kernel
def t84914 : CertTree := (.advance 7 9 t123700)
theorem t84914_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,0,8,2,5] [] [] t84914 = true := by
  dsimp only [t84914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123700_ok]
  decide +kernel
def t84913 : CertTree := (.conflictDup 3 5 7 10)
theorem t84913_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,0,8,2,5] [] [] t84913 = true := by
  decide +kernel
def t84912 : CertTree := (.conflictDup 2 4 7 10)
theorem t84912_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,0,8,2,5] [] [] t84912 = true := by
  decide +kernel
def t84911 : CertTree := (.dual 10003 [(714,p 0x2a89e31482c418820c2),(715,p 0x2679a31482c418820c2),(2142,p 0x79a294a)] [])
theorem t84911_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,0,8,2,5] [9] [] t84911 = true := by
  decide +kernel
def t84910 : CertTree := (.branch false t123696 [(2,t123697),(4,t123698),(5,t123699)])
theorem t84910_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,8,9,2,5] [] [] t84910 = true := by
  dsimp only [t84910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123696_ok,t123697_ok,t123698_ok,t123699_ok]
  decide +kernel
def t84909 : CertTree := (.branch false t123692 [(2,t123693),(4,t123694),(7,t123695)])
theorem t84909_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,8,0,2,5] [] [] t84909 = true := by
  dsimp only [t84909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123692_ok,t123693_ok,t123694_ok,t123695_ok]
  decide +kernel
def t84908 : CertTree := (.branch false t123688 [(2,t123689),(5,t123690),(7,t123691)])
theorem t84908_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,8,0,2,5] [] [] t84908 = true := by
  dsimp only [t84908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123688_ok,t123689_ok,t123690_ok,t123691_ok]
  decide +kernel
def t84907 : CertTree := (.branch false t123684 [(4,t123685),(5,t123686),(7,t123687)])
theorem t84907_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,8,0,2,5] [] [] t84907 = true := by
  dsimp only [t84907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123684_ok,t123685_ok,t123686_ok,t123687_ok]
  decide +kernel
def t84906 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t84906_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,8,0,2,5] [9] [] t84906 = true := by
  decide +kernel
def t84905 : CertTree := (.branch false t123680 [(2,t123681),(4,t123682),(6,t123683)])
theorem t84905_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,0,9,2,5] [] [] t84905 = true := by
  dsimp only [t84905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123680_ok,t123681_ok,t123682_ok,t123683_ok]
  decide +kernel
def t84904 : CertTree := (.branch false t123676 [(2,t123677),(4,t123678),(7,t123679)])
theorem t84904_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,9,0,2,5] [] [] t84904 = true := by
  dsimp only [t84904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123676_ok,t123677_ok,t123678_ok,t123679_ok]
  decide +kernel
def t84903 : CertTree := (.branch false t123672 [(2,t123673),(6,t123674),(7,t123675)])
theorem t84903_ok : checkTreeNode 11 72 10 [1,3,0,6,9,8,0,0,2,5] [] [] t84903 = true := by
  dsimp only [t84903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123672_ok,t123673_ok,t123674_ok,t123675_ok]
  decide +kernel
def t84902 : CertTree := (.branch false t123668 [(4,t123669),(6,t123670),(7,t123671)])
theorem t84902_ok : checkTreeNode 11 72 10 [1,3,9,6,0,8,0,0,2,5] [] [] t84902 = true := by
  dsimp only [t84902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123668_ok,t123669_ok,t123670_ok,t123671_ok]
  decide +kernel
def t84901 : CertTree := (.dual 10002 [(1667,p 0x5531ce61a314824418820c2),(1666,p 0x44739c294a),(1667,p 0x739c294a)] [])
theorem t84901_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,0,0,2,5] [9] [] t84901 = true := by
  decide +kernel
def t84900 : CertTree := (.branch false t123664 [(2,t123665),(5,t123666),(6,t123667)])
theorem t84900_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,0,9,2,5] [] [] t84900 = true := by
  dsimp only [t84900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123664_ok,t123665_ok,t123666_ok,t123667_ok]
  decide +kernel
def t84899 : CertTree := (.branch false t123660 [(2,t123661),(5,t123662),(7,t123663)])
theorem t84899_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,9,0,2,5] [] [] t84899 = true := by
  dsimp only [t84899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123660_ok,t123661_ok,t123662_ok,t123663_ok]
  decide +kernel
def t84898 : CertTree := (.branch false t123656 [(2,t123657),(6,t123658),(7,t123659)])
theorem t84898_ok : checkTreeNode 11 72 10 [1,3,0,6,8,9,0,0,2,5] [] [] t84898 = true := by
  dsimp only [t84898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123656_ok,t123657_ok,t123658_ok,t123659_ok]
  decide +kernel
def t84897 : CertTree := (.branch false t123652 [(5,t123653),(6,t123654),(7,t123655)])
theorem t84897_ok : checkTreeNode 11 72 10 [1,3,9,6,8,0,0,0,2,5] [] [] t84897 = true := by
  dsimp only [t84897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123652_ok,t123653_ok,t123654_ok,t123655_ok]
  decide +kernel
def t84896 : CertTree := (.dual 10002 [(1429,p 0x5533c6314318824418820c2),(1428,p 0x133c631818c6),(2857,p 0x1e318c)] [])
theorem t84896_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,0,0,2,5] [9] [] t84896 = true := by
  decide +kernel
def t50770 : CertTree := (.branch false t84911 [(2,t84912),(4,t84913),(5,t84914),(6,t84915)])
theorem t50770_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,8,2,5] [] [] t50770 = true := by
  dsimp only [t50770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84911_ok,t84912_ok,t84913_ok,t84914_ok,t84915_ok]
  decide +kernel
def t50769 : CertTree := (.branch false t84906 [(2,t84907),(4,t84908),(5,t84909),(7,t84910)])
theorem t50769_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,8,0,2,5] [] [] t50769 = true := by
  dsimp only [t50769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84906_ok,t84907_ok,t84908_ok,t84909_ok,t84910_ok]
  decide +kernel
def t50768 : CertTree := (.branch false t84901 [(2,t84902),(4,t84903),(6,t84904),(7,t84905)])
theorem t50768_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,0,0,2,5] [] [] t50768 = true := by
  dsimp only [t50768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84901_ok,t84902_ok,t84903_ok,t84904_ok,t84905_ok]
  decide +kernel
def t50767 : CertTree := (.branch false t84896 [(2,t84897),(5,t84898),(6,t84899),(7,t84900)])
theorem t50767_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,0,0,2,5] [] [] t50767 = true := by
  dsimp only [t50767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84896_ok,t84897_ok,t84898_ok,t84899_ok,t84900_ok]
  decide +kernel
def t50766 : CertTree := (.dual 3 [(1,p 0xa9e79a2948)] [])
theorem t50766_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,0,0,2,5] [] [] t50766 = true := by
  decide +kernel
def t50765 : CertTree := (.dual 10 [(1,p 0xaaa89e31482c418820c2),(1,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t50765_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,0,2,5] [8] [] t50765 = true := by
  decide +kernel
def t25998 : CertTree := (.branch false t50765 [(2,t50766),(4,t50767),(5,t50768),(6,t50769),(7,t50770)])
theorem t25998_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,0,0,2,5] [] [] t25998 = true := by
  dsimp only [t25998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50765_ok,t50766_ok,t50767_ok,t50768_ok,t50769_ok,t50770_ok]
  decide +kernel
def t10542 : CertTree := (.advance 8 10 t25998)
theorem t10542_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,0,0,2,5] [] [] t10542 = true := by
  dsimp only [t10542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25998_ok]
  decide +kernel
end Pure11L72
