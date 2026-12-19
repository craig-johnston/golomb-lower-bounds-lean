import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211026 : CertTree := (.conflictDup 0 3 7 10)
theorem t211026_ok : checkTreeNode 11 72 14 [1,3,13,9,6,8,11,5,2,10] [] [] t211026 = true := by
  decide +kernel
def t211025 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211025_ok : checkTreeNode 11 72 14 [1,3,0,9,6,8,11,5,2,10] [13] [] t211025 = true := by
  decide +kernel
def t211024 : CertTree := (.conflictDup 0 3 7 10)
theorem t211024_ok : checkTreeNode 11 72 14 [1,3,13,8,6,9,11,5,2,10] [] [] t211024 = true := by
  decide +kernel
def t211023 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211023_ok : checkTreeNode 11 72 14 [1,3,0,8,6,9,11,5,2,10] [13] [] t211023 = true := by
  decide +kernel
def t211022 : CertTree := (.conflictDup 1 3 7 10)
theorem t211022_ok : checkTreeNode 11 72 14 [1,3,13,6,8,10,12,5,2,9] [] [] t211022 = true := by
  decide +kernel
def t211021 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211021_ok : checkTreeNode 11 72 14 [1,3,0,6,8,10,12,5,2,9] [13] [] t211021 = true := by
  decide +kernel
def t189889 : CertTree := (.conflictDup 4 6 6 9)
theorem t189889_ok : checkTreeNode 11 72 13 [1,3,0,9,12,6,11,5,2,8] [] [] t189889 = true := by
  decide +kernel
def t189888 : CertTree := (.conflictDup 1 3 7 10)
theorem t189888_ok : checkTreeNode 11 72 13 [1,3,12,9,0,6,11,5,2,8] [] [] t189888 = true := by
  decide +kernel
def t189887 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189887_ok : checkTreeNode 11 72 13 [1,3,0,9,0,6,11,5,2,8] [12] [] t189887 = true := by
  decide +kernel
def t189886 : CertTree := (.conflictDup 4 6 6 8)
theorem t189886_ok : checkTreeNode 11 72 13 [1,3,0,9,11,6,12,5,2,8] [] [] t189886 = true := by
  decide +kernel
def t189885 : CertTree := (.conflictDup 1 3 7 10)
theorem t189885_ok : checkTreeNode 11 72 13 [1,3,12,9,11,6,0,5,2,8] [] [] t189885 = true := by
  decide +kernel
def t189884 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189884_ok : checkTreeNode 11 72 13 [1,3,0,9,11,6,0,5,2,8] [12] [] t189884 = true := by
  decide +kernel
def t189883 : CertTree := (.conflictDup 3 5 5 7)
theorem t189883_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,12,5,2,9] [] [] t189883 = true := by
  decide +kernel
def t189882 : CertTree := (.conflictDup 0 3 7 10)
theorem t189882_ok : checkTreeNode 11 72 13 [1,3,12,10,8,6,0,5,2,9] [] [] t189882 = true := by
  decide +kernel
def t189881 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189881_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,0,5,2,9] [12] [] t189881 = true := by
  decide +kernel
def t189880 : CertTree := (.branch false t211025 [(2,t211026)])
theorem t189880_ok : checkTreeNode 11 72 13 [1,3,0,9,6,8,11,5,2,10] [] [] t189880 = true := by
  dsimp only [t189880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211025_ok,t211026_ok]
  decide +kernel
def t189879 : CertTree := (.conflictDup 3 6 6 10)
theorem t189879_ok : checkTreeNode 11 72 13 [1,3,0,8,6,12,10,5,2,9] [] [] t189879 = true := by
  decide +kernel
def t189878 : CertTree := (.conflictDup 0 3 7 10)
theorem t189878_ok : checkTreeNode 11 72 13 [1,3,12,8,6,0,10,5,2,9] [] [] t189878 = true := by
  decide +kernel
def t189877 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189877_ok : checkTreeNode 11 72 13 [1,3,0,8,6,0,10,5,2,9] [12] [] t189877 = true := by
  decide +kernel
def t189876 : CertTree := (.branch false t211023 [(2,t211024)])
theorem t189876_ok : checkTreeNode 11 72 13 [1,3,0,8,6,9,11,5,2,10] [] [] t189876 = true := by
  dsimp only [t189876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211023_ok,t211024_ok]
  decide +kernel
def t189875 : CertTree := (.conflictDup 3 5 6 9)
theorem t189875_ok : checkTreeNode 11 72 13 [1,3,0,6,12,9,11,5,2,8] [] [] t189875 = true := by
  decide +kernel
def t189874 : CertTree := (.conflictDup 1 3 7 10)
theorem t189874_ok : checkTreeNode 11 72 13 [1,3,12,6,0,9,11,5,2,8] [] [] t189874 = true := by
  decide +kernel
def t189873 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189873_ok : checkTreeNode 11 72 13 [1,3,0,6,0,9,11,5,2,8] [12] [] t189873 = true := by
  decide +kernel
def t189872 : CertTree := (.conflictDup 3 5 6 8)
theorem t189872_ok : checkTreeNode 11 72 13 [1,3,0,6,11,9,12,5,2,8] [] [] t189872 = true := by
  decide +kernel
def t189871 : CertTree := (.conflictDup 1 3 7 10)
theorem t189871_ok : checkTreeNode 11 72 13 [1,3,12,6,11,9,0,5,2,8] [] [] t189871 = true := by
  decide +kernel
def t189870 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189870_ok : checkTreeNode 11 72 13 [1,3,0,6,11,9,0,5,2,8] [12] [] t189870 = true := by
  decide +kernel
def t189869 : CertTree := (.conflictDup 3 6 6 10)
theorem t189869_ok : checkTreeNode 11 72 13 [1,3,0,6,8,12,10,5,2,9] [] [] t189869 = true := by
  decide +kernel
def t189868 : CertTree := (.conflictDup 0 3 7 10)
theorem t189868_ok : checkTreeNode 11 72 13 [1,3,12,6,8,0,10,5,2,9] [] [] t189868 = true := by
  decide +kernel
def t189867 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189867_ok : checkTreeNode 11 72 13 [1,3,0,6,8,0,10,5,2,9] [12] [] t189867 = true := by
  decide +kernel
def t189866 : CertTree := (.branch false t211021 [(2,t211022)])
theorem t189866_ok : checkTreeNode 11 72 13 [1,3,0,6,8,10,12,5,2,9] [] [] t189866 = true := by
  dsimp only [t189866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211021_ok,t211022_ok]
  decide +kernel
def t189865 : CertTree := (.conflictDup 0 3 7 10)
theorem t189865_ok : checkTreeNode 11 72 13 [1,3,12,6,8,10,0,5,2,9] [] [] t189865 = true := by
  decide +kernel
def t189864 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189864_ok : checkTreeNode 11 72 13 [1,3,0,6,8,10,0,5,2,9] [12] [] t189864 = true := by
  decide +kernel
def t159976 : CertTree := (.branch false t189887 [(2,t189888),(4,t189889)])
theorem t159976_ok : checkTreeNode 11 72 12 [1,3,0,9,0,6,11,5,2,8] [] [] t159976 = true := by
  dsimp only [t159976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189887_ok,t189888_ok,t189889_ok]
  decide +kernel
def t159975 : CertTree := (.branch false t189884 [(2,t189885),(6,t189886)])
theorem t159975_ok : checkTreeNode 11 72 12 [1,3,0,9,11,6,0,5,2,8] [] [] t159975 = true := by
  dsimp only [t159975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189884_ok,t189885_ok,t189886_ok]
  decide +kernel
def t159974 : CertTree := (.conflictDup 0 3 7 10)
theorem t159974_ok : checkTreeNode 11 72 12 [1,3,11,9,0,6,0,5,2,8] [] [] t159974 = true := by
  decide +kernel
def t159973 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159973_ok : checkTreeNode 11 72 12 [1,3,0,9,0,6,0,5,2,8] [11] [] t159973 = true := by
  decide +kernel
def t159972 : CertTree := (.branch false t189881 [(2,t189882),(6,t189883)])
theorem t159972_ok : checkTreeNode 11 72 12 [1,3,0,10,8,6,0,5,2,9] [] [] t159972 = true := by
  dsimp only [t159972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189881_ok,t189882_ok,t189883_ok]
  decide +kernel
def t159971 : CertTree := (.advance 8 10 t189880)
theorem t159971_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,11,5,2,10] [] [] t159971 = true := by
  dsimp only [t159971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189880_ok]
  decide +kernel
def t159970 : CertTree := (.conflictDup 1 3 4 6)
theorem t159970_ok : checkTreeNode 11 72 12 [1,3,11,9,6,8,0,5,2,10] [] [] t159970 = true := by
  decide +kernel
def t159969 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t159969_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,0,5,2,10] [11] [] t159969 = true := by
  decide +kernel
def t159968 : CertTree := (.branch false t189877 [(2,t189878),(5,t189879)])
theorem t159968_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,10,5,2,9] [] [] t159968 = true := by
  dsimp only [t159968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189877_ok,t189878_ok,t189879_ok]
  decide +kernel
def t159967 : CertTree := (.advance 8 10 t189876)
theorem t159967_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,11,5,2,10] [] [] t159967 = true := by
  dsimp only [t159967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189876_ok]
  decide +kernel
def t159966 : CertTree := (.conflictDup 0 3 4 6)
theorem t159966_ok : checkTreeNode 11 72 12 [1,3,11,8,6,9,0,5,2,10] [] [] t159966 = true := by
  decide +kernel
def t159965 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t159965_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,0,5,2,10] [11] [] t159965 = true := by
  decide +kernel
def t159964 : CertTree := (.branch false t189873 [(2,t189874),(4,t189875)])
theorem t159964_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,11,5,2,8] [] [] t159964 = true := by
  dsimp only [t159964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189873_ok,t189874_ok,t189875_ok]
  decide +kernel
def t159963 : CertTree := (.branch false t189870 [(2,t189871),(6,t189872)])
theorem t159963_ok : checkTreeNode 11 72 12 [1,3,0,6,11,9,0,5,2,8] [] [] t159963 = true := by
  dsimp only [t159963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189870_ok,t189871_ok,t189872_ok]
  decide +kernel
def t159962 : CertTree := (.conflictDup 0 3 7 10)
theorem t159962_ok : checkTreeNode 11 72 12 [1,3,11,6,0,9,0,5,2,8] [] [] t159962 = true := by
  decide +kernel
def t159961 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159961_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,0,5,2,8] [11] [] t159961 = true := by
  decide +kernel
def t159960 : CertTree := (.branch false t189867 [(2,t189868),(5,t189869)])
theorem t159960_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,10,5,2,9] [] [] t159960 = true := by
  dsimp only [t159960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189867_ok,t189868_ok,t189869_ok]
  decide +kernel
def t159959 : CertTree := (.branch false t189864 [(2,t189865),(6,t189866)])
theorem t159959_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,0,5,2,9] [] [] t159959 = true := by
  dsimp only [t159959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189864_ok,t189865_ok,t189866_ok]
  decide +kernel
def t123651 : CertTree := (.branch false t159973 [(2,t159974),(4,t159975),(6,t159976)])
theorem t123651_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,0,5,2,8] [] [] t123651 = true := by
  dsimp only [t123651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159973_ok,t159974_ok,t159975_ok,t159976_ok]
  decide +kernel
def t123650 : CertTree := (.conflictDup 5 7 7 10)
theorem t123650_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,10,5,2,9] [] [] t123650 = true := by
  decide +kernel
def t123649 : CertTree := (.advance 8 10 t159972)
theorem t123649_ok : checkTreeNode 11 72 11 [1,3,0,10,8,6,0,5,2,9] [] [] t123649 = true := by
  dsimp only [t123649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159972_ok]
  decide +kernel
def t123648 : CertTree := (.conflictDup 0 3 4 6)
theorem t123648_ok : checkTreeNode 11 72 11 [1,3,10,0,8,6,0,5,2,9] [] [] t123648 = true := by
  decide +kernel
def t123647 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123647_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,0,5,2,9] [10] [] t123647 = true := by
  decide +kernel
def t123646 : CertTree := (.conflictDup 3 5 7 10)
theorem t123646_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,0,5,2,10] [] [] t123646 = true := by
  decide +kernel
def t123645 : CertTree := (.conflictDup 3 5 6 9)
theorem t123645_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,10,5,2,0] [] [] t123645 = true := by
  decide +kernel
def t123644 : CertTree := (.conflictDup 0 3 4 6)
theorem t123644_ok : checkTreeNode 11 72 11 [1,3,10,9,8,6,0,5,2,0] [] [] t123644 = true := by
  decide +kernel
def t123643 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123643_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,0,5,2,0] [10] [] t123643 = true := by
  decide +kernel
def t123642 : CertTree := (.conflictDup 5 7 7 10)
theorem t123642_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,10,5,2,9] [] [] t123642 = true := by
  decide +kernel
def t123641 : CertTree := (.conflictDup 4 6 7 10)
theorem t123641_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,0,5,2,9] [] [] t123641 = true := by
  decide +kernel
def t123640 : CertTree := (.dual 4 [(1,p 0x131ce61a2948)] [])
theorem t123640_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,0,5,2,9] [] [] t123640 = true := by
  decide +kernel
def t123639 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123639_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,0,5,2,9] [10] [] t123639 = true := by
  decide +kernel
def t123638 : CertTree := (.conflictDup 3 5 7 10)
theorem t123638_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,0,5,2,10] [] [] t123638 = true := by
  decide +kernel
def t123637 : CertTree := (.conflictDup 3 5 6 9)
theorem t123637_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,10,5,2,0] [] [] t123637 = true := by
  decide +kernel
def t123636 : CertTree := (.dual 4 [(1,p 0x2a529229482639cc)] [])
theorem t123636_ok : checkTreeNode 11 72 11 [1,3,10,8,9,6,0,5,2,0] [] [] t123636 = true := by
  decide +kernel
def t123635 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123635_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,0,5,2,0] [10] [] t123635 = true := by
  decide +kernel
def t123634 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t123634_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,10,5,2,9] [] [] t123634 = true := by
  decide +kernel
def t123633 : CertTree := (.conflictDup 3 5 7 10)
theorem t123633_ok : checkTreeNode 11 72 11 [1,3,0,10,6,8,0,5,2,9] [] [] t123633 = true := by
  decide +kernel
def t123632 : CertTree := (.conflictDup 0 3 4 6)
theorem t123632_ok : checkTreeNode 11 72 11 [1,3,10,0,6,8,0,5,2,9] [] [] t123632 = true := by
  decide +kernel
def t123631 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123631_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,0,5,2,9] [10] [] t123631 = true := by
  decide +kernel
def t123630 : CertTree := (.branch false t159969 [(2,t159970),(6,t159971)])
theorem t123630_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,0,5,2,10] [] [] t123630 = true := by
  dsimp only [t123630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159969_ok,t159970_ok,t159971_ok]
  decide +kernel
def t123629 : CertTree := (.conflictDup 3 5 6 8)
theorem t123629_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,10,5,2,0] [] [] t123629 = true := by
  decide +kernel
def t123628 : CertTree := (.conflictDup 0 3 4 6)
theorem t123628_ok : checkTreeNode 11 72 11 [1,3,10,9,6,8,0,5,2,0] [] [] t123628 = true := by
  decide +kernel
def t123627 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123627_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,0,5,2,0] [10] [] t123627 = true := by
  decide +kernel
def t123626 : CertTree := (.advance 8 10 t159968)
theorem t123626_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,10,5,2,9] [] [] t123626 = true := by
  dsimp only [t123626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159968_ok]
  decide +kernel
def t123625 : CertTree := (.conflictDup 4 6 7 10)
theorem t123625_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,0,5,2,9] [] [] t123625 = true := by
  decide +kernel
def t123624 : CertTree := (.conflictDup 0 3 3 5)
theorem t123624_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,0,5,2,9] [] [] t123624 = true := by
  decide +kernel
def t123623 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t123623_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,0,5,2,9] [10] [] t123623 = true := by
  decide +kernel
def t123622 : CertTree := (.branch false t159965 [(2,t159966),(6,t159967)])
theorem t123622_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,0,5,2,10] [] [] t123622 = true := by
  dsimp only [t123622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159965_ok,t159966_ok,t159967_ok]
  decide +kernel
def t123621 : CertTree := (.conflictDup 4 6 6 8)
theorem t123621_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,10,5,2,0] [] [] t123621 = true := by
  decide +kernel
def t123620 : CertTree := (.conflictDup 0 3 3 5)
theorem t123620_ok : checkTreeNode 11 72 11 [1,3,10,8,6,9,0,5,2,0] [] [] t123620 = true := by
  decide +kernel
def t123619 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123619_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,0,5,2,0] [10] [] t123619 = true := by
  decide +kernel
def t123618 : CertTree := (.branch false t159961 [(2,t159962),(4,t159963),(6,t159964)])
theorem t123618_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,0,5,2,8] [] [] t123618 = true := by
  dsimp only [t123618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159961_ok,t159962_ok,t159963_ok,t159964_ok]
  decide +kernel
def t123617 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t123617_ok : checkTreeNode 11 72 11 [1,3,0,6,0,10,8,5,2,9] [] [] t123617 = true := by
  decide +kernel
def t123616 : CertTree := (.conflictDup 3 5 7 10)
theorem t123616_ok : checkTreeNode 11 72 11 [1,3,0,6,10,0,8,5,2,9] [] [] t123616 = true := by
  decide +kernel
def t123615 : CertTree := (.conflictDup 2 4 7 10)
theorem t123615_ok : checkTreeNode 11 72 11 [1,3,10,6,0,0,8,5,2,9] [] [] t123615 = true := by
  decide +kernel
def t123614 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t123614_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,8,5,2,9] [10] [] t123614 = true := by
  decide +kernel
def t123613 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t123613_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,10,5,2,9] [] [] t123613 = true := by
  decide +kernel
def t123612 : CertTree := (.conflictDup 3 5 7 10)
theorem t123612_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,0,5,2,9] [] [] t123612 = true := by
  decide +kernel
def t123611 : CertTree := (.conflictDup 2 4 7 10)
theorem t123611_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,0,5,2,9] [] [] t123611 = true := by
  decide +kernel
def t123610 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123610_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,0,5,2,9] [10] [] t123610 = true := by
  decide +kernel
def t123609 : CertTree := (.conflictDup 4 6 7 10)
theorem t123609_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,0,5,2,10] [] [] t123609 = true := by
  decide +kernel
def t123608 : CertTree := (.conflictDup 4 6 6 9)
theorem t123608_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,10,5,2,0] [] [] t123608 = true := by
  decide +kernel
def t123607 : CertTree := (.dual 7 [(1,p 0x54a52452904c939839ca)] [])
theorem t123607_ok : checkTreeNode 11 72 11 [1,3,10,6,9,8,0,5,2,0] [] [] t123607 = true := by
  decide +kernel
def t123606 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123606_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,0,5,2,0] [10] [] t123606 = true := by
  decide +kernel
def t123605 : CertTree := (.advance 8 10 t159960)
theorem t123605_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,10,5,2,9] [] [] t123605 = true := by
  dsimp only [t123605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159960_ok]
  decide +kernel
def t123604 : CertTree := (.advance 8 10 t159959)
theorem t123604_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,0,5,2,9] [] [] t123604 = true := by
  dsimp only [t123604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159959_ok]
  decide +kernel
def t123603 : CertTree := (.conflictDup 2 4 7 10)
theorem t123603_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,0,5,2,9] [] [] t123603 = true := by
  decide +kernel
def t123602 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t123602_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,0,5,2,9] [10] [] t123602 = true := by
  decide +kernel
def t123601 : CertTree := (.conflictDup 4 6 7 10)
theorem t123601_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,0,5,2,10] [] [] t123601 = true := by
  decide +kernel
def t123600 : CertTree := (.conflictDup 4 6 6 9)
theorem t123600_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,10,5,2,0] [] [] t123600 = true := by
  decide +kernel
def t123599 : CertTree := (.conflictDup 0 3 3 5)
theorem t123599_ok : checkTreeNode 11 72 11 [1,3,10,6,8,9,0,5,2,0] [] [] t123599 = true := by
  decide +kernel
def t123598 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123598_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,0,5,2,0] [10] [] t123598 = true := by
  decide +kernel
def t84895 : CertTree := (.conflictDup 5 7 7 10)
theorem t84895_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,9,5,2,8] [] [] t84895 = true := by
  decide +kernel
def t84894 : CertTree := (.conflictDup 4 6 7 10)
theorem t84894_ok : checkTreeNode 11 72 10 [1,3,0,0,9,6,0,5,2,8] [] [] t84894 = true := by
  decide +kernel
def t84893 : CertTree := (.advance 8 10 t123651)
theorem t84893_ok : checkTreeNode 11 72 10 [1,3,0,9,0,6,0,5,2,8] [] [] t84893 = true := by
  dsimp only [t84893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123651_ok]
  decide +kernel
def t84892 : CertTree := (.dual 8 [(1,p 0x1324e61a68841842082102),(2,p 0x1ce71a2108)] [])
theorem t84892_ok : checkTreeNode 11 72 10 [1,3,9,0,0,6,0,5,2,8] [] [] t84892 = true := by
  decide +kernel
def t84891 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t84891_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,0,5,2,8] [9] [] t84891 = true := by
  decide +kernel
def t84890 : CertTree := (.branch false t123647 [(2,t123648),(3,t123649),(6,t123650)])
theorem t84890_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,0,5,2,9] [] [] t84890 = true := by
  dsimp only [t84890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123647_ok,t123648_ok,t123649_ok,t123650_ok]
  decide +kernel
def t84889 : CertTree := (.conflictDup 4 6 6 8)
theorem t84889_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,9,5,2,0] [] [] t84889 = true := by
  decide +kernel
def t84888 : CertTree := (.branch false t123643 [(2,t123644),(6,t123645),(9,t123646)])
theorem t84888_ok : checkTreeNode 11 72 10 [1,3,0,9,8,6,0,5,2,0] [] [] t84888 = true := by
  dsimp only [t84888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123643_ok,t123644_ok,t123645_ok,t123646_ok]
  decide +kernel
def t84887 : CertTree := (.dual 9999 [(286,p 0xa94a48a520992730839468c41842082102),(285,p 0xa94a48a520992730739468c41842082102),(286,p 0xa94a48a520992730739468841842082102),(3714,p 0xa94a48739c2108)] [])
theorem t84887_ok : checkTreeNode 11 72 10 [1,3,9,0,8,6,0,5,2,0] [] [] t84887 = true := by
  decide +kernel
def t84886 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t84886_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,0,5,2,0] [9] [] t84886 = true := by
  decide +kernel
def t84885 : CertTree := (.branch false t123639 [(2,t123640),(4,t123641),(6,t123642)])
theorem t84885_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,0,5,2,9] [] [] t84885 = true := by
  dsimp only [t84885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123639_ok,t123640_ok,t123641_ok,t123642_ok]
  decide +kernel
def t84884 : CertTree := (.dual 10003 [(1429,p 0x54a524529029471e31482c418820c2),(1428,p 0x54a524294a)] [])
theorem t84884_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,9,5,2,0] [] [] t84884 = true := by
  decide +kernel
def t84883 : CertTree := (.branch false t123635 [(2,t123636),(6,t123637),(9,t123638)])
theorem t84883_ok : checkTreeNode 11 72 10 [1,3,0,8,9,6,0,5,2,0] [] [] t84883 = true := by
  dsimp only [t84883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123635_ok,t123636_ok,t123637_ok,t123638_ok]
  decide +kernel
def t84882 : CertTree := (.dual 10001 [(455,p 0x15294914a41524e61a3148),(681,p 0x15294914a41320e61a3148),(1591,p 0x54a524529020e71a2948),(228,p 0x15294914a40739c314a),(227,p 0xa94a48a520294a)] [])
theorem t84882_ok : checkTreeNode 11 72 10 [1,3,9,8,0,6,0,5,2,0] [] [] t84882 = true := by
  decide +kernel
def t84881 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t84881_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,0,5,2,0] [9] [] t84881 = true := by
  decide +kernel
def t84880 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t84880_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,9,5,2,8] [] [] t84880 = true := by
  decide +kernel
def t84879 : CertTree := (.conflictDup 4 6 7 10)
theorem t84879_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,0,5,2,8] [] [] t84879 = true := by
  decide +kernel
def t84878 : CertTree := (.conflictDup 3 5 7 10)
theorem t84878_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,0,5,2,8] [] [] t84878 = true := by
  decide +kernel
def t84877 : CertTree := (.dual 4 [(1,p 0x113463142908),(1,p 0xf3463142908)] [])
theorem t84877_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,0,5,2,8] [] [] t84877 = true := by
  decide +kernel
def t84876 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t84876_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,0,5,2,8] [9] [] t84876 = true := by
  decide +kernel
def t84875 : CertTree := (.branch false t123631 [(2,t123632),(3,t123633),(6,t123634)])
theorem t84875_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,0,5,2,9] [] [] t84875 = true := by
  dsimp only [t84875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123631_ok,t123632_ok,t123633_ok,t123634_ok]
  decide +kernel
def t84874 : CertTree := (.conflictDup 4 6 6 8)
theorem t84874_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,9,5,2,0] [] [] t84874 = true := by
  decide +kernel
def t84873 : CertTree := (.branch false t123627 [(2,t123628),(6,t123629),(9,t123630)])
theorem t84873_ok : checkTreeNode 11 72 10 [1,3,0,9,6,8,0,5,2,0] [] [] t84873 = true := by
  dsimp only [t84873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123627_ok,t123628_ok,t123629_ok,t123630_ok]
  decide +kernel
def t84872 : CertTree := (.dual 5000 [(263,p 0xa94a48a520a92730839468a41852082902),(1316,p 0x15294914a40839c2908)] [])
theorem t84872_ok : checkTreeNode 11 72 10 [1,3,9,0,6,8,0,5,2,0] [] [] t84872 = true := by
  decide +kernel
def t84871 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t84871_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,0,5,2,0] [9] [] t84871 = true := by
  decide +kernel
def t84870 : CertTree := (.branch false t123623 [(2,t123624),(5,t123625),(6,t123626)])
theorem t84870_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,0,5,2,9] [] [] t84870 = true := by
  dsimp only [t84870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123623_ok,t123624_ok,t123625_ok,t123626_ok]
  decide +kernel
def t84869 : CertTree := (.conflictDup 3 5 6 8)
theorem t84869_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,9,5,2,0] [] [] t84869 = true := by
  decide +kernel
def t84868 : CertTree := (.branch false t123619 [(2,t123620),(6,t123621),(9,t123622)])
theorem t84868_ok : checkTreeNode 11 72 10 [1,3,0,8,6,9,0,5,2,0] [] [] t84868 = true := by
  dsimp only [t84868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123619_ok,t123620_ok,t123621_ok,t123622_ok]
  decide +kernel
def t84867 : CertTree := (.dual 10001 [(833,p 0x2a529229482a98c62863103186),(834,p 0x15294914a4134463143188)] [])
theorem t84867_ok : checkTreeNode 11 72 10 [1,3,9,8,6,0,0,5,2,0] [] [] t84867 = true := by
  decide +kernel
def t84866 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t84866_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,0,5,2,0] [9] [] t84866 = true := by
  decide +kernel
def t84865 : CertTree := (.dual 10002 [(1667,p 0x79a294824418820c2),(5000,p 0x1a294a)] [])
theorem t84865_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,9,5,2,8] [] [] t84865 = true := by
  decide +kernel
def t84864 : CertTree := (.advance 8 10 t123618)
theorem t84864_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,0,5,2,8] [] [] t84864 = true := by
  dsimp only [t84864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123618_ok]
  decide +kernel
def t84863 : CertTree := (.conflictDup 3 5 7 10)
theorem t84863_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,0,5,2,8] [] [] t84863 = true := by
  decide +kernel
def t84862 : CertTree := (.conflictDup 2 4 7 10)
theorem t84862_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,0,5,2,8] [] [] t84862 = true := by
  decide +kernel
def t84861 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t84861_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,0,5,2,8] [9] [] t84861 = true := by
  decide +kernel
def t84860 : CertTree := (.branch false t123614 [(2,t123615),(4,t123616),(5,t123617)])
theorem t84860_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,8,5,2,9] [] [] t84860 = true := by
  dsimp only [t84860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123614_ok,t123615_ok,t123616_ok,t123617_ok]
  decide +kernel
def t84859 : CertTree := (.dual 10003 [(1429,p 0x54a524529029471e31482c418820c2),(1428,p 0x54a524294a)] [])
theorem t84859_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,8,5,2,0] [] [] t84859 = true := by
  decide +kernel
def t84858 : CertTree := (.conflictDup 3 5 6 9)
theorem t84858_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,8,5,2,0] [] [] t84858 = true := by
  decide +kernel
def t84857 : CertTree := (.conflictDup 2 4 6 9)
theorem t84857_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,8,5,2,0] [] [] t84857 = true := by
  decide +kernel
def t84856 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t84856_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,8,5,2,0] [9] [] t84856 = true := by
  decide +kernel
def t84855 : CertTree := (.branch false t123610 [(2,t123611),(4,t123612),(6,t123613)])
theorem t84855_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,0,5,2,9] [] [] t84855 = true := by
  dsimp only [t84855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123610_ok,t123611_ok,t123612_ok,t123613_ok]
  decide +kernel
def t84854 : CertTree := (.dual 10003 [(1429,p 0x54a524529029471e31482c418820c2),(1428,p 0x54a524294a)] [])
theorem t84854_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,9,5,2,0] [] [] t84854 = true := by
  decide +kernel
def t84853 : CertTree := (.branch false t123606 [(2,t123607),(6,t123608),(9,t123609)])
theorem t84853_ok : checkTreeNode 11 72 10 [1,3,0,6,9,8,0,5,2,0] [] [] t84853 = true := by
  dsimp only [t84853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123606_ok,t123607_ok,t123608_ok,t123609_ok]
  decide +kernel
def t84852 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t84852_ok : checkTreeNode 11 72 10 [1,3,9,6,0,8,0,5,2,0] [] [] t84852 = true := by
  decide +kernel
def t84851 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t84851_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,0,5,2,0] [9] [] t84851 = true := by
  decide +kernel
def t84850 : CertTree := (.branch false t123602 [(2,t123603),(5,t123604),(6,t123605)])
theorem t84850_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,0,5,2,9] [] [] t84850 = true := by
  dsimp only [t84850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123602_ok,t123603_ok,t123604_ok,t123605_ok]
  decide +kernel
def t84849 : CertTree := (.conflictDup 3 5 6 8)
theorem t84849_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,9,5,2,0] [] [] t84849 = true := by
  decide +kernel
def t84848 : CertTree := (.branch false t123598 [(2,t123599),(6,t123600),(9,t123601)])
theorem t84848_ok : checkTreeNode 11 72 10 [1,3,0,6,8,9,0,5,2,0] [] [] t84848 = true := by
  dsimp only [t84848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123598_ok,t123599_ok,t123600_ok,t123601_ok]
  decide +kernel
def t84847 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t84847_ok : checkTreeNode 11 72 10 [1,3,9,6,8,0,0,5,2,0] [] [] t84847 = true := by
  decide +kernel
def t84846 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t84846_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,0,5,2,0] [9] [] t84846 = true := by
  decide +kernel
def t50764 : CertTree := (.branch false t84891 [(2,t84892),(3,t84893),(4,t84894),(6,t84895)])
theorem t50764_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,0,5,2,8] [] [] t50764 = true := by
  dsimp only [t50764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84891_ok,t84892_ok,t84893_ok,t84894_ok,t84895_ok]
  decide +kernel
def t50763 : CertTree := (.dual 10001 [(455,p 0xa94a48a520528e34d24418820c2),(227,p 0x54a524529034d24418820c2),(454,p 0x54a524529034d24418818c2),(1591,p 0x2a529229481a58e18c4),(228,p 0x2a529229481a48e18c4),(227,p 0x2a52922948162108)] [])
theorem t50763_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,8,5,2,0] [] [] t50763 = true := by
  decide +kernel
def t50762 : CertTree := (.branch false t84886 [(2,t84887),(3,t84888),(6,t84889),(9,t84890)])
theorem t50762_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,0,5,2,0] [] [] t50762 = true := by
  dsimp only [t50762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84886_ok,t84887_ok,t84888_ok,t84889_ok,t84890_ok]
  decide +kernel
def t50761 : CertTree := (.branch false t84881 [(2,t84882),(4,t84883),(6,t84884),(9,t84885)])
theorem t50761_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,0,5,2,0] [] [] t50761 = true := by
  dsimp only [t50761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84881_ok,t84882_ok,t84883_ok,t84884_ok,t84885_ok]
  decide +kernel
def t50760 : CertTree := (.dual 11 [(1,p 0x15294914a41324e61a68a41842082102),(2,p 0x2a52921ce71a2108),(2,p 0x2a52921ce7162108)] [])
theorem t50760_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,0,5,2,0] [] [] t50760 = true := by
  decide +kernel
def t50759 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t50759_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,0,5,2,0] [8] [] t50759 = true := by
  decide +kernel
def t50758 : CertTree := (.branch false t84876 [(2,t84877),(3,t84878),(5,t84879),(6,t84880)])
theorem t50758_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,5,2,8] [] [] t50758 = true := by
  dsimp only [t50758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84876_ok,t84877_ok,t84878_ok,t84879_ok,t84880_ok]
  decide +kernel
def t50757 : CertTree := (.dual 3 [(1,p 0xa94a48a52078c628b1c318818c2)] [])
theorem t50757_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,8,5,2,0] [] [] t50757 = true := by
  decide +kernel
def t50756 : CertTree := (.branch false t84871 [(2,t84872),(3,t84873),(6,t84874),(9,t84875)])
theorem t50756_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,0,5,2,0] [] [] t50756 = true := by
  dsimp only [t50756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84871_ok,t84872_ok,t84873_ok,t84874_ok,t84875_ok]
  decide +kernel
def t50755 : CertTree := (.branch false t84866 [(2,t84867),(5,t84868),(6,t84869),(9,t84870)])
theorem t50755_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,0,5,2,0] [] [] t50755 = true := by
  dsimp only [t50755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84866_ok,t84867_ok,t84868_ok,t84869_ok,t84870_ok]
  decide +kernel
def t50754 : CertTree := (.dual 10003 [(465,p 0x15294914a4154c931468a41852082902),(233,p 0x15294914a4134c731468a41852082902),(3721,p 0x2a52923c63182108)] [])
theorem t50754_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,0,5,2,0] [] [] t50754 = true := by
  decide +kernel
def t50753 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t50753_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,5,2,0] [8] [] t50753 = true := by
  decide +kernel
def t50752 : CertTree := (.branch false t84861 [(2,t84862),(4,t84863),(5,t84864),(6,t84865)])
theorem t50752_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,5,2,8] [] [] t50752 = true := by
  dsimp only [t50752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84861_ok,t84862_ok,t84863_ok,t84864_ok,t84865_ok]
  decide +kernel
def t50751 : CertTree := (.branch false t84856 [(2,t84857),(4,t84858),(5,t84859),(9,t84860)])
theorem t50751_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,8,5,2,0] [] [] t50751 = true := by
  dsimp only [t50751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84856_ok,t84857_ok,t84858_ok,t84859_ok,t84860_ok]
  decide +kernel
def t50750 : CertTree := (.branch false t84851 [(2,t84852),(4,t84853),(6,t84854),(9,t84855)])
theorem t50750_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,0,5,2,0] [] [] t50750 = true := by
  dsimp only [t50750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84851_ok,t84852_ok,t84853_ok,t84854_ok,t84855_ok]
  decide +kernel
def t50749 : CertTree := (.branch false t84846 [(2,t84847),(5,t84848),(6,t84849),(9,t84850)])
theorem t50749_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,0,5,2,0] [] [] t50749 = true := by
  dsimp only [t50749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84846_ok,t84847_ok,t84848_ok,t84849_ok,t84850_ok]
  decide +kernel
def t50748 : CertTree := (.dual 10002 [(417,p 0x54a52452905533462903146),(625,p 0x54a52452905513452902946),(833,p 0x54a52452904cd3452902946),(417,p 0xa94a48a52089a314a),(833,p 0x294a1a294a),(1250,p 0xa528318c)] [])
theorem t50748_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,0,5,2,0] [] [] t50748 = true := by
  decide +kernel
def t50747 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t50747_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,5,2,0] [8] [] t50747 = true := by
  decide +kernel
def t25997 : CertTree := (.branch false t50759 [(2,t50760),(3,t50761),(4,t50762),(6,t50763),(9,t50764)])
theorem t25997_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,0,5,2,0] [] [] t25997 = true := by
  dsimp only [t25997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50759_ok,t50760_ok,t50761_ok,t50762_ok,t50763_ok,t50764_ok]
  decide +kernel
def t25996 : CertTree := (.branch false t50753 [(2,t50754),(3,t50755),(5,t50756),(6,t50757),(9,t50758)])
theorem t25996_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,5,2,0] [] [] t25996 = true := by
  dsimp only [t25996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50753_ok,t50754_ok,t50755_ok,t50756_ok,t50757_ok,t50758_ok]
  decide +kernel
def t25995 : CertTree := (.branch false t50747 [(2,t50748),(4,t50749),(5,t50750),(6,t50751),(9,t50752)])
theorem t25995_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,0,5,2,0] [] [] t25995 = true := by
  dsimp only [t25995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50747_ok,t50748_ok,t50749_ok,t50750_ok,t50751_ok,t50752_ok]
  decide +kernel
def t10539 : CertTree := (.dual 4 [(1,p 0x44d2c91c318818c2),(1,p 0x79a59218c6),(1,p 0x1e6962108),(1,p 0x6962108)] [])
theorem t10539_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,5,2,6] [] [] t10539 = true := by
  decide +kernel
def t10538 : CertTree := (.dual 3 [(1,p 0x15294914a40f34b1c318818c2)] [])
theorem t10538_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,6,5,2,0] [] [] t10538 = true := by
  decide +kernel
def t10537 : CertTree := (.advance 7 9 t25997)
theorem t10537_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,0,5,2,0] [] [] t10537 = true := by
  dsimp only [t10537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25997_ok]
  decide +kernel
def t10536 : CertTree := (.advance 7 9 t25996)
theorem t10536_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,0,5,2,0] [] [] t10536 = true := by
  dsimp only [t10536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25996_ok]
  decide +kernel
def t10535 : CertTree := (.advance 7 9 t25995)
theorem t10535_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,0,5,2,0] [] [] t10535 = true := by
  dsimp only [t10535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25995_ok]
  decide +kernel
def t10534 : CertTree := (.dual 10001 [(455,p 0x2a529229482a99a68841842082102),(227,p 0x2a529229482689a68841842082102),(454,p 0x15294914a41344d34420c2104),(1591,p 0x2a529229482269a2908),(228,p 0x2a529229481e69a2108),(227,p 0xa94a48a5206962108)] [])
theorem t10534_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,0,5,2,0] [] [] t10534 = true := by
  decide +kernel
def t10533 : CertTree := (.dual 30 [(1,p 0x54a524529055544f34518828c2),(2,p 0x54a52452905513cd2c418820c2),(2,p 0x54a52452903cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t10533_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,5,2,0] [6] [] t10533 = true := by
  decide +kernel
def t3348 : CertTree := (.conflictDup 0 2 8 10)
theorem t3348_ok : checkTreeNode 11 72 6 [1,5,3,0,0,0,0,0,2,4] [] [] t3348 = true := by
  decide +kernel
def t3347 : CertTree := (.dual 30 [(1,p 0x1555544f1883162882),(2,p 0x155513cd1483122082),(2,p 0x54f3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t3347_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,0,2,4] [5] [] t3347 = true := by
  decide +kernel
def t3310 : CertTree := (.branch false t10533 [(2,t10534),(3,t10535),(4,t10536),(5,t10537),(6,t10538),(9,t10539)])
theorem t3310_ok : checkTreeNode 11 72 6 [1,3,0,0,0,0,0,5,2,0] [] [] t3310 = true := by
  dsimp only [t3310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10533_ok,t10534_ok,t10535_ok,t10536_ok,t10537_ok,t10538_ok,t10539_ok]
  decide +kernel
end Pure11L72
