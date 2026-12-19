import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218853 : CertTree := (.conflictDup 1 3 6 9)
theorem t218853_ok : checkTreeNode 11 72 14 [4,12,9,1,0,7,13,6,2,3] [] [] t218853 = true := by
  decide +kernel
def t218852 : CertTree := (.conflictDup 1 3 3 6)
theorem t218852_ok : checkTreeNode 11 72 14 [4,12,9,1,13,7,0,6,2,3] [] [] t218852 = true := by
  decide +kernel
def t218851 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t218851_ok : checkTreeNode 11 72 14 [4,12,9,1,0,7,0,6,2,3] [13] [] t218851 = true := by
  decide +kernel
def t218850 : CertTree := (.conflictDup 4 6 6 10)
theorem t218850_ok : checkTreeNode 11 72 14 [4,7,0,1,8,13,6,10,2,3] [] [] t218850 = true := by
  decide +kernel
def t218849 : CertTree := (.conflictDup 1 4 6 10)
theorem t218849_ok : checkTreeNode 11 72 14 [4,7,13,1,8,0,6,10,2,3] [] [] t218849 = true := by
  decide +kernel
def t218848 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218848_ok : checkTreeNode 11 72 14 [4,7,0,1,8,0,6,10,2,3] [13] [] t218848 = true := by
  decide +kernel
def t205123 : CertTree := (.conflictDup 3 6 7 9)
theorem t205123_ok : checkTreeNode 11 72 13 [3,8,0,1,4,12,6,10,7,2] [] [] t205123 = true := by
  decide +kernel
def t205122 : CertTree := (.conflictDup 2 5 7 9)
theorem t205122_ok : checkTreeNode 11 72 13 [3,8,12,1,4,0,6,10,7,2] [] [] t205122 = true := by
  decide +kernel
def t205121 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205121_ok : checkTreeNode 11 72 13 [3,8,0,1,4,0,6,10,7,2] [12] [] t205121 = true := by
  decide +kernel
def t205120 : CertTree := (.conflictDup 3 7 7 10)
theorem t205120_ok : checkTreeNode 11 72 13 [3,8,0,1,4,10,6,12,7,2] [] [] t205120 = true := by
  decide +kernel
def t205119 : CertTree := (.conflictDup 1 3 4 7)
theorem t205119_ok : checkTreeNode 11 72 13 [3,8,12,1,4,10,6,0,7,2] [] [] t205119 = true := by
  decide +kernel
def t205118 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205118_ok : checkTreeNode 11 72 13 [3,8,0,1,4,10,6,0,7,2] [12] [] t205118 = true := by
  decide +kernel
def t205117 : CertTree := (.conflictDup 3 6 7 9)
theorem t205117_ok : checkTreeNode 11 72 13 [3,7,0,1,4,12,6,8,9,2] [] [] t205117 = true := by
  decide +kernel
def t205116 : CertTree := (.conflictDup 1 3 7 10)
theorem t205116_ok : checkTreeNode 11 72 13 [3,7,12,1,4,0,6,8,9,2] [] [] t205116 = true := by
  decide +kernel
def t205115 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205115_ok : checkTreeNode 11 72 13 [3,7,0,1,4,0,6,8,9,2] [12] [] t205115 = true := by
  decide +kernel
def t205114 : CertTree := (.conflictDup 3 6 7 10)
theorem t205114_ok : checkTreeNode 11 72 13 [3,6,0,1,4,12,11,7,8,2] [] [] t205114 = true := by
  decide +kernel
def t205113 : CertTree := (.conflictDup 2 5 7 10)
theorem t205113_ok : checkTreeNode 11 72 13 [3,6,12,1,4,0,11,7,8,2] [] [] t205113 = true := by
  decide +kernel
def t205112 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205112_ok : checkTreeNode 11 72 13 [3,6,0,1,4,0,11,7,8,2] [12] [] t205112 = true := by
  decide +kernel
def t205111 : CertTree := (.conflictDup 5 7 7 9)
theorem t205111_ok : checkTreeNode 11 72 13 [3,6,0,1,4,12,7,11,8,2] [] [] t205111 = true := by
  decide +kernel
def t205110 : CertTree := (.conflictDup 0 3 7 10)
theorem t205110_ok : checkTreeNode 11 72 13 [3,6,12,1,4,0,7,11,8,2] [] [] t205110 = true := by
  decide +kernel
def t205109 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205109_ok : checkTreeNode 11 72 13 [3,6,0,1,4,0,7,11,8,2] [12] [] t205109 = true := by
  decide +kernel
def t205108 : CertTree := (.conflictDup 4 7 7 10)
theorem t205108_ok : checkTreeNode 11 72 13 [3,6,0,1,4,11,7,12,8,2] [] [] t205108 = true := by
  decide +kernel
def t205107 : CertTree := (.conflictDup 1 3 5 7)
theorem t205107_ok : checkTreeNode 11 72 13 [3,6,12,1,4,11,7,0,8,2] [] [] t205107 = true := by
  decide +kernel
def t205106 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205106_ok : checkTreeNode 11 72 13 [3,6,0,1,4,11,7,0,8,2] [12] [] t205106 = true := by
  decide +kernel
def t204986 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t204986_ok : checkTreeNode 11 72 13 [4,0,9,1,0,7,12,6,2,3] [] [] t204986 = true := by
  decide +kernel
def t204985 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t204985_ok : checkTreeNode 11 72 13 [4,0,9,1,12,7,0,6,2,3] [] [] t204985 = true := by
  decide +kernel
def t204984 : CertTree := (.branch false t218851 [(4,t218852),(6,t218853)])
theorem t204984_ok : checkTreeNode 11 72 13 [4,12,9,1,0,7,0,6,2,3] [] [] t204984 = true := by
  dsimp only [t204984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218851_ok,t218852_ok,t218853_ok]
  decide +kernel
def t204983 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t204983_ok : checkTreeNode 11 72 13 [4,0,9,1,0,7,0,6,2,3] [12] [] t204983 = true := by
  decide +kernel
def t204982 : CertTree := (.conflictDup 0 2 3 5)
theorem t204982_ok : checkTreeNode 11 72 13 [4,9,0,1,12,7,10,6,2,3] [] [] t204982 = true := by
  decide +kernel
def t204981 : CertTree := (.conflictDup 1 3 6 10)
theorem t204981_ok : checkTreeNode 11 72 13 [4,9,12,1,0,7,10,6,2,3] [] [] t204981 = true := by
  decide +kernel
def t204980 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204980_ok : checkTreeNode 11 72 13 [4,9,0,1,0,7,10,6,2,3] [12] [] t204980 = true := by
  decide +kernel
def t204979 : CertTree := (.conflictDup 4 6 7 10)
theorem t204979_ok : checkTreeNode 11 72 13 [4,7,0,1,9,8,6,12,2,3] [] [] t204979 = true := by
  decide +kernel
def t204978 : CertTree := (.conflictDup 0 3 4 7)
theorem t204978_ok : checkTreeNode 11 72 13 [4,7,12,1,9,8,6,0,2,3] [] [] t204978 = true := by
  decide +kernel
def t204977 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204977_ok : checkTreeNode 11 72 13 [4,7,0,1,9,8,6,0,2,3] [12] [] t204977 = true := by
  decide +kernel
def t204976 : CertTree := (.conflictDup 1 4 7 10)
theorem t204976_ok : checkTreeNode 11 72 13 [4,7,9,1,0,8,6,12,2,3] [] [] t204976 = true := by
  decide +kernel
def t204975 : CertTree := (.conflictDup 0 3 4 6)
theorem t204975_ok : checkTreeNode 11 72 13 [4,7,9,1,12,8,6,0,2,3] [] [] t204975 = true := by
  decide +kernel
def t204974 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t204974_ok : checkTreeNode 11 72 13 [4,7,9,1,0,8,6,0,2,3] [12] [] t204974 = true := by
  decide +kernel
def t204973 : CertTree := (.branch false t218848 [(2,t218849),(5,t218850)])
theorem t204973_ok : checkTreeNode 11 72 13 [4,7,0,1,8,0,6,10,2,3] [] [] t204973 = true := by
  dsimp only [t204973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218848_ok,t218849_ok,t218850_ok]
  decide +kernel
def t204972 : CertTree := (.conflictDup 4 6 6 8)
theorem t204972_ok : checkTreeNode 11 72 13 [4,7,0,1,8,10,6,12,2,3] [] [] t204972 = true := by
  decide +kernel
def t204971 : CertTree := (.conflictDup 0 4 4 7)
theorem t204971_ok : checkTreeNode 11 72 13 [4,7,12,1,8,10,6,0,2,3] [] [] t204971 = true := by
  decide +kernel
def t204970 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204970_ok : checkTreeNode 11 72 13 [4,7,0,1,8,10,6,0,2,3] [12] [] t204970 = true := by
  decide +kernel
def t180036 : CertTree := (.conflictDup 5 7 7 10)
theorem t180036_ok : checkTreeNode 11 72 12 [3,10,0,1,4,11,6,8,7,2] [] [] t180036 = true := by
  decide +kernel
def t180035 : CertTree := (.conflictDup 1 3 6 9)
theorem t180035_ok : checkTreeNode 11 72 12 [3,10,11,1,4,0,6,8,7,2] [] [] t180035 = true := by
  decide +kernel
def t180034 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180034_ok : checkTreeNode 11 72 12 [3,10,0,1,4,0,6,8,7,2] [11] [] t180034 = true := by
  decide +kernel
def t180033 : CertTree := (.branch false t205121 [(2,t205122),(5,t205123)])
theorem t180033_ok : checkTreeNode 11 72 12 [3,8,0,1,4,0,6,10,7,2] [] [] t180033 = true := by
  dsimp only [t180033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205121_ok,t205122_ok,t205123_ok]
  decide +kernel
def t180032 : CertTree := (.branch false t205118 [(2,t205119),(7,t205120)])
theorem t180032_ok : checkTreeNode 11 72 12 [3,8,0,1,4,10,6,0,7,2] [] [] t180032 = true := by
  dsimp only [t180032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205118_ok,t205119_ok,t205120_ok]
  decide +kernel
def t180031 : CertTree := (.conflictDup 5 7 7 10)
theorem t180031_ok : checkTreeNode 11 72 12 [3,9,0,1,4,11,6,7,8,2] [] [] t180031 = true := by
  decide +kernel
def t180030 : CertTree := (.conflictDup 0 3 6 10)
theorem t180030_ok : checkTreeNode 11 72 12 [3,9,11,1,4,0,6,7,8,2] [] [] t180030 = true := by
  decide +kernel
def t180029 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180029_ok : checkTreeNode 11 72 12 [3,9,0,1,4,0,6,7,8,2] [11] [] t180029 = true := by
  decide +kernel
def t180028 : CertTree := (.branch false t205115 [(2,t205116),(5,t205117)])
theorem t180028_ok : checkTreeNode 11 72 12 [3,7,0,1,4,0,6,8,9,2] [] [] t180028 = true := by
  dsimp only [t180028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205115_ok,t205116_ok,t205117_ok]
  decide +kernel
def t180027 : CertTree := (.branch false t205112 [(2,t205113),(5,t205114)])
theorem t180027_ok : checkTreeNode 11 72 12 [3,6,0,1,4,0,11,7,8,2] [] [] t180027 = true := by
  dsimp only [t180027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205112_ok,t205113_ok,t205114_ok]
  decide +kernel
def t180026 : CertTree := (.conflictDup 4 6 7 9)
theorem t180026_ok : checkTreeNode 11 72 12 [3,6,0,1,4,11,0,7,8,2] [] [] t180026 = true := by
  decide +kernel
def t180025 : CertTree := (.conflictDup 1 3 7 10)
theorem t180025_ok : checkTreeNode 11 72 12 [3,6,11,1,4,0,0,7,8,2] [] [] t180025 = true := by
  decide +kernel
def t180024 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t180024_ok : checkTreeNode 11 72 12 [3,6,0,1,4,0,0,7,8,2] [11] [] t180024 = true := by
  decide +kernel
def t180023 : CertTree := (.conflictDup 5 7 7 10)
theorem t180023_ok : checkTreeNode 11 72 12 [3,6,0,1,4,11,8,7,10,2] [] [] t180023 = true := by
  decide +kernel
def t180022 : CertTree := (.conflictDup 2 4 8 10)
theorem t180022_ok : checkTreeNode 11 72 12 [3,6,11,1,4,0,8,7,10,2] [] [] t180022 = true := by
  decide +kernel
def t180021 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180021_ok : checkTreeNode 11 72 12 [3,6,0,1,4,0,8,7,10,2] [11] [] t180021 = true := by
  decide +kernel
def t180020 : CertTree := (.branch false t205109 [(2,t205110),(5,t205111)])
theorem t180020_ok : checkTreeNode 11 72 12 [3,6,0,1,4,0,7,11,8,2] [] [] t180020 = true := by
  dsimp only [t180020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205109_ok,t205110_ok,t205111_ok]
  decide +kernel
def t180019 : CertTree := (.branch false t205106 [(2,t205107),(7,t205108)])
theorem t180019_ok : checkTreeNode 11 72 12 [3,6,0,1,4,11,7,0,8,2] [] [] t180019 = true := by
  dsimp only [t180019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205106_ok,t205107_ok,t205108_ok]
  decide +kernel
def t180018 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t180018_ok : checkTreeNode 11 72 12 [3,6,11,1,4,0,7,0,8,2] [] [] t180018 = true := by
  decide +kernel
def t180017 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180017_ok : checkTreeNode 11 72 12 [3,6,0,1,4,0,7,0,8,2] [11] [] t180017 = true := by
  decide +kernel
def t180016 : CertTree := (.conflictDup 5 7 7 9)
theorem t180016_ok : checkTreeNode 11 72 12 [3,6,0,1,4,11,7,8,10,2] [] [] t180016 = true := by
  decide +kernel
def t180015 : CertTree := (.conflictDup 2 4 8 10)
theorem t180015_ok : checkTreeNode 11 72 12 [3,6,11,1,4,0,7,8,10,2] [] [] t180015 = true := by
  decide +kernel
def t180014 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180014_ok : checkTreeNode 11 72 12 [3,6,0,1,4,0,7,8,10,2] [11] [] t180014 = true := by
  decide +kernel
def t179868 : CertTree := (.branch false t204983 [(1,t204984),(4,t204985),(6,t204986)])
theorem t179868_ok : checkTreeNode 11 72 12 [4,0,9,1,0,7,0,6,2,3] [] [] t179868 = true := by
  dsimp only [t179868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204983_ok,t204984_ok,t204985_ok,t204986_ok]
  decide +kernel
def t179867 : CertTree := (.branch false t204980 [(2,t204981),(4,t204982)])
theorem t179867_ok : checkTreeNode 11 72 12 [4,9,0,1,0,7,10,6,2,3] [] [] t179867 = true := by
  dsimp only [t179867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204980_ok,t204981_ok,t204982_ok]
  decide +kernel
def t179866 : CertTree := (.conflictDup 3 6 7 10)
theorem t179866_ok : checkTreeNode 11 72 12 [4,10,0,1,8,7,6,11,2,3] [] [] t179866 = true := by
  decide +kernel
def t179865 : CertTree := (.conflictDup 1 3 4 7)
theorem t179865_ok : checkTreeNode 11 72 12 [4,10,11,1,8,7,6,0,2,3] [] [] t179865 = true := by
  decide +kernel
def t179864 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179864_ok : checkTreeNode 11 72 12 [4,10,0,1,8,7,6,0,2,3] [11] [] t179864 = true := by
  decide +kernel
def t179863 : CertTree := (.conflictDup 5 7 7 9)
theorem t179863_ok : checkTreeNode 11 72 12 [4,10,8,1,0,7,6,11,2,3] [] [] t179863 = true := by
  decide +kernel
def t179862 : CertTree := (.conflictDup 1 3 4 6)
theorem t179862_ok : checkTreeNode 11 72 12 [4,10,8,1,11,7,6,0,2,3] [] [] t179862 = true := by
  decide +kernel
def t179861 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179861_ok : checkTreeNode 11 72 12 [4,10,8,1,0,7,6,0,2,3] [11] [] t179861 = true := by
  decide +kernel
def t179860 : CertTree := (.conflictDup 4 6 7 10)
theorem t179860_ok : checkTreeNode 11 72 12 [4,8,0,1,9,7,6,11,2,3] [] [] t179860 = true := by
  decide +kernel
def t179859 : CertTree := (.conflictDup 0 3 3 7)
theorem t179859_ok : checkTreeNode 11 72 12 [4,8,11,1,9,7,6,0,2,3] [] [] t179859 = true := by
  decide +kernel
def t179858 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179858_ok : checkTreeNode 11 72 12 [4,8,0,1,9,7,6,0,2,3] [11] [] t179858 = true := by
  decide +kernel
def t179857 : CertTree := (.conflictDup 5 7 7 9)
theorem t179857_ok : checkTreeNode 11 72 12 [4,8,9,1,0,7,6,11,2,3] [] [] t179857 = true := by
  decide +kernel
def t179856 : CertTree := (.conflictDup 1 4 4 6)
theorem t179856_ok : checkTreeNode 11 72 12 [4,8,9,1,11,7,6,0,2,3] [] [] t179856 = true := by
  decide +kernel
def t179855 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179855_ok : checkTreeNode 11 72 12 [4,8,9,1,0,7,6,0,2,3] [11] [] t179855 = true := by
  decide +kernel
def t179854 : CertTree := (.conflictDup 4 6 7 10)
theorem t179854_ok : checkTreeNode 11 72 12 [4,10,0,1,7,9,6,11,2,3] [] [] t179854 = true := by
  decide +kernel
def t179853 : CertTree := (.conflictDup 1 4 4 7)
theorem t179853_ok : checkTreeNode 11 72 12 [4,10,11,1,7,9,6,0,2,3] [] [] t179853 = true := by
  decide +kernel
def t179852 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179852_ok : checkTreeNode 11 72 12 [4,10,0,1,7,9,6,0,2,3] [11] [] t179852 = true := by
  decide +kernel
def t179851 : CertTree := (.conflictDup 2 5 6 8)
theorem t179851_ok : checkTreeNode 11 72 12 [4,0,9,1,7,0,6,11,2,3] [] [] t179851 = true := by
  decide +kernel
def t179850 : CertTree := (.conflictDup 2 5 5 7)
theorem t179850_ok : checkTreeNode 11 72 12 [4,0,9,1,7,11,6,0,2,3] [] [] t179850 = true := by
  decide +kernel
def t179849 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t179849_ok : checkTreeNode 11 72 12 [4,11,9,1,7,0,6,0,2,3] [] [] t179849 = true := by
  decide +kernel
def t179848 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t179848_ok : checkTreeNode 11 72 12 [4,0,9,1,7,0,6,0,2,3] [11] [] t179848 = true := by
  decide +kernel
def t179847 : CertTree := (.conflictDup 4 6 6 9)
theorem t179847_ok : checkTreeNode 11 72 12 [4,9,0,1,7,11,6,10,2,3] [] [] t179847 = true := by
  decide +kernel
def t179846 : CertTree := (.conflictDup 2 4 7 9)
theorem t179846_ok : checkTreeNode 11 72 12 [4,9,11,1,7,0,6,10,2,3] [] [] t179846 = true := by
  decide +kernel
def t179845 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179845_ok : checkTreeNode 11 72 12 [4,9,0,1,7,0,6,10,2,3] [11] [] t179845 = true := by
  decide +kernel
def t179844 : CertTree := (.conflictDup 5 7 7 10)
theorem t179844_ok : checkTreeNode 11 72 12 [4,9,0,1,7,10,6,11,2,3] [] [] t179844 = true := by
  decide +kernel
def t179843 : CertTree := (.conflictDup 0 3 3 7)
theorem t179843_ok : checkTreeNode 11 72 12 [4,9,11,1,7,10,6,0,2,3] [] [] t179843 = true := by
  decide +kernel
def t179842 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179842_ok : checkTreeNode 11 72 12 [4,9,0,1,7,10,6,0,2,3] [11] [] t179842 = true := by
  decide +kernel
def t179841 : CertTree := (.conflictDup 0 4 6 10)
theorem t179841_ok : checkTreeNode 11 72 12 [4,10,7,1,0,9,6,11,2,3] [] [] t179841 = true := by
  decide +kernel
def t179840 : CertTree := (.conflictDup 0 3 3 6)
theorem t179840_ok : checkTreeNode 11 72 12 [4,10,7,1,11,9,6,0,2,3] [] [] t179840 = true := by
  decide +kernel
def t179839 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179839_ok : checkTreeNode 11 72 12 [4,10,7,1,0,9,6,0,2,3] [11] [] t179839 = true := by
  decide +kernel
def t179838 : CertTree := (.conflictDup 2 5 6 8)
theorem t179838_ok : checkTreeNode 11 72 12 [4,0,7,1,9,0,6,11,2,3] [] [] t179838 = true := by
  decide +kernel
def t179837 : CertTree := (.conflictDup 2 5 5 7)
theorem t179837_ok : checkTreeNode 11 72 12 [4,0,7,1,9,11,6,0,2,3] [] [] t179837 = true := by
  decide +kernel
def t179836 : CertTree := (.dual 10002 [(1111,p 0x54a41c78e62873103186),(556,p 0x2a520e3c63143188)] [])
theorem t179836_ok : checkTreeNode 11 72 12 [4,11,7,1,9,0,6,0,2,3] [] [] t179836 = true := by
  decide +kernel
def t179835 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t179835_ok : checkTreeNode 11 72 12 [4,0,7,1,9,0,6,0,2,3] [11] [] t179835 = true := by
  decide +kernel
def t179834 : CertTree := (.branch false t204977 [(2,t204978),(7,t204979)])
theorem t179834_ok : checkTreeNode 11 72 12 [4,7,0,1,9,8,6,0,2,3] [] [] t179834 = true := by
  dsimp only [t179834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204977_ok,t204978_ok,t204979_ok]
  decide +kernel
def t179833 : CertTree := (.branch false t204974 [(4,t204975),(7,t204976)])
theorem t179833_ok : checkTreeNode 11 72 12 [4,7,9,1,0,8,6,0,2,3] [] [] t179833 = true := by
  dsimp only [t179833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204974_ok,t204975_ok,t204976_ok]
  decide +kernel
def t179832 : CertTree := (.advance 7 9 t204973)
theorem t179832_ok : checkTreeNode 11 72 12 [4,7,0,1,8,0,6,10,2,3] [] [] t179832 = true := by
  dsimp only [t179832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204973_ok]
  decide +kernel
def t179831 : CertTree := (.branch false t204970 [(2,t204971),(7,t204972)])
theorem t179831_ok : checkTreeNode 11 72 12 [4,7,0,1,8,10,6,0,2,3] [] [] t179831 = true := by
  dsimp only [t179831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204970_ok,t204971_ok,t204972_ok]
  decide +kernel
def t146339 : CertTree := (.conflictDup 3 6 7 9)
theorem t146339_ok : checkTreeNode 11 72 11 [3,0,0,1,4,10,6,8,7,2] [] [] t146339 = true := by
  decide +kernel
def t146338 : CertTree := (.conflictDup 2 5 7 9)
theorem t146338_ok : checkTreeNode 11 72 11 [3,0,10,1,4,0,6,8,7,2] [] [] t146338 = true := by
  decide +kernel
def t146337 : CertTree := (.branch false t180034 [(2,t180035),(5,t180036)])
theorem t146337_ok : checkTreeNode 11 72 11 [3,10,0,1,4,0,6,8,7,2] [] [] t146337 = true := by
  dsimp only [t146337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180034_ok,t180035_ok,t180036_ok]
  decide +kernel
def t146336 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t146336_ok : checkTreeNode 11 72 11 [3,0,0,1,4,0,6,8,7,2] [10] [] t146336 = true := by
  decide +kernel
def t146335 : CertTree := (.advance 0 2 t180033)
theorem t146335_ok : checkTreeNode 11 72 11 [3,8,0,1,4,0,6,10,7,2] [] [] t146335 = true := by
  dsimp only [t146335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180033_ok]
  decide +kernel
def t146334 : CertTree := (.advance 0 2 t180032)
theorem t146334_ok : checkTreeNode 11 72 11 [3,8,0,1,4,10,6,0,7,2] [] [] t146334 = true := by
  dsimp only [t146334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180032_ok]
  decide +kernel
def t146333 : CertTree := (.conflictDup 0 2 2 4)
theorem t146333_ok : checkTreeNode 11 72 11 [3,8,10,1,4,0,6,0,7,2] [] [] t146333 = true := by
  decide +kernel
def t146332 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146332_ok : checkTreeNode 11 72 11 [3,8,0,1,4,0,6,0,7,2] [10] [] t146332 = true := by
  decide +kernel
def t146331 : CertTree := (.branch false t180029 [(2,t180030),(5,t180031)])
theorem t146331_ok : checkTreeNode 11 72 11 [3,9,0,1,4,0,6,7,8,2] [] [] t146331 = true := by
  dsimp only [t146331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180029_ok,t180030_ok,t180031_ok]
  decide +kernel
def t146330 : CertTree := (.advance 8 10 t180028)
theorem t146330_ok : checkTreeNode 11 72 11 [3,7,0,1,4,0,6,8,9,2] [] [] t146330 = true := by
  dsimp only [t146330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180028_ok]
  decide +kernel
def t146329 : CertTree := (.branch false t180024 [(2,t180025),(5,t180026),(6,t180027)])
theorem t146329_ok : checkTreeNode 11 72 11 [3,6,0,1,4,0,0,7,8,2] [] [] t146329 = true := by
  dsimp only [t146329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180024_ok,t180025_ok,t180026_ok,t180027_ok]
  decide +kernel
def t146328 : CertTree := (.branch false t180021 [(2,t180022),(5,t180023)])
theorem t146328_ok : checkTreeNode 11 72 11 [3,6,0,1,4,0,8,7,10,2] [] [] t146328 = true := by
  dsimp only [t146328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180021_ok,t180022_ok,t180023_ok]
  decide +kernel
def t146327 : CertTree := (.conflictDup 3 6 6 8)
theorem t146327_ok : checkTreeNode 11 72 11 [3,6,0,1,4,10,8,7,0,2] [] [] t146327 = true := by
  decide +kernel
def t146326 : CertTree := (.conflictDup 2 5 6 8)
theorem t146326_ok : checkTreeNode 11 72 11 [3,6,10,1,4,0,8,7,0,2] [] [] t146326 = true := by
  decide +kernel
def t146325 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t146325_ok : checkTreeNode 11 72 11 [3,6,0,1,4,0,8,7,0,2] [10] [] t146325 = true := by
  decide +kernel
def t146324 : CertTree := (.conflictDup 4 6 8 10)
theorem t146324_ok : checkTreeNode 11 72 11 [3,6,0,1,4,8,0,7,10,2] [] [] t146324 = true := by
  decide +kernel
def t146323 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(2,p 0x5252)] [])
theorem t146323_ok : checkTreeNode 11 72 11 [3,6,0,1,4,8,10,7,0,2] [] [] t146323 = true := by
  decide +kernel
def t146322 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t146322_ok : checkTreeNode 11 72 11 [3,6,10,1,4,8,0,7,0,2] [] [] t146322 = true := by
  decide +kernel
def t146321 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146321_ok : checkTreeNode 11 72 11 [3,6,0,1,4,8,0,7,0,2] [10] [] t146321 = true := by
  decide +kernel
def t146320 : CertTree := (.branch false t180017 [(2,t180018),(5,t180019),(7,t180020)])
theorem t146320_ok : checkTreeNode 11 72 11 [3,6,0,1,4,0,7,0,8,2] [] [] t146320 = true := by
  dsimp only [t146320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180017_ok,t180018_ok,t180019_ok,t180020_ok]
  decide +kernel
def t146319 : CertTree := (.branch false t180014 [(2,t180015),(5,t180016)])
theorem t146319_ok : checkTreeNode 11 72 11 [3,6,0,1,4,0,7,8,10,2] [] [] t146319 = true := by
  dsimp only [t146319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180014_ok,t180015_ok,t180016_ok]
  decide +kernel
def t146318 : CertTree := (.conflictDup 3 6 6 8)
theorem t146318_ok : checkTreeNode 11 72 11 [3,6,0,1,4,10,7,8,0,2] [] [] t146318 = true := by
  decide +kernel
def t146317 : CertTree := (.conflictDup 2 5 6 8)
theorem t146317_ok : checkTreeNode 11 72 11 [3,6,10,1,4,0,7,8,0,2] [] [] t146317 = true := by
  decide +kernel
def t146316 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t146316_ok : checkTreeNode 11 72 11 [3,6,0,1,4,0,7,8,0,2] [10] [] t146316 = true := by
  decide +kernel
def t146151 : CertTree := (.advance 7 10 t179868)
theorem t146151_ok : checkTreeNode 11 72 11 [4,0,9,1,0,7,0,6,2,3] [] [] t146151 = true := by
  dsimp only [t146151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179868_ok]
  decide +kernel
def t146150 : CertTree := (.advance 7 10 t179867)
theorem t146150_ok : checkTreeNode 11 72 11 [4,9,0,1,0,7,10,6,2,3] [] [] t146150 = true := by
  dsimp only [t146150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179867_ok]
  decide +kernel
def t146149 : CertTree := (.conflictDup 3 5 7 10)
theorem t146149_ok : checkTreeNode 11 72 11 [4,9,0,1,10,7,0,6,2,3] [] [] t146149 = true := by
  decide +kernel
def t146148 : CertTree := (.conflictDup 2 4 7 10)
theorem t146148_ok : checkTreeNode 11 72 11 [4,9,10,1,0,7,0,6,2,3] [] [] t146148 = true := by
  decide +kernel
def t146147 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t146147_ok : checkTreeNode 11 72 11 [4,9,0,1,0,7,0,6,2,3] [10] [] t146147 = true := by
  decide +kernel
def t146146 : CertTree := (.conflictDup 4 6 7 10)
theorem t146146_ok : checkTreeNode 11 72 11 [4,0,0,1,8,7,6,10,2,3] [] [] t146146 = true := by
  decide +kernel
def t146145 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146145_ok : checkTreeNode 11 72 11 [4,0,10,1,8,7,6,0,2,3] [] [] t146145 = true := by
  decide +kernel
def t146144 : CertTree := (.branch false t179864 [(2,t179865),(7,t179866)])
theorem t146144_ok : checkTreeNode 11 72 11 [4,10,0,1,8,7,6,0,2,3] [] [] t146144 = true := by
  dsimp only [t146144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179864_ok,t179865_ok,t179866_ok]
  decide +kernel
def t146143 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146143_ok : checkTreeNode 11 72 11 [4,0,0,1,8,7,6,0,2,3] [10] [] t146143 = true := by
  decide +kernel
def t146142 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t146142_ok : checkTreeNode 11 72 11 [4,0,8,1,0,7,6,10,2,3] [] [] t146142 = true := by
  decide +kernel
def t146141 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146141_ok : checkTreeNode 11 72 11 [4,0,8,1,10,7,6,0,2,3] [] [] t146141 = true := by
  decide +kernel
def t146140 : CertTree := (.branch false t179861 [(4,t179862),(7,t179863)])
theorem t146140_ok : checkTreeNode 11 72 11 [4,10,8,1,0,7,6,0,2,3] [] [] t146140 = true := by
  dsimp only [t146140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179861_ok,t179862_ok,t179863_ok]
  decide +kernel
def t146139 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146139_ok : checkTreeNode 11 72 11 [4,0,8,1,0,7,6,0,2,3] [10] [] t146139 = true := by
  decide +kernel
def t146138 : CertTree := (.branch false t179858 [(2,t179859),(7,t179860)])
theorem t146138_ok : checkTreeNode 11 72 11 [4,8,0,1,9,7,6,0,2,3] [] [] t146138 = true := by
  dsimp only [t146138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179858_ok,t179859_ok,t179860_ok]
  decide +kernel
def t146137 : CertTree := (.branch false t179855 [(4,t179856),(7,t179857)])
theorem t146137_ok : checkTreeNode 11 72 11 [4,8,9,1,0,7,6,0,2,3] [] [] t146137 = true := by
  dsimp only [t146137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179855_ok,t179856_ok,t179857_ok]
  decide +kernel
def t146136 : CertTree := (.conflictDup 4 6 6 9)
theorem t146136_ok : checkTreeNode 11 72 11 [4,0,0,1,7,10,6,9,2,3] [] [] t146136 = true := by
  decide +kernel
def t146135 : CertTree := (.conflictDup 2 4 7 9)
theorem t146135_ok : checkTreeNode 11 72 11 [4,0,10,1,7,0,6,9,2,3] [] [] t146135 = true := by
  decide +kernel
def t146134 : CertTree := (.conflictDup 0 2 7 10)
theorem t146134_ok : checkTreeNode 11 72 11 [4,10,0,1,7,0,6,9,2,3] [] [] t146134 = true := by
  decide +kernel
def t146133 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t146133_ok : checkTreeNode 11 72 11 [4,0,0,1,7,0,6,9,2,3] [10] [] t146133 = true := by
  decide +kernel
def t146132 : CertTree := (.conflictDup 5 7 7 10)
theorem t146132_ok : checkTreeNode 11 72 11 [4,0,0,1,7,9,6,10,2,3] [] [] t146132 = true := by
  decide +kernel
def t146131 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146131_ok : checkTreeNode 11 72 11 [4,0,10,1,7,9,6,0,2,3] [] [] t146131 = true := by
  decide +kernel
def t146130 : CertTree := (.branch false t179852 [(2,t179853),(7,t179854)])
theorem t146130_ok : checkTreeNode 11 72 11 [4,10,0,1,7,9,6,0,2,3] [] [] t146130 = true := by
  dsimp only [t146130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179852_ok,t179853_ok,t179854_ok]
  decide +kernel
def t146129 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146129_ok : checkTreeNode 11 72 11 [4,0,0,1,7,9,6,0,2,3] [10] [] t146129 = true := by
  decide +kernel
def t146128 : CertTree := (.branch false t179848 [(1,t179849),(5,t179850),(7,t179851)])
theorem t146128_ok : checkTreeNode 11 72 11 [4,0,9,1,7,0,6,0,2,3] [] [] t146128 = true := by
  dsimp only [t146128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179848_ok,t179849_ok,t179850_ok,t179851_ok]
  decide +kernel
def t146127 : CertTree := (.branch false t179845 [(2,t179846),(5,t179847)])
theorem t146127_ok : checkTreeNode 11 72 11 [4,9,0,1,7,0,6,10,2,3] [] [] t146127 = true := by
  dsimp only [t146127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179845_ok,t179846_ok,t179847_ok]
  decide +kernel
def t146126 : CertTree := (.branch false t179842 [(2,t179843),(7,t179844)])
theorem t146126_ok : checkTreeNode 11 72 11 [4,9,0,1,7,10,6,0,2,3] [] [] t146126 = true := by
  dsimp only [t146126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179842_ok,t179843_ok,t179844_ok]
  decide +kernel
def t146125 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t146125_ok : checkTreeNode 11 72 11 [4,9,10,1,7,0,6,0,2,3] [] [] t146125 = true := by
  decide +kernel
def t146124 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146124_ok : checkTreeNode 11 72 11 [4,9,0,1,7,0,6,0,2,3] [10] [] t146124 = true := by
  decide +kernel
def t146123 : CertTree := (.conflictDup 5 7 7 10)
theorem t146123_ok : checkTreeNode 11 72 11 [4,0,7,1,0,9,6,10,2,3] [] [] t146123 = true := by
  decide +kernel
def t146122 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146122_ok : checkTreeNode 11 72 11 [4,0,7,1,10,9,6,0,2,3] [] [] t146122 = true := by
  decide +kernel
def t146121 : CertTree := (.branch false t179839 [(4,t179840),(7,t179841)])
theorem t146121_ok : checkTreeNode 11 72 11 [4,10,7,1,0,9,6,0,2,3] [] [] t146121 = true := by
  dsimp only [t146121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179839_ok,t179840_ok,t179841_ok]
  decide +kernel
def t146120 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146120_ok : checkTreeNode 11 72 11 [4,0,7,1,0,9,6,0,2,3] [10] [] t146120 = true := by
  decide +kernel
def t146119 : CertTree := (.branch false t179835 [(1,t179836),(5,t179837),(7,t179838)])
theorem t146119_ok : checkTreeNode 11 72 11 [4,0,7,1,9,0,6,0,2,3] [] [] t146119 = true := by
  dsimp only [t146119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179835_ok,t179836_ok,t179837_ok,t179838_ok]
  decide +kernel
def t146118 : CertTree := (.conflictDup 0 4 6 10)
theorem t146118_ok : checkTreeNode 11 72 11 [4,9,7,1,0,0,6,10,2,3] [] [] t146118 = true := by
  decide +kernel
def t146117 : CertTree := (.conflictDup 1 3 5 7)
theorem t146117_ok : checkTreeNode 11 72 11 [4,9,7,1,0,10,6,0,2,3] [] [] t146117 = true := by
  decide +kernel
def t146116 : CertTree := (.dual 10002 [(1111,p 0x54a41c78e62873103186),(556,p 0x2a520e3c63143188)] [])
theorem t146116_ok : checkTreeNode 11 72 11 [4,9,7,1,10,0,6,0,2,3] [] [] t146116 = true := by
  decide +kernel
def t146115 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t146115_ok : checkTreeNode 11 72 11 [4,9,7,1,0,0,6,0,2,3] [10] [] t146115 = true := by
  decide +kernel
def t146114 : CertTree := (.advance 0 2 t179834)
theorem t146114_ok : checkTreeNode 11 72 11 [4,7,0,1,9,8,6,0,2,3] [] [] t146114 = true := by
  dsimp only [t146114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179834_ok]
  decide +kernel
def t146113 : CertTree := (.advance 0 2 t179833)
theorem t146113_ok : checkTreeNode 11 72 11 [4,7,9,1,0,8,6,0,2,3] [] [] t146113 = true := by
  dsimp only [t146113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179833_ok]
  decide +kernel
def t146112 : CertTree := (.advance 0 2 t179832)
theorem t146112_ok : checkTreeNode 11 72 11 [4,7,0,1,8,0,6,10,2,3] [] [] t146112 = true := by
  dsimp only [t146112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179832_ok]
  decide +kernel
def t146111 : CertTree := (.advance 0 2 t179831)
theorem t146111_ok : checkTreeNode 11 72 11 [4,7,0,1,8,10,6,0,2,3] [] [] t146111 = true := by
  dsimp only [t146111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179831_ok]
  decide +kernel
def t146110 : CertTree := (.conflictDup 0 2 2 4)
theorem t146110_ok : checkTreeNode 11 72 11 [4,7,10,1,8,0,6,0,2,3] [] [] t146110 = true := by
  decide +kernel
def t146109 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146109_ok : checkTreeNode 11 72 11 [4,7,0,1,8,0,6,0,2,3] [10] [] t146109 = true := by
  decide +kernel
def t146108 : CertTree := (.conflictDup 1 3 7 10)
theorem t146108_ok : checkTreeNode 11 72 11 [4,7,8,1,0,0,6,10,2,3] [] [] t146108 = true := by
  decide +kernel
def t146107 : CertTree := (.conflictDup 1 4 5 7)
theorem t146107_ok : checkTreeNode 11 72 11 [4,7,8,1,0,10,6,0,2,3] [] [] t146107 = true := by
  decide +kernel
def t146106 : CertTree := (.conflictDup 0 2 3 5)
theorem t146106_ok : checkTreeNode 11 72 11 [4,7,8,1,10,0,6,0,2,3] [] [] t146106 = true := by
  decide +kernel
def t146105 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t146105_ok : checkTreeNode 11 72 11 [4,7,8,1,0,0,6,0,2,3] [10] [] t146105 = true := by
  decide +kernel
def t107166 : CertTree := (.branch false t146336 [(1,t146337),(2,t146338),(5,t146339)])
theorem t107166_ok : checkTreeNode 11 72 10 [3,0,0,1,4,0,6,8,7,2] [] [] t107166 = true := by
  dsimp only [t107166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146336_ok,t146337_ok,t146338_ok,t146339_ok]
  decide +kernel
def t107165 : CertTree := (.branch false t146332 [(2,t146333),(5,t146334),(7,t146335)])
theorem t107165_ok : checkTreeNode 11 72 10 [3,8,0,1,4,0,6,0,7,2] [] [] t107165 = true := by
  dsimp only [t107165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146332_ok,t146333_ok,t146334_ok,t146335_ok]
  decide +kernel
def t107164 : CertTree := (.conflictDup 5 7 7 9)
theorem t107164_ok : checkTreeNode 11 72 10 [3,0,0,1,4,9,6,7,8,2] [] [] t107164 = true := by
  decide +kernel
def t107163 : CertTree := (.conflictDup 2 4 8 10)
theorem t107163_ok : checkTreeNode 11 72 10 [3,0,9,1,4,0,6,7,8,2] [] [] t107163 = true := by
  decide +kernel
def t107162 : CertTree := (.advance 8 10 t146331)
theorem t107162_ok : checkTreeNode 11 72 10 [3,9,0,1,4,0,6,7,8,2] [] [] t107162 = true := by
  dsimp only [t107162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146331_ok]
  decide +kernel
def t107161 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t107161_ok : checkTreeNode 11 72 10 [3,0,0,1,4,0,6,7,8,2] [9] [] t107161 = true := by
  decide +kernel
def t107160 : CertTree := (.conflictDup 0 2 8 10)
theorem t107160_ok : checkTreeNode 11 72 10 [3,8,0,1,4,0,6,7,9,2] [] [] t107160 = true := by
  decide +kernel
def t107159 : CertTree := (.conflictDup 4 6 6 8)
theorem t107159_ok : checkTreeNode 11 72 10 [3,8,0,1,4,9,6,7,0,2] [] [] t107159 = true := by
  decide +kernel
def t107158 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t107158_ok : checkTreeNode 11 72 10 [3,8,9,1,4,0,6,7,0,2] [] [] t107158 = true := by
  decide +kernel
def t107157 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t107157_ok : checkTreeNode 11 72 10 [3,8,0,1,4,0,6,7,0,2] [9] [] t107157 = true := by
  decide +kernel
def t107156 : CertTree := (.advance 0 2 t146330)
theorem t107156_ok : checkTreeNode 11 72 10 [3,7,0,1,4,0,6,8,9,2] [] [] t107156 = true := by
  dsimp only [t107156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146330_ok]
  decide +kernel
def t107155 : CertTree := (.conflictDup 3 6 6 8)
theorem t107155_ok : checkTreeNode 11 72 10 [3,7,0,1,4,9,6,8,0,2] [] [] t107155 = true := by
  decide +kernel
def t107154 : CertTree := (.conflictDup 2 5 6 8)
theorem t107154_ok : checkTreeNode 11 72 10 [3,7,9,1,4,0,6,8,0,2] [] [] t107154 = true := by
  decide +kernel
def t107153 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t107153_ok : checkTreeNode 11 72 10 [3,7,0,1,4,0,6,8,0,2] [9] [] t107153 = true := by
  decide +kernel
def t107152 : CertTree := (.advance 8 10 t146329)
theorem t107152_ok : checkTreeNode 11 72 10 [3,6,0,1,4,0,0,7,8,2] [] [] t107152 = true := by
  dsimp only [t107152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146329_ok]
  decide +kernel
def t107151 : CertTree := (.branch false t146325 [(2,t146326),(5,t146327),(8,t146328)])
theorem t107151_ok : checkTreeNode 11 72 10 [3,6,0,1,4,0,8,7,0,2] [] [] t107151 = true := by
  dsimp only [t107151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146325_ok,t146326_ok,t146327_ok,t146328_ok]
  decide +kernel
def t107150 : CertTree := (.branch false t146321 [(2,t146322),(6,t146323),(8,t146324)])
theorem t107150_ok : checkTreeNode 11 72 10 [3,6,0,1,4,8,0,7,0,2] [] [] t107150 = true := by
  dsimp only [t107150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146321_ok,t146322_ok,t146323_ok,t146324_ok]
  decide +kernel
def t107149 : CertTree := (.advance 8 10 t146320)
theorem t107149_ok : checkTreeNode 11 72 10 [3,6,0,1,4,0,7,0,8,2] [] [] t107149 = true := by
  dsimp only [t107149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146320_ok]
  decide +kernel
def t107148 : CertTree := (.branch false t146316 [(2,t146317),(5,t146318),(8,t146319)])
theorem t107148_ok : checkTreeNode 11 72 10 [3,6,0,1,4,0,7,8,0,2] [] [] t107148 = true := by
  dsimp only [t107148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146316_ok,t146317_ok,t146318_ok,t146319_ok]
  decide +kernel
def t106994 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082)] [])
theorem t106994_ok : checkTreeNode 11 72 10 [4,0,0,1,0,7,9,6,2,3] [] [] t106994 = true := by
  decide +kernel
def t106993 : CertTree := (.dual 4 [(1,p 0x44739848a1082),(1,p 0x739c48a1082)] [])
theorem t106993_ok : checkTreeNode 11 72 10 [4,0,0,1,9,7,0,6,2,3] [] [] t106993 = true := by
  decide +kernel
def t106992 : CertTree := (.advance 2 4 t146151)
theorem t106992_ok : checkTreeNode 11 72 10 [4,0,9,1,0,7,0,6,2,3] [] [] t106992 = true := by
  dsimp only [t106992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146151_ok]
  decide +kernel
def t106991 : CertTree := (.branch false t146147 [(2,t146148),(4,t146149),(6,t146150)])
theorem t106991_ok : checkTreeNode 11 72 10 [4,9,0,1,0,7,0,6,2,3] [] [] t106991 = true := by
  dsimp only [t106991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146147_ok,t146148_ok,t146149_ok,t146150_ok]
  decide +kernel
def t106990 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t106990_ok : checkTreeNode 11 72 10 [4,0,0,1,0,7,0,6,2,3] [9] [] t106990 = true := by
  decide +kernel
def t106989 : CertTree := (.branch false t146143 [(1,t146144),(2,t146145),(7,t146146)])
theorem t106989_ok : checkTreeNode 11 72 10 [4,0,0,1,8,7,6,0,2,3] [] [] t106989 = true := by
  dsimp only [t106989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146143_ok,t146144_ok,t146145_ok,t146146_ok]
  decide +kernel
def t106988 : CertTree := (.branch false t146139 [(1,t146140),(4,t146141),(7,t146142)])
theorem t106988_ok : checkTreeNode 11 72 10 [4,0,8,1,0,7,6,0,2,3] [] [] t106988 = true := by
  dsimp only [t106988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146139_ok,t146140_ok,t146141_ok,t146142_ok]
  decide +kernel
def t106987 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106987_ok : checkTreeNode 11 72 10 [4,8,0,1,0,7,6,9,2,3] [] [] t106987 = true := by
  decide +kernel
def t106986 : CertTree := (.advance 3 5 t146138)
theorem t106986_ok : checkTreeNode 11 72 10 [4,8,0,1,9,7,6,0,2,3] [] [] t106986 = true := by
  dsimp only [t106986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146138_ok]
  decide +kernel
def t106985 : CertTree := (.advance 2 4 t146137)
theorem t106985_ok : checkTreeNode 11 72 10 [4,8,9,1,0,7,6,0,2,3] [] [] t106985 = true := by
  dsimp only [t106985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146137_ok]
  decide +kernel
def t106984 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106984_ok : checkTreeNode 11 72 10 [4,8,0,1,0,7,6,0,2,3] [9] [] t106984 = true := by
  decide +kernel
def t106983 : CertTree := (.branch false t146133 [(1,t146134),(2,t146135),(5,t146136)])
theorem t106983_ok : checkTreeNode 11 72 10 [4,0,0,1,7,0,6,9,2,3] [] [] t106983 = true := by
  dsimp only [t106983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146133_ok,t146134_ok,t146135_ok,t146136_ok]
  decide +kernel
def t106982 : CertTree := (.branch false t146129 [(1,t146130),(2,t146131),(7,t146132)])
theorem t106982_ok : checkTreeNode 11 72 10 [4,0,0,1,7,9,6,0,2,3] [] [] t106982 = true := by
  dsimp only [t106982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146129_ok,t146130_ok,t146131_ok,t146132_ok]
  decide +kernel
def t106981 : CertTree := (.advance 2 4 t146128)
theorem t106981_ok : checkTreeNode 11 72 10 [4,0,9,1,7,0,6,0,2,3] [] [] t106981 = true := by
  dsimp only [t106981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146128_ok]
  decide +kernel
def t106980 : CertTree := (.branch false t146124 [(2,t146125),(5,t146126),(7,t146127)])
theorem t106980_ok : checkTreeNode 11 72 10 [4,9,0,1,7,0,6,0,2,3] [] [] t106980 = true := by
  dsimp only [t106980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146124_ok,t146125_ok,t146126_ok,t146127_ok]
  decide +kernel
def t106979 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t106979_ok : checkTreeNode 11 72 10 [4,0,0,1,7,0,6,0,2,3] [9] [] t106979 = true := by
  decide +kernel
def t106978 : CertTree := (.dual 10004 [(556,p 0xa9e394818a3122082),(1111,p 0x79a314814a3122082)] [])
theorem t106978_ok : checkTreeNode 11 72 10 [4,0,7,1,0,0,6,9,2,3] [] [] t106978 = true := by
  decide +kernel
def t106977 : CertTree := (.branch false t146120 [(1,t146121),(4,t146122),(7,t146123)])
theorem t106977_ok : checkTreeNode 11 72 10 [4,0,7,1,0,9,6,0,2,3] [] [] t106977 = true := by
  dsimp only [t106977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146120_ok,t146121_ok,t146122_ok,t146123_ok]
  decide +kernel
def t106976 : CertTree := (.advance 3 5 t146119)
theorem t106976_ok : checkTreeNode 11 72 10 [4,0,7,1,9,0,6,0,2,3] [] [] t106976 = true := by
  dsimp only [t106976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146119_ok]
  decide +kernel
def t106975 : CertTree := (.branch false t146115 [(4,t146116),(5,t146117),(7,t146118)])
theorem t106975_ok : checkTreeNode 11 72 10 [4,9,7,1,0,0,6,0,2,3] [] [] t106975 = true := by
  dsimp only [t106975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146115_ok,t146116_ok,t146117_ok,t146118_ok]
  decide +kernel
def t106974 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t106974_ok : checkTreeNode 11 72 10 [4,0,7,1,0,0,6,0,2,3] [9] [] t106974 = true := by
  decide +kernel
def t106973 : CertTree := (.conflictDup 5 7 7 10)
theorem t106973_ok : checkTreeNode 11 72 10 [4,7,0,1,0,8,6,9,2,3] [] [] t106973 = true := by
  decide +kernel
def t106972 : CertTree := (.advance 3 5 t146114)
theorem t106972_ok : checkTreeNode 11 72 10 [4,7,0,1,9,8,6,0,2,3] [] [] t106972 = true := by
  dsimp only [t106972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146114_ok]
  decide +kernel
def t106971 : CertTree := (.advance 2 4 t146113)
theorem t106971_ok : checkTreeNode 11 72 10 [4,7,9,1,0,8,6,0,2,3] [] [] t106971 = true := by
  dsimp only [t106971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146113_ok]
  decide +kernel
def t106970 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106970_ok : checkTreeNode 11 72 10 [4,7,0,1,0,8,6,0,2,3] [9] [] t106970 = true := by
  decide +kernel
def t106969 : CertTree := (.branch false t146109 [(2,t146110),(5,t146111),(7,t146112)])
theorem t106969_ok : checkTreeNode 11 72 10 [4,7,0,1,8,0,6,0,2,3] [] [] t106969 = true := by
  dsimp only [t106969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146109_ok,t146110_ok,t146111_ok,t146112_ok]
  decide +kernel
def t106968 : CertTree := (.branch false t146105 [(4,t146106),(5,t146107),(7,t146108)])
theorem t106968_ok : checkTreeNode 11 72 10 [4,7,8,1,0,0,6,0,2,3] [] [] t106968 = true := by
  dsimp only [t106968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146105_ok,t146106_ok,t146107_ok,t146108_ok]
  decide +kernel
def t67768 : CertTree := (.advance 8 10 t107166)
theorem t67768_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,6,8,7,2] [] [] t67768 = true := by
  dsimp only [t67768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107166_ok]
  decide +kernel
def t67767 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(2308,p 0x1084)] [])
theorem t67767_ok : checkTreeNode 11 72 9 [3,0,0,1,4,8,6,0,7,2] [] [] t67767 = true := by
  decide +kernel
def t67766 : CertTree := (.conflictDup 2 4 8 10)
theorem t67766_ok : checkTreeNode 11 72 9 [3,0,8,1,4,0,6,0,7,2] [] [] t67766 = true := by
  decide +kernel
def t67765 : CertTree := (.advance 8 10 t107165)
theorem t67765_ok : checkTreeNode 11 72 9 [3,8,0,1,4,0,6,0,7,2] [] [] t67765 = true := by
  dsimp only [t67765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107165_ok]
  decide +kernel
def t67764 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t67764_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,6,0,7,2] [8] [] t67764 = true := by
  decide +kernel
def t67763 : CertTree := (.branch false t107161 [(1,t107162),(2,t107163),(5,t107164)])
theorem t67763_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,6,7,8,2] [] [] t67763 = true := by
  dsimp only [t67763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107161_ok,t107162_ok,t107163_ok,t107164_ok]
  decide +kernel
def t67762 : CertTree := (.conflictDup 3 6 6 8)
theorem t67762_ok : checkTreeNode 11 72 9 [3,0,0,1,4,8,6,7,0,2] [] [] t67762 = true := by
  decide +kernel
def t67761 : CertTree := (.conflictDup 2 5 6 8)
theorem t67761_ok : checkTreeNode 11 72 9 [3,0,8,1,4,0,6,7,0,2] [] [] t67761 = true := by
  decide +kernel
def t67760 : CertTree := (.branch false t107157 [(2,t107158),(5,t107159),(8,t107160)])
theorem t67760_ok : checkTreeNode 11 72 9 [3,8,0,1,4,0,6,7,0,2] [] [] t67760 = true := by
  dsimp only [t67760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107157_ok,t107158_ok,t107159_ok,t107160_ok]
  decide +kernel
def t67759 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t67759_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,6,7,0,2] [8] [] t67759 = true := by
  decide +kernel
def t67758 : CertTree := (.conflictDup 0 2 8 10)
theorem t67758_ok : checkTreeNode 11 72 9 [3,7,0,1,4,0,6,0,8,2] [] [] t67758 = true := by
  decide +kernel
def t67757 : CertTree := (.branch false t107153 [(2,t107154),(5,t107155),(8,t107156)])
theorem t67757_ok : checkTreeNode 11 72 9 [3,7,0,1,4,0,6,8,0,2] [] [] t67757 = true := by
  dsimp only [t67757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107153_ok,t107154_ok,t107155_ok,t107156_ok]
  decide +kernel
def t67756 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t67756_ok : checkTreeNode 11 72 9 [3,7,0,1,4,8,6,0,0,2] [] [] t67756 = true := by
  decide +kernel
def t67755 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t67755_ok : checkTreeNode 11 72 9 [3,7,8,1,4,0,6,0,0,2] [] [] t67755 = true := by
  decide +kernel
def t67754 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t67754_ok : checkTreeNode 11 72 9 [3,7,0,1,4,0,6,0,0,2] [8] [] t67754 = true := by
  decide +kernel
def t67753 : CertTree := (.advance 0 2 t107152)
theorem t67753_ok : checkTreeNode 11 72 9 [3,6,0,1,4,0,0,7,8,2] [] [] t67753 = true := by
  dsimp only [t67753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107152_ok]
  decide +kernel
def t67752 : CertTree := (.advance 0 2 t107151)
theorem t67752_ok : checkTreeNode 11 72 9 [3,6,0,1,4,0,8,7,0,2] [] [] t67752 = true := by
  dsimp only [t67752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107151_ok]
  decide +kernel
def t67751 : CertTree := (.advance 0 2 t107150)
theorem t67751_ok : checkTreeNode 11 72 9 [3,6,0,1,4,8,0,7,0,2] [] [] t67751 = true := by
  dsimp only [t67751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107150_ok]
  decide +kernel
def t67750 : CertTree := (.conflictDup 0 2 2 4)
theorem t67750_ok : checkTreeNode 11 72 9 [3,6,8,1,4,0,0,7,0,2] [] [] t67750 = true := by
  decide +kernel
def t67749 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t67749_ok : checkTreeNode 11 72 9 [3,6,0,1,4,0,0,7,0,2] [8] [] t67749 = true := by
  decide +kernel
def t67748 : CertTree := (.advance 0 2 t107149)
theorem t67748_ok : checkTreeNode 11 72 9 [3,6,0,1,4,0,7,0,8,2] [] [] t67748 = true := by
  dsimp only [t67748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107149_ok]
  decide +kernel
def t67747 : CertTree := (.advance 0 2 t107148)
theorem t67747_ok : checkTreeNode 11 72 9 [3,6,0,1,4,0,7,8,0,2] [] [] t67747 = true := by
  dsimp only [t67747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107148_ok]
  decide +kernel
def t67746 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t67746_ok : checkTreeNode 11 72 9 [3,6,0,1,4,8,7,0,0,2] [] [] t67746 = true := by
  decide +kernel
def t67745 : CertTree := (.conflictDup 0 2 2 4)
theorem t67745_ok : checkTreeNode 11 72 9 [3,6,8,1,4,0,7,0,0,2] [] [] t67745 = true := by
  decide +kernel
def t67744 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t67744_ok : checkTreeNode 11 72 9 [3,6,0,1,4,0,7,0,0,2] [8] [] t67744 = true := by
  decide +kernel
def t67629 : CertTree := (.branch false t106990 [(1,t106991),(2,t106992),(4,t106993),(6,t106994)])
theorem t67629_ok : checkTreeNode 11 72 9 [4,0,0,1,0,7,0,6,2,3] [] [] t67629 = true := by
  dsimp only [t67629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106990_ok,t106991_ok,t106992_ok,t106993_ok,t106994_ok]
  decide +kernel
def t67628 : CertTree := (.conflictDup 5 7 7 10)
theorem t67628_ok : checkTreeNode 11 72 9 [4,0,0,1,0,7,6,8,2,3] [] [] t67628 = true := by
  decide +kernel
def t67627 : CertTree := (.advance 3 5 t106989)
theorem t67627_ok : checkTreeNode 11 72 9 [4,0,0,1,8,7,6,0,2,3] [] [] t67627 = true := by
  dsimp only [t67627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106989_ok]
  decide +kernel
def t67626 : CertTree := (.advance 2 4 t106988)
theorem t67626_ok : checkTreeNode 11 72 9 [4,0,8,1,0,7,6,0,2,3] [] [] t67626 = true := by
  dsimp only [t67626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106988_ok]
  decide +kernel
def t67625 : CertTree := (.branch false t106984 [(2,t106985),(4,t106986),(7,t106987)])
theorem t67625_ok : checkTreeNode 11 72 9 [4,8,0,1,0,7,6,0,2,3] [] [] t67625 = true := by
  dsimp only [t67625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106984_ok,t106985_ok,t106986_ok,t106987_ok]
  decide +kernel
def t67624 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t67624_ok : checkTreeNode 11 72 9 [4,0,0,1,0,7,6,0,2,3] [8] [] t67624 = true := by
  decide +kernel
def t67623 : CertTree := (.branch false t106979 [(1,t106980),(2,t106981),(5,t106982),(7,t106983)])
theorem t67623_ok : checkTreeNode 11 72 9 [4,0,0,1,7,0,6,0,2,3] [] [] t67623 = true := by
  dsimp only [t67623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106979_ok,t106980_ok,t106981_ok,t106982_ok,t106983_ok]
  decide +kernel
def t67622 : CertTree := (.branch false t106974 [(1,t106975),(4,t106976),(5,t106977),(7,t106978)])
theorem t67622_ok : checkTreeNode 11 72 9 [4,0,7,1,0,0,6,0,2,3] [] [] t67622 = true := by
  dsimp only [t67622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106974_ok,t106975_ok,t106976_ok,t106977_ok,t106978_ok]
  decide +kernel
def t67621 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t67621_ok : checkTreeNode 11 72 9 [4,7,0,1,0,0,6,8,2,3] [] [] t67621 = true := by
  decide +kernel
def t67620 : CertTree := (.branch false t106970 [(2,t106971),(4,t106972),(7,t106973)])
theorem t67620_ok : checkTreeNode 11 72 9 [4,7,0,1,0,8,6,0,2,3] [] [] t67620 = true := by
  dsimp only [t67620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106970_ok,t106971_ok,t106972_ok,t106973_ok]
  decide +kernel
def t67619 : CertTree := (.advance 3 5 t106969)
theorem t67619_ok : checkTreeNode 11 72 9 [4,7,0,1,8,0,6,0,2,3] [] [] t67619 = true := by
  dsimp only [t67619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106969_ok]
  decide +kernel
def t67618 : CertTree := (.advance 2 4 t106968)
theorem t67618_ok : checkTreeNode 11 72 9 [4,7,8,1,0,0,6,0,2,3] [] [] t67618 = true := by
  dsimp only [t67618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106968_ok]
  decide +kernel
def t67617 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67617_ok : checkTreeNode 11 72 9 [4,7,0,1,0,0,6,0,2,3] [8] [] t67617 = true := by
  decide +kernel
def t36246 : CertTree := (.branch false t67764 [(1,t67765),(2,t67766),(5,t67767),(7,t67768)])
theorem t36246_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,6,0,7,2] [] [] t36246 = true := by
  dsimp only [t36246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67764_ok,t67765_ok,t67766_ok,t67767_ok,t67768_ok]
  decide +kernel
def t36245 : CertTree := (.branch false t67759 [(1,t67760),(2,t67761),(5,t67762),(8,t67763)])
theorem t36245_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,6,7,0,2] [] [] t36245 = true := by
  dsimp only [t36245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67759_ok,t67760_ok,t67761_ok,t67762_ok,t67763_ok]
  decide +kernel
def t36244 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t36244_ok : checkTreeNode 11 72 8 [3,0,0,1,4,7,6,0,0,2] [] [] t36244 = true := by
  decide +kernel
def t36243 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t36243_ok : checkTreeNode 11 72 8 [3,0,7,1,4,0,6,0,0,2] [] [] t36243 = true := by
  decide +kernel
def t36242 : CertTree := (.branch false t67754 [(2,t67755),(5,t67756),(7,t67757),(8,t67758)])
theorem t36242_ok : checkTreeNode 11 72 8 [3,7,0,1,4,0,6,0,0,2] [] [] t36242 = true := by
  dsimp only [t36242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67754_ok,t67755_ok,t67756_ok,t67757_ok,t67758_ok]
  decide +kernel
def t36241 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t36241_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,6,0,0,2] [7] [] t36241 = true := by
  decide +kernel
def t36240 : CertTree := (.dual 9999 [(357,p 0x55528e614728a39079a3082),(714,p 0x153c739848a1082),(1965,p 0x44739c48a1082),(535,p 0x111ce70a1082)] [])
theorem t36240_ok : checkTreeNode 11 72 8 [3,0,0,1,4,6,0,0,7,2] [] [] t36240 = true := by
  decide +kernel
def t36239 : CertTree := (.dual 10004 [(290,p 0xa94941528e614728a39079a3082),(435,p 0xa94941520e610728839069a2882),(724,p 0xa92940739c48a1082),(870,p 0x29290a1082)] [])
theorem t36239_ok : checkTreeNode 11 72 8 [3,0,0,1,4,6,0,7,0,2] [] [] t36239 = true := by
  decide +kernel
def t36238 : CertTree := (.dual 10 [(1,p 0x55529071483084146962882),(1,p 0x29290a1082)] [])
theorem t36238_ok : checkTreeNode 11 72 8 [3,0,0,1,4,6,7,0,0,2] [] [] t36238 = true := by
  decide +kernel
def t36237 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t36237_ok : checkTreeNode 11 72 8 [3,0,7,1,4,6,0,0,0,2] [] [] t36237 = true := by
  decide +kernel
def t36236 : CertTree := (.conflictDup 0 2 4 6)
theorem t36236_ok : checkTreeNode 11 72 8 [3,7,0,1,4,6,0,0,0,2] [] [] t36236 = true := by
  decide +kernel
def t36235 : CertTree := (.dual 30 [(1,p 0x1555528e61072873906962882),(2,p 0xaaaa9073073945922082),(2,p 0x5553c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t36235_ok : checkTreeNode 11 72 8 [3,0,0,1,4,6,0,0,0,2] [7] [] t36235 = true := by
  decide +kernel
def t36234 : CertTree := (.conflictDup 0 2 8 10)
theorem t36234_ok : checkTreeNode 11 72 8 [3,6,0,1,4,0,0,0,7,2] [] [] t36234 = true := by
  decide +kernel
def t36233 : CertTree := (.branch false t67749 [(2,t67750),(5,t67751),(6,t67752),(8,t67753)])
theorem t36233_ok : checkTreeNode 11 72 8 [3,6,0,1,4,0,0,7,0,2] [] [] t36233 = true := by
  dsimp only [t36233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67749_ok,t67750_ok,t67751_ok,t67752_ok,t67753_ok]
  decide +kernel
def t36232 : CertTree := (.branch false t67744 [(2,t67745),(5,t67746),(7,t67747),(8,t67748)])
theorem t36232_ok : checkTreeNode 11 72 8 [3,6,0,1,4,0,7,0,0,2] [] [] t36232 = true := by
  dsimp only [t36232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67744_ok,t67745_ok,t67746_ok,t67747_ok,t67748_ok]
  decide +kernel
def t36231 : CertTree := (.dual 10000 [(769,p 0xaaaa90730839441c834618830c2),(385,p 0x1544739c20c6),(1923,p 0xaa239ce),(385,p 0x2a4210)] [])
theorem t36231_ok : checkTreeNode 11 72 8 [3,6,0,1,4,7,0,0,0,2] [] [] t36231 = true := by
  decide +kernel
def t36230 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t36230_ok : checkTreeNode 11 72 8 [3,6,7,1,4,0,0,0,0,2] [] [] t36230 = true := by
  decide +kernel
def t36229 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t36229_ok : checkTreeNode 11 72 8 [3,6,0,1,4,0,0,0,0,2] [7] [] t36229 = true := by
  decide +kernel
def t36163 : CertTree := (.dual 9999 [(769,p 0x153c72905922082),(2308,p 0xd2c529048a1082),(769,p 0x63181084)] [])
theorem t36163_ok : checkTreeNode 11 72 8 [4,0,0,1,0,0,7,6,2,3] [] [] t36163 = true := by
  decide +kernel
def t36162 : CertTree := (.advance 7 9 t67629)
theorem t36162_ok : checkTreeNode 11 72 8 [4,0,0,1,0,7,0,6,2,3] [] [] t36162 = true := by
  dsimp only [t36162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67629_ok]
  decide +kernel
def t36161 : CertTree := (.conflictDup 3 5 7 9)
theorem t36161_ok : checkTreeNode 11 72 8 [4,0,0,1,7,0,0,6,2,3] [] [] t36161 = true := by
  decide +kernel
def t36160 : CertTree := (.conflictDup 2 4 7 9)
theorem t36160_ok : checkTreeNode 11 72 8 [4,0,7,1,0,0,0,6,2,3] [] [] t36160 = true := by
  decide +kernel
def t36159 : CertTree := (.conflictDup 0 2 7 10)
theorem t36159_ok : checkTreeNode 11 72 8 [4,7,0,1,0,0,0,6,2,3] [] [] t36159 = true := by
  decide +kernel
def t36158 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t36158_ok : checkTreeNode 11 72 8 [4,0,0,1,0,0,0,6,2,3] [7] [] t36158 = true := by
  decide +kernel
def t36157 : CertTree := (.dual 9999 [(769,p 0x153c72905922082),(2308,p 0xd2c529048a1082),(769,p 0x63181084)] [])
theorem t36157_ok : checkTreeNode 11 72 8 [4,0,0,1,0,0,6,7,2,3] [] [] t36157 = true := by
  decide +kernel
def t36156 : CertTree := (.branch false t67624 [(1,t67625),(2,t67626),(4,t67627),(7,t67628)])
theorem t36156_ok : checkTreeNode 11 72 8 [4,0,0,1,0,7,6,0,2,3] [] [] t36156 = true := by
  dsimp only [t36156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67624_ok,t67625_ok,t67626_ok,t67627_ok,t67628_ok]
  decide +kernel
def t36155 : CertTree := (.advance 3 5 t67623)
theorem t36155_ok : checkTreeNode 11 72 8 [4,0,0,1,7,0,6,0,2,3] [] [] t36155 = true := by
  dsimp only [t36155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67623_ok]
  decide +kernel
def t36154 : CertTree := (.advance 2 4 t67622)
theorem t36154_ok : checkTreeNode 11 72 8 [4,0,7,1,0,0,6,0,2,3] [] [] t36154 = true := by
  dsimp only [t36154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67622_ok]
  decide +kernel
def t36153 : CertTree := (.branch false t67617 [(2,t67618),(4,t67619),(5,t67620),(7,t67621)])
theorem t36153_ok : checkTreeNode 11 72 8 [4,7,0,1,0,0,6,0,2,3] [] [] t36153 = true := by
  dsimp only [t36153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67617_ok,t67618_ok,t67619_ok,t67620_ok,t67621_ok]
  decide +kernel
def t36152 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36152_ok : checkTreeNode 11 72 8 [4,0,0,1,0,0,6,0,2,3] [7] [] t36152 = true := by
  decide +kernel
def t16746 : CertTree := (.branch false t36241 [(1,t36242),(2,t36243),(5,t36244),(7,t36245),(8,t36246)])
theorem t16746_ok : checkTreeNode 11 72 7 [3,0,0,1,4,0,6,0,0,2] [] [] t16746 = true := by
  dsimp only [t16746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36241_ok,t36242_ok,t36243_ok,t36244_ok,t36245_ok,t36246_ok]
  decide +kernel
def t16745 : CertTree := (.branch false t36235 [(1,t36236),(2,t36237),(6,t36238),(7,t36239),(8,t36240)])
theorem t16745_ok : checkTreeNode 11 72 7 [3,0,0,1,4,6,0,0,0,2] [] [] t16745 = true := by
  dsimp only [t16745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36235_ok,t36236_ok,t36237_ok,t36238_ok,t36239_ok,t36240_ok]
  decide +kernel
def t16744 : CertTree := (.dual 8 [(1,p 0x155553c731439881cc3162882)] [])
theorem t16744_ok : checkTreeNode 11 72 7 [3,0,6,1,4,0,0,0,0,2] [] [] t16744 = true := by
  decide +kernel
def t16743 : CertTree := (.branch false t36229 [(2,t36230),(5,t36231),(6,t36232),(7,t36233),(8,t36234)])
theorem t16743_ok : checkTreeNode 11 72 7 [3,6,0,1,4,0,0,0,0,2] [] [] t16743 = true := by
  dsimp only [t16743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36229_ok,t36230_ok,t36231_ok,t36232_ok,t36233_ok,t36234_ok]
  decide +kernel
def t16742 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t16742_ok : checkTreeNode 11 72 7 [3,0,0,1,4,0,0,0,0,2] [6] [] t16742 = true := by
  decide +kernel
def t16694 : CertTree := (.branch false t36158 [(1,t36159),(2,t36160),(4,t36161),(5,t36162),(6,t36163)])
theorem t16694_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,0,6,2,3] [] [] t16694 = true := by
  dsimp only [t16694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36158_ok,t36159_ok,t36160_ok,t36161_ok,t36162_ok,t36163_ok]
  decide +kernel
def t16693 : CertTree := (.branch false t36152 [(1,t36153),(2,t36154),(4,t36155),(5,t36156),(7,t36157)])
theorem t16693_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,6,0,2,3] [] [] t16693 = true := by
  dsimp only [t16693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36152_ok,t36153_ok,t36154_ok,t36155_ok,t36156_ok,t36157_ok]
  decide +kernel
end Pure11L72
