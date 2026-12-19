import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228871 : CertTree := (.conflictDup 0 4 7 10)
theorem t228871_ok : checkTreeNode 11 72 17 [1,3,11,9,10,7,5,16,2,6] [13] [] t228871 = true := by
  decide +kernel
def t228870 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228870_ok : checkTreeNode 11 72 17 [1,3,11,9,10,7,5,0,2,6] [16,13] [] t228870 = true := by
  decide +kernel
def t228869 : CertTree := (.conflictDup 0 4 7 10)
theorem t228869_ok : checkTreeNode 11 72 17 [1,3,9,11,7,10,5,16,2,6] [14] [] t228869 = true := by
  decide +kernel
def t228868 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228868_ok : checkTreeNode 11 72 17 [1,3,9,11,7,10,5,0,2,6] [16,14] [] t228868 = true := by
  decide +kernel
def t226498 : CertTree := (.branch false t228870 [(7,t228871)])
theorem t226498_ok : checkTreeNode 11 72 16 [1,3,11,9,10,7,5,0,2,6] [13] [] t226498 = true := by
  dsimp only [t226498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228870_ok,t228871_ok]
  decide +kernel
def t226497 : CertTree := (.branch false t228868 [(7,t228869)])
theorem t226497_ok : checkTreeNode 11 72 16 [1,3,9,11,7,10,5,0,2,6] [14] [] t226497 = true := by
  dsimp only [t226497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228868_ok,t228869_ok]
  decide +kernel
def t226496 : CertTree := (.conflictDup 0 3 7 10)
theorem t226496_ok : checkTreeNode 11 72 16 [1,3,15,7,6,12,5,9,2,8] [] [] t226496 = true := by
  decide +kernel
def t226495 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226495_ok : checkTreeNode 11 72 16 [1,3,0,7,6,12,5,9,2,8] [15] [] t226495 = true := by
  decide +kernel
def t221874 : CertTree := (.advance 0 3 t226498)
theorem t221874_ok : checkTreeNode 11 72 15 [1,3,11,9,10,7,5,0,2,6] [13] [] t221874 = true := by
  dsimp only [t221874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226498_ok]
  decide +kernel
def t221873 : CertTree := (.conflictDup 4 7 7 10)
theorem t221873_ok : checkTreeNode 11 72 15 [1,3,9,11,7,10,5,14,2,6] [] [] t221873 = true := by
  decide +kernel
def t221872 : CertTree := (.advance 5 7 t226497)
theorem t221872_ok : checkTreeNode 11 72 15 [1,3,9,11,7,10,5,0,2,6] [14] [] t221872 = true := by
  dsimp only [t221872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226497_ok]
  decide +kernel
def t221871 : CertTree := (.conflictDup 2 4 7 9)
theorem t221871_ok : checkTreeNode 11 72 15 [1,3,9,7,11,10,5,14,2,6] [] [] t221871 = true := by
  decide +kernel
def t221870 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t221870_ok : checkTreeNode 11 72 15 [1,3,9,7,11,10,5,0,2,6] [14] [] t221870 = true := by
  decide +kernel
def t221869 : CertTree := (.conflictDup 2 4 7 9)
theorem t221869_ok : checkTreeNode 11 72 15 [1,3,9,7,0,6,5,14,2,8] [] [] t221869 = true := by
  decide +kernel
def t221868 : CertTree := (.conflictDup 0 4 4 6)
theorem t221868_ok : checkTreeNode 11 72 15 [1,3,9,7,14,6,5,0,2,8] [] [] t221868 = true := by
  decide +kernel
def t221867 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t221867_ok : checkTreeNode 11 72 15 [1,3,9,7,0,6,5,0,2,8] [14] [] t221867 = true := by
  decide +kernel
def t221866 : CertTree := (.branch false t226495 [(2,t226496)])
theorem t221866_ok : checkTreeNode 11 72 15 [1,3,0,7,6,12,5,9,2,8] [] [] t221866 = true := by
  dsimp only [t221866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226495_ok,t226496_ok]
  decide +kernel
def t211020 : CertTree := (.conflictDup 0 3 7 9)
theorem t211020_ok : checkTreeNode 11 72 14 [1,3,11,9,10,7,5,13,2,6] [] [] t211020 = true := by
  decide +kernel
def t211019 : CertTree := (.advance 1 3 t221874)
theorem t211019_ok : checkTreeNode 11 72 14 [1,3,11,9,10,7,5,0,2,6] [13] [] t211019 = true := by
  dsimp only [t211019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221874_ok]
  decide +kernel
def t211018 : CertTree := (.branch false t221872 [(7,t221873)])
theorem t211018_ok : checkTreeNode 11 72 14 [1,3,9,11,7,10,5,0,2,6] [] [] t211018 = true := by
  dsimp only [t211018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221872_ok,t221873_ok]
  decide +kernel
def t211017 : CertTree := (.branch false t221870 [(7,t221871)])
theorem t211017_ok : checkTreeNode 11 72 14 [1,3,9,7,11,10,5,0,2,6] [] [] t211017 = true := by
  dsimp only [t211017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221870_ok,t221871_ok]
  decide +kernel
def t211016 : CertTree := (.conflictDup 2 4 7 10)
theorem t211016_ok : checkTreeNode 11 72 14 [1,3,12,10,8,6,5,13,2,7] [] [] t211016 = true := by
  decide +kernel
def t211015 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t211015_ok : checkTreeNode 11 72 14 [1,3,12,10,8,6,5,0,2,7] [13] [] t211015 = true := by
  decide +kernel
def t211014 : CertTree := (.conflictDup 4 6 7 10)
theorem t211014_ok : checkTreeNode 11 72 14 [1,3,0,8,13,6,5,10,2,7] [] [] t211014 = true := by
  decide +kernel
def t211013 : CertTree := (.conflictDup 1 4 6 10)
theorem t211013_ok : checkTreeNode 11 72 14 [1,3,13,8,0,6,5,10,2,7] [] [] t211013 = true := by
  decide +kernel
def t211012 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t211012_ok : checkTreeNode 11 72 14 [1,3,0,8,0,6,5,10,2,7] [13] [] t211012 = true := by
  decide +kernel
def t211011 : CertTree := (.branch false t221867 [(4,t221868),(7,t221869)])
theorem t211011_ok : checkTreeNode 11 72 14 [1,3,9,7,0,6,5,0,2,8] [] [] t211011 = true := by
  dsimp only [t211011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221867_ok,t221868_ok,t221869_ok]
  decide +kernel
def t211010 : CertTree := (.conflictDup 5 7 7 9)
theorem t211010_ok : checkTreeNode 11 72 14 [1,3,8,0,6,10,5,13,2,7] [] [] t211010 = true := by
  decide +kernel
def t211009 : CertTree := (.conflictDup 2 4 4 7)
theorem t211009_ok : checkTreeNode 11 72 14 [1,3,8,13,6,10,5,0,2,7] [] [] t211009 = true := by
  decide +kernel
def t211008 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t211008_ok : checkTreeNode 11 72 14 [1,3,8,0,6,10,5,0,2,7] [13] [] t211008 = true := by
  decide +kernel
def t211007 : CertTree := (.conflictDup 0 4 7 10)
theorem t211007_ok : checkTreeNode 11 72 14 [1,3,8,10,6,0,5,13,2,7] [] [] t211007 = true := by
  decide +kernel
def t211006 : CertTree := (.conflictDup 2 4 5 7)
theorem t211006_ok : checkTreeNode 11 72 14 [1,3,8,10,6,13,5,0,2,7] [] [] t211006 = true := by
  decide +kernel
def t211005 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t211005_ok : checkTreeNode 11 72 14 [1,3,8,10,6,0,5,0,2,7] [13] [] t211005 = true := by
  decide +kernel
def t211004 : CertTree := (.advance 6 8 t221866)
theorem t211004_ok : checkTreeNode 11 72 14 [1,3,0,7,6,12,5,9,2,8] [] [] t211004 = true := by
  dsimp only [t211004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221866_ok]
  decide +kernel
def t189863 : CertTree := (.branch false t211019 [(7,t211020)])
theorem t189863_ok : checkTreeNode 11 72 13 [1,3,11,9,10,7,5,0,2,6] [] [] t189863 = true := by
  dsimp only [t189863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211019_ok,t211020_ok]
  decide +kernel
def t189862 : CertTree := (.conflictDup 5 7 7 9)
theorem t189862_ok : checkTreeNode 11 72 13 [1,3,0,10,7,9,5,12,2,6] [11] [] t189862 = true := by
  decide +kernel
def t189861 : CertTree := (.conflictDup 0 3 4 6)
theorem t189861_ok : checkTreeNode 11 72 13 [1,3,12,10,7,9,5,0,2,6] [11] [] t189861 = true := by
  decide +kernel
def t189860 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189860_ok : checkTreeNode 11 72 13 [1,3,0,10,7,9,5,0,2,6] [12,11] [] t189860 = true := by
  decide +kernel
def t189859 : CertTree := (.advance 0 3 t211018)
theorem t189859_ok : checkTreeNode 11 72 13 [1,3,9,11,7,10,5,0,2,6] [] [] t189859 = true := by
  dsimp only [t189859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211018_ok]
  decide +kernel
def t189858 : CertTree := (.conflictDup 4 6 6 10)
theorem t189858_ok : checkTreeNode 11 72 13 [1,3,0,7,12,10,5,9,2,6] [] [] t189858 = true := by
  decide +kernel
def t189857 : CertTree := (.conflictDup 1 4 6 10)
theorem t189857_ok : checkTreeNode 11 72 13 [1,3,12,7,0,10,5,9,2,6] [] [] t189857 = true := by
  decide +kernel
def t189856 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189856_ok : checkTreeNode 11 72 13 [1,3,0,7,0,10,5,9,2,6] [12] [] t189856 = true := by
  decide +kernel
def t189855 : CertTree := (.advance 0 3 t211017)
theorem t189855_ok : checkTreeNode 11 72 13 [1,3,9,7,11,10,5,0,2,6] [] [] t189855 = true := by
  dsimp only [t189855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211017_ok]
  decide +kernel
def t189854 : CertTree := (.conflictDup 4 6 7 9)
theorem t189854_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,5,12,2,7] [] [] t189854 = true := by
  decide +kernel
def t189853 : CertTree := (.branch false t211015 [(7,t211016)])
theorem t189853_ok : checkTreeNode 11 72 13 [1,3,12,10,8,6,5,0,2,7] [] [] t189853 = true := by
  dsimp only [t189853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211015_ok,t211016_ok]
  decide +kernel
def t189852 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t189852_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,5,0,2,7] [12] [] t189852 = true := by
  decide +kernel
def t189851 : CertTree := (.branch false t211012 [(2,t211013),(4,t211014)])
theorem t189851_ok : checkTreeNode 11 72 13 [1,3,0,8,0,6,5,10,2,7] [] [] t189851 = true := by
  dsimp only [t189851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211012_ok,t211013_ok,t211014_ok]
  decide +kernel
def t189850 : CertTree := (.conflictDup 4 7 7 10)
theorem t189850_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,5,12,2,7] [] [] t189850 = true := by
  decide +kernel
def t189849 : CertTree := (.conflictDup 0 3 4 6)
theorem t189849_ok : checkTreeNode 11 72 13 [1,3,12,8,10,6,5,0,2,7] [] [] t189849 = true := by
  decide +kernel
def t189848 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t189848_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,5,0,2,7] [12] [] t189848 = true := by
  decide +kernel
def t189847 : CertTree := (.conflictDup 1 4 7 10)
theorem t189847_ok : checkTreeNode 11 72 13 [1,3,10,8,0,6,5,12,2,7] [] [] t189847 = true := by
  decide +kernel
def t189846 : CertTree := (.conflictDup 2 4 4 6)
theorem t189846_ok : checkTreeNode 11 72 13 [1,3,10,8,12,6,5,0,2,7] [] [] t189846 = true := by
  decide +kernel
def t189845 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t189845_ok : checkTreeNode 11 72 13 [1,3,10,8,0,6,5,0,2,7] [12] [] t189845 = true := by
  decide +kernel
def t189844 : CertTree := (.conflictDup 3 6 7 10)
theorem t189844_ok : checkTreeNode 11 72 13 [1,3,0,9,7,6,5,12,2,8] [] [] t189844 = true := by
  decide +kernel
def t189843 : CertTree := (.conflictDup 0 3 3 5)
theorem t189843_ok : checkTreeNode 11 72 13 [1,3,12,9,7,6,5,0,2,8] [] [] t189843 = true := by
  decide +kernel
def t189842 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189842_ok : checkTreeNode 11 72 13 [1,3,0,9,7,6,5,0,2,8] [12] [] t189842 = true := by
  decide +kernel
def t189841 : CertTree := (.conflictDup 3 6 7 10)
theorem t189841_ok : checkTreeNode 11 72 13 [1,3,0,7,9,6,5,12,2,8] [] [] t189841 = true := by
  decide +kernel
def t189840 : CertTree := (.conflictDup 1 3 4 6)
theorem t189840_ok : checkTreeNode 11 72 13 [1,3,12,7,9,6,5,0,2,8] [] [] t189840 = true := by
  decide +kernel
def t189839 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189839_ok : checkTreeNode 11 72 13 [1,3,0,7,9,6,5,0,2,8] [12] [] t189839 = true := by
  decide +kernel
def t189838 : CertTree := (.advance 0 3 t211011)
theorem t189838_ok : checkTreeNode 11 72 13 [1,3,9,7,0,6,5,0,2,8] [] [] t189838 = true := by
  dsimp only [t189838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211011_ok]
  decide +kernel
def t189837 : CertTree := (.branch false t211008 [(3,t211009),(7,t211010)])
theorem t189837_ok : checkTreeNode 11 72 13 [1,3,8,0,6,10,5,0,2,7] [] [] t189837 = true := by
  dsimp only [t189837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211008_ok,t211009_ok,t211010_ok]
  decide +kernel
def t189836 : CertTree := (.branch false t211005 [(5,t211006),(7,t211007)])
theorem t189836_ok : checkTreeNode 11 72 13 [1,3,8,10,6,0,5,0,2,7] [] [] t189836 = true := by
  dsimp only [t189836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211005_ok,t211006_ok,t211007_ok]
  decide +kernel
def t189835 : CertTree := (.advance 3 5 t211004)
theorem t189835_ok : checkTreeNode 11 72 13 [1,3,0,7,6,12,5,9,2,8] [] [] t189835 = true := by
  dsimp only [t189835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211004_ok]
  decide +kernel
def t189834 : CertTree := (.conflictDup 2 4 7 10)
theorem t189834_ok : checkTreeNode 11 72 13 [1,3,12,7,6,0,5,9,2,8] [] [] t189834 = true := by
  decide +kernel
def t189833 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189833_ok : checkTreeNode 11 72 13 [1,3,0,7,6,0,5,9,2,8] [12] [] t189833 = true := by
  decide +kernel
def t159958 : CertTree := (.conflictDup 3 5 7 10)
theorem t159958_ok : checkTreeNode 11 72 12 [1,3,0,10,9,7,5,11,2,6] [] [] t159958 = true := by
  decide +kernel
def t159957 : CertTree := (.conflictDup 2 4 4 7)
theorem t159957_ok : checkTreeNode 11 72 12 [1,3,11,10,9,7,5,0,2,6] [] [] t159957 = true := by
  decide +kernel
def t159956 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(1428,p 0x18c6)] [])
theorem t159956_ok : checkTreeNode 11 72 12 [1,3,0,10,9,7,5,0,2,6] [11] [] t159956 = true := by
  decide +kernel
def t159955 : CertTree := (.conflictDup 1 3 7 9)
theorem t159955_ok : checkTreeNode 11 72 12 [1,3,10,0,9,7,5,11,2,6] [] [] t159955 = true := by
  decide +kernel
def t159954 : CertTree := (.conflictDup 2 4 4 7)
theorem t159954_ok : checkTreeNode 11 72 12 [1,3,10,11,9,7,5,0,2,6] [] [] t159954 = true := by
  decide +kernel
def t159953 : CertTree := (.dual 10003 [(1429,p 0x2a520e2106162106),(4285,p 0x2108)] [])
theorem t159953_ok : checkTreeNode 11 72 12 [1,3,10,0,9,7,5,0,2,6] [11] [] t159953 = true := by
  decide +kernel
def t159952 : CertTree := (.conflictDup 3 5 7 10)
theorem t159952_ok : checkTreeNode 11 72 12 [1,3,0,9,10,7,5,11,2,6] [] [] t159952 = true := by
  decide +kernel
def t159951 : CertTree := (.advance 5 7 t189863)
theorem t159951_ok : checkTreeNode 11 72 12 [1,3,11,9,10,7,5,0,2,6] [] [] t159951 = true := by
  dsimp only [t159951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189863_ok]
  decide +kernel
def t159950 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(1428,p 0x18c6)] [])
theorem t159950_ok : checkTreeNode 11 72 12 [1,3,0,9,10,7,5,0,2,6] [11] [] t159950 = true := by
  decide +kernel
def t159949 : CertTree := (.conflictDup 2 4 7 10)
theorem t159949_ok : checkTreeNode 11 72 12 [1,3,10,9,0,7,5,11,2,6] [] [] t159949 = true := by
  decide +kernel
def t159948 : CertTree := (.conflictDup 0 4 4 7)
theorem t159948_ok : checkTreeNode 11 72 12 [1,3,10,9,11,7,5,0,2,6] [] [] t159948 = true := by
  decide +kernel
def t159947 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e3948),(1428,p 0x294a)] [])
theorem t159947_ok : checkTreeNode 11 72 12 [1,3,10,9,0,7,5,0,2,6] [11] [] t159947 = true := by
  decide +kernel
def t159946 : CertTree := (.conflictDup 3 5 7 10)
theorem t159946_ok : checkTreeNode 11 72 12 [1,3,0,11,7,9,5,10,2,6] [] [] t159946 = true := by
  decide +kernel
def t159945 : CertTree := (.conflictDup 0 3 6 8)
theorem t159945_ok : checkTreeNode 11 72 12 [1,3,11,0,7,9,5,10,2,6] [] [] t159945 = true := by
  decide +kernel
def t159944 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t159944_ok : checkTreeNode 11 72 12 [1,3,0,0,7,9,5,10,2,6] [11] [] t159944 = true := by
  decide +kernel
def t159943 : CertTree := (.conflictDup 4 6 6 8)
theorem t159943_ok : checkTreeNode 11 72 12 [1,3,0,10,7,9,5,11,2,6] [] [] t159943 = true := by
  decide +kernel
def t159942 : CertTree := (.conflictDup 1 3 5 7)
theorem t159942_ok : checkTreeNode 11 72 12 [1,3,11,10,7,9,5,0,2,6] [] [] t159942 = true := by
  decide +kernel
def t159941 : CertTree := (.branch false t189860 [(2,t189861),(7,t189862)])
theorem t159941_ok : checkTreeNode 11 72 12 [1,3,0,10,7,9,5,0,2,6] [11] [] t159941 = true := by
  dsimp only [t159941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189860_ok,t189861_ok,t189862_ok]
  decide +kernel
def t159940 : CertTree := (.conflictDup 4 6 7 10)
theorem t159940_ok : checkTreeNode 11 72 12 [1,3,0,9,7,11,5,10,2,6] [] [] t159940 = true := by
  decide +kernel
def t159939 : CertTree := (.conflictDup 1 4 6 10)
theorem t159939_ok : checkTreeNode 11 72 12 [1,3,11,9,7,0,5,10,2,6] [] [] t159939 = true := by
  decide +kernel
def t159938 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159938_ok : checkTreeNode 11 72 12 [1,3,0,9,7,0,5,10,2,6] [11] [] t159938 = true := by
  decide +kernel
def t159937 : CertTree := (.conflictDup 3 5 6 8)
theorem t159937_ok : checkTreeNode 11 72 12 [1,3,0,9,7,10,5,11,2,6] [] [] t159937 = true := by
  decide +kernel
def t159936 : CertTree := (.conflictDup 0 3 5 7)
theorem t159936_ok : checkTreeNode 11 72 12 [1,3,11,9,7,10,5,0,2,6] [] [] t159936 = true := by
  decide +kernel
def t159935 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t159935_ok : checkTreeNode 11 72 12 [1,3,0,9,7,10,5,0,2,6] [11] [] t159935 = true := by
  decide +kernel
def t159934 : CertTree := (.conflictDup 2 4 7 10)
theorem t159934_ok : checkTreeNode 11 72 12 [1,3,10,9,7,0,5,11,2,6] [] [] t159934 = true := by
  decide +kernel
def t159933 : CertTree := (.conflictDup 3 5 5 7)
theorem t159933_ok : checkTreeNode 11 72 12 [1,3,10,9,7,11,5,0,2,6] [] [] t159933 = true := by
  decide +kernel
def t159932 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t159932_ok : checkTreeNode 11 72 12 [1,3,10,9,7,0,5,0,2,6] [11] [] t159932 = true := by
  decide +kernel
def t159931 : CertTree := (.conflictDup 0 3 7 9)
theorem t159931_ok : checkTreeNode 11 72 12 [1,3,9,0,7,10,5,11,2,6] [] [] t159931 = true := by
  decide +kernel
def t159930 : CertTree := (.advance 1 3 t189859)
theorem t159930_ok : checkTreeNode 11 72 12 [1,3,9,11,7,10,5,0,2,6] [] [] t159930 = true := by
  dsimp only [t159930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189859_ok]
  decide +kernel
def t159929 : CertTree := (.dual 10002 [(1667,p 0x152907162106),(5000,p 0x2108)] [])
theorem t159929_ok : checkTreeNode 11 72 12 [1,3,9,0,7,10,5,0,2,6] [11] [] t159929 = true := by
  decide +kernel
def t159928 : CertTree := (.conflictDup 2 4 7 10)
theorem t159928_ok : checkTreeNode 11 72 12 [1,3,9,10,7,0,5,11,2,6] [] [] t159928 = true := by
  decide +kernel
def t159927 : CertTree := (.conflictDup 0 4 4 7)
theorem t159927_ok : checkTreeNode 11 72 12 [1,3,9,10,7,11,5,0,2,6] [] [] t159927 = true := by
  decide +kernel
def t159926 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t159926_ok : checkTreeNode 11 72 12 [1,3,9,10,7,0,5,0,2,6] [11] [] t159926 = true := by
  decide +kernel
def t159925 : CertTree := (.branch false t189856 [(2,t189857),(4,t189858)])
theorem t159925_ok : checkTreeNode 11 72 12 [1,3,0,7,0,10,5,9,2,6] [] [] t159925 = true := by
  dsimp only [t159925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189856_ok,t189857_ok,t189858_ok]
  decide +kernel
def t159924 : CertTree := (.conflictDup 3 5 7 10)
theorem t159924_ok : checkTreeNode 11 72 12 [1,3,0,7,11,9,5,10,2,6] [] [] t159924 = true := by
  decide +kernel
def t159923 : CertTree := (.conflictDup 2 4 7 10)
theorem t159923_ok : checkTreeNode 11 72 12 [1,3,11,7,0,9,5,10,2,6] [] [] t159923 = true := by
  decide +kernel
def t159922 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159922_ok : checkTreeNode 11 72 12 [1,3,0,7,0,9,5,10,2,6] [11] [] t159922 = true := by
  decide +kernel
def t159921 : CertTree := (.conflictDup 4 6 7 10)
theorem t159921_ok : checkTreeNode 11 72 12 [1,3,0,7,10,9,5,11,2,6] [] [] t159921 = true := by
  decide +kernel
def t159920 : CertTree := (.conflictDup 1 3 5 7)
theorem t159920_ok : checkTreeNode 11 72 12 [1,3,11,7,10,9,5,0,2,6] [] [] t159920 = true := by
  decide +kernel
def t159919 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(1428,p 0x18c6)] [])
theorem t159919_ok : checkTreeNode 11 72 12 [1,3,0,7,10,9,5,0,2,6] [11] [] t159919 = true := by
  decide +kernel
def t159918 : CertTree := (.conflictDup 3 5 5 7)
theorem t159918_ok : checkTreeNode 11 72 12 [1,3,0,7,9,11,5,10,2,6] [] [] t159918 = true := by
  decide +kernel
def t159917 : CertTree := (.conflictDup 2 4 7 10)
theorem t159917_ok : checkTreeNode 11 72 12 [1,3,11,7,9,0,5,10,2,6] [] [] t159917 = true := by
  decide +kernel
def t159916 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159916_ok : checkTreeNode 11 72 12 [1,3,0,7,9,0,5,10,2,6] [11] [] t159916 = true := by
  decide +kernel
def t159915 : CertTree := (.conflictDup 4 6 7 10)
theorem t159915_ok : checkTreeNode 11 72 12 [1,3,0,7,9,10,5,11,2,6] [] [] t159915 = true := by
  decide +kernel
def t159914 : CertTree := (.conflictDup 0 3 5 7)
theorem t159914_ok : checkTreeNode 11 72 12 [1,3,11,7,9,10,5,0,2,6] [] [] t159914 = true := by
  decide +kernel
def t159913 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t159913_ok : checkTreeNode 11 72 12 [1,3,0,7,9,10,5,0,2,6] [11] [] t159913 = true := by
  decide +kernel
def t159912 : CertTree := (.conflictDup 1 3 7 9)
theorem t159912_ok : checkTreeNode 11 72 12 [1,3,10,7,9,0,5,11,2,6] [] [] t159912 = true := by
  decide +kernel
def t159911 : CertTree := (.conflictDup 3 5 5 7)
theorem t159911_ok : checkTreeNode 11 72 12 [1,3,10,7,9,11,5,0,2,6] [] [] t159911 = true := by
  decide +kernel
def t159910 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t159910_ok : checkTreeNode 11 72 12 [1,3,10,7,9,0,5,0,2,6] [11] [] t159910 = true := by
  decide +kernel
def t159909 : CertTree := (.conflictDup 1 4 7 10)
theorem t159909_ok : checkTreeNode 11 72 12 [1,3,9,7,0,10,5,11,2,6] [] [] t159909 = true := by
  decide +kernel
def t159908 : CertTree := (.advance 1 3 t189855)
theorem t159908_ok : checkTreeNode 11 72 12 [1,3,9,7,11,10,5,0,2,6] [] [] t159908 = true := by
  dsimp only [t159908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189855_ok]
  decide +kernel
def t159907 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t159907_ok : checkTreeNode 11 72 12 [1,3,9,7,0,10,5,0,2,6] [11] [] t159907 = true := by
  decide +kernel
def t159906 : CertTree := (.conflictDup 1 4 7 10)
theorem t159906_ok : checkTreeNode 11 72 12 [1,3,9,7,10,0,5,11,2,6] [] [] t159906 = true := by
  decide +kernel
def t159905 : CertTree := (.conflictDup 2 4 5 7)
theorem t159905_ok : checkTreeNode 11 72 12 [1,3,9,7,10,11,5,0,2,6] [] [] t159905 = true := by
  decide +kernel
def t159904 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t159904_ok : checkTreeNode 11 72 12 [1,3,9,7,10,0,5,0,2,6] [11] [] t159904 = true := by
  decide +kernel
def t159903 : CertTree := (.branch false t189852 [(2,t189853),(7,t189854)])
theorem t159903_ok : checkTreeNode 11 72 12 [1,3,0,10,8,6,5,0,2,7] [] [] t159903 = true := by
  dsimp only [t159903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189852_ok,t189853_ok,t189854_ok]
  decide +kernel
def t159902 : CertTree := (.advance 7 9 t189851)
theorem t159902_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,5,10,2,7] [] [] t159902 = true := by
  dsimp only [t159902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189851_ok]
  decide +kernel
def t159901 : CertTree := (.branch false t189848 [(2,t189849),(7,t189850)])
theorem t159901_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,5,0,2,7] [] [] t159901 = true := by
  dsimp only [t159901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189848_ok,t189849_ok,t189850_ok]
  decide +kernel
def t159900 : CertTree := (.branch false t189845 [(4,t189846),(7,t189847)])
theorem t159900_ok : checkTreeNode 11 72 12 [1,3,10,8,0,6,5,0,2,7] [] [] t159900 = true := by
  dsimp only [t159900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189845_ok,t189846_ok,t189847_ok]
  decide +kernel
def t159899 : CertTree := (.branch false t189842 [(2,t189843),(7,t189844)])
theorem t159899_ok : checkTreeNode 11 72 12 [1,3,0,9,7,6,5,0,2,8] [] [] t159899 = true := by
  dsimp only [t159899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189842_ok,t189843_ok,t189844_ok]
  decide +kernel
def t159898 : CertTree := (.branch false t189839 [(2,t189840),(7,t189841)])
theorem t159898_ok : checkTreeNode 11 72 12 [1,3,0,7,9,6,5,0,2,8] [] [] t159898 = true := by
  dsimp only [t159898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189839_ok,t189840_ok,t189841_ok]
  decide +kernel
def t159897 : CertTree := (.advance 1 3 t189838)
theorem t159897_ok : checkTreeNode 11 72 12 [1,3,9,7,0,6,5,0,2,8] [] [] t159897 = true := by
  dsimp only [t159897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189838_ok]
  decide +kernel
def t159896 : CertTree := (.conflictDup 5 7 7 9)
theorem t159896_ok : checkTreeNode 11 72 12 [1,3,0,10,6,8,5,11,2,7] [] [] t159896 = true := by
  decide +kernel
def t159895 : CertTree := (.conflictDup 1 3 4 6)
theorem t159895_ok : checkTreeNode 11 72 12 [1,3,11,10,6,8,5,0,2,7] [] [] t159895 = true := by
  decide +kernel
def t159894 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159894_ok : checkTreeNode 11 72 12 [1,3,0,10,6,8,5,0,2,7] [11] [] t159894 = true := by
  decide +kernel
def t159893 : CertTree := (.conflictDup 4 6 6 9)
theorem t159893_ok : checkTreeNode 11 72 12 [1,3,0,8,6,11,5,10,2,7] [] [] t159893 = true := by
  decide +kernel
def t159892 : CertTree := (.conflictDup 2 4 7 10)
theorem t159892_ok : checkTreeNode 11 72 12 [1,3,11,8,6,0,5,10,2,7] [] [] t159892 = true := by
  decide +kernel
def t159891 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159891_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,5,10,2,7] [11] [] t159891 = true := by
  decide +kernel
def t159890 : CertTree := (.conflictDup 4 6 6 8)
theorem t159890_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,5,11,2,7] [] [] t159890 = true := by
  decide +kernel
def t159889 : CertTree := (.conflictDup 0 3 5 7)
theorem t159889_ok : checkTreeNode 11 72 12 [1,3,11,8,6,10,5,0,2,7] [] [] t159889 = true := by
  decide +kernel
def t159888 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t159888_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,5,0,2,7] [11] [] t159888 = true := by
  decide +kernel
def t159887 : CertTree := (.advance 0 3 t189837)
theorem t159887_ok : checkTreeNode 11 72 12 [1,3,8,0,6,10,5,0,2,7] [] [] t159887 = true := by
  dsimp only [t159887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189837_ok]
  decide +kernel
def t159886 : CertTree := (.advance 0 3 t189836)
theorem t159886_ok : checkTreeNode 11 72 12 [1,3,8,10,6,0,5,0,2,7] [] [] t159886 = true := by
  dsimp only [t159886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189836_ok]
  decide +kernel
def t159885 : CertTree := (.conflictDup 4 6 7 9)
theorem t159885_ok : checkTreeNode 11 72 12 [1,3,0,9,6,7,5,11,2,8] [] [] t159885 = true := by
  decide +kernel
def t159884 : CertTree := (.conflictDup 0 3 3 5)
theorem t159884_ok : checkTreeNode 11 72 12 [1,3,11,9,6,7,5,0,2,8] [] [] t159884 = true := by
  decide +kernel
def t159883 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159883_ok : checkTreeNode 11 72 12 [1,3,0,9,6,7,5,0,2,8] [11] [] t159883 = true := by
  decide +kernel
def t159882 : CertTree := (.branch false t189833 [(2,t189834),(5,t189835)])
theorem t159882_ok : checkTreeNode 11 72 12 [1,3,0,7,6,0,5,9,2,8] [] [] t159882 = true := by
  dsimp only [t159882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189833_ok,t189834_ok,t189835_ok]
  decide +kernel
def t159881 : CertTree := (.conflictDup 3 5 7 9)
theorem t159881_ok : checkTreeNode 11 72 12 [1,3,0,7,6,9,5,11,2,8] [] [] t159881 = true := by
  decide +kernel
def t159880 : CertTree := (.conflictDup 1 3 5 7)
theorem t159880_ok : checkTreeNode 11 72 12 [1,3,11,7,6,9,5,0,2,8] [] [] t159880 = true := by
  decide +kernel
def t159879 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159879_ok : checkTreeNode 11 72 12 [1,3,0,7,6,9,5,0,2,8] [11] [] t159879 = true := by
  decide +kernel
def t123597 : CertTree := (.conflictDup 5 7 7 9)
theorem t123597_ok : checkTreeNode 11 72 11 [1,3,0,0,9,7,5,10,2,6] [] [] t123597 = true := by
  decide +kernel
def t123596 : CertTree := (.branch false t159956 [(2,t159957),(7,t159958)])
theorem t123596_ok : checkTreeNode 11 72 11 [1,3,0,10,9,7,5,0,2,6] [] [] t123596 = true := by
  dsimp only [t123596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159956_ok,t159957_ok,t159958_ok]
  decide +kernel
def t123595 : CertTree := (.branch false t159953 [(3,t159954),(7,t159955)])
theorem t123595_ok : checkTreeNode 11 72 11 [1,3,10,0,9,7,5,0,2,6] [] [] t123595 = true := by
  dsimp only [t123595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159953_ok,t159954_ok,t159955_ok]
  decide +kernel
def t123594 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t123594_ok : checkTreeNode 11 72 11 [1,3,0,0,9,7,5,0,2,6] [10] [] t123594 = true := by
  decide +kernel
def t123593 : CertTree := (.conflictDup 5 7 7 9)
theorem t123593_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,5,10,2,6] [] [] t123593 = true := by
  decide +kernel
def t123592 : CertTree := (.branch false t159950 [(2,t159951),(7,t159952)])
theorem t123592_ok : checkTreeNode 11 72 11 [1,3,0,9,10,7,5,0,2,6] [] [] t123592 = true := by
  dsimp only [t123592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159950_ok,t159951_ok,t159952_ok]
  decide +kernel
def t123591 : CertTree := (.branch false t159947 [(4,t159948),(7,t159949)])
theorem t123591_ok : checkTreeNode 11 72 11 [1,3,10,9,0,7,5,0,2,6] [] [] t123591 = true := by
  dsimp only [t123591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159947_ok,t159948_ok,t159949_ok]
  decide +kernel
def t123590 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t123590_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,5,0,2,6] [10] [] t123590 = true := by
  decide +kernel
def t123589 : CertTree := (.conflictDup 4 6 7 10)
theorem t123589_ok : checkTreeNode 11 72 11 [1,3,0,0,7,10,5,9,2,6] [] [] t123589 = true := by
  decide +kernel
def t123588 : CertTree := (.conflictDup 3 5 7 10)
theorem t123588_ok : checkTreeNode 11 72 11 [1,3,0,10,7,0,5,9,2,6] [] [] t123588 = true := by
  decide +kernel
def t123587 : CertTree := (.conflictDup 0 3 6 8)
theorem t123587_ok : checkTreeNode 11 72 11 [1,3,10,0,7,0,5,9,2,6] [] [] t123587 = true := by
  decide +kernel
def t123586 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t123586_ok : checkTreeNode 11 72 11 [1,3,0,0,7,0,5,9,2,6] [10] [] t123586 = true := by
  decide +kernel
def t123585 : CertTree := (.branch false t159944 [(2,t159945),(3,t159946)])
theorem t123585_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,5,10,2,6] [] [] t123585 = true := by
  dsimp only [t123585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159944_ok,t159945_ok,t159946_ok]
  decide +kernel
def t123584 : CertTree := (.branch false t159941 [(2,t159942),(7,t159943)])
theorem t123584_ok : checkTreeNode 11 72 11 [1,3,0,10,7,9,5,0,2,6] [] [] t123584 = true := by
  dsimp only [t123584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159941_ok,t159942_ok,t159943_ok]
  decide +kernel
def t123583 : CertTree := (.conflictDup 0 3 5 7)
theorem t123583_ok : checkTreeNode 11 72 11 [1,3,10,0,7,9,5,0,2,6] [] [] t123583 = true := by
  decide +kernel
def t123582 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t123582_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,5,0,2,6] [10] [] t123582 = true := by
  decide +kernel
def t123581 : CertTree := (.branch false t159938 [(2,t159939),(5,t159940)])
theorem t123581_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,5,10,2,6] [] [] t123581 = true := by
  dsimp only [t123581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159938_ok,t159939_ok,t159940_ok]
  decide +kernel
def t123580 : CertTree := (.branch false t159935 [(2,t159936),(7,t159937)])
theorem t123580_ok : checkTreeNode 11 72 11 [1,3,0,9,7,10,5,0,2,6] [] [] t123580 = true := by
  dsimp only [t123580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159935_ok,t159936_ok,t159937_ok]
  decide +kernel
def t123579 : CertTree := (.branch false t159932 [(5,t159933),(7,t159934)])
theorem t123579_ok : checkTreeNode 11 72 11 [1,3,10,9,7,0,5,0,2,6] [] [] t123579 = true := by
  dsimp only [t123579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159932_ok,t159933_ok,t159934_ok]
  decide +kernel
def t123578 : CertTree := (.dual 13 [(1,p 0x2a520e4c731439882c518828c2),(1,p 0x2a4a0e3c7314318824318818c2)] [])
theorem t123578_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,5,0,2,6] [10] [] t123578 = true := by
  decide +kernel
def t123577 : CertTree := (.conflictDup 1 3 7 9)
theorem t123577_ok : checkTreeNode 11 72 11 [1,3,9,0,7,0,5,10,2,6] [] [] t123577 = true := by
  decide +kernel
def t123576 : CertTree := (.branch false t159929 [(3,t159930),(7,t159931)])
theorem t123576_ok : checkTreeNode 11 72 11 [1,3,9,0,7,10,5,0,2,6] [] [] t123576 = true := by
  dsimp only [t123576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159929_ok,t159930_ok,t159931_ok]
  decide +kernel
def t123575 : CertTree := (.branch false t159926 [(5,t159927),(7,t159928)])
theorem t123575_ok : checkTreeNode 11 72 11 [1,3,9,10,7,0,5,0,2,6] [] [] t123575 = true := by
  dsimp only [t123575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159926_ok,t159927_ok,t159928_ok]
  decide +kernel
def t123574 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t123574_ok : checkTreeNode 11 72 11 [1,3,9,0,7,0,5,0,2,6] [10] [] t123574 = true := by
  decide +kernel
def t123573 : CertTree := (.advance 7 9 t159925)
theorem t123573_ok : checkTreeNode 11 72 11 [1,3,0,7,0,10,5,9,2,6] [] [] t123573 = true := by
  dsimp only [t123573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159925_ok]
  decide +kernel
def t123572 : CertTree := (.conflictDup 3 5 7 10)
theorem t123572_ok : checkTreeNode 11 72 11 [1,3,0,7,10,0,5,9,2,6] [] [] t123572 = true := by
  decide +kernel
def t123571 : CertTree := (.conflictDup 2 4 7 10)
theorem t123571_ok : checkTreeNode 11 72 11 [1,3,10,7,0,0,5,9,2,6] [] [] t123571 = true := by
  decide +kernel
def t123570 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t123570_ok : checkTreeNode 11 72 11 [1,3,0,7,0,0,5,9,2,6] [10] [] t123570 = true := by
  decide +kernel
def t123569 : CertTree := (.branch false t159922 [(2,t159923),(4,t159924)])
theorem t123569_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,5,10,2,6] [] [] t123569 = true := by
  dsimp only [t123569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159922_ok,t159923_ok,t159924_ok]
  decide +kernel
def t123568 : CertTree := (.branch false t159919 [(2,t159920),(7,t159921)])
theorem t123568_ok : checkTreeNode 11 72 11 [1,3,0,7,10,9,5,0,2,6] [] [] t123568 = true := by
  dsimp only [t123568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159919_ok,t159920_ok,t159921_ok]
  decide +kernel
def t123567 : CertTree := (.conflictDup 0 3 5 7)
theorem t123567_ok : checkTreeNode 11 72 11 [1,3,10,7,0,9,5,0,2,6] [] [] t123567 = true := by
  decide +kernel
def t123566 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t123566_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,5,0,2,6] [10] [] t123566 = true := by
  decide +kernel
def t123565 : CertTree := (.branch false t159916 [(2,t159917),(5,t159918)])
theorem t123565_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,5,10,2,6] [] [] t123565 = true := by
  dsimp only [t123565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159916_ok,t159917_ok,t159918_ok]
  decide +kernel
def t123564 : CertTree := (.branch false t159913 [(2,t159914),(7,t159915)])
theorem t123564_ok : checkTreeNode 11 72 11 [1,3,0,7,9,10,5,0,2,6] [] [] t123564 = true := by
  dsimp only [t123564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159913_ok,t159914_ok,t159915_ok]
  decide +kernel
def t123563 : CertTree := (.branch false t159910 [(5,t159911),(7,t159912)])
theorem t123563_ok : checkTreeNode 11 72 11 [1,3,10,7,9,0,5,0,2,6] [] [] t123563 = true := by
  dsimp only [t123563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159910_ok,t159911_ok,t159912_ok]
  decide +kernel
def t123562 : CertTree := (.dual 13 [(1,p 0x2a520e4c731439882c518828c2),(1,p 0x2a4a0e3c7314318824318818c2)] [])
theorem t123562_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,5,0,2,6] [10] [] t123562 = true := by
  decide +kernel
def t123561 : CertTree := (.conflictDup 1 3 7 9)
theorem t123561_ok : checkTreeNode 11 72 11 [1,3,9,7,0,0,5,10,2,6] [] [] t123561 = true := by
  decide +kernel
def t123560 : CertTree := (.branch false t159907 [(4,t159908),(7,t159909)])
theorem t123560_ok : checkTreeNode 11 72 11 [1,3,9,7,0,10,5,0,2,6] [] [] t123560 = true := by
  dsimp only [t123560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159907_ok,t159908_ok,t159909_ok]
  decide +kernel
def t123559 : CertTree := (.branch false t159904 [(5,t159905),(7,t159906)])
theorem t123559_ok : checkTreeNode 11 72 11 [1,3,9,7,10,0,5,0,2,6] [] [] t123559 = true := by
  dsimp only [t123559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159904_ok,t159905_ok,t159906_ok]
  decide +kernel
def t123558 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t123558_ok : checkTreeNode 11 72 11 [1,3,9,7,0,0,5,0,2,6] [10] [] t123558 = true := by
  decide +kernel
def t123557 : CertTree := (.conflictDup 4 7 7 10)
theorem t123557_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,5,10,2,7] [] [] t123557 = true := by
  decide +kernel
def t123556 : CertTree := (.advance 5 7 t159903)
theorem t123556_ok : checkTreeNode 11 72 11 [1,3,0,10,8,6,5,0,2,7] [] [] t123556 = true := by
  dsimp only [t123556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159903_ok]
  decide +kernel
def t123555 : CertTree := (.conflictDup 0 3 4 6)
theorem t123555_ok : checkTreeNode 11 72 11 [1,3,10,0,8,6,5,0,2,7] [] [] t123555 = true := by
  decide +kernel
def t123554 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t123554_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,5,0,2,7] [10] [] t123554 = true := by
  decide +kernel
def t123553 : CertTree := (.advance 5 7 t159902)
theorem t123553_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,5,10,2,7] [] [] t123553 = true := by
  dsimp only [t123553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159902_ok]
  decide +kernel
def t123552 : CertTree := (.advance 5 7 t159901)
theorem t123552_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,5,0,2,7] [] [] t123552 = true := by
  dsimp only [t123552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159901_ok]
  decide +kernel
def t123551 : CertTree := (.advance 5 7 t159900)
theorem t123551_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,5,0,2,7] [] [] t123551 = true := by
  dsimp only [t123551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159900_ok]
  decide +kernel
def t123550 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t123550_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,5,0,2,7] [10] [] t123550 = true := by
  decide +kernel
def t123549 : CertTree := (.advance 5 7 t159899)
theorem t123549_ok : checkTreeNode 11 72 11 [1,3,0,9,7,6,5,0,2,8] [] [] t123549 = true := by
  dsimp only [t123549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159899_ok]
  decide +kernel
def t123548 : CertTree := (.advance 5 7 t159898)
theorem t123548_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,5,0,2,8] [] [] t123548 = true := by
  dsimp only [t123548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159898_ok]
  decide +kernel
def t123547 : CertTree := (.advance 5 7 t159897)
theorem t123547_ok : checkTreeNode 11 72 11 [1,3,9,7,0,6,5,0,2,8] [] [] t123547 = true := by
  dsimp only [t123547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159897_ok]
  decide +kernel
def t123546 : CertTree := (.conflictDup 4 7 7 10)
theorem t123546_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,5,10,2,7] [] [] t123546 = true := by
  decide +kernel
def t123545 : CertTree := (.branch false t159894 [(2,t159895),(7,t159896)])
theorem t123545_ok : checkTreeNode 11 72 11 [1,3,0,10,6,8,5,0,2,7] [] [] t123545 = true := by
  dsimp only [t123545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159894_ok,t159895_ok,t159896_ok]
  decide +kernel
def t123544 : CertTree := (.conflictDup 1 3 5 7)
theorem t123544_ok : checkTreeNode 11 72 11 [1,3,10,0,6,8,5,0,2,7] [] [] t123544 = true := by
  decide +kernel
def t123543 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t123543_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,5,0,2,7] [10] [] t123543 = true := by
  decide +kernel
def t123542 : CertTree := (.branch false t159891 [(2,t159892),(5,t159893)])
theorem t123542_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,5,10,2,7] [] [] t123542 = true := by
  dsimp only [t123542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159891_ok,t159892_ok,t159893_ok]
  decide +kernel
def t123541 : CertTree := (.branch false t159888 [(2,t159889),(7,t159890)])
theorem t123541_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,5,0,2,7] [] [] t123541 = true := by
  dsimp only [t123541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159888_ok,t159889_ok,t159890_ok]
  decide +kernel
def t123540 : CertTree := (.conflictDup 0 3 3 5)
theorem t123540_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,5,0,2,7] [] [] t123540 = true := by
  decide +kernel
def t123539 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t123539_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,5,0,2,7] [10] [] t123539 = true := by
  decide +kernel
def t123538 : CertTree := (.conflictDup 0 3 7 9)
theorem t123538_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,5,10,2,7] [] [] t123538 = true := by
  decide +kernel
def t123537 : CertTree := (.advance 1 3 t159887)
theorem t123537_ok : checkTreeNode 11 72 11 [1,3,8,0,6,10,5,0,2,7] [] [] t123537 = true := by
  dsimp only [t123537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159887_ok]
  decide +kernel
def t123536 : CertTree := (.advance 1 3 t159886)
theorem t123536_ok : checkTreeNode 11 72 11 [1,3,8,10,6,0,5,0,2,7] [] [] t123536 = true := by
  dsimp only [t123536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159886_ok]
  decide +kernel
def t123535 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t123535_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,5,0,2,7] [10] [] t123535 = true := by
  decide +kernel
def t123534 : CertTree := (.branch false t159883 [(2,t159884),(7,t159885)])
theorem t123534_ok : checkTreeNode 11 72 11 [1,3,0,9,6,7,5,0,2,8] [] [] t123534 = true := by
  dsimp only [t123534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159883_ok,t159884_ok,t159885_ok]
  decide +kernel
def t123533 : CertTree := (.conflictDup 3 6 7 10)
theorem t123533_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,5,10,2,9] [] [] t123533 = true := by
  decide +kernel
def t123532 : CertTree := (.conflictDup 2 4 4 7)
theorem t123532_ok : checkTreeNode 11 72 11 [1,3,10,8,6,7,5,0,2,9] [] [] t123532 = true := by
  decide +kernel
def t123531 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t123531_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,5,0,2,9] [10] [] t123531 = true := by
  decide +kernel
def t123530 : CertTree := (.advance 7 9 t159882)
theorem t123530_ok : checkTreeNode 11 72 11 [1,3,0,7,6,0,5,9,2,8] [] [] t123530 = true := by
  dsimp only [t123530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159882_ok]
  decide +kernel
def t123529 : CertTree := (.branch false t159879 [(2,t159880),(7,t159881)])
theorem t123529_ok : checkTreeNode 11 72 11 [1,3,0,7,6,9,5,0,2,8] [] [] t123529 = true := by
  dsimp only [t123529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159879_ok,t159880_ok,t159881_ok]
  decide +kernel
def t84845 : CertTree := (.dual 4 [(1,p 0x34b1c318818c2),(1,p 0x59218c6)] [])
theorem t84845_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,5,9,2,6] [] [] t84845 = true := by
  decide +kernel
def t84844 : CertTree := (.branch false t123594 [(2,t123595),(3,t123596),(7,t123597)])
theorem t84844_ok : checkTreeNode 11 72 10 [1,3,0,0,9,7,5,0,2,6] [] [] t84844 = true := by
  dsimp only [t84844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123594_ok,t123595_ok,t123596_ok,t123597_ok]
  decide +kernel
def t84843 : CertTree := (.branch false t123590 [(2,t123591),(4,t123592),(7,t123593)])
theorem t84843_ok : checkTreeNode 11 72 10 [1,3,0,9,0,7,5,0,2,6] [] [] t84843 = true := by
  dsimp only [t84843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123590_ok,t123591_ok,t123592_ok,t123593_ok]
  decide +kernel
def t84842 : CertTree := (.conflictDup 1 3 5 7)
theorem t84842_ok : checkTreeNode 11 72 10 [1,3,9,0,0,7,5,0,2,6] [] [] t84842 = true := by
  decide +kernel
def t84841 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t84841_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,5,0,2,6] [9] [] t84841 = true := by
  decide +kernel
def t84840 : CertTree := (.branch false t123586 [(2,t123587),(3,t123588),(5,t123589)])
theorem t84840_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,5,9,2,6] [] [] t84840 = true := by
  dsimp only [t84840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123586_ok,t123587_ok,t123588_ok,t123589_ok]
  decide +kernel
def t84839 : CertTree := (.branch false t123582 [(2,t123583),(3,t123584),(7,t123585)])
theorem t84839_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,5,0,2,6] [] [] t84839 = true := by
  dsimp only [t84839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123582_ok,t123583_ok,t123584_ok,t123585_ok]
  decide +kernel
def t84838 : CertTree := (.branch false t123578 [(2,t123579),(5,t123580),(7,t123581)])
theorem t84838_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,5,0,2,6] [] [] t84838 = true := by
  dsimp only [t84838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123578_ok,t123579_ok,t123580_ok,t123581_ok]
  decide +kernel
def t84837 : CertTree := (.branch false t123574 [(3,t123575),(5,t123576),(7,t123577)])
theorem t84837_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,5,0,2,6] [] [] t84837 = true := by
  dsimp only [t84837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123574_ok,t123575_ok,t123576_ok,t123577_ok]
  decide +kernel
def t84836 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b24318818c2),(3333,p 0x18c61218c6)] [])
theorem t84836_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,5,0,2,6] [9] [] t84836 = true := by
  decide +kernel
def t84835 : CertTree := (.branch false t123570 [(2,t123571),(4,t123572),(5,t123573)])
theorem t84835_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,5,9,2,6] [] [] t84835 = true := by
  dsimp only [t84835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123570_ok,t123571_ok,t123572_ok,t123573_ok]
  decide +kernel
def t84834 : CertTree := (.branch false t123566 [(2,t123567),(4,t123568),(7,t123569)])
theorem t84834_ok : checkTreeNode 11 72 10 [1,3,0,7,0,9,5,0,2,6] [] [] t84834 = true := by
  dsimp only [t84834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123566_ok,t123567_ok,t123568_ok,t123569_ok]
  decide +kernel
def t84833 : CertTree := (.branch false t123562 [(2,t123563),(5,t123564),(7,t123565)])
theorem t84833_ok : checkTreeNode 11 72 10 [1,3,0,7,9,0,5,0,2,6] [] [] t84833 = true := by
  dsimp only [t84833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123562_ok,t123563_ok,t123564_ok,t123565_ok]
  decide +kernel
def t84832 : CertTree := (.branch false t123558 [(4,t123559),(5,t123560),(7,t123561)])
theorem t84832_ok : checkTreeNode 11 72 10 [1,3,9,7,0,0,5,0,2,6] [] [] t84832 = true := by
  dsimp only [t84832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123558_ok,t123559_ok,t123560_ok,t123561_ok]
  decide +kernel
def t84831 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t84831_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,5,0,2,6] [9] [] t84831 = true := by
  decide +kernel
def t84830 : CertTree := (.branch false t123554 [(2,t123555),(3,t123556),(7,t123557)])
theorem t84830_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,5,0,2,7] [] [] t84830 = true := by
  dsimp only [t84830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123554_ok,t123555_ok,t123556_ok,t123557_ok]
  decide +kernel
def t84829 : CertTree := (.branch false t123550 [(2,t123551),(4,t123552),(7,t123553)])
theorem t84829_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,5,0,2,7] [] [] t84829 = true := by
  dsimp only [t84829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123550_ok,t123551_ok,t123552_ok,t123553_ok]
  decide +kernel
def t84828 : CertTree := (.conflictDup 5 7 7 9)
theorem t84828_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,5,9,2,8] [] [] t84828 = true := by
  decide +kernel
def t84827 : CertTree := (.advance 8 10 t123549)
theorem t84827_ok : checkTreeNode 11 72 10 [1,3,0,9,7,6,5,0,2,8] [] [] t84827 = true := by
  dsimp only [t84827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123549_ok]
  decide +kernel
def t84826 : CertTree := (.conflictDup 0 3 4 6)
theorem t84826_ok : checkTreeNode 11 72 10 [1,3,9,0,7,6,5,0,2,8] [] [] t84826 = true := by
  decide +kernel
def t84825 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t84825_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,5,0,2,8] [9] [] t84825 = true := by
  decide +kernel
def t84824 : CertTree := (.conflictDup 5 7 8 10)
theorem t84824_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,5,0,2,9] [] [] t84824 = true := by
  decide +kernel
def t84823 : CertTree := (.conflictDup 5 7 7 9)
theorem t84823_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,5,9,2,0] [] [] t84823 = true := by
  decide +kernel
def t84822 : CertTree := (.conflictDup 0 3 4 6)
theorem t84822_ok : checkTreeNode 11 72 10 [1,3,9,8,7,6,5,0,2,0] [] [] t84822 = true := by
  decide +kernel
def t84821 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84821_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,5,0,2,0] [9] [] t84821 = true := by
  decide +kernel
def t84820 : CertTree := (.conflictDup 5 7 7 9)
theorem t84820_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,5,9,2,8] [] [] t84820 = true := by
  decide +kernel
def t84819 : CertTree := (.advance 8 10 t123548)
theorem t84819_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,5,0,2,8] [] [] t84819 = true := by
  dsimp only [t84819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123548_ok]
  decide +kernel
def t84818 : CertTree := (.advance 8 10 t123547)
theorem t84818_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,5,0,2,8] [] [] t84818 = true := by
  dsimp only [t84818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123547_ok]
  decide +kernel
def t84817 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t84817_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,5,0,2,8] [9] [] t84817 = true := by
  decide +kernel
def t84816 : CertTree := (.conflictDup 5 7 8 10)
theorem t84816_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,5,0,2,9] [] [] t84816 = true := by
  decide +kernel
def t84815 : CertTree := (.conflictDup 5 7 7 9)
theorem t84815_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,5,9,2,0] [] [] t84815 = true := by
  decide +kernel
def t84814 : CertTree := (.conflictDup 1 4 4 7)
theorem t84814_ok : checkTreeNode 11 72 10 [1,3,9,7,8,6,5,0,2,0] [] [] t84814 = true := by
  decide +kernel
def t84813 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84813_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,5,0,2,0] [9] [] t84813 = true := by
  decide +kernel
def t84812 : CertTree := (.branch false t123543 [(2,t123544),(3,t123545),(7,t123546)])
theorem t84812_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,5,0,2,7] [] [] t84812 = true := by
  dsimp only [t84812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123543_ok,t123544_ok,t123545_ok,t123546_ok]
  decide +kernel
def t84811 : CertTree := (.branch false t123539 [(2,t123540),(5,t123541),(7,t123542)])
theorem t84811_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,5,0,2,7] [] [] t84811 = true := by
  dsimp only [t84811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123539_ok,t123540_ok,t123541_ok,t123542_ok]
  decide +kernel
def t84810 : CertTree := (.branch false t123535 [(3,t123536),(5,t123537),(7,t123538)])
theorem t84810_ok : checkTreeNode 11 72 10 [1,3,8,0,6,0,5,0,2,7] [] [] t84810 = true := by
  dsimp only [t84810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123535_ok,t123536_ok,t123537_ok,t123538_ok]
  decide +kernel
def t84809 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t84809_ok : checkTreeNode 11 72 10 [1,3,0,0,6,7,5,9,2,8] [] [] t84809 = true := by
  decide +kernel
def t84808 : CertTree := (.advance 8 10 t123534)
theorem t84808_ok : checkTreeNode 11 72 10 [1,3,0,9,6,7,5,0,2,8] [] [] t84808 = true := by
  dsimp only [t84808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123534_ok]
  decide +kernel
def t84807 : CertTree := (.conflictDup 1 3 5 7)
theorem t84807_ok : checkTreeNode 11 72 10 [1,3,9,0,6,7,5,0,2,8] [] [] t84807 = true := by
  decide +kernel
def t84806 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t84806_ok : checkTreeNode 11 72 10 [1,3,0,0,6,7,5,0,2,8] [9] [] t84806 = true := by
  decide +kernel
def t84805 : CertTree := (.branch false t123531 [(2,t123532),(7,t123533)])
theorem t84805_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,5,0,2,9] [] [] t84805 = true := by
  dsimp only [t84805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123531_ok,t123532_ok,t123533_ok]
  decide +kernel
def t84804 : CertTree := (.conflictDup 3 5 6 8)
theorem t84804_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,5,9,2,0] [] [] t84804 = true := by
  decide +kernel
def t84803 : CertTree := (.conflictDup 1 3 5 7)
theorem t84803_ok : checkTreeNode 11 72 10 [1,3,9,8,6,7,5,0,2,0] [] [] t84803 = true := by
  decide +kernel
def t84802 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84802_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,5,0,2,0] [9] [] t84802 = true := by
  decide +kernel
def t84801 : CertTree := (.advance 8 10 t123530)
theorem t84801_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,5,9,2,8] [] [] t84801 = true := by
  dsimp only [t84801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123530_ok]
  decide +kernel
def t84800 : CertTree := (.advance 8 10 t123529)
theorem t84800_ok : checkTreeNode 11 72 10 [1,3,0,7,6,9,5,0,2,8] [] [] t84800 = true := by
  dsimp only [t84800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123529_ok]
  decide +kernel
def t84799 : CertTree := (.conflictDup 0 3 3 5)
theorem t84799_ok : checkTreeNode 11 72 10 [1,3,9,7,6,0,5,0,2,8] [] [] t84799 = true := by
  decide +kernel
def t84798 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t84798_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,5,0,2,8] [9] [] t84798 = true := by
  decide +kernel
def t84797 : CertTree := (.conflictDup 0 3 8 10)
theorem t84797_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,5,0,2,9] [] [] t84797 = true := by
  decide +kernel
def t84796 : CertTree := (.conflictDup 0 3 7 9)
theorem t84796_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,5,9,2,0] [] [] t84796 = true := by
  decide +kernel
def t84795 : CertTree := (.conflictDup 1 4 4 7)
theorem t84795_ok : checkTreeNode 11 72 10 [1,3,7,9,6,8,5,0,2,0] [] [] t84795 = true := by
  decide +kernel
def t84794 : CertTree := (.dual 30 [(1,p 0xa94a495290714830841478c41852082902),(2,p 0x54a524a94838841868a41842082102),(2,p 0xa94a48a4202908),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t84794_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,5,0,2,0] [9] [] t84794 = true := by
  decide +kernel
def t50746 : CertTree := (.branch false t84841 [(2,t84842),(3,t84843),(4,t84844),(7,t84845)])
theorem t50746_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,5,0,2,6] [] [] t50746 = true := by
  dsimp only [t50746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84841_ok,t84842_ok,t84843_ok,t84844_ok,t84845_ok]
  decide +kernel
def t50745 : CertTree := (.branch false t84836 [(2,t84837),(3,t84838),(5,t84839),(7,t84840)])
theorem t50745_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,5,0,2,6] [] [] t50745 = true := by
  dsimp only [t50745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84836_ok,t84837_ok,t84838_ok,t84839_ok,t84840_ok]
  decide +kernel
def t50744 : CertTree := (.branch false t84831 [(2,t84832),(4,t84833),(5,t84834),(7,t84835)])
theorem t50744_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,5,0,2,6] [] [] t50744 = true := by
  dsimp only [t50744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84831_ok,t84832_ok,t84833_ok,t84834_ok,t84835_ok]
  decide +kernel
def t50743 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t50743_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,5,8,2,7] [] [] t50743 = true := by
  decide +kernel
def t50742 : CertTree := (.advance 8 10 t84830)
theorem t50742_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,5,0,2,7] [] [] t50742 = true := by
  dsimp only [t50742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84830_ok]
  decide +kernel
def t50741 : CertTree := (.advance 8 10 t84829)
theorem t50741_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,5,0,2,7] [] [] t50741 = true := by
  dsimp only [t50741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84829_ok]
  decide +kernel
def t50740 : CertTree := (.conflictDup 1 3 5 7)
theorem t50740_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,5,0,2,7] [] [] t50740 = true := by
  decide +kernel
def t50739 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t50739_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,5,0,2,7] [8] [] t50739 = true := by
  decide +kernel
def t50738 : CertTree := (.branch false t84825 [(2,t84826),(3,t84827),(7,t84828)])
theorem t50738_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,5,0,2,8] [] [] t50738 = true := by
  dsimp only [t50738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84825_ok,t84826_ok,t84827_ok,t84828_ok]
  decide +kernel
def t50737 : CertTree := (.conflictDup 4 6 6 8)
theorem t50737_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,5,8,2,0] [] [] t50737 = true := by
  decide +kernel
def t50736 : CertTree := (.branch false t84821 [(2,t84822),(7,t84823),(9,t84824)])
theorem t50736_ok : checkTreeNode 11 72 9 [1,3,0,8,7,6,5,0,2,0] [] [] t50736 = true := by
  dsimp only [t50736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84821_ok,t84822_ok,t84823_ok,t84824_ok]
  decide +kernel
def t50735 : CertTree := (.conflictDup 1 3 5 7)
theorem t50735_ok : checkTreeNode 11 72 9 [1,3,8,0,7,6,5,0,2,0] [] [] t50735 = true := by
  decide +kernel
def t50734 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50734_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,5,0,2,0] [8] [] t50734 = true := by
  decide +kernel
def t50733 : CertTree := (.branch false t84817 [(2,t84818),(4,t84819),(7,t84820)])
theorem t50733_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,5,0,2,8] [] [] t50733 = true := by
  dsimp only [t50733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84817_ok,t84818_ok,t84819_ok,t84820_ok]
  decide +kernel
def t50732 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t50732_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,5,8,2,0] [] [] t50732 = true := by
  decide +kernel
def t50731 : CertTree := (.branch false t84813 [(2,t84814),(7,t84815),(9,t84816)])
theorem t50731_ok : checkTreeNode 11 72 9 [1,3,0,7,8,6,5,0,2,0] [] [] t50731 = true := by
  dsimp only [t50731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84813_ok,t84814_ok,t84815_ok,t84816_ok]
  decide +kernel
def t50730 : CertTree := (.conflictDup 1 3 5 7)
theorem t50730_ok : checkTreeNode 11 72 9 [1,3,8,7,0,6,5,0,2,0] [] [] t50730 = true := by
  decide +kernel
def t50729 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t50729_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,5,0,2,0] [8] [] t50729 = true := by
  decide +kernel
def t50728 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t50728_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,8,2,7] [] [] t50728 = true := by
  decide +kernel
def t50727 : CertTree := (.advance 8 10 t84812)
theorem t50727_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,5,0,2,7] [] [] t50727 = true := by
  dsimp only [t50727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84812_ok]
  decide +kernel
def t50726 : CertTree := (.advance 8 10 t84811)
theorem t50726_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,5,0,2,7] [] [] t50726 = true := by
  dsimp only [t50726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84811_ok]
  decide +kernel
def t50725 : CertTree := (.advance 8 10 t84810)
theorem t50725_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,5,0,2,7] [] [] t50725 = true := by
  dsimp only [t50725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84810_ok]
  decide +kernel
def t50724 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t50724_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,0,2,7] [8] [] t50724 = true := by
  decide +kernel
def t50723 : CertTree := (.dual 4 [(1,p 0x78c628b1c318818c2),(1,p 0x18c61218c6),(1,p 0x2108)] [])
theorem t50723_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,7,2,8] [] [] t50723 = true := by
  decide +kernel
def t50722 : CertTree := (.conflictDup 4 6 6 9)
theorem t50722_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,5,7,2,0] [] [] t50722 = true := by
  decide +kernel
def t50721 : CertTree := (.conflictDup 3 5 6 9)
theorem t50721_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,5,7,2,0] [] [] t50721 = true := by
  decide +kernel
def t50720 : CertTree := (.conflictDup 0 3 6 8)
theorem t50720_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,5,7,2,0] [] [] t50720 = true := by
  decide +kernel
def t50719 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t50719_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,7,2,0] [8] [] t50719 = true := by
  decide +kernel
def t50718 : CertTree := (.branch false t84806 [(2,t84807),(3,t84808),(7,t84809)])
theorem t50718_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,5,0,2,8] [] [] t50718 = true := by
  dsimp only [t50718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84806_ok,t84807_ok,t84808_ok,t84809_ok]
  decide +kernel
def t50717 : CertTree := (.conflictDup 4 6 6 8)
theorem t50717_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,5,8,2,0] [] [] t50717 = true := by
  decide +kernel
def t50716 : CertTree := (.branch false t84802 [(2,t84803),(7,t84804),(9,t84805)])
theorem t50716_ok : checkTreeNode 11 72 9 [1,3,0,8,6,7,5,0,2,0] [] [] t50716 = true := by
  dsimp only [t50716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84802_ok,t84803_ok,t84804_ok,t84805_ok]
  decide +kernel
def t50715 : CertTree := (.conflictDup 0 3 5 7)
theorem t50715_ok : checkTreeNode 11 72 9 [1,3,8,0,6,7,5,0,2,0] [] [] t50715 = true := by
  decide +kernel
def t50714 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50714_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,5,0,2,0] [8] [] t50714 = true := by
  decide +kernel
def t50713 : CertTree := (.branch false t84798 [(2,t84799),(5,t84800),(7,t84801)])
theorem t50713_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,5,0,2,8] [] [] t50713 = true := by
  dsimp only [t50713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84798_ok,t84799_ok,t84800_ok,t84801_ok]
  decide +kernel
def t50712 : CertTree := (.conflictDup 3 5 6 8)
theorem t50712_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,5,8,2,0] [] [] t50712 = true := by
  decide +kernel
def t50711 : CertTree := (.conflictDup 3 5 5 7)
theorem t50711_ok : checkTreeNode 11 72 9 [1,3,0,7,6,8,5,0,2,0] [] [] t50711 = true := by
  decide +kernel
def t50710 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c73143988),(666,p 0x1529492a520e4473143988),(4667,p 0x5294)] [])
theorem t50710_ok : checkTreeNode 11 72 9 [1,3,8,7,6,0,5,0,2,0] [] [] t50710 = true := by
  decide +kernel
def t50709 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50709_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,5,0,2,0] [8] [] t50709 = true := by
  decide +kernel
def t50708 : CertTree := (.conflictDup 1 3 8 10)
theorem t50708_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,5,0,2,8] [] [] t50708 = true := by
  decide +kernel
def t50707 : CertTree := (.conflictDup 1 3 7 9)
theorem t50707_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,5,8,2,0] [] [] t50707 = true := by
  decide +kernel
def t50706 : CertTree := (.branch false t84794 [(3,t84795),(7,t84796),(9,t84797)])
theorem t50706_ok : checkTreeNode 11 72 9 [1,3,7,0,6,8,5,0,2,0] [] [] t50706 = true := by
  dsimp only [t50706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84794_ok,t84795_ok,t84796_ok,t84797_ok]
  decide +kernel
def t50705 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c73143988),(666,p 0x1529492a520e4473143988),(4667,p 0x5294)] [])
theorem t50705_ok : checkTreeNode 11 72 9 [1,3,7,8,6,0,5,0,2,0] [] [] t50705 = true := by
  decide +kernel
def t50704 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t50704_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,5,0,2,0] [8] [] t50704 = true := by
  decide +kernel
def t25994 : CertTree := (.dual 10000 [(3333,p 0x112cb1c318818c2),(3334,p 0x162108)] [])
theorem t25994_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,5,7,2,6] [] [] t25994 = true := by
  decide +kernel
def t25993 : CertTree := (.advance 8 10 t50746)
theorem t25993_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,5,0,2,6] [] [] t25993 = true := by
  dsimp only [t25993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50746_ok]
  decide +kernel
def t25992 : CertTree := (.advance 8 10 t50745)
theorem t25992_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,5,0,2,6] [] [] t25992 = true := by
  dsimp only [t25992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50745_ok]
  decide +kernel
def t25991 : CertTree := (.advance 8 10 t50744)
theorem t25991_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,5,0,2,6] [] [] t25991 = true := by
  dsimp only [t25991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50744_ok]
  decide +kernel
def t25990 : CertTree := (.dual 2 [(1,p 0x94206962108),(1,p 0x6962108)] [])
theorem t25990_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,5,0,2,6] [] [] t25990 = true := by
  decide +kernel
def t25989 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t25989_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,5,0,2,6] [7] [] t25989 = true := by
  decide +kernel
def t25988 : CertTree := (.branch false t50739 [(2,t50740),(3,t50741),(4,t50742),(7,t50743)])
theorem t25988_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,5,0,2,7] [] [] t25988 = true := by
  dsimp only [t25988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50739_ok,t50740_ok,t50741_ok,t50742_ok,t50743_ok]
  decide +kernel
def t25987 : CertTree := (.dual 10001 [(455,p 0xa94a48a520528e34d24418820c2),(227,p 0x54a524529034d24418820c2),(454,p 0x54a524529034d24418818c2),(1591,p 0x2a529229481a58e18c4),(228,p 0x2a529229481a48e18c4),(227,p 0x2a52922948162108)] [])
theorem t25987_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,5,7,2,0] [] [] t25987 = true := by
  decide +kernel
def t25986 : CertTree := (.branch false t50734 [(2,t50735),(3,t50736),(7,t50737),(9,t50738)])
theorem t25986_ok : checkTreeNode 11 72 8 [1,3,0,0,7,6,5,0,2,0] [] [] t25986 = true := by
  dsimp only [t25986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50734_ok,t50735_ok,t50736_ok,t50737_ok,t50738_ok]
  decide +kernel
def t25985 : CertTree := (.branch false t50729 [(2,t50730),(4,t50731),(7,t50732),(9,t50733)])
theorem t25985_ok : checkTreeNode 11 72 8 [1,3,0,7,0,6,5,0,2,0] [] [] t25985 = true := by
  dsimp only [t25985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50729_ok,t50730_ok,t50731_ok,t50732_ok,t50733_ok]
  decide +kernel
def t25984 : CertTree := (.conflictDup 0 3 5 7)
theorem t25984_ok : checkTreeNode 11 72 8 [1,3,7,0,0,6,5,0,2,0] [] [] t25984 = true := by
  decide +kernel
def t25983 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t25983_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,5,0,2,0] [7] [] t25983 = true := by
  decide +kernel
def t25982 : CertTree := (.branch false t50724 [(2,t50725),(3,t50726),(5,t50727),(7,t50728)])
theorem t25982_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,5,0,2,7] [] [] t25982 = true := by
  dsimp only [t25982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50724_ok,t50725_ok,t50726_ok,t50727_ok,t50728_ok]
  decide +kernel
def t25981 : CertTree := (.branch false t50719 [(2,t50720),(3,t50721),(5,t50722),(9,t50723)])
theorem t25981_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,5,7,2,0] [] [] t25981 = true := by
  dsimp only [t25981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50719_ok,t50720_ok,t50721_ok,t50722_ok,t50723_ok]
  decide +kernel
def t25980 : CertTree := (.branch false t50714 [(2,t50715),(3,t50716),(7,t50717),(9,t50718)])
theorem t25980_ok : checkTreeNode 11 72 8 [1,3,0,0,6,7,5,0,2,0] [] [] t25980 = true := by
  dsimp only [t25980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50714_ok,t50715_ok,t50716_ok,t50717_ok,t50718_ok]
  decide +kernel
def t25979 : CertTree := (.branch false t50709 [(2,t50710),(5,t50711),(7,t50712),(9,t50713)])
theorem t25979_ok : checkTreeNode 11 72 8 [1,3,0,7,6,0,5,0,2,0] [] [] t25979 = true := by
  dsimp only [t25979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50709_ok,t50710_ok,t50711_ok,t50712_ok,t50713_ok]
  decide +kernel
def t25978 : CertTree := (.branch false t50704 [(3,t50705),(5,t50706),(7,t50707),(9,t50708)])
theorem t25978_ok : checkTreeNode 11 72 8 [1,3,7,0,6,0,5,0,2,0] [] [] t25978 = true := by
  dsimp only [t25978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50704_ok,t50705_ok,t50706_ok,t50707_ok,t50708_ok]
  decide +kernel
def t25977 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t25977_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,5,0,2,0] [7] [] t25977 = true := by
  decide +kernel
def t10541 : CertTree := (.dual 2 [(1,p 0x99e6962108),(1,p 0x1e6962108)] [])
theorem t10541_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,0,0,2,5] [] [] t10541 = true := by
  decide +kernel
def t10540 : CertTree := (.dual 30 [(1,p 0x1555544f34518828c2),(2,p 0x155513cd2c418820c2),(2,p 0x153cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t10540_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,0,2,5] [6] [] t10540 = true := by
  decide +kernel
def t10532 : CertTree := (.branch false t25989 [(2,t25990),(3,t25991),(4,t25992),(5,t25993),(7,t25994)])
theorem t10532_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,5,0,2,6] [] [] t10532 = true := by
  dsimp only [t10532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25989_ok,t25990_ok,t25991_ok,t25992_ok,t25993_ok,t25994_ok]
  decide +kernel
def t10531 : CertTree := (.dual 3 [(1,p 0x15294914a40f34b1c318818c2)] [])
theorem t10531_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,5,6,2,0] [] [] t10531 = true := by
  decide +kernel
def t10530 : CertTree := (.branch false t25983 [(2,t25984),(3,t25985),(4,t25986),(7,t25987),(9,t25988)])
theorem t10530_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,5,0,2,0] [] [] t10530 = true := by
  dsimp only [t10530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25983_ok,t25984_ok,t25985_ok,t25986_ok,t25987_ok,t25988_ok]
  decide +kernel
def t10529 : CertTree := (.branch false t25977 [(2,t25978),(3,t25979),(5,t25980),(7,t25981),(9,t25982)])
theorem t10529_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,5,0,2,0] [] [] t10529 = true := by
  dsimp only [t10529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25977_ok,t25978_ok,t25979_ok,t25980_ok,t25981_ok,t25982_ok]
  decide +kernel
end Pure11L72
