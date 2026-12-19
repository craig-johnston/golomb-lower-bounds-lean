import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225857 : CertTree := (.conflictDup 2 4 7 10)
theorem t225857_ok : checkTreeNode 11 72 16 [1,2,15,5,8,6,12,9,7,4] [10] [] t225857 = true := by
  decide +kernel
def t225856 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225856_ok : checkTreeNode 11 72 16 [1,2,0,5,8,6,12,9,7,4] [15,10] [] t225856 = true := by
  decide +kernel
def t220415 : CertTree := (.branch false t225856 [(2,t225857)])
theorem t220415_ok : checkTreeNode 11 72 15 [1,2,0,5,8,6,12,9,7,4] [10] [] t220415 = true := by
  dsimp only [t220415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225856_ok,t225857_ok]
  decide +kernel
def t220414 : CertTree := (.conflictDup 2 4 6 10)
theorem t220414_ok : checkTreeNode 11 72 15 [1,2,14,8,12,11,7,6,4,5] [] [] t220414 = true := by
  decide +kernel
def t220413 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220413_ok : checkTreeNode 11 72 15 [1,2,0,8,12,11,7,6,4,5] [14] [] t220413 = true := by
  decide +kernel
def t207882 : CertTree := (.advance 4 6 t220415)
theorem t207882_ok : checkTreeNode 11 72 14 [1,2,0,5,8,6,12,9,7,4] [10] [] t207882 = true := by
  dsimp only [t207882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220415_ok]
  decide +kernel
def t207881 : CertTree := (.branch false t220413 [(2,t220414)])
theorem t207881_ok : checkTreeNode 11 72 14 [1,2,0,8,12,11,7,6,4,5] [] [] t207881 = true := by
  dsimp only [t207881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220413_ok,t220414_ok]
  decide +kernel
def t207880 : CertTree := (.conflictDup 1 3 7 10)
theorem t207880_ok : checkTreeNode 11 72 14 [1,2,13,8,12,7,11,6,4,5] [] [] t207880 = true := by
  decide +kernel
def t207879 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t207879_ok : checkTreeNode 11 72 14 [1,2,0,8,12,7,11,6,4,5] [13] [] t207879 = true := by
  decide +kernel
def t184022 : CertTree := (.advance 3 5 t207882)
theorem t184022_ok : checkTreeNode 11 72 13 [1,2,0,5,8,6,12,9,7,4] [10] [] t184022 = true := by
  dsimp only [t184022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207882_ok]
  decide +kernel
def t184021 : CertTree := (.conflictDup 0 4 7 10)
theorem t184021_ok : checkTreeNode 11 72 13 [1,2,12,5,8,6,0,9,7,4] [10] [] t184021 = true := by
  decide +kernel
def t184020 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t184020_ok : checkTreeNode 11 72 13 [1,2,0,5,8,6,0,9,7,4] [12,10] [] t184020 = true := by
  decide +kernel
def t184019 : CertTree := (.conflictDup 4 7 7 10)
theorem t184019_ok : checkTreeNode 11 72 13 [1,2,0,5,8,6,9,12,7,4] [10] [] t184019 = true := by
  decide +kernel
def t184018 : CertTree := (.conflictDup 0 3 5 7)
theorem t184018_ok : checkTreeNode 11 72 13 [1,2,12,5,8,6,9,0,7,4] [10] [] t184018 = true := by
  decide +kernel
def t184017 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184017_ok : checkTreeNode 11 72 13 [1,2,0,5,8,6,9,0,7,4] [12,10] [] t184017 = true := by
  decide +kernel
def t184016 : CertTree := (.conflictDup 0 4 7 10)
theorem t184016_ok : checkTreeNode 11 72 13 [1,2,12,5,6,8,10,7,9,4] [] [] t184016 = true := by
  decide +kernel
def t184015 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t184015_ok : checkTreeNode 11 72 13 [1,2,0,5,6,8,10,7,9,4] [12] [] t184015 = true := by
  decide +kernel
def t184014 : CertTree := (.conflictDup 1 3 8 10)
theorem t184014_ok : checkTreeNode 11 72 13 [1,2,12,5,6,7,8,9,10,4] [] [] t184014 = true := by
  decide +kernel
def t184013 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t184013_ok : checkTreeNode 11 72 13 [1,2,0,5,6,7,8,9,10,4] [12] [] t184013 = true := by
  decide +kernel
def t184012 : CertTree := (.conflictDup 3 5 5 7)
theorem t184012_ok : checkTreeNode 11 72 13 [1,2,0,11,8,12,7,6,4,5] [] [] t184012 = true := by
  decide +kernel
def t184011 : CertTree := (.conflictDup 0 3 7 10)
theorem t184011_ok : checkTreeNode 11 72 13 [1,2,12,11,8,0,7,6,4,5] [] [] t184011 = true := by
  decide +kernel
def t184010 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184010_ok : checkTreeNode 11 72 13 [1,2,0,11,8,0,7,6,4,5] [12] [] t184010 = true := by
  decide +kernel
def t184009 : CertTree := (.advance 6 8 t207881)
theorem t184009_ok : checkTreeNode 11 72 13 [1,2,0,8,12,11,7,6,4,5] [] [] t184009 = true := by
  dsimp only [t184009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207881_ok]
  decide +kernel
def t184008 : CertTree := (.conflictDup 0 3 7 10)
theorem t184008_ok : checkTreeNode 11 72 13 [1,2,12,8,0,11,7,6,4,5] [] [] t184008 = true := by
  decide +kernel
def t184007 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184007_ok : checkTreeNode 11 72 13 [1,2,0,8,0,11,7,6,4,5] [12] [] t184007 = true := by
  decide +kernel
def t184006 : CertTree := (.conflictDup 3 5 5 7)
theorem t184006_ok : checkTreeNode 11 72 13 [1,2,0,8,11,12,7,6,4,5] [] [] t184006 = true := by
  decide +kernel
def t184005 : CertTree := (.conflictDup 0 3 7 10)
theorem t184005_ok : checkTreeNode 11 72 13 [1,2,12,8,11,0,7,6,4,5] [] [] t184005 = true := by
  decide +kernel
def t184004 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184004_ok : checkTreeNode 11 72 13 [1,2,0,8,11,0,7,6,4,5] [12] [] t184004 = true := by
  decide +kernel
def t184003 : CertTree := (.branch false t207879 [(2,t207880)])
theorem t184003_ok : checkTreeNode 11 72 13 [1,2,0,8,12,7,11,6,4,5] [] [] t184003 = true := by
  dsimp only [t184003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207879_ok,t207880_ok]
  decide +kernel
def t184002 : CertTree := (.conflictDup 0 3 7 10)
theorem t184002_ok : checkTreeNode 11 72 13 [1,2,12,8,0,7,11,6,4,5] [] [] t184002 = true := by
  decide +kernel
def t184001 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t184001_ok : checkTreeNode 11 72 13 [1,2,0,8,0,7,11,6,4,5] [12] [] t184001 = true := by
  decide +kernel
def t184000 : CertTree := (.conflictDup 4 6 6 8)
theorem t184000_ok : checkTreeNode 11 72 13 [1,2,0,8,11,7,12,6,4,5] [] [] t184000 = true := by
  decide +kernel
def t183999 : CertTree := (.conflictDup 0 3 7 10)
theorem t183999_ok : checkTreeNode 11 72 13 [1,2,12,8,11,7,0,6,4,5] [] [] t183999 = true := by
  decide +kernel
def t183998 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t183998_ok : checkTreeNode 11 72 13 [1,2,0,8,11,7,0,6,4,5] [12] [] t183998 = true := by
  decide +kernel
def t183997 : CertTree := (.conflictDup 4 6 6 10)
theorem t183997_ok : checkTreeNode 11 72 13 [1,2,0,7,12,11,8,6,4,5] [] [] t183997 = true := by
  decide +kernel
def t183996 : CertTree := (.conflictDup 0 3 7 10)
theorem t183996_ok : checkTreeNode 11 72 13 [1,2,12,7,0,11,8,6,4,5] [] [] t183996 = true := by
  decide +kernel
def t183995 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183995_ok : checkTreeNode 11 72 13 [1,2,0,7,0,11,8,6,4,5] [12] [] t183995 = true := by
  decide +kernel
def t183994 : CertTree := (.conflictDup 3 5 5 7)
theorem t183994_ok : checkTreeNode 11 72 13 [1,2,0,7,12,8,11,6,4,5] [] [] t183994 = true := by
  decide +kernel
def t183993 : CertTree := (.conflictDup 0 3 7 10)
theorem t183993_ok : checkTreeNode 11 72 13 [1,2,12,7,0,8,11,6,4,5] [] [] t183993 = true := by
  decide +kernel
def t183992 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t183992_ok : checkTreeNode 11 72 13 [1,2,0,7,0,8,11,6,4,5] [12] [] t183992 = true := by
  decide +kernel
def t183991 : CertTree := (.conflictDup 3 5 6 8)
theorem t183991_ok : checkTreeNode 11 72 13 [1,2,0,7,11,8,12,6,4,5] [] [] t183991 = true := by
  decide +kernel
def t183990 : CertTree := (.conflictDup 0 3 7 10)
theorem t183990_ok : checkTreeNode 11 72 13 [1,2,12,7,11,8,0,6,4,5] [] [] t183990 = true := by
  decide +kernel
def t183989 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t183989_ok : checkTreeNode 11 72 13 [1,2,0,7,11,8,0,6,4,5] [12] [] t183989 = true := by
  decide +kernel
def t151913 : CertTree := (.branch false t184020 [(2,t184021),(6,t184022)])
theorem t151913_ok : checkTreeNode 11 72 12 [1,2,0,5,8,6,0,9,7,4] [10] [] t151913 = true := by
  dsimp only [t151913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184020_ok,t184021_ok,t184022_ok]
  decide +kernel
def t151912 : CertTree := (.branch false t184017 [(2,t184018),(7,t184019)])
theorem t151912_ok : checkTreeNode 11 72 12 [1,2,0,5,8,6,9,0,7,4] [10] [] t151912 = true := by
  dsimp only [t151912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184017_ok,t184018_ok,t184019_ok]
  decide +kernel
def t151911 : CertTree := (.branch false t184015 [(2,t184016)])
theorem t151911_ok : checkTreeNode 11 72 12 [1,2,0,5,6,8,10,7,9,4] [] [] t151911 = true := by
  dsimp only [t151911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184015_ok,t184016_ok]
  decide +kernel
def t151910 : CertTree := (.branch false t184013 [(2,t184014)])
theorem t151910_ok : checkTreeNode 11 72 12 [1,2,0,5,6,7,8,9,10,4] [] [] t151910 = true := by
  dsimp only [t151910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184013_ok,t184014_ok]
  decide +kernel
def t151909 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t151909_ok : checkTreeNode 11 72 12 [1,2,0,0,8,11,7,6,4,5] [] [] t151909 = true := by
  decide +kernel
def t151908 : CertTree := (.branch false t184010 [(2,t184011),(5,t184012)])
theorem t151908_ok : checkTreeNode 11 72 12 [1,2,0,11,8,0,7,6,4,5] [] [] t151908 = true := by
  dsimp only [t151908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184010_ok,t184011_ok,t184012_ok]
  decide +kernel
def t151907 : CertTree := (.conflictDup 1 3 6 8)
theorem t151907_ok : checkTreeNode 11 72 12 [1,2,11,0,8,0,7,6,4,5] [] [] t151907 = true := by
  decide +kernel
def t151906 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t151906_ok : checkTreeNode 11 72 12 [1,2,0,0,8,0,7,6,4,5] [11] [] t151906 = true := by
  decide +kernel
def t151905 : CertTree := (.branch false t184007 [(2,t184008),(4,t184009)])
theorem t151905_ok : checkTreeNode 11 72 12 [1,2,0,8,0,11,7,6,4,5] [] [] t151905 = true := by
  dsimp only [t151905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184007_ok,t184008_ok,t184009_ok]
  decide +kernel
def t151904 : CertTree := (.branch false t184004 [(2,t184005),(5,t184006)])
theorem t151904_ok : checkTreeNode 11 72 12 [1,2,0,8,11,0,7,6,4,5] [] [] t151904 = true := by
  dsimp only [t151904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184004_ok,t184005_ok,t184006_ok]
  decide +kernel
def t151903 : CertTree := (.conflictDup 0 4 6 10)
theorem t151903_ok : checkTreeNode 11 72 12 [1,2,11,8,0,0,7,6,4,5] [] [] t151903 = true := by
  decide +kernel
def t151902 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t151902_ok : checkTreeNode 11 72 12 [1,2,0,8,0,0,7,6,4,5] [11] [] t151902 = true := by
  decide +kernel
def t151901 : CertTree := (.branch false t184001 [(2,t184002),(4,t184003)])
theorem t151901_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,11,6,4,5] [] [] t151901 = true := by
  dsimp only [t151901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184001_ok,t184002_ok,t184003_ok]
  decide +kernel
def t151900 : CertTree := (.branch false t183998 [(2,t183999),(6,t184000)])
theorem t151900_ok : checkTreeNode 11 72 12 [1,2,0,8,11,7,0,6,4,5] [] [] t151900 = true := by
  dsimp only [t151900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183998_ok,t183999_ok,t184000_ok]
  decide +kernel
def t151899 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t151899_ok : checkTreeNode 11 72 12 [1,2,11,8,0,7,0,6,4,5] [] [] t151899 = true := by
  decide +kernel
def t151898 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t151898_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,0,6,4,5] [11] [] t151898 = true := by
  decide +kernel
def t151897 : CertTree := (.conflictDup 4 6 6 9)
theorem t151897_ok : checkTreeNode 11 72 12 [1,2,0,0,7,11,8,6,4,5] [] [] t151897 = true := by
  decide +kernel
def t151896 : CertTree := (.conflictDup 3 5 6 9)
theorem t151896_ok : checkTreeNode 11 72 12 [1,2,0,11,7,0,8,6,4,5] [] [] t151896 = true := by
  decide +kernel
def t151895 : CertTree := (.conflictDup 0 3 6 8)
theorem t151895_ok : checkTreeNode 11 72 12 [1,2,11,0,7,0,8,6,4,5] [] [] t151895 = true := by
  decide +kernel
def t151894 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t151894_ok : checkTreeNode 11 72 12 [1,2,0,0,7,0,8,6,4,5] [11] [] t151894 = true := by
  decide +kernel
def t151893 : CertTree := (.branch false t183995 [(2,t183996),(4,t183997)])
theorem t151893_ok : checkTreeNode 11 72 12 [1,2,0,7,0,11,8,6,4,5] [] [] t151893 = true := by
  dsimp only [t151893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183995_ok,t183996_ok,t183997_ok]
  decide +kernel
def t151892 : CertTree := (.conflictDup 3 5 6 9)
theorem t151892_ok : checkTreeNode 11 72 12 [1,2,0,7,11,0,8,6,4,5] [] [] t151892 = true := by
  decide +kernel
def t151891 : CertTree := (.conflictDup 2 4 6 9)
theorem t151891_ok : checkTreeNode 11 72 12 [1,2,11,7,0,0,8,6,4,5] [] [] t151891 = true := by
  decide +kernel
def t151890 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t151890_ok : checkTreeNode 11 72 12 [1,2,0,7,0,0,8,6,4,5] [11] [] t151890 = true := by
  decide +kernel
def t151889 : CertTree := (.branch false t183992 [(2,t183993),(4,t183994)])
theorem t151889_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,11,6,4,5] [] [] t151889 = true := by
  dsimp only [t151889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183992_ok,t183993_ok,t183994_ok]
  decide +kernel
def t151888 : CertTree := (.branch false t183989 [(2,t183990),(6,t183991)])
theorem t151888_ok : checkTreeNode 11 72 12 [1,2,0,7,11,8,0,6,4,5] [] [] t151888 = true := by
  dsimp only [t151888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183989_ok,t183990_ok,t183991_ok]
  decide +kernel
def t151887 : CertTree := (.dual 5 [(1,p 0x111ce61a2948),(2,p 0x739c294a)] [])
theorem t151887_ok : checkTreeNode 11 72 12 [1,2,11,7,0,8,0,6,4,5] [] [] t151887 = true := by
  decide +kernel
def t151886 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t151886_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,0,6,4,5] [11] [] t151886 = true := by
  decide +kernel
def t113692 : CertTree := (.conflictDup 4 6 7 9)
theorem t113692_ok : checkTreeNode 11 72 11 [1,2,0,5,10,6,8,9,7,4] [] [] t113692 = true := by
  decide +kernel
def t113691 : CertTree := (.conflictDup 1 4 6 8)
theorem t113691_ok : checkTreeNode 11 72 11 [1,2,10,5,0,6,8,9,7,4] [] [] t113691 = true := by
  decide +kernel
def t113690 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t113690_ok : checkTreeNode 11 72 11 [1,2,0,5,0,6,8,9,7,4] [10] [] t113690 = true := by
  decide +kernel
def t113689 : CertTree := (.conflictDup 5 7 7 9)
theorem t113689_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,10,9,7,4] [] [] t113689 = true := by
  decide +kernel
def t113688 : CertTree := (.conflictDup 0 3 3 5)
theorem t113688_ok : checkTreeNode 11 72 11 [1,2,10,5,8,6,0,9,7,4] [] [] t113688 = true := by
  decide +kernel
def t113687 : CertTree := (.advance 8 10 t151913)
theorem t113687_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,0,9,7,4] [10] [] t113687 = true := by
  dsimp only [t113687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151913_ok]
  decide +kernel
def t113686 : CertTree := (.conflictDup 3 6 6 8)
theorem t113686_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,9,10,7,4] [] [] t113686 = true := by
  decide +kernel
def t113685 : CertTree := (.conflictDup 2 4 5 7)
theorem t113685_ok : checkTreeNode 11 72 11 [1,2,10,5,8,6,9,0,7,4] [] [] t113685 = true := by
  decide +kernel
def t113684 : CertTree := (.advance 8 10 t151912)
theorem t113684_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,9,0,7,4] [10] [] t113684 = true := by
  dsimp only [t113684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151912_ok]
  decide +kernel
def t113683 : CertTree := (.conflictDup 4 6 7 9)
theorem t113683_ok : checkTreeNode 11 72 11 [1,2,0,5,10,6,8,7,9,4] [] [] t113683 = true := by
  decide +kernel
def t113682 : CertTree := (.conflictDup 0 3 8 10)
theorem t113682_ok : checkTreeNode 11 72 11 [1,2,10,5,0,6,8,7,9,4] [] [] t113682 = true := by
  decide +kernel
def t113681 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t113681_ok : checkTreeNode 11 72 11 [1,2,0,5,0,6,8,7,9,4] [10] [] t113681 = true := by
  decide +kernel
def t113680 : CertTree := (.conflictDup 4 6 8 10)
theorem t113680_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,9,7,10,4] [] [] t113680 = true := by
  decide +kernel
def t113679 : CertTree := (.conflictDup 2 4 5 7)
theorem t113679_ok : checkTreeNode 11 72 11 [1,2,10,5,8,6,9,7,0,4] [] [] t113679 = true := by
  decide +kernel
def t113678 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113678_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,9,7,0,4] [10] [] t113678 = true := by
  decide +kernel
def t113677 : CertTree := (.conflictDup 3 6 7 10)
theorem t113677_ok : checkTreeNode 11 72 11 [1,2,0,5,10,6,7,9,8,4] [] [] t113677 = true := by
  decide +kernel
def t113676 : CertTree := (.conflictDup 1 3 8 10)
theorem t113676_ok : checkTreeNode 11 72 11 [1,2,10,5,0,6,7,9,8,4] [] [] t113676 = true := by
  decide +kernel
def t113675 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t113675_ok : checkTreeNode 11 72 11 [1,2,0,5,0,6,7,9,8,4] [10] [] t113675 = true := by
  decide +kernel
def t113674 : CertTree := (.conflictDup 4 7 7 10)
theorem t113674_ok : checkTreeNode 11 72 11 [1,2,0,5,9,6,7,10,8,4] [] [] t113674 = true := by
  decide +kernel
def t113673 : CertTree := (.conflictDup 1 3 8 10)
theorem t113673_ok : checkTreeNode 11 72 11 [1,2,10,5,9,6,7,0,8,4] [] [] t113673 = true := by
  decide +kernel
def t113672 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t113672_ok : checkTreeNode 11 72 11 [1,2,0,5,9,6,7,0,8,4] [10] [] t113672 = true := by
  decide +kernel
def t113671 : CertTree := (.conflictDup 4 7 7 10)
theorem t113671_ok : checkTreeNode 11 72 11 [1,2,0,5,7,6,9,8,10,4] [] [] t113671 = true := by
  decide +kernel
def t113670 : CertTree := (.conflictDup 1 4 6 8)
theorem t113670_ok : checkTreeNode 11 72 11 [1,2,10,5,7,6,9,8,0,4] [] [] t113670 = true := by
  decide +kernel
def t113669 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113669_ok : checkTreeNode 11 72 11 [1,2,0,5,7,6,9,8,0,4] [10] [] t113669 = true := by
  decide +kernel
def t113668 : CertTree := (.conflictDup 5 7 8 10)
theorem t113668_ok : checkTreeNode 11 72 11 [1,2,0,5,7,6,8,9,10,4] [] [] t113668 = true := by
  decide +kernel
def t113667 : CertTree := (.conflictDup 1 4 6 8)
theorem t113667_ok : checkTreeNode 11 72 11 [1,2,10,5,7,6,8,9,0,4] [] [] t113667 = true := by
  decide +kernel
def t113666 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113666_ok : checkTreeNode 11 72 11 [1,2,0,5,7,6,8,9,0,4] [10] [] t113666 = true := by
  decide +kernel
def t113665 : CertTree := (.conflictDup 5 7 7 10)
theorem t113665_ok : checkTreeNode 11 72 11 [1,2,0,5,6,10,9,7,8,4] [] [] t113665 = true := by
  decide +kernel
def t113664 : CertTree := (.conflictDup 1 3 8 10)
theorem t113664_ok : checkTreeNode 11 72 11 [1,2,10,5,6,0,9,7,8,4] [] [] t113664 = true := by
  decide +kernel
def t113663 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t113663_ok : checkTreeNode 11 72 11 [1,2,0,5,6,0,9,7,8,4] [10] [] t113663 = true := by
  decide +kernel
def t113662 : CertTree := (.conflictDup 4 6 7 9)
theorem t113662_ok : checkTreeNode 11 72 11 [1,2,0,5,6,10,8,7,9,4] [] [] t113662 = true := by
  decide +kernel
def t113661 : CertTree := (.conflictDup 0 3 8 10)
theorem t113661_ok : checkTreeNode 11 72 11 [1,2,10,5,6,0,8,7,9,4] [] [] t113661 = true := by
  decide +kernel
def t113660 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t113660_ok : checkTreeNode 11 72 11 [1,2,0,5,6,0,8,7,9,4] [10] [] t113660 = true := by
  decide +kernel
def t113659 : CertTree := (.advance 3 5 t151911)
theorem t113659_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,10,7,9,4] [] [] t113659 = true := by
  dsimp only [t113659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151911_ok]
  decide +kernel
def t113658 : CertTree := (.conflictDup 0 3 8 10)
theorem t113658_ok : checkTreeNode 11 72 11 [1,2,10,5,6,8,0,7,9,4] [] [] t113658 = true := by
  decide +kernel
def t113657 : CertTree := (.dual 12 [(1,p 0xa94730839441c834618830c2)] [])
theorem t113657_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,0,7,9,4] [10] [] t113657 = true := by
  decide +kernel
def t113656 : CertTree := (.conflictDup 4 6 8 10)
theorem t113656_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,9,7,10,4] [] [] t113656 = true := by
  decide +kernel
def t113655 : CertTree := (.conflictDup 0 5 5 8)
theorem t113655_ok : checkTreeNode 11 72 11 [1,2,10,5,6,8,9,7,0,4] [] [] t113655 = true := by
  decide +kernel
def t113654 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113654_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,9,7,0,4] [10] [] t113654 = true := by
  decide +kernel
def t113653 : CertTree := (.conflictDup 3 6 7 10)
theorem t113653_ok : checkTreeNode 11 72 11 [1,2,0,5,6,10,7,9,8,4] [] [] t113653 = true := by
  decide +kernel
def t113652 : CertTree := (.conflictDup 1 3 8 10)
theorem t113652_ok : checkTreeNode 11 72 11 [1,2,10,5,6,0,7,9,8,4] [] [] t113652 = true := by
  decide +kernel
def t113651 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t113651_ok : checkTreeNode 11 72 11 [1,2,0,5,6,0,7,9,8,4] [10] [] t113651 = true := by
  decide +kernel
def t113650 : CertTree := (.conflictDup 4 7 7 10)
theorem t113650_ok : checkTreeNode 11 72 11 [1,2,0,5,6,9,7,10,8,4] [] [] t113650 = true := by
  decide +kernel
def t113649 : CertTree := (.conflictDup 1 3 8 10)
theorem t113649_ok : checkTreeNode 11 72 11 [1,2,10,5,6,9,7,0,8,4] [] [] t113649 = true := by
  decide +kernel
def t113648 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t113648_ok : checkTreeNode 11 72 11 [1,2,0,5,6,9,7,0,8,4] [10] [] t113648 = true := by
  decide +kernel
def t113647 : CertTree := (.conflictDup 3 6 7 10)
theorem t113647_ok : checkTreeNode 11 72 11 [1,2,0,5,6,10,7,8,9,4] [] [] t113647 = true := by
  decide +kernel
def t113646 : CertTree := (.conflictDup 0 3 8 10)
theorem t113646_ok : checkTreeNode 11 72 11 [1,2,10,5,6,0,7,8,9,4] [] [] t113646 = true := by
  decide +kernel
def t113645 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t113645_ok : checkTreeNode 11 72 11 [1,2,0,5,6,0,7,8,9,4] [10] [] t113645 = true := by
  decide +kernel
def t113644 : CertTree := (.conflictDup 3 6 7 9)
theorem t113644_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,7,10,9,4] [] [] t113644 = true := by
  decide +kernel
def t113643 : CertTree := (.conflictDup 0 3 8 10)
theorem t113643_ok : checkTreeNode 11 72 11 [1,2,10,5,6,8,7,0,9,4] [] [] t113643 = true := by
  decide +kernel
def t113642 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t113642_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,7,0,9,4] [10] [] t113642 = true := by
  decide +kernel
def t113641 : CertTree := (.conflictDup 4 6 8 10)
theorem t113641_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,7,9,10,4] [] [] t113641 = true := by
  decide +kernel
def t113640 : CertTree := (.conflictDup 0 5 5 8)
theorem t113640_ok : checkTreeNode 11 72 11 [1,2,10,5,6,8,7,9,0,4] [] [] t113640 = true := by
  decide +kernel
def t113639 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113639_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,7,9,0,4] [10] [] t113639 = true := by
  decide +kernel
def t113638 : CertTree := (.conflictDup 5 7 7 9)
theorem t113638_ok : checkTreeNode 11 72 11 [1,2,0,5,6,7,10,9,8,4] [] [] t113638 = true := by
  decide +kernel
def t113637 : CertTree := (.conflictDup 1 3 8 10)
theorem t113637_ok : checkTreeNode 11 72 11 [1,2,10,5,6,7,0,9,8,4] [] [] t113637 = true := by
  decide +kernel
def t113636 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(3333,p 0x39ce)] [])
theorem t113636_ok : checkTreeNode 11 72 11 [1,2,0,5,6,7,0,9,8,4] [10] [] t113636 = true := by
  decide +kernel
def t113635 : CertTree := (.conflictDup 4 7 7 10)
theorem t113635_ok : checkTreeNode 11 72 11 [1,2,0,5,6,7,9,10,8,4] [] [] t113635 = true := by
  decide +kernel
def t113634 : CertTree := (.conflictDup 1 3 8 10)
theorem t113634_ok : checkTreeNode 11 72 11 [1,2,10,5,6,7,9,0,8,4] [] [] t113634 = true := by
  decide +kernel
def t113633 : CertTree := (.dual 10002 [(1667,p 0x2a420e24418820c2),(3333,p 0x4210)] [])
theorem t113633_ok : checkTreeNode 11 72 11 [1,2,0,5,6,7,9,0,8,4] [10] [] t113633 = true := by
  decide +kernel
def t113632 : CertTree := (.conflictDup 4 7 7 10)
theorem t113632_ok : checkTreeNode 11 72 11 [1,2,0,5,6,7,9,8,10,4] [] [] t113632 = true := by
  decide +kernel
def t113631 : CertTree := (.conflictDup 1 4 6 8)
theorem t113631_ok : checkTreeNode 11 72 11 [1,2,10,5,6,7,9,8,0,4] [] [] t113631 = true := by
  decide +kernel
def t113630 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113630_ok : checkTreeNode 11 72 11 [1,2,0,5,6,7,9,8,0,4] [10] [] t113630 = true := by
  decide +kernel
def t113629 : CertTree := (.advance 3 5 t151910)
theorem t113629_ok : checkTreeNode 11 72 11 [1,2,0,5,6,7,8,9,10,4] [] [] t113629 = true := by
  dsimp only [t113629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151910_ok]
  decide +kernel
def t113628 : CertTree := (.conflictDup 1 4 6 8)
theorem t113628_ok : checkTreeNode 11 72 11 [1,2,10,5,6,7,8,9,0,4] [] [] t113628 = true := by
  decide +kernel
def t113627 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113627_ok : checkTreeNode 11 72 11 [1,2,0,5,6,7,8,9,0,4] [10] [] t113627 = true := by
  decide +kernel
def t113626 : CertTree := (.branch false t151906 [(2,t151907),(3,t151908),(5,t151909)])
theorem t113626_ok : checkTreeNode 11 72 11 [1,2,0,0,8,0,7,6,4,5] [] [] t113626 = true := by
  dsimp only [t113626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151906_ok,t151907_ok,t151908_ok,t151909_ok]
  decide +kernel
def t113625 : CertTree := (.branch false t151902 [(2,t151903),(4,t151904),(5,t151905)])
theorem t113625_ok : checkTreeNode 11 72 11 [1,2,0,8,0,0,7,6,4,5] [] [] t113625 = true := by
  dsimp only [t113625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151902_ok,t151903_ok,t151904_ok,t151905_ok]
  decide +kernel
def t113624 : CertTree := (.branch false t151898 [(2,t151899),(4,t151900),(6,t151901)])
theorem t113624_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,0,6,4,5] [] [] t113624 = true := by
  dsimp only [t113624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151898_ok,t151899_ok,t151900_ok,t151901_ok]
  decide +kernel
def t113623 : CertTree := (.branch false t151894 [(2,t151895),(3,t151896),(5,t151897)])
theorem t113623_ok : checkTreeNode 11 72 11 [1,2,0,0,7,0,8,6,4,5] [] [] t113623 = true := by
  dsimp only [t113623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151894_ok,t151895_ok,t151896_ok,t151897_ok]
  decide +kernel
def t113622 : CertTree := (.branch false t151890 [(2,t151891),(4,t151892),(5,t151893)])
theorem t113622_ok : checkTreeNode 11 72 11 [1,2,0,7,0,0,8,6,4,5] [] [] t113622 = true := by
  dsimp only [t113622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151890_ok,t151891_ok,t151892_ok,t151893_ok]
  decide +kernel
def t113621 : CertTree := (.branch false t151886 [(2,t151887),(4,t151888),(6,t151889)])
theorem t113621_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,0,6,4,5] [] [] t113621 = true := by
  dsimp only [t113621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151886_ok,t151887_ok,t151888_ok,t151889_ok]
  decide +kernel
def t74679 : CertTree := (.conflictDup 5 7 7 9)
theorem t74679_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,9,8,7,4] [] [] t74679 = true := by
  decide +kernel
def t74678 : CertTree := (.conflictDup 4 6 7 9)
theorem t74678_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,0,8,7,4] [] [] t74678 = true := by
  decide +kernel
def t74677 : CertTree := (.conflictDup 1 3 8 10)
theorem t74677_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,0,8,7,4] [] [] t74677 = true := by
  decide +kernel
def t74676 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t74676_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,0,8,7,4] [9] [] t74676 = true := by
  decide +kernel
def t74675 : CertTree := (.branch false t113690 [(2,t113691),(4,t113692)])
theorem t74675_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,8,9,7,4] [] [] t74675 = true := by
  dsimp only [t74675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113690_ok,t113691_ok,t113692_ok]
  decide +kernel
def t74674 : CertTree := (.conflictDup 3 5 5 7)
theorem t74674_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,8,0,7,4] [] [] t74674 = true := by
  decide +kernel
def t74673 : CertTree := (.conflictDup 1 3 8 10)
theorem t74673_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,8,0,7,4] [] [] t74673 = true := by
  decide +kernel
def t74672 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t74672_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,8,0,7,4] [9] [] t74672 = true := by
  decide +kernel
def t74671 : CertTree := (.branch false t113687 [(2,t113688),(6,t113689)])
theorem t74671_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,9,7,4] [] [] t74671 = true := by
  dsimp only [t74671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113687_ok,t113688_ok,t113689_ok]
  decide +kernel
def t74670 : CertTree := (.branch false t113684 [(2,t113685),(7,t113686)])
theorem t74670_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,9,0,7,4] [] [] t74670 = true := by
  dsimp only [t74670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113684_ok,t113685_ok,t113686_ok]
  decide +kernel
def t74669 : CertTree := (.conflictDup 1 3 8 10)
theorem t74669_ok : checkTreeNode 11 72 10 [1,2,9,5,8,6,0,0,7,4] [] [] t74669 = true := by
  decide +kernel
def t74668 : CertTree := (.dual 9998 [(769,p 0x2a990730739439c82c418820c2),(769,p 0xaa239cc24418820c2),(2308,p 0x2239ce)] [])
theorem t74668_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,0,7,4] [9] [] t74668 = true := by
  decide +kernel
def t74667 : CertTree := (.conflictDup 5 7 7 9)
theorem t74667_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,9,7,8,4] [] [] t74667 = true := by
  decide +kernel
def t74666 : CertTree := (.conflictDup 4 6 7 9)
theorem t74666_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,0,7,8,4] [] [] t74666 = true := by
  decide +kernel
def t74665 : CertTree := (.conflictDup 0 3 8 10)
theorem t74665_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,0,7,8,4] [] [] t74665 = true := by
  decide +kernel
def t74664 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t74664_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,0,7,8,4] [9] [] t74664 = true := by
  decide +kernel
def t74663 : CertTree := (.branch false t113681 [(2,t113682),(4,t113683)])
theorem t74663_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,8,7,9,4] [] [] t74663 = true := by
  dsimp only [t74663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113681_ok,t113682_ok,t113683_ok]
  decide +kernel
def t74662 : CertTree := (.conflictDup 4 6 6 8)
theorem t74662_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,8,7,0,4] [] [] t74662 = true := by
  decide +kernel
def t74661 : CertTree := (.conflictDup 2 4 5 7)
theorem t74661_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,8,7,0,4] [] [] t74661 = true := by
  decide +kernel
def t74660 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t74660_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,8,7,0,4] [9] [] t74660 = true := by
  decide +kernel
def t74659 : CertTree := (.conflictDup 3 5 8 10)
theorem t74659_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,7,9,4] [] [] t74659 = true := by
  decide +kernel
def t74658 : CertTree := (.branch false t113678 [(2,t113679),(8,t113680)])
theorem t74658_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,9,7,0,4] [] [] t74658 = true := by
  dsimp only [t74658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113678_ok,t113679_ok,t113680_ok]
  decide +kernel
def t74657 : CertTree := (.conflictDup 2 4 4 6)
theorem t74657_ok : checkTreeNode 11 72 10 [1,2,9,5,8,6,0,7,0,4] [] [] t74657 = true := by
  decide +kernel
def t74656 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t74656_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,7,0,4] [9] [] t74656 = true := by
  decide +kernel
def t74655 : CertTree := (.branch false t113675 [(2,t113676),(4,t113677)])
theorem t74655_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,7,9,8,4] [] [] t74655 = true := by
  dsimp only [t74655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113675_ok,t113676_ok,t113677_ok]
  decide +kernel
def t74654 : CertTree := (.branch false t113672 [(2,t113673),(7,t113674)])
theorem t74654_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,7,0,8,4] [] [] t74654 = true := by
  dsimp only [t74654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113672_ok,t113673_ok,t113674_ok]
  decide +kernel
def t74653 : CertTree := (.conflictDup 0 3 8 10)
theorem t74653_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,7,0,8,4] [] [] t74653 = true := by
  decide +kernel
def t74652 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t74652_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,7,0,8,4] [9] [] t74652 = true := by
  decide +kernel
def t74651 : CertTree := (.conflictDup 5 7 8 10)
theorem t74651_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,7,8,9,4] [] [] t74651 = true := by
  decide +kernel
def t74650 : CertTree := (.conflictDup 4 6 6 8)
theorem t74650_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,7,8,0,4] [] [] t74650 = true := by
  decide +kernel
def t74649 : CertTree := (.dual 3 [(1,p 0x1525281a2948)] [])
theorem t74649_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,7,8,0,4] [] [] t74649 = true := by
  decide +kernel
def t74648 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t74648_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,7,8,0,4] [9] [] t74648 = true := by
  decide +kernel
def t74647 : CertTree := (.conflictDup 4 6 8 10)
theorem t74647_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,0,8,9,4] [] [] t74647 = true := by
  decide +kernel
def t74646 : CertTree := (.branch false t113669 [(2,t113670),(8,t113671)])
theorem t74646_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,9,8,0,4] [] [] t74646 = true := by
  dsimp only [t74646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113669_ok,t113670_ok,t113671_ok]
  decide +kernel
def t74645 : CertTree := (.conflictDup 0 3 3 5)
theorem t74645_ok : checkTreeNode 11 72 10 [1,2,9,5,7,6,0,8,0,4] [] [] t74645 = true := by
  decide +kernel
def t74644 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t74644_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,0,8,0,4] [9] [] t74644 = true := by
  decide +kernel
def t74643 : CertTree := (.conflictDup 4 6 8 10)
theorem t74643_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,8,0,9,4] [] [] t74643 = true := by
  decide +kernel
def t74642 : CertTree := (.branch false t113666 [(2,t113667),(8,t113668)])
theorem t74642_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,8,9,0,4] [] [] t74642 = true := by
  dsimp only [t74642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113666_ok,t113667_ok,t113668_ok]
  decide +kernel
def t74641 : CertTree := (.conflictDup 2 4 5 7)
theorem t74641_ok : checkTreeNode 11 72 10 [1,2,9,5,7,6,8,0,0,4] [] [] t74641 = true := by
  decide +kernel
def t74640 : CertTree := (.dual 10004 [(667,p 0x5552907108308414420834618830c2),(2000,p 0x54842018c6),(2000,p 0x264210)] [])
theorem t74640_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,8,0,0,4] [9] [] t74640 = true := by
  decide +kernel
def t74639 : CertTree := (.branch false t113663 [(2,t113664),(5,t113665)])
theorem t74639_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,9,7,8,4] [] [] t74639 = true := by
  dsimp only [t74639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113663_ok,t113664_ok,t113665_ok]
  decide +kernel
def t74638 : CertTree := (.conflictDup 4 6 7 9)
theorem t74638_ok : checkTreeNode 11 72 10 [1,2,0,5,6,9,0,7,8,4] [] [] t74638 = true := by
  decide +kernel
def t74637 : CertTree := (.conflictDup 0 3 8 10)
theorem t74637_ok : checkTreeNode 11 72 10 [1,2,9,5,6,0,0,7,8,4] [] [] t74637 = true := by
  decide +kernel
def t74636 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t74636_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,0,7,8,4] [9] [] t74636 = true := by
  decide +kernel
def t74635 : CertTree := (.branch false t113660 [(2,t113661),(5,t113662)])
theorem t74635_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,8,7,9,4] [] [] t74635 = true := by
  dsimp only [t74635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113660_ok,t113661_ok,t113662_ok]
  decide +kernel
def t74634 : CertTree := (.conflictDup 4 6 6 8)
theorem t74634_ok : checkTreeNode 11 72 10 [1,2,0,5,6,9,8,7,0,4] [] [] t74634 = true := by
  decide +kernel
def t74633 : CertTree := (.conflictDup 1 3 3 5)
theorem t74633_ok : checkTreeNode 11 72 10 [1,2,9,5,6,0,8,7,0,4] [] [] t74633 = true := by
  decide +kernel
def t74632 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t74632_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,8,7,0,4] [9] [] t74632 = true := by
  decide +kernel
def t74631 : CertTree := (.branch false t113657 [(2,t113658),(6,t113659)])
theorem t74631_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,0,7,9,4] [] [] t74631 = true := by
  dsimp only [t74631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113657_ok,t113658_ok,t113659_ok]
  decide +kernel
def t74630 : CertTree := (.branch false t113654 [(2,t113655),(8,t113656)])
theorem t74630_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,9,7,0,4] [] [] t74630 = true := by
  dsimp only [t74630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113654_ok,t113655_ok,t113656_ok]
  decide +kernel
def t74629 : CertTree := (.conflictDup 2 4 4 6)
theorem t74629_ok : checkTreeNode 11 72 10 [1,2,9,5,6,8,0,7,0,4] [] [] t74629 = true := by
  decide +kernel
def t74628 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t74628_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,0,7,0,4] [9] [] t74628 = true := by
  decide +kernel
def t74627 : CertTree := (.branch false t113651 [(2,t113652),(5,t113653)])
theorem t74627_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,7,9,8,4] [] [] t74627 = true := by
  dsimp only [t74627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113651_ok,t113652_ok,t113653_ok]
  decide +kernel
def t74626 : CertTree := (.branch false t113648 [(2,t113649),(7,t113650)])
theorem t74626_ok : checkTreeNode 11 72 10 [1,2,0,5,6,9,7,0,8,4] [] [] t74626 = true := by
  dsimp only [t74626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113648_ok,t113649_ok,t113650_ok]
  decide +kernel
def t74625 : CertTree := (.conflictDup 0 3 8 10)
theorem t74625_ok : checkTreeNode 11 72 10 [1,2,9,5,6,0,7,0,8,4] [] [] t74625 = true := by
  decide +kernel
def t74624 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t74624_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,7,0,8,4] [9] [] t74624 = true := by
  decide +kernel
def t74623 : CertTree := (.branch false t113645 [(2,t113646),(5,t113647)])
theorem t74623_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,7,8,9,4] [] [] t74623 = true := by
  dsimp only [t74623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113645_ok,t113646_ok,t113647_ok]
  decide +kernel
def t74622 : CertTree := (.conflictDup 4 6 6 8)
theorem t74622_ok : checkTreeNode 11 72 10 [1,2,0,5,6,9,7,8,0,4] [] [] t74622 = true := by
  decide +kernel
def t74621 : CertTree := (.conflictDup 1 3 3 5)
theorem t74621_ok : checkTreeNode 11 72 10 [1,2,9,5,6,0,7,8,0,4] [] [] t74621 = true := by
  decide +kernel
def t74620 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t74620_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,7,8,0,4] [9] [] t74620 = true := by
  decide +kernel
def t74619 : CertTree := (.branch false t113642 [(2,t113643),(7,t113644)])
theorem t74619_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,7,0,9,4] [] [] t74619 = true := by
  dsimp only [t74619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113642_ok,t113643_ok,t113644_ok]
  decide +kernel
def t74618 : CertTree := (.branch false t113639 [(2,t113640),(8,t113641)])
theorem t74618_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,7,9,0,4] [] [] t74618 = true := by
  dsimp only [t74618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113639_ok,t113640_ok,t113641_ok]
  decide +kernel
def t74617 : CertTree := (.conflictDup 2 4 4 6)
theorem t74617_ok : checkTreeNode 11 72 10 [1,2,9,5,6,8,7,0,0,4] [] [] t74617 = true := by
  decide +kernel
def t74616 : CertTree := (.dual 10004 [(667,p 0x5552907108308414420834618830c2),(2000,p 0x54842018c6),(2000,p 0x264210)] [])
theorem t74616_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,7,0,0,4] [9] [] t74616 = true := by
  decide +kernel
def t74615 : CertTree := (.branch false t113636 [(2,t113637),(6,t113638)])
theorem t74615_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,0,9,8,4] [] [] t74615 = true := by
  dsimp only [t74615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113636_ok,t113637_ok,t113638_ok]
  decide +kernel
def t74614 : CertTree := (.branch false t113633 [(2,t113634),(7,t113635)])
theorem t74614_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,9,0,8,4] [] [] t74614 = true := by
  dsimp only [t74614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113633_ok,t113634_ok,t113635_ok]
  decide +kernel
def t74613 : CertTree := (.conflictDup 0 3 8 10)
theorem t74613_ok : checkTreeNode 11 72 10 [1,2,9,5,6,7,0,0,8,4] [] [] t74613 = true := by
  decide +kernel
def t74612 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t74612_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,0,0,8,4] [9] [] t74612 = true := by
  decide +kernel
def t74611 : CertTree := (.conflictDup 4 6 8 10)
theorem t74611_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,0,8,9,4] [] [] t74611 = true := by
  decide +kernel
def t74610 : CertTree := (.branch false t113630 [(2,t113631),(8,t113632)])
theorem t74610_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,9,8,0,4] [] [] t74610 = true := by
  dsimp only [t74610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113630_ok,t113631_ok,t113632_ok]
  decide +kernel
def t74609 : CertTree := (.conflictDup 1 3 3 5)
theorem t74609_ok : checkTreeNode 11 72 10 [1,2,9,5,6,7,0,8,0,4] [] [] t74609 = true := by
  decide +kernel
def t74608 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t74608_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,0,8,0,4] [9] [] t74608 = true := by
  decide +kernel
def t74607 : CertTree := (.conflictDup 4 6 8 10)
theorem t74607_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,8,0,9,4] [] [] t74607 = true := by
  decide +kernel
def t74606 : CertTree := (.branch false t113627 [(2,t113628),(8,t113629)])
theorem t74606_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,8,9,0,4] [] [] t74606 = true := by
  dsimp only [t74606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113627_ok,t113628_ok,t113629_ok]
  decide +kernel
def t74605 : CertTree := (.conflictDup 1 3 3 5)
theorem t74605_ok : checkTreeNode 11 72 10 [1,2,9,5,6,7,8,0,0,4] [] [] t74605 = true := by
  decide +kernel
def t74604 : CertTree := (.dual 10004 [(667,p 0x5552907108308414420834618830c2),(2000,p 0x54842018c6),(2000,p 0x264210)] [])
theorem t74604_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,8,0,0,4] [9] [] t74604 = true := by
  decide +kernel
def t74603 : CertTree := (.advance 7 9 t113626)
theorem t74603_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,7,6,4,5] [] [] t74603 = true := by
  dsimp only [t74603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113626_ok]
  decide +kernel
def t74602 : CertTree := (.advance 7 9 t113625)
theorem t74602_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,7,6,4,5] [] [] t74602 = true := by
  dsimp only [t74602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113625_ok]
  decide +kernel
def t74601 : CertTree := (.advance 7 9 t113624)
theorem t74601_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,0,6,4,5] [] [] t74601 = true := by
  dsimp only [t74601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113624_ok]
  decide +kernel
def t74600 : CertTree := (.advance 7 9 t113623)
theorem t74600_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,8,6,4,5] [] [] t74600 = true := by
  dsimp only [t74600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113623_ok]
  decide +kernel
def t74599 : CertTree := (.advance 7 9 t113622)
theorem t74599_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,8,6,4,5] [] [] t74599 = true := by
  dsimp only [t74599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113622_ok]
  decide +kernel
def t74598 : CertTree := (.advance 7 9 t113621)
theorem t74598_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,0,6,4,5] [] [] t74598 = true := by
  dsimp only [t74598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113621_ok]
  decide +kernel
def t42038 : CertTree := (.branch false t74676 [(2,t74677),(4,t74678),(6,t74679)])
theorem t42038_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,8,7,4] [] [] t42038 = true := by
  dsimp only [t42038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74676_ok,t74677_ok,t74678_ok,t74679_ok]
  decide +kernel
def t42037 : CertTree := (.branch false t74672 [(2,t74673),(4,t74674),(7,t74675)])
theorem t42037_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,8,0,7,4] [] [] t42037 = true := by
  dsimp only [t42037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74672_ok,t74673_ok,t74674_ok,t74675_ok]
  decide +kernel
def t42036 : CertTree := (.branch false t74668 [(2,t74669),(6,t74670),(7,t74671)])
theorem t42036_ok : checkTreeNode 11 72 9 [1,2,0,5,8,6,0,0,7,4] [] [] t42036 = true := by
  dsimp only [t42036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74668_ok,t74669_ok,t74670_ok,t74671_ok]
  decide +kernel
def t42035 : CertTree := (.conflictDup 0 3 8 10)
theorem t42035_ok : checkTreeNode 11 72 9 [1,2,8,5,0,6,0,0,7,4] [] [] t42035 = true := by
  decide +kernel
def t42034 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t42034_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,0,7,4] [8] [] t42034 = true := by
  decide +kernel
def t42033 : CertTree := (.branch false t74664 [(2,t74665),(4,t74666),(6,t74667)])
theorem t42033_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,7,8,4] [] [] t42033 = true := by
  dsimp only [t42033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74664_ok,t74665_ok,t74666_ok,t74667_ok]
  decide +kernel
def t42032 : CertTree := (.branch false t74660 [(2,t74661),(4,t74662),(8,t74663)])
theorem t42032_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,8,7,0,4] [] [] t42032 = true := by
  dsimp only [t42032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74660_ok,t74661_ok,t74662_ok,t74663_ok]
  decide +kernel
def t42031 : CertTree := (.branch false t74656 [(2,t74657),(6,t74658),(8,t74659)])
theorem t42031_ok : checkTreeNode 11 72 9 [1,2,0,5,8,6,0,7,0,4] [] [] t42031 = true := by
  dsimp only [t42031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74656_ok,t74657_ok,t74658_ok,t74659_ok]
  decide +kernel
def t42030 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t42030_ok : checkTreeNode 11 72 9 [1,2,8,5,0,6,0,7,0,4] [] [] t42030 = true := by
  decide +kernel
def t42029 : CertTree := (.dual 7 [(1,p 0xa94941520e61e31482c418820c2)] [])
theorem t42029_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,7,0,4] [8] [] t42029 = true := by
  decide +kernel
def t42028 : CertTree := (.branch false t74652 [(2,t74653),(4,t74654),(7,t74655)])
theorem t42028_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,7,0,8,4] [] [] t42028 = true := by
  dsimp only [t42028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74652_ok,t74653_ok,t74654_ok,t74655_ok]
  decide +kernel
def t42027 : CertTree := (.branch false t74648 [(2,t74649),(4,t74650),(8,t74651)])
theorem t42027_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,7,8,0,4] [] [] t42027 = true := by
  dsimp only [t42027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74648_ok,t74649_ok,t74650_ok,t74651_ok]
  decide +kernel
def t42026 : CertTree := (.conflictDup 3 5 5 7)
theorem t42026_ok : checkTreeNode 11 72 9 [1,2,0,5,8,6,7,0,0,4] [] [] t42026 = true := by
  decide +kernel
def t42025 : CertTree := (.conflictDup 2 4 5 7)
theorem t42025_ok : checkTreeNode 11 72 9 [1,2,8,5,0,6,7,0,0,4] [] [] t42025 = true := by
  decide +kernel
def t42024 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t42024_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,7,0,0,4] [8] [] t42024 = true := by
  decide +kernel
def t42023 : CertTree := (.conflictDup 3 5 8 10)
theorem t42023_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,0,0,8,4] [] [] t42023 = true := by
  decide +kernel
def t42022 : CertTree := (.branch false t74644 [(2,t74645),(6,t74646),(8,t74647)])
theorem t42022_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,0,8,0,4] [] [] t42022 = true := by
  dsimp only [t42022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74644_ok,t74645_ok,t74646_ok,t74647_ok]
  decide +kernel
def t42021 : CertTree := (.branch false t74640 [(2,t74641),(7,t74642),(8,t74643)])
theorem t42021_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,8,0,0,4] [] [] t42021 = true := by
  dsimp only [t42021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74640_ok,t74641_ok,t74642_ok,t74643_ok]
  decide +kernel
def t42020 : CertTree := (.conflictDup 2 4 4 6)
theorem t42020_ok : checkTreeNode 11 72 9 [1,2,8,5,7,6,0,0,0,4] [] [] t42020 = true := by
  decide +kernel
def t42019 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t42019_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,0,0,0,4] [8] [] t42019 = true := by
  decide +kernel
def t42018 : CertTree := (.branch false t74636 [(2,t74637),(5,t74638),(6,t74639)])
theorem t42018_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,0,7,8,4] [] [] t42018 = true := by
  dsimp only [t42018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74636_ok,t74637_ok,t74638_ok,t74639_ok]
  decide +kernel
def t42017 : CertTree := (.branch false t74632 [(2,t74633),(5,t74634),(8,t74635)])
theorem t42017_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,8,7,0,4] [] [] t42017 = true := by
  dsimp only [t42017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74632_ok,t74633_ok,t74634_ok,t74635_ok]
  decide +kernel
def t42016 : CertTree := (.branch false t74628 [(2,t74629),(6,t74630),(8,t74631)])
theorem t42016_ok : checkTreeNode 11 72 9 [1,2,0,5,6,8,0,7,0,4] [] [] t42016 = true := by
  dsimp only [t42016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74628_ok,t74629_ok,t74630_ok,t74631_ok]
  decide +kernel
def t42015 : CertTree := (.conflictDup 0 3 3 5)
theorem t42015_ok : checkTreeNode 11 72 9 [1,2,8,5,6,0,0,7,0,4] [] [] t42015 = true := by
  decide +kernel
def t42014 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t42014_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,0,7,0,4] [8] [] t42014 = true := by
  decide +kernel
def t42013 : CertTree := (.branch false t74624 [(2,t74625),(5,t74626),(7,t74627)])
theorem t42013_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,7,0,8,4] [] [] t42013 = true := by
  dsimp only [t42013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74624_ok,t74625_ok,t74626_ok,t74627_ok]
  decide +kernel
def t42012 : CertTree := (.branch false t74620 [(2,t74621),(5,t74622),(8,t74623)])
theorem t42012_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,7,8,0,4] [] [] t42012 = true := by
  dsimp only [t42012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74620_ok,t74621_ok,t74622_ok,t74623_ok]
  decide +kernel
def t42011 : CertTree := (.branch false t74616 [(2,t74617),(7,t74618),(8,t74619)])
theorem t42011_ok : checkTreeNode 11 72 9 [1,2,0,5,6,8,7,0,0,4] [] [] t42011 = true := by
  dsimp only [t42011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74616_ok,t74617_ok,t74618_ok,t74619_ok]
  decide +kernel
def t42010 : CertTree := (.conflictDup 0 3 3 5)
theorem t42010_ok : checkTreeNode 11 72 9 [1,2,8,5,6,0,7,0,0,4] [] [] t42010 = true := by
  decide +kernel
def t42009 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t42009_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,7,0,0,4] [8] [] t42009 = true := by
  decide +kernel
def t42008 : CertTree := (.branch false t74612 [(2,t74613),(6,t74614),(7,t74615)])
theorem t42008_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,0,0,8,4] [] [] t42008 = true := by
  dsimp only [t42008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74612_ok,t74613_ok,t74614_ok,t74615_ok]
  decide +kernel
def t42007 : CertTree := (.branch false t74608 [(2,t74609),(6,t74610),(8,t74611)])
theorem t42007_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,0,8,0,4] [] [] t42007 = true := by
  dsimp only [t42007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74608_ok,t74609_ok,t74610_ok,t74611_ok]
  decide +kernel
def t42006 : CertTree := (.branch false t74604 [(2,t74605),(7,t74606),(8,t74607)])
theorem t42006_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,8,0,0,4] [] [] t42006 = true := by
  dsimp only [t42006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74604_ok,t74605_ok,t74606_ok,t74607_ok]
  decide +kernel
def t42005 : CertTree := (.conflictDup 2 4 4 6)
theorem t42005_ok : checkTreeNode 11 72 9 [1,2,8,5,6,7,0,0,0,4] [] [] t42005 = true := by
  decide +kernel
def t42004 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t42004_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,0,0,0,4] [8] [] t42004 = true := by
  decide +kernel
def t42003 : CertTree := (.conflictDup 5 7 7 10)
theorem t42003_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,7,6,4,5] [] [] t42003 = true := by
  decide +kernel
def t42002 : CertTree := (.advance 8 10 t74603)
theorem t42002_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,7,6,4,5] [] [] t42002 = true := by
  dsimp only [t42002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74603_ok]
  decide +kernel
def t42001 : CertTree := (.advance 8 10 t74602)
theorem t42001_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,7,6,4,5] [] [] t42001 = true := by
  dsimp only [t42001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74602_ok]
  decide +kernel
def t42000 : CertTree := (.conflictDup 1 3 7 9)
theorem t42000_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,7,6,4,5] [] [] t42000 = true := by
  decide +kernel
def t41999 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t41999_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,7,6,4,5] [8] [] t41999 = true := by
  decide +kernel
def t41998 : CertTree := (.conflictDup 5 7 7 10)
theorem t41998_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,8,6,4,5] [] [] t41998 = true := by
  decide +kernel
def t41997 : CertTree := (.conflictDup 4 6 7 10)
theorem t41997_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,0,6,4,5] [] [] t41997 = true := by
  decide +kernel
def t41996 : CertTree := (.advance 8 10 t74601)
theorem t41996_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,0,6,4,5] [] [] t41996 = true := by
  dsimp only [t41996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74601_ok]
  decide +kernel
def t41995 : CertTree := (.conflictDup 1 3 7 9)
theorem t41995_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,0,6,4,5] [] [] t41995 = true := by
  decide +kernel
def t41994 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41994_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,0,6,4,5] [8] [] t41994 = true := by
  decide +kernel
def t41993 : CertTree := (.advance 8 10 t74600)
theorem t41993_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,8,6,4,5] [] [] t41993 = true := by
  dsimp only [t41993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74600_ok]
  decide +kernel
def t41992 : CertTree := (.conflictDup 4 6 7 10)
theorem t41992_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,0,6,4,5] [] [] t41992 = true := by
  decide +kernel
def t41991 : CertTree := (.conflictDup 3 5 7 10)
theorem t41991_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,0,6,4,5] [] [] t41991 = true := by
  decide +kernel
def t41990 : CertTree := (.conflictDup 1 3 7 9)
theorem t41990_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,0,6,4,5] [] [] t41990 = true := by
  decide +kernel
def t41989 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41989_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,0,6,4,5] [8] [] t41989 = true := by
  decide +kernel
def t41988 : CertTree := (.advance 8 10 t74599)
theorem t41988_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,8,6,4,5] [] [] t41988 = true := by
  dsimp only [t41988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74599_ok]
  decide +kernel
def t41987 : CertTree := (.advance 8 10 t74598)
theorem t41987_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,0,6,4,5] [] [] t41987 = true := by
  dsimp only [t41987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74598_ok]
  decide +kernel
def t41986 : CertTree := (.conflictDup 3 5 7 10)
theorem t41986_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,0,6,4,5] [] [] t41986 = true := by
  decide +kernel
def t41985 : CertTree := (.conflictDup 2 4 7 10)
theorem t41985_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,0,6,4,5] [] [] t41985 = true := by
  decide +kernel
def t41984 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41984_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,0,6,4,5] [8] [] t41984 = true := by
  decide +kernel
def t20057 : CertTree := (.branch false t42034 [(2,t42035),(4,t42036),(6,t42037),(7,t42038)])
theorem t20057_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,0,0,7,4] [] [] t20057 = true := by
  dsimp only [t20057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42034_ok,t42035_ok,t42036_ok,t42037_ok,t42038_ok]
  decide +kernel
def t20056 : CertTree := (.branch false t42029 [(2,t42030),(4,t42031),(6,t42032),(8,t42033)])
theorem t20056_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,0,7,0,4] [] [] t20056 = true := by
  dsimp only [t20056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42029_ok,t42030_ok,t42031_ok,t42032_ok,t42033_ok]
  decide +kernel
def t20055 : CertTree := (.branch false t42024 [(2,t42025),(4,t42026),(7,t42027),(8,t42028)])
theorem t20055_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,7,0,0,4] [] [] t20055 = true := by
  dsimp only [t20055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42024_ok,t42025_ok,t42026_ok,t42027_ok,t42028_ok]
  decide +kernel
def t20054 : CertTree := (.branch false t42019 [(2,t42020),(6,t42021),(7,t42022),(8,t42023)])
theorem t20054_ok : checkTreeNode 11 72 8 [1,2,0,5,7,6,0,0,0,4] [] [] t20054 = true := by
  dsimp only [t20054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42019_ok,t42020_ok,t42021_ok,t42022_ok,t42023_ok]
  decide +kernel
def t20053 : CertTree := (.dual 8 [(1,p 0x2aaa239cc3452902946),(1,p 0x551447398314a),(2,p 0x1344739c294a)] [])
theorem t20053_ok : checkTreeNode 11 72 8 [1,2,7,5,0,6,0,0,0,4] [] [] t20053 = true := by
  decide +kernel
def t20052 : CertTree := (.dual 10003 [(1429,p 0x1555520e61e31482c418820c2),(1428,p 0x94a4294a)] [])
theorem t20052_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,0,0,0,4] [7] [] t20052 = true := by
  decide +kernel
def t20051 : CertTree := (.conflictDup 3 5 8 10)
theorem t20051_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,0,0,7,4] [] [] t20051 = true := by
  decide +kernel
def t20050 : CertTree := (.branch false t42014 [(2,t42015),(5,t42016),(6,t42017),(8,t42018)])
theorem t20050_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,0,7,0,4] [] [] t20050 = true := by
  dsimp only [t20050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42014_ok,t42015_ok,t42016_ok,t42017_ok,t42018_ok]
  decide +kernel
def t20049 : CertTree := (.branch false t42009 [(2,t42010),(5,t42011),(7,t42012),(8,t42013)])
theorem t20049_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,7,0,0,4] [] [] t20049 = true := by
  dsimp only [t20049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42009_ok,t42010_ok,t42011_ok,t42012_ok,t42013_ok]
  decide +kernel
def t20048 : CertTree := (.branch false t42004 [(2,t42005),(6,t42006),(7,t42007),(8,t42008)])
theorem t20048_ok : checkTreeNode 11 72 8 [1,2,0,5,6,7,0,0,0,4] [] [] t20048 = true := by
  dsimp only [t20048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42004_ok,t42005_ok,t42006_ok,t42007_ok,t42008_ok]
  decide +kernel
def t20047 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t20047_ok : checkTreeNode 11 72 8 [1,2,7,5,6,0,0,0,0,4] [] [] t20047 = true := by
  decide +kernel
def t20046 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t20046_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,0,0,0,4] [7] [] t20046 = true := by
  decide +kernel
def t20045 : CertTree := (.branch false t41999 [(2,t42000),(3,t42001),(4,t42002),(5,t42003)])
theorem t20045_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,7,6,4,5] [] [] t20045 = true := by
  dsimp only [t20045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41999_ok,t42000_ok,t42001_ok,t42002_ok,t42003_ok]
  decide +kernel
def t20044 : CertTree := (.branch false t41994 [(2,t41995),(3,t41996),(4,t41997),(6,t41998)])
theorem t20044_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,0,6,4,5] [] [] t20044 = true := by
  dsimp only [t20044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41994_ok,t41995_ok,t41996_ok,t41997_ok,t41998_ok]
  decide +kernel
def t20043 : CertTree := (.branch false t41989 [(2,t41990),(3,t41991),(5,t41992),(6,t41993)])
theorem t20043_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,0,6,4,5] [] [] t20043 = true := by
  dsimp only [t20043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41989_ok,t41990_ok,t41991_ok,t41992_ok,t41993_ok]
  decide +kernel
def t20042 : CertTree := (.branch false t41984 [(2,t41985),(4,t41986),(5,t41987),(6,t41988)])
theorem t20042_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,0,6,4,5] [] [] t20042 = true := by
  dsimp only [t20042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41984_ok,t41985_ok,t41986_ok,t41987_ok,t41988_ok]
  decide +kernel
def t20041 : CertTree := (.conflictDup 1 3 8 10)
theorem t20041_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,0,6,4,5] [] [] t20041 = true := by
  decide +kernel
def t20040 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t20040_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,0,6,4,5] [7] [] t20040 = true := by
  decide +kernel
def t7174 : CertTree := (.branch false t20052 [(2,t20053),(4,t20054),(6,t20055),(7,t20056),(8,t20057)])
theorem t7174_ok : checkTreeNode 11 72 7 [1,2,0,5,0,6,0,0,0,4] [] [] t7174 = true := by
  dsimp only [t7174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20052_ok,t20053_ok,t20054_ok,t20055_ok,t20056_ok,t20057_ok]
  decide +kernel
def t7173 : CertTree := (.branch false t20046 [(2,t20047),(5,t20048),(6,t20049),(7,t20050),(8,t20051)])
theorem t7173_ok : checkTreeNode 11 72 7 [1,2,0,5,6,0,0,0,0,4] [] [] t7173 = true := by
  dsimp only [t7173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20046_ok,t20047_ok,t20048_ok,t20049_ok,t20050_ok,t20051_ok]
  decide +kernel
def t7172 : CertTree := (.dual 8 [(1,p 0x55544f3452902946),(1,p 0xaa289e314a),(2,p 0x9a279a294a)] [])
theorem t7172_ok : checkTreeNode 11 72 7 [1,2,6,5,0,0,0,0,0,4] [] [] t7172 = true := by
  decide +kernel
def t7171 : CertTree := (.dual 10003 [(1429,p 0x2aaaa89e31482c418820c2),(1428,p 0x25291a294a)] [])
theorem t7171_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,0,0,0,4] [6] [] t7171 = true := by
  decide +kernel
def t7170 : CertTree := (.branch false t20040 [(2,t20041),(3,t20042),(4,t20043),(5,t20044),(6,t20045)])
theorem t7170_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,6,4,5] [] [] t7170 = true := by
  dsimp only [t7170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20040_ok,t20041_ok,t20042_ok,t20043_ok,t20044_ok,t20045_ok]
  decide +kernel
end Pure11L72
