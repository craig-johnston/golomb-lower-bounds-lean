import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228186 : CertTree := (.conflictDup 1 4 6 9)
theorem t228186_ok : checkTreeNode 11 72 16 [6,4,15,1,13,8,11,7,2,3] [] [] t228186 = true := by
  decide +kernel
def t228185 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228185_ok : checkTreeNode 11 72 16 [6,4,0,1,13,8,11,7,2,3] [15] [] t228185 = true := by
  decide +kernel
def t225198 : CertTree := (.branch false t228185 [(2,t228186)])
theorem t225198_ok : checkTreeNode 11 72 15 [6,4,0,1,13,8,11,7,2,3] [] [] t225198 = true := by
  dsimp only [t225198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228185_ok,t228186_ok]
  decide +kernel
def t218863 : CertTree := (.conflictDup 4 6 6 10)
theorem t218863_ok : checkTreeNode 11 72 14 [7,4,0,1,8,13,6,10,2,3] [] [] t218863 = true := by
  decide +kernel
def t218862 : CertTree := (.conflictDup 1 4 6 9)
theorem t218862_ok : checkTreeNode 11 72 14 [7,4,13,1,8,0,6,10,2,3] [] [] t218862 = true := by
  decide +kernel
def t218861 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218861_ok : checkTreeNode 11 72 14 [7,4,0,1,8,0,6,10,2,3] [13] [] t218861 = true := by
  decide +kernel
def t218860 : CertTree := (.advance 3 5 t225198)
theorem t218860_ok : checkTreeNode 11 72 14 [6,4,0,1,13,8,11,7,2,3] [] [] t218860 = true := by
  dsimp only [t218860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225198_ok]
  decide +kernel
def t218859 : CertTree := (.conflictDup 0 3 6 10)
theorem t218859_ok : checkTreeNode 11 72 14 [6,4,13,1,0,8,11,7,2,3] [] [] t218859 = true := by
  decide +kernel
def t218858 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t218858_ok : checkTreeNode 11 72 14 [6,4,0,1,0,8,11,7,2,3] [13] [] t218858 = true := by
  decide +kernel
def t218857 : CertTree := (.conflictDup 1 3 7 10)
theorem t218857_ok : checkTreeNode 11 72 14 [6,4,13,1,8,7,11,12,2,3] [] [] t218857 = true := by
  decide +kernel
def t218856 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218856_ok : checkTreeNode 11 72 14 [6,4,0,1,8,7,11,12,2,3] [13] [] t218856 = true := by
  decide +kernel
def t218855 : CertTree := (.conflictDup 1 3 7 10)
theorem t218855_ok : checkTreeNode 11 72 14 [6,4,13,1,7,11,9,12,2,3] [] [] t218855 = true := by
  decide +kernel
def t218854 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218854_ok : checkTreeNode 11 72 14 [6,4,0,1,7,11,9,12,2,3] [13] [] t218854 = true := by
  decide +kernel
def t205021 : CertTree := (.conflictDup 4 6 7 10)
theorem t205021_ok : checkTreeNode 11 72 13 [7,4,0,1,9,8,6,12,2,3] [] [] t205021 = true := by
  decide +kernel
def t205020 : CertTree := (.conflictDup 0 3 4 7)
theorem t205020_ok : checkTreeNode 11 72 13 [7,4,12,1,9,8,6,0,2,3] [] [] t205020 = true := by
  decide +kernel
def t205019 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205019_ok : checkTreeNode 11 72 13 [7,4,0,1,9,8,6,0,2,3] [12] [] t205019 = true := by
  decide +kernel
def t205018 : CertTree := (.branch false t218861 [(2,t218862),(5,t218863)])
theorem t205018_ok : checkTreeNode 11 72 13 [7,4,0,1,8,0,6,10,2,3] [] [] t205018 = true := by
  dsimp only [t205018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218861_ok,t218862_ok,t218863_ok]
  decide +kernel
def t205017 : CertTree := (.conflictDup 4 6 6 8)
theorem t205017_ok : checkTreeNode 11 72 13 [7,4,0,1,8,10,6,12,2,3] [] [] t205017 = true := by
  decide +kernel
def t205016 : CertTree := (.conflictDup 1 3 5 7)
theorem t205016_ok : checkTreeNode 11 72 13 [7,4,12,1,8,10,6,0,2,3] [] [] t205016 = true := by
  decide +kernel
def t205015 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205015_ok : checkTreeNode 11 72 13 [7,4,0,1,8,10,6,0,2,3] [12] [] t205015 = true := by
  decide +kernel
def t205014 : CertTree := (.conflictDup 5 7 7 9)
theorem t205014_ok : checkTreeNode 11 72 13 [7,4,0,1,9,6,8,12,2,3] [] [] t205014 = true := by
  decide +kernel
def t205013 : CertTree := (.conflictDup 0 3 4 7)
theorem t205013_ok : checkTreeNode 11 72 13 [7,4,12,1,9,6,8,0,2,3] [] [] t205013 = true := by
  decide +kernel
def t205012 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205012_ok : checkTreeNode 11 72 13 [7,4,0,1,9,6,8,0,2,3] [12] [] t205012 = true := by
  decide +kernel
def t205011 : CertTree := (.conflictDup 4 6 7 9)
theorem t205011_ok : checkTreeNode 11 72 13 [7,4,0,1,8,6,10,12,2,3] [] [] t205011 = true := by
  decide +kernel
def t205010 : CertTree := (.conflictDup 1 3 5 7)
theorem t205010_ok : checkTreeNode 11 72 13 [7,4,12,1,8,6,10,0,2,3] [] [] t205010 = true := by
  decide +kernel
def t205009 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205009_ok : checkTreeNode 11 72 13 [7,4,0,1,8,6,10,0,2,3] [12] [] t205009 = true := by
  decide +kernel
def t205008 : CertTree := (.branch false t218858 [(2,t218859),(4,t218860)])
theorem t205008_ok : checkTreeNode 11 72 13 [6,4,0,1,0,8,11,7,2,3] [] [] t205008 = true := by
  dsimp only [t205008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218858_ok,t218859_ok,t218860_ok]
  decide +kernel
def t205007 : CertTree := (.conflictDup 4 6 6 9)
theorem t205007_ok : checkTreeNode 11 72 13 [6,4,0,1,8,12,7,11,2,3] [] [] t205007 = true := by
  decide +kernel
def t205006 : CertTree := (.conflictDup 1 3 7 10)
theorem t205006_ok : checkTreeNode 11 72 13 [6,4,12,1,8,0,7,11,2,3] [] [] t205006 = true := by
  decide +kernel
def t205005 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205005_ok : checkTreeNode 11 72 13 [6,4,0,1,8,0,7,11,2,3] [12] [] t205005 = true := by
  decide +kernel
def t205004 : CertTree := (.conflictDup 4 6 6 8)
theorem t205004_ok : checkTreeNode 11 72 13 [6,4,0,1,8,11,7,12,2,3] [] [] t205004 = true := by
  decide +kernel
def t205003 : CertTree := (.dual 10002 [(1667,p 0x2a520e)] [])
theorem t205003_ok : checkTreeNode 11 72 13 [6,4,12,1,8,11,7,0,2,3] [] [] t205003 = true := by
  decide +kernel
def t205002 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205002_ok : checkTreeNode 11 72 13 [6,4,0,1,8,11,7,0,2,3] [12] [] t205002 = true := by
  decide +kernel
def t205001 : CertTree := (.conflictDup 4 6 6 9)
theorem t205001_ok : checkTreeNode 11 72 13 [6,4,0,1,12,7,8,9,2,3] [] [] t205001 = true := by
  decide +kernel
def t205000 : CertTree := (.conflictDup 0 3 6 10)
theorem t205000_ok : checkTreeNode 11 72 13 [6,4,12,1,0,7,8,9,2,3] [] [] t205000 = true := by
  decide +kernel
def t204999 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204999_ok : checkTreeNode 11 72 13 [6,4,0,1,0,7,8,9,2,3] [12] [] t204999 = true := by
  decide +kernel
def t204998 : CertTree := (.branch false t218856 [(2,t218857)])
theorem t204998_ok : checkTreeNode 11 72 13 [6,4,0,1,8,7,11,12,2,3] [] [] t204998 = true := by
  dsimp only [t204998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218856_ok,t218857_ok]
  decide +kernel
def t204997 : CertTree := (.conflictDup 1 3 3 6)
theorem t204997_ok : checkTreeNode 11 72 13 [6,4,12,1,8,7,11,0,2,3] [] [] t204997 = true := by
  decide +kernel
def t204996 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204996_ok : checkTreeNode 11 72 13 [6,4,0,1,8,7,11,0,2,3] [12] [] t204996 = true := by
  decide +kernel
def t204995 : CertTree := (.conflictDup 3 6 6 8)
theorem t204995_ok : checkTreeNode 11 72 13 [6,4,0,1,7,12,9,11,2,3] [] [] t204995 = true := by
  decide +kernel
def t204994 : CertTree := (.conflictDup 1 3 7 10)
theorem t204994_ok : checkTreeNode 11 72 13 [6,4,12,1,7,0,9,11,2,3] [] [] t204994 = true := by
  decide +kernel
def t204993 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204993_ok : checkTreeNode 11 72 13 [6,4,0,1,7,0,9,11,2,3] [12] [] t204993 = true := by
  decide +kernel
def t204992 : CertTree := (.branch false t218854 [(2,t218855)])
theorem t204992_ok : checkTreeNode 11 72 13 [6,4,0,1,7,11,9,12,2,3] [] [] t204992 = true := by
  dsimp only [t204992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218854_ok,t218855_ok]
  decide +kernel
def t204991 : CertTree := (.conflictDup 2 5 5 7)
theorem t204991_ok : checkTreeNode 11 72 13 [6,4,12,1,7,11,9,0,2,3] [] [] t204991 = true := by
  decide +kernel
def t204990 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204990_ok : checkTreeNode 11 72 13 [6,4,0,1,7,11,9,0,2,3] [12] [] t204990 = true := by
  decide +kernel
def t204989 : CertTree := (.conflictDup 3 6 7 10)
theorem t204989_ok : checkTreeNode 11 72 13 [6,4,0,1,7,9,11,12,2,3] [] [] t204989 = true := by
  decide +kernel
def t204988 : CertTree := (.conflictDup 2 5 5 7)
theorem t204988_ok : checkTreeNode 11 72 13 [6,4,12,1,7,9,11,0,2,3] [] [] t204988 = true := by
  decide +kernel
def t204987 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204987_ok : checkTreeNode 11 72 13 [6,4,0,1,7,9,11,0,2,3] [12] [] t204987 = true := by
  decide +kernel
def t179900 : CertTree := (.branch false t205019 [(2,t205020),(7,t205021)])
theorem t179900_ok : checkTreeNode 11 72 12 [7,4,0,1,9,8,6,0,2,3] [] [] t179900 = true := by
  dsimp only [t179900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205019_ok,t205020_ok,t205021_ok]
  decide +kernel
def t179899 : CertTree := (.advance 7 9 t205018)
theorem t179899_ok : checkTreeNode 11 72 12 [7,4,0,1,8,0,6,10,2,3] [] [] t179899 = true := by
  dsimp only [t179899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205018_ok]
  decide +kernel
def t179898 : CertTree := (.branch false t205015 [(2,t205016),(7,t205017)])
theorem t179898_ok : checkTreeNode 11 72 12 [7,4,0,1,8,10,6,0,2,3] [] [] t179898 = true := by
  dsimp only [t179898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205015_ok,t205016_ok,t205017_ok]
  decide +kernel
def t179897 : CertTree := (.branch false t205012 [(2,t205013),(7,t205014)])
theorem t179897_ok : checkTreeNode 11 72 12 [7,4,0,1,9,6,8,0,2,3] [] [] t179897 = true := by
  dsimp only [t179897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205012_ok,t205013_ok,t205014_ok]
  decide +kernel
def t179896 : CertTree := (.branch false t205009 [(2,t205010),(7,t205011)])
theorem t179896_ok : checkTreeNode 11 72 12 [7,4,0,1,8,6,10,0,2,3] [] [] t179896 = true := by
  dsimp only [t179896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205009_ok,t205010_ok,t205011_ok]
  decide +kernel
def t179895 : CertTree := (.conflictDup 4 6 7 10)
theorem t179895_ok : checkTreeNode 11 72 12 [8,4,0,1,6,10,9,11,2,3] [] [] t179895 = true := by
  decide +kernel
def t179894 : CertTree := (.conflictDup 1 4 4 6)
theorem t179894_ok : checkTreeNode 11 72 12 [8,4,11,1,6,10,9,0,2,3] [] [] t179894 = true := by
  decide +kernel
def t179893 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179893_ok : checkTreeNode 11 72 12 [8,4,0,1,6,10,9,0,2,3] [11] [] t179893 = true := by
  decide +kernel
def t179892 : CertTree := (.conflictDup 3 6 7 10)
theorem t179892_ok : checkTreeNode 11 72 12 [8,4,0,1,6,9,10,11,2,3] [] [] t179892 = true := by
  decide +kernel
def t179891 : CertTree := (.conflictDup 1 3 4 6)
theorem t179891_ok : checkTreeNode 11 72 12 [8,4,11,1,6,9,10,0,2,3] [] [] t179891 = true := by
  decide +kernel
def t179890 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179890_ok : checkTreeNode 11 72 12 [8,4,0,1,6,9,10,0,2,3] [11] [] t179890 = true := by
  decide +kernel
def t179889 : CertTree := (.advance 7 10 t205008)
theorem t179889_ok : checkTreeNode 11 72 12 [6,4,0,1,0,8,11,7,2,3] [] [] t179889 = true := by
  dsimp only [t179889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205008_ok]
  decide +kernel
def t179888 : CertTree := (.conflictDup 3 5 7 10)
theorem t179888_ok : checkTreeNode 11 72 12 [6,4,0,1,11,8,0,7,2,3] [] [] t179888 = true := by
  decide +kernel
def t179887 : CertTree := (.conflictDup 2 4 7 10)
theorem t179887_ok : checkTreeNode 11 72 12 [6,4,11,1,0,8,0,7,2,3] [] [] t179887 = true := by
  decide +kernel
def t179886 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t179886_ok : checkTreeNode 11 72 12 [6,4,0,1,0,8,0,7,2,3] [11] [] t179886 = true := by
  decide +kernel
def t179885 : CertTree := (.branch false t205005 [(2,t205006),(5,t205007)])
theorem t179885_ok : checkTreeNode 11 72 12 [6,4,0,1,8,0,7,11,2,3] [] [] t179885 = true := by
  dsimp only [t179885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205005_ok,t205006_ok,t205007_ok]
  decide +kernel
def t179884 : CertTree := (.branch false t205002 [(2,t205003),(7,t205004)])
theorem t179884_ok : checkTreeNode 11 72 12 [6,4,0,1,8,11,7,0,2,3] [] [] t179884 = true := by
  dsimp only [t179884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205002_ok,t205003_ok,t205004_ok]
  decide +kernel
def t179883 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t179883_ok : checkTreeNode 11 72 12 [6,4,11,1,8,0,7,0,2,3] [] [] t179883 = true := by
  decide +kernel
def t179882 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179882_ok : checkTreeNode 11 72 12 [6,4,0,1,8,0,7,0,2,3] [11] [] t179882 = true := by
  decide +kernel
def t179881 : CertTree := (.branch false t204999 [(2,t205000),(4,t205001)])
theorem t179881_ok : checkTreeNode 11 72 12 [6,4,0,1,0,7,8,9,2,3] [] [] t179881 = true := by
  dsimp only [t179881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204999_ok,t205000_ok,t205001_ok]
  decide +kernel
def t179880 : CertTree := (.conflictDup 3 6 7 10)
theorem t179880_ok : checkTreeNode 11 72 12 [6,4,0,1,8,7,0,11,2,3] [] [] t179880 = true := by
  decide +kernel
def t179879 : CertTree := (.branch false t204996 [(2,t204997),(7,t204998)])
theorem t179879_ok : checkTreeNode 11 72 12 [6,4,0,1,8,7,11,0,2,3] [] [] t179879 = true := by
  dsimp only [t179879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204996_ok,t204997_ok,t204998_ok]
  decide +kernel
def t179878 : CertTree := (.conflictDup 1 3 4 6)
theorem t179878_ok : checkTreeNode 11 72 12 [6,4,11,1,8,7,0,0,2,3] [] [] t179878 = true := by
  decide +kernel
def t179877 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179877_ok : checkTreeNode 11 72 12 [6,4,0,1,8,7,0,0,2,3] [11] [] t179877 = true := by
  decide +kernel
def t179876 : CertTree := (.branch false t204993 [(2,t204994),(5,t204995)])
theorem t179876_ok : checkTreeNode 11 72 12 [6,4,0,1,7,0,9,11,2,3] [] [] t179876 = true := by
  dsimp only [t179876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204993_ok,t204994_ok,t204995_ok]
  decide +kernel
def t179875 : CertTree := (.branch false t204990 [(2,t204991),(7,t204992)])
theorem t179875_ok : checkTreeNode 11 72 12 [6,4,0,1,7,11,9,0,2,3] [] [] t179875 = true := by
  dsimp only [t179875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204990_ok,t204991_ok,t204992_ok]
  decide +kernel
def t179874 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t179874_ok : checkTreeNode 11 72 12 [6,4,11,1,7,0,9,0,2,3] [] [] t179874 = true := by
  decide +kernel
def t179873 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179873_ok : checkTreeNode 11 72 12 [6,4,0,1,7,0,9,0,2,3] [11] [] t179873 = true := by
  decide +kernel
def t179872 : CertTree := (.conflictDup 4 6 7 10)
theorem t179872_ok : checkTreeNode 11 72 12 [6,4,0,1,7,9,0,11,2,3] [] [] t179872 = true := by
  decide +kernel
def t179871 : CertTree := (.branch false t204987 [(2,t204988),(7,t204989)])
theorem t179871_ok : checkTreeNode 11 72 12 [6,4,0,1,7,9,11,0,2,3] [] [] t179871 = true := by
  dsimp only [t179871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204987_ok,t204988_ok,t204989_ok]
  decide +kernel
def t179870 : CertTree := (.conflictDup 1 4 4 6)
theorem t179870_ok : checkTreeNode 11 72 12 [6,4,11,1,7,9,0,0,2,3] [] [] t179870 = true := by
  decide +kernel
def t179869 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179869_ok : checkTreeNode 11 72 12 [6,4,0,1,7,9,0,0,2,3] [11] [] t179869 = true := by
  decide +kernel
def t146175 : CertTree := (.advance 0 2 t179900)
theorem t146175_ok : checkTreeNode 11 72 11 [7,4,0,1,9,8,6,0,2,3] [] [] t146175 = true := by
  dsimp only [t146175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179900_ok]
  decide +kernel
def t146174 : CertTree := (.advance 0 2 t179899)
theorem t146174_ok : checkTreeNode 11 72 11 [7,4,0,1,8,0,6,10,2,3] [] [] t146174 = true := by
  dsimp only [t146174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179899_ok]
  decide +kernel
def t146173 : CertTree := (.advance 0 2 t179898)
theorem t146173_ok : checkTreeNode 11 72 11 [7,4,0,1,8,10,6,0,2,3] [] [] t146173 = true := by
  dsimp only [t146173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179898_ok]
  decide +kernel
def t146172 : CertTree := (.conflictDup 0 2 2 4)
theorem t146172_ok : checkTreeNode 11 72 11 [7,4,10,1,8,0,6,0,2,3] [] [] t146172 = true := by
  decide +kernel
def t146171 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t146171_ok : checkTreeNode 11 72 11 [7,4,0,1,8,0,6,0,2,3] [10] [] t146171 = true := by
  decide +kernel
def t146170 : CertTree := (.advance 0 2 t179897)
theorem t146170_ok : checkTreeNode 11 72 11 [7,4,0,1,9,6,8,0,2,3] [] [] t146170 = true := by
  dsimp only [t146170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179897_ok]
  decide +kernel
def t146169 : CertTree := (.conflictDup 3 6 7 10)
theorem t146169_ok : checkTreeNode 11 72 11 [7,4,0,1,8,6,0,10,2,3] [] [] t146169 = true := by
  decide +kernel
def t146168 : CertTree := (.advance 0 2 t179896)
theorem t146168_ok : checkTreeNode 11 72 11 [7,4,0,1,8,6,10,0,2,3] [] [] t146168 = true := by
  dsimp only [t146168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179896_ok]
  decide +kernel
def t146167 : CertTree := (.conflictDup 1 3 4 6)
theorem t146167_ok : checkTreeNode 11 72 11 [7,4,10,1,8,6,0,0,2,3] [] [] t146167 = true := by
  decide +kernel
def t146166 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t146166_ok : checkTreeNode 11 72 11 [7,4,0,1,8,6,0,0,2,3] [10] [] t146166 = true := by
  decide +kernel
def t146165 : CertTree := (.conflictDup 0 2 7 9)
theorem t146165_ok : checkTreeNode 11 72 11 [8,4,0,1,6,0,9,10,2,3] [] [] t146165 = true := by
  decide +kernel
def t146164 : CertTree := (.branch false t179893 [(2,t179894),(7,t179895)])
theorem t146164_ok : checkTreeNode 11 72 11 [8,4,0,1,6,10,9,0,2,3] [] [] t146164 = true := by
  dsimp only [t146164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179893_ok,t179894_ok,t179895_ok]
  decide +kernel
def t146163 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t146163_ok : checkTreeNode 11 72 11 [8,4,10,1,6,0,9,0,2,3] [] [] t146163 = true := by
  decide +kernel
def t146162 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t146162_ok : checkTreeNode 11 72 11 [8,4,0,1,6,0,9,0,2,3] [10] [] t146162 = true := by
  decide +kernel
def t146161 : CertTree := (.conflictDup 4 6 7 10)
theorem t146161_ok : checkTreeNode 11 72 11 [8,4,0,1,6,9,0,10,2,3] [] [] t146161 = true := by
  decide +kernel
def t146160 : CertTree := (.branch false t179890 [(2,t179891),(7,t179892)])
theorem t146160_ok : checkTreeNode 11 72 11 [8,4,0,1,6,9,10,0,2,3] [] [] t146160 = true := by
  dsimp only [t146160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179890_ok,t179891_ok,t179892_ok]
  decide +kernel
def t146159 : CertTree := (.conflictDup 1 4 4 6)
theorem t146159_ok : checkTreeNode 11 72 11 [8,4,10,1,6,9,0,0,2,3] [] [] t146159 = true := by
  decide +kernel
def t146158 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t146158_ok : checkTreeNode 11 72 11 [8,4,0,1,6,9,0,0,2,3] [10] [] t146158 = true := by
  decide +kernel
def t146157 : CertTree := (.branch false t179886 [(2,t179887),(4,t179888),(6,t179889)])
theorem t146157_ok : checkTreeNode 11 72 11 [6,4,0,1,0,8,0,7,2,3] [] [] t146157 = true := by
  dsimp only [t146157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179886_ok,t179887_ok,t179888_ok,t179889_ok]
  decide +kernel
def t146156 : CertTree := (.branch false t179882 [(2,t179883),(5,t179884),(7,t179885)])
theorem t146156_ok : checkTreeNode 11 72 11 [6,4,0,1,8,0,7,0,2,3] [] [] t146156 = true := by
  dsimp only [t146156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179882_ok,t179883_ok,t179884_ok,t179885_ok]
  decide +kernel
def t146155 : CertTree := (.advance 7 9 t179881)
theorem t146155_ok : checkTreeNode 11 72 11 [6,4,0,1,0,7,8,9,2,3] [] [] t146155 = true := by
  dsimp only [t146155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179881_ok]
  decide +kernel
def t146154 : CertTree := (.branch false t179877 [(2,t179878),(6,t179879),(7,t179880)])
theorem t146154_ok : checkTreeNode 11 72 11 [6,4,0,1,8,7,0,0,2,3] [] [] t146154 = true := by
  dsimp only [t146154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179877_ok,t179878_ok,t179879_ok,t179880_ok]
  decide +kernel
def t146153 : CertTree := (.branch false t179873 [(2,t179874),(5,t179875),(7,t179876)])
theorem t146153_ok : checkTreeNode 11 72 11 [6,4,0,1,7,0,9,0,2,3] [] [] t146153 = true := by
  dsimp only [t146153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179873_ok,t179874_ok,t179875_ok,t179876_ok]
  decide +kernel
def t146152 : CertTree := (.branch false t179869 [(2,t179870),(6,t179871),(7,t179872)])
theorem t146152_ok : checkTreeNode 11 72 11 [6,4,0,1,7,9,0,0,2,3] [] [] t146152 = true := by
  dsimp only [t146152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179869_ok,t179870_ok,t179871_ok,t179872_ok]
  decide +kernel
def t107029 : CertTree := (.conflictDup 5 7 7 10)
theorem t107029_ok : checkTreeNode 11 72 10 [7,4,0,1,0,8,6,9,2,3] [] [] t107029 = true := by
  decide +kernel
def t107028 : CertTree := (.advance 3 5 t146175)
theorem t107028_ok : checkTreeNode 11 72 10 [7,4,0,1,9,8,6,0,2,3] [] [] t107028 = true := by
  dsimp only [t107028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146175_ok]
  decide +kernel
def t107027 : CertTree := (.conflictDup 1 4 5 7)
theorem t107027_ok : checkTreeNode 11 72 10 [7,4,9,1,0,8,6,0,2,3] [] [] t107027 = true := by
  decide +kernel
def t107026 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107026_ok : checkTreeNode 11 72 10 [7,4,0,1,0,8,6,0,2,3] [9] [] t107026 = true := by
  decide +kernel
def t107025 : CertTree := (.branch false t146171 [(2,t146172),(5,t146173),(7,t146174)])
theorem t107025_ok : checkTreeNode 11 72 10 [7,4,0,1,8,0,6,0,2,3] [] [] t107025 = true := by
  dsimp only [t107025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146171_ok,t146172_ok,t146173_ok,t146174_ok]
  decide +kernel
def t107024 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107024_ok : checkTreeNode 11 72 10 [7,4,0,1,0,6,9,8,2,3] [] [] t107024 = true := by
  decide +kernel
def t107023 : CertTree := (.conflictDup 3 5 7 9)
theorem t107023_ok : checkTreeNode 11 72 10 [7,4,0,1,9,6,0,8,2,3] [] [] t107023 = true := by
  decide +kernel
def t107022 : CertTree := (.conflictDup 1 3 7 10)
theorem t107022_ok : checkTreeNode 11 72 10 [7,4,9,1,0,6,0,8,2,3] [] [] t107022 = true := by
  decide +kernel
def t107021 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107021_ok : checkTreeNode 11 72 10 [7,4,0,1,0,6,0,8,2,3] [9] [] t107021 = true := by
  decide +kernel
def t107020 : CertTree := (.conflictDup 5 7 7 10)
theorem t107020_ok : checkTreeNode 11 72 10 [7,4,0,1,0,6,8,9,2,3] [] [] t107020 = true := by
  decide +kernel
def t107019 : CertTree := (.advance 3 5 t146170)
theorem t107019_ok : checkTreeNode 11 72 10 [7,4,0,1,9,6,8,0,2,3] [] [] t107019 = true := by
  dsimp only [t107019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146170_ok]
  decide +kernel
def t107018 : CertTree := (.conflictDup 1 4 5 7)
theorem t107018_ok : checkTreeNode 11 72 10 [7,4,9,1,0,6,8,0,2,3] [] [] t107018 = true := by
  decide +kernel
def t107017 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107017_ok : checkTreeNode 11 72 10 [7,4,0,1,0,6,8,0,2,3] [9] [] t107017 = true := by
  decide +kernel
def t107016 : CertTree := (.branch false t146166 [(2,t146167),(6,t146168),(7,t146169)])
theorem t107016_ok : checkTreeNode 11 72 10 [7,4,0,1,8,6,0,0,2,3] [] [] t107016 = true := by
  dsimp only [t107016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146166_ok,t146167_ok,t146168_ok,t146169_ok]
  decide +kernel
def t107015 : CertTree := (.dual 5 [(1,p 0x99e318a18c41620c4),(1,p 0x1e318c)] [])
theorem t107015_ok : checkTreeNode 11 72 10 [8,4,0,1,6,0,0,9,2,3] [] [] t107015 = true := by
  decide +kernel
def t107014 : CertTree := (.branch false t146162 [(2,t146163),(5,t146164),(7,t146165)])
theorem t107014_ok : checkTreeNode 11 72 10 [8,4,0,1,6,0,9,0,2,3] [] [] t107014 = true := by
  dsimp only [t107014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146162_ok,t146163_ok,t146164_ok,t146165_ok]
  decide +kernel
def t107013 : CertTree := (.branch false t146158 [(2,t146159),(6,t146160),(7,t146161)])
theorem t107013_ok : checkTreeNode 11 72 10 [8,4,0,1,6,9,0,0,2,3] [] [] t107013 = true := by
  dsimp only [t107013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146158_ok,t146159_ok,t146160_ok,t146161_ok]
  decide +kernel
def t107012 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t107012_ok : checkTreeNode 11 72 10 [8,4,9,1,6,0,0,0,2,3] [] [] t107012 = true := by
  decide +kernel
def t107011 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107011_ok : checkTreeNode 11 72 10 [8,4,0,1,6,0,0,0,2,3] [9] [] t107011 = true := by
  decide +kernel
def t107010 : CertTree := (.advance 0 2 t146157)
theorem t107010_ok : checkTreeNode 11 72 10 [6,4,0,1,0,8,0,7,2,3] [] [] t107010 = true := by
  dsimp only [t107010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146157_ok]
  decide +kernel
def t107009 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107009_ok : checkTreeNode 11 72 10 [6,4,0,1,0,8,7,9,2,3] [] [] t107009 = true := by
  decide +kernel
def t107008 : CertTree := (.conflictDup 0 2 3 5)
theorem t107008_ok : checkTreeNode 11 72 10 [6,4,0,1,9,8,7,0,2,3] [] [] t107008 = true := by
  decide +kernel
def t107007 : CertTree := (.conflictDup 0 2 2 4)
theorem t107007_ok : checkTreeNode 11 72 10 [6,4,9,1,0,8,7,0,2,3] [] [] t107007 = true := by
  decide +kernel
def t107006 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107006_ok : checkTreeNode 11 72 10 [6,4,0,1,0,8,7,0,2,3] [9] [] t107006 = true := by
  decide +kernel
def t107005 : CertTree := (.advance 0 2 t146156)
theorem t107005_ok : checkTreeNode 11 72 10 [6,4,0,1,8,0,7,0,2,3] [] [] t107005 = true := by
  dsimp only [t107005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146156_ok]
  decide +kernel
def t107004 : CertTree := (.advance 0 2 t146155)
theorem t107004_ok : checkTreeNode 11 72 10 [6,4,0,1,0,7,8,9,2,3] [] [] t107004 = true := by
  dsimp only [t107004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146155_ok]
  decide +kernel
def t107003 : CertTree := (.conflictDup 0 2 3 5)
theorem t107003_ok : checkTreeNode 11 72 10 [6,4,0,1,9,7,8,0,2,3] [] [] t107003 = true := by
  decide +kernel
def t107002 : CertTree := (.conflictDup 0 2 2 4)
theorem t107002_ok : checkTreeNode 11 72 10 [6,4,9,1,0,7,8,0,2,3] [] [] t107002 = true := by
  decide +kernel
def t107001 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107001_ok : checkTreeNode 11 72 10 [6,4,0,1,0,7,8,0,2,3] [9] [] t107001 = true := by
  decide +kernel
def t107000 : CertTree := (.advance 0 2 t146154)
theorem t107000_ok : checkTreeNode 11 72 10 [6,4,0,1,8,7,0,0,2,3] [] [] t107000 = true := by
  dsimp only [t107000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146154_ok]
  decide +kernel
def t106999 : CertTree := (.dual 2 [(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t106999_ok : checkTreeNode 11 72 10 [6,4,0,1,7,0,0,9,2,3] [] [] t106999 = true := by
  decide +kernel
def t106998 : CertTree := (.advance 0 2 t146153)
theorem t106998_ok : checkTreeNode 11 72 10 [6,4,0,1,7,0,9,0,2,3] [] [] t106998 = true := by
  dsimp only [t106998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146153_ok]
  decide +kernel
def t106997 : CertTree := (.advance 0 2 t146152)
theorem t106997_ok : checkTreeNode 11 72 10 [6,4,0,1,7,9,0,0,2,3] [] [] t106997 = true := by
  dsimp only [t106997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146152_ok]
  decide +kernel
def t106996 : CertTree := (.conflictDup 0 2 2 4)
theorem t106996_ok : checkTreeNode 11 72 10 [6,4,9,1,7,0,0,0,2,3] [] [] t106996 = true := by
  decide +kernel
def t106995 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106995_ok : checkTreeNode 11 72 10 [6,4,0,1,7,0,0,0,2,3] [9] [] t106995 = true := by
  decide +kernel
def t67661 : CertTree := (.dual 4 [(1,p 0x44b14a41220c4),(1,p 0x6962948)] [])
theorem t67661_ok : checkTreeNode 11 72 9 [7,4,0,1,0,0,6,8,2,3] [] [] t67661 = true := by
  decide +kernel
def t67660 : CertTree := (.branch false t107026 [(2,t107027),(4,t107028),(7,t107029)])
theorem t67660_ok : checkTreeNode 11 72 9 [7,4,0,1,0,8,6,0,2,3] [] [] t67660 = true := by
  dsimp only [t67660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107026_ok,t107027_ok,t107028_ok,t107029_ok]
  decide +kernel
def t67659 : CertTree := (.advance 3 5 t107025)
theorem t67659_ok : checkTreeNode 11 72 9 [7,4,0,1,8,0,6,0,2,3] [] [] t67659 = true := by
  dsimp only [t67659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107025_ok]
  decide +kernel
def t67658 : CertTree := (.dual 5 [(1,p 0xa92838f3462902946),(1,p 0x318c)] [])
theorem t67658_ok : checkTreeNode 11 72 9 [7,4,8,1,0,0,6,0,2,3] [] [] t67658 = true := by
  decide +kernel
def t67657 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67657_ok : checkTreeNode 11 72 9 [7,4,0,1,0,0,6,0,2,3] [8] [] t67657 = true := by
  decide +kernel
def t67656 : CertTree := (.branch false t107021 [(2,t107022),(4,t107023),(6,t107024)])
theorem t67656_ok : checkTreeNode 11 72 9 [7,4,0,1,0,6,0,8,2,3] [] [] t67656 = true := by
  dsimp only [t67656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107021_ok,t107022_ok,t107023_ok,t107024_ok]
  decide +kernel
def t67655 : CertTree := (.branch false t107017 [(2,t107018),(4,t107019),(7,t107020)])
theorem t67655_ok : checkTreeNode 11 72 9 [7,4,0,1,0,6,8,0,2,3] [] [] t67655 = true := by
  dsimp only [t67655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107017_ok,t107018_ok,t107019_ok,t107020_ok]
  decide +kernel
def t67654 : CertTree := (.advance 3 5 t107016)
theorem t67654_ok : checkTreeNode 11 72 9 [7,4,0,1,8,6,0,0,2,3] [] [] t67654 = true := by
  dsimp only [t67654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107016_ok]
  decide +kernel
def t67653 : CertTree := (.dual 5 [(1,p 0xaa639cc3462902946),(1,p 0x39ce)] [])
theorem t67653_ok : checkTreeNode 11 72 9 [7,4,8,1,0,6,0,0,2,3] [] [] t67653 = true := by
  decide +kernel
def t67652 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67652_ok : checkTreeNode 11 72 9 [7,4,0,1,0,6,0,0,2,3] [8] [] t67652 = true := by
  decide +kernel
def t67651 : CertTree := (.dual 10004 [(355,p 0x2aa90628731068a310b),(496,p 0x2a78c628631058a3109),(497,p 0x2268c62863105883105),(2624,p 0x78c6305)] [])
theorem t67651_ok : checkTreeNode 11 72 9 [0,4,0,1,6,0,0,8,2,3] [] [] t67651 = true := by
  decide +kernel
def t67650 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t67650_ok : checkTreeNode 11 72 9 [0,4,0,1,6,0,8,0,2,3] [] [] t67650 = true := by
  decide +kernel
def t67649 : CertTree := (.dual 50 [(2,p 0x55528e612728939068c310b),(1,p 0x55520e60e728739068a310b),(2,p 0x5551ce60e728739058a310b),(5,p 0x108403),(20,p 0x3)] [])
theorem t67649_ok : checkTreeNode 11 72 9 [0,4,0,1,6,8,0,0,2,3] [] [] t67649 = true := by
  decide +kernel
def t67648 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t67648_ok : checkTreeNode 11 72 9 [0,4,8,1,6,0,0,0,2,3] [] [] t67648 = true := by
  decide +kernel
def t67647 : CertTree := (.branch false t107011 [(2,t107012),(5,t107013),(6,t107014),(7,t107015)])
theorem t67647_ok : checkTreeNode 11 72 9 [8,4,0,1,6,0,0,0,2,3] [] [] t67647 = true := by
  dsimp only [t67647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107011_ok,t107012_ok,t107013_ok,t107014_ok,t107015_ok]
  decide +kernel
def t67646 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t67646_ok : checkTreeNode 11 72 9 [0,4,0,1,6,0,0,0,2,3] [8] [] t67646 = true := by
  decide +kernel
def t67645 : CertTree := (.dual 2 [(1,p 0xd2c529020c6),(1,p 0x318c)] [])
theorem t67645_ok : checkTreeNode 11 72 9 [6,4,0,1,0,0,8,7,2,3] [] [] t67645 = true := by
  decide +kernel
def t67644 : CertTree := (.advance 7 9 t107010)
theorem t67644_ok : checkTreeNode 11 72 9 [6,4,0,1,0,8,0,7,2,3] [] [] t67644 = true := by
  dsimp only [t67644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107010_ok]
  decide +kernel
def t67643 : CertTree := (.conflictDup 3 5 7 9)
theorem t67643_ok : checkTreeNode 11 72 9 [6,4,0,1,8,0,0,7,2,3] [] [] t67643 = true := by
  decide +kernel
def t67642 : CertTree := (.conflictDup 1 3 7 10)
theorem t67642_ok : checkTreeNode 11 72 9 [6,4,8,1,0,0,0,7,2,3] [] [] t67642 = true := by
  decide +kernel
def t67641 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t67641_ok : checkTreeNode 11 72 9 [6,4,0,1,0,0,0,7,2,3] [8] [] t67641 = true := by
  decide +kernel
def t67640 : CertTree := (.conflictDup 0 2 7 9)
theorem t67640_ok : checkTreeNode 11 72 9 [6,4,0,1,0,0,7,8,2,3] [] [] t67640 = true := by
  decide +kernel
def t67639 : CertTree := (.branch false t107006 [(2,t107007),(4,t107008),(7,t107009)])
theorem t67639_ok : checkTreeNode 11 72 9 [6,4,0,1,0,8,7,0,2,3] [] [] t67639 = true := by
  dsimp only [t67639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107006_ok,t107007_ok,t107008_ok,t107009_ok]
  decide +kernel
def t67638 : CertTree := (.advance 3 5 t107005)
theorem t67638_ok : checkTreeNode 11 72 9 [6,4,0,1,8,0,7,0,2,3] [] [] t67638 = true := by
  dsimp only [t67638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107005_ok]
  decide +kernel
def t67637 : CertTree := (.dual 5 [(1,p 0xa92838f3462902946),(1,p 0x318c)] [])
theorem t67637_ok : checkTreeNode 11 72 9 [6,4,8,1,0,0,7,0,2,3] [] [] t67637 = true := by
  decide +kernel
def t67636 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67636_ok : checkTreeNode 11 72 9 [6,4,0,1,0,0,7,0,2,3] [8] [] t67636 = true := by
  decide +kernel
def t67635 : CertTree := (.conflictDup 0 2 7 9)
theorem t67635_ok : checkTreeNode 11 72 9 [6,4,0,1,0,7,0,8,2,3] [] [] t67635 = true := by
  decide +kernel
def t67634 : CertTree := (.branch false t107001 [(2,t107002),(4,t107003),(7,t107004)])
theorem t67634_ok : checkTreeNode 11 72 9 [6,4,0,1,0,7,8,0,2,3] [] [] t67634 = true := by
  dsimp only [t67634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107001_ok,t107002_ok,t107003_ok,t107004_ok]
  decide +kernel
def t67633 : CertTree := (.advance 3 5 t107000)
theorem t67633_ok : checkTreeNode 11 72 9 [6,4,0,1,8,7,0,0,2,3] [] [] t67633 = true := by
  dsimp only [t67633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107000_ok]
  decide +kernel
def t67632 : CertTree := (.dual 5 [(1,p 0xaa639cc3462902946),(1,p 0x39ce)] [])
theorem t67632_ok : checkTreeNode 11 72 9 [6,4,8,1,0,7,0,0,2,3] [] [] t67632 = true := by
  decide +kernel
def t67631 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67631_ok : checkTreeNode 11 72 9 [6,4,0,1,0,7,0,0,2,3] [8] [] t67631 = true := by
  decide +kernel
def t67630 : CertTree := (.branch false t106995 [(2,t106996),(5,t106997),(6,t106998),(7,t106999)])
theorem t67630_ok : checkTreeNode 11 72 9 [6,4,0,1,7,0,0,0,2,3] [] [] t67630 = true := by
  dsimp only [t67630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106995_ok,t106996_ok,t106997_ok,t106998_ok,t106999_ok]
  decide +kernel
def t36182 : CertTree := (.dual 4 [(1,p 0x112c52904883105),(1,p 0x68a5285)] [])
theorem t36182_ok : checkTreeNode 11 72 8 [0,4,0,1,0,0,6,7,2,3] [] [] t36182 = true := by
  decide +kernel
def t36181 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t36181_ok : checkTreeNode 11 72 8 [0,4,0,1,0,7,6,0,2,3] [] [] t36181 = true := by
  decide +kernel
def t36180 : CertTree := (.dual 8 [(1,p 0x54a41c88e628731058a3109),(1,p 0x21080c6305),(2,p 0x3)] [])
theorem t36180_ok : checkTreeNode 11 72 8 [0,4,0,1,7,0,6,0,2,3] [] [] t36180 = true := by
  decide +kernel
def t36179 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a30a510b),(2,p 0x2a520e44f18a40a5189),(2,p 0x29081e68a5207),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t36179_ok : checkTreeNode 11 72 8 [0,4,7,1,0,0,6,0,2,3] [] [] t36179 = true := by
  decide +kernel
def t36178 : CertTree := (.branch false t67657 [(2,t67658),(4,t67659),(5,t67660),(7,t67661)])
theorem t36178_ok : checkTreeNode 11 72 8 [7,4,0,1,0,0,6,0,2,3] [] [] t36178 = true := by
  dsimp only [t36178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67657_ok,t67658_ok,t67659_ok,t67660_ok,t67661_ok]
  decide +kernel
def t36177 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t36177_ok : checkTreeNode 11 72 8 [0,4,0,1,0,0,6,0,2,3] [7] [] t36177 = true := by
  decide +kernel
def t36176 : CertTree := (.dual 4 [(1,p 0x2639cc3462904883105)] [])
theorem t36176_ok : checkTreeNode 11 72 8 [0,4,0,1,0,6,0,7,2,3] [] [] t36176 = true := by
  decide +kernel
def t36175 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t36175_ok : checkTreeNode 11 72 8 [0,4,0,1,0,6,7,0,2,3] [] [] t36175 = true := by
  decide +kernel
def t36174 : CertTree := (.dual 4999 [(441,p 0x55528e610728739068a310b),(147,p 0x54739c4883105),(74,p 0x128403),(2426,p 0x3)] [])
theorem t36174_ok : checkTreeNode 11 72 8 [0,4,0,1,7,6,0,0,2,3] [] [] t36174 = true := by
  decide +kernel
def t36173 : CertTree := (.dual 30 [(1,p 0x55528e622394818a30a510b),(2,p 0x2aa90730f18a40a5189),(2,p 0x153c739868a5207),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36173_ok : checkTreeNode 11 72 8 [0,4,7,1,0,6,0,0,2,3] [] [] t36173 = true := by
  decide +kernel
def t36172 : CertTree := (.branch false t67652 [(2,t67653),(4,t67654),(6,t67655),(7,t67656)])
theorem t36172_ok : checkTreeNode 11 72 8 [7,4,0,1,0,6,0,0,2,3] [] [] t36172 = true := by
  dsimp only [t36172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67652_ok,t67653_ok,t67654_ok,t67655_ok,t67656_ok]
  decide +kernel
def t36171 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36171_ok : checkTreeNode 11 72 8 [0,4,0,1,0,6,0,0,2,3] [7] [] t36171 = true := by
  decide +kernel
def t36170 : CertTree := (.branch false t67646 [(0,t67647),(2,t67648),(5,t67649),(6,t67650),(7,t67651)])
theorem t36170_ok : checkTreeNode 11 72 8 [0,4,0,1,6,0,0,0,2,3] [] [] t36170 = true := by
  dsimp only [t36170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67646_ok,t67647_ok,t67648_ok,t67649_ok,t67650_ok,t67651_ok]
  decide +kernel
def t36169 : CertTree := (.branch false t67641 [(2,t67642),(4,t67643),(5,t67644),(6,t67645)])
theorem t36169_ok : checkTreeNode 11 72 8 [6,4,0,1,0,0,0,7,2,3] [] [] t36169 = true := by
  dsimp only [t36169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67641_ok,t67642_ok,t67643_ok,t67644_ok,t67645_ok]
  decide +kernel
def t36168 : CertTree := (.branch false t67636 [(2,t67637),(4,t67638),(5,t67639),(7,t67640)])
theorem t36168_ok : checkTreeNode 11 72 8 [6,4,0,1,0,0,7,0,2,3] [] [] t36168 = true := by
  dsimp only [t36168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67636_ok,t67637_ok,t67638_ok,t67639_ok,t67640_ok]
  decide +kernel
def t36167 : CertTree := (.branch false t67631 [(2,t67632),(4,t67633),(6,t67634),(7,t67635)])
theorem t36167_ok : checkTreeNode 11 72 8 [6,4,0,1,0,7,0,0,2,3] [] [] t36167 = true := by
  dsimp only [t36167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67631_ok,t67632_ok,t67633_ok,t67634_ok,t67635_ok]
  decide +kernel
def t36166 : CertTree := (.advance 3 5 t67630)
theorem t36166_ok : checkTreeNode 11 72 8 [6,4,0,1,7,0,0,0,2,3] [] [] t36166 = true := by
  dsimp only [t36166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67630_ok]
  decide +kernel
def t36165 : CertTree := (.dual 3 [(1,p 0xa9e79a2948)] [])
theorem t36165_ok : checkTreeNode 11 72 8 [6,4,7,1,0,0,0,0,2,3] [] [] t36165 = true := by
  decide +kernel
def t36164 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t36164_ok : checkTreeNode 11 72 8 [6,4,0,1,0,0,0,0,2,3] [7] [] t36164 = true := by
  decide +kernel
def t16701 : CertTree := (.dual 10001 [(667,p 0x5533462905883109),(666,p 0x4cf3462904883105),(1334,p 0xf34b14a4083185),(1333,p 0x1e68a5285),(667,p 0xc6303)] [])
theorem t16701_ok : checkTreeNode 11 72 7 [0,4,0,1,0,0,0,6,2,3] [] [] t16701 = true := by
  decide +kernel
def t16700 : CertTree := (.branch false t36177 [(0,t36178),(2,t36179),(4,t36180),(5,t36181),(7,t36182)])
theorem t16700_ok : checkTreeNode 11 72 7 [0,4,0,1,0,0,6,0,2,3] [] [] t16700 = true := by
  dsimp only [t16700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36177_ok,t36178_ok,t36179_ok,t36180_ok,t36181_ok,t36182_ok]
  decide +kernel
def t16699 : CertTree := (.branch false t36171 [(0,t36172),(2,t36173),(4,t36174),(6,t36175),(7,t36176)])
theorem t16699_ok : checkTreeNode 11 72 7 [0,4,0,1,0,6,0,0,2,3] [] [] t16699 = true := by
  dsimp only [t16699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36171_ok,t36172_ok,t36173_ok,t36174_ok,t36175_ok,t36176_ok]
  decide +kernel
def t16698 : CertTree := (.advance 3 5 t36170)
theorem t16698_ok : checkTreeNode 11 72 7 [0,4,0,1,6,0,0,0,2,3] [] [] t16698 = true := by
  dsimp only [t16698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36170_ok]
  decide +kernel
def t16697 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a30a510b),(2,p 0x55544f18a40a5189),(2,p 0x2a79e68a5207),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t16697_ok : checkTreeNode 11 72 7 [0,4,6,1,0,0,0,0,2,3] [] [] t16697 = true := by
  decide +kernel
def t16696 : CertTree := (.branch false t36164 [(2,t36165),(4,t36166),(5,t36167),(6,t36168),(7,t36169)])
theorem t16696_ok : checkTreeNode 11 72 7 [6,4,0,1,0,0,0,0,2,3] [] [] t16696 = true := by
  dsimp only [t16696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36164_ok,t36165_ok,t36166_ok,t36167_ok,t36168_ok,t36169_ok]
  decide +kernel
def t16695 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t16695_ok : checkTreeNode 11 72 7 [0,4,0,1,0,0,0,0,2,3] [6] [] t16695 = true := by
  decide +kernel
def t5904 : CertTree := (.branch false t16695 [(0,t16696),(2,t16697),(4,t16698),(5,t16699),(6,t16700),(7,t16701)])
theorem t5904_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,0,0,2,3] [] [] t5904 = true := by
  dsimp only [t5904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16695_ok,t16696_ok,t16697_ok,t16698_ok,t16699_ok,t16700_ok,t16701_ok]
  decide +kernel
def t1630 : CertTree := (.conflictDup 3 5 8 10)
theorem t1630_ok : checkTreeNode 11 72 5 [0,0,0,1,4,0,0,0,2,3] [] [] t1630 = true := by
  decide +kernel
def t1629 : CertTree := (.conflictDup 2 4 8 10)
theorem t1629_ok : checkTreeNode 11 72 5 [0,0,4,1,0,0,0,0,2,3] [] [] t1629 = true := by
  decide +kernel
def t1628 : CertTree := (.advance 8 10 t5904)
theorem t1628_ok : checkTreeNode 11 72 5 [0,4,0,1,0,0,0,0,2,3] [] [] t1628 = true := by
  dsimp only [t1628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5904_ok]
  decide +kernel
end Pure11L72
