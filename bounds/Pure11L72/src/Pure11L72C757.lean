import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230050 : CertTree := (.conflictDup 0 4 6 10)
theorem t230050_ok : checkTreeNode 11 72 18 [1,4,17,3,11,8,10,6,7,2] [12] [] t230050 = true := by
  decide +kernel
def t230049 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230049_ok : checkTreeNode 11 72 18 [1,4,0,3,11,8,10,6,7,2] [17,12] [] t230049 = true := by
  decide +kernel
def t229114 : CertTree := (.branch false t230049 [(2,t230050)])
theorem t229114_ok : checkTreeNode 11 72 17 [1,4,0,3,11,8,10,6,7,2] [12] [] t229114 = true := by
  dsimp only [t229114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230049_ok,t230050_ok]
  decide +kernel
def t229113 : CertTree := (.conflictDup 0 5 5 10)
theorem t229113_ok : checkTreeNode 11 72 17 [1,4,16,3,11,8,12,6,7,2] [10] [] t229113 = true := by
  decide +kernel
def t229112 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229112_ok : checkTreeNode 11 72 17 [1,4,0,3,11,8,12,6,7,2] [16,10] [] t229112 = true := by
  decide +kernel
def t229111 : CertTree := (.conflictDup 2 5 6 9)
theorem t229111_ok : checkTreeNode 11 72 17 [1,4,16,3,8,10,14,6,7,2] [12] [] t229111 = true := by
  decide +kernel
def t229110 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229110_ok : checkTreeNode 11 72 17 [1,4,0,3,8,10,14,6,7,2] [16,12] [] t229110 = true := by
  decide +kernel
def t229109 : CertTree := (.conflictDup 1 4 6 9)
theorem t229109_ok : checkTreeNode 11 72 17 [1,4,16,3,7,12,8,6,9,2] [13] [] t229109 = true := by
  decide +kernel
def t229108 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229108_ok : checkTreeNode 11 72 17 [1,4,0,3,7,12,8,6,9,2] [16,13] [] t229108 = true := by
  decide +kernel
def t229107 : CertTree := (.conflictDup 1 4 6 10)
theorem t229107_ok : checkTreeNode 11 72 17 [1,4,16,3,10,12,6,8,7,2] [11] [] t229107 = true := by
  decide +kernel
def t229106 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229106_ok : checkTreeNode 11 72 17 [1,4,0,3,10,12,6,8,7,2] [16,11] [] t229106 = true := by
  decide +kernel
def t226964 : CertTree := (.advance 6 8 t229114)
theorem t226964_ok : checkTreeNode 11 72 16 [1,4,0,3,11,8,10,6,7,2] [12] [] t226964 = true := by
  dsimp only [t226964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229114_ok]
  decide +kernel
def t226963 : CertTree := (.branch false t229112 [(2,t229113)])
theorem t226963_ok : checkTreeNode 11 72 16 [1,4,0,3,11,8,12,6,7,2] [10] [] t226963 = true := by
  dsimp only [t226963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229112_ok,t229113_ok]
  decide +kernel
def t226962 : CertTree := (.branch false t229110 [(2,t229111)])
theorem t226962_ok : checkTreeNode 11 72 16 [1,4,0,3,8,10,14,6,7,2] [12] [] t226962 = true := by
  dsimp only [t226962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229110_ok,t229111_ok]
  decide +kernel
def t226961 : CertTree := (.branch false t229108 [(2,t229109)])
theorem t226961_ok : checkTreeNode 11 72 16 [1,4,0,3,7,12,8,6,9,2] [13] [] t226961 = true := by
  dsimp only [t226961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229108_ok,t229109_ok]
  decide +kernel
def t226960 : CertTree := (.branch false t229106 [(2,t229107)])
theorem t226960_ok : checkTreeNode 11 72 16 [1,4,0,3,10,12,6,8,7,2] [11] [] t226960 = true := by
  dsimp only [t226960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229106_ok,t229107_ok]
  decide +kernel
def t222821 : CertTree := (.advance 7 10 t226964)
theorem t222821_ok : checkTreeNode 11 72 15 [1,4,0,3,11,8,10,6,7,2] [12] [] t222821 = true := by
  dsimp only [t222821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226964_ok]
  decide +kernel
def t222820 : CertTree := (.advance 7 10 t226963)
theorem t222820_ok : checkTreeNode 11 72 15 [1,4,0,3,11,8,12,6,7,2] [10] [] t222820 = true := by
  dsimp only [t222820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226963_ok]
  decide +kernel
def t222819 : CertTree := (.advance 7 10 t226962)
theorem t222819_ok : checkTreeNode 11 72 15 [1,4,0,3,8,10,14,6,7,2] [12] [] t222819 = true := by
  dsimp only [t222819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226962_ok]
  decide +kernel
def t222818 : CertTree := (.conflictDup 1 3 4 6)
theorem t222818_ok : checkTreeNode 11 72 15 [1,4,14,3,8,10,0,6,7,2] [12] [] t222818 = true := by
  decide +kernel
def t222817 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222817_ok : checkTreeNode 11 72 15 [1,4,0,3,8,10,0,6,7,2] [14,12] [] t222817 = true := by
  decide +kernel
def t222816 : CertTree := (.advance 7 9 t226961)
theorem t222816_ok : checkTreeNode 11 72 15 [1,4,0,3,7,12,8,6,9,2] [13] [] t222816 = true := by
  dsimp only [t222816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226961_ok]
  decide +kernel
def t222815 : CertTree := (.advance 7 9 t226960)
theorem t222815_ok : checkTreeNode 11 72 15 [1,4,0,3,10,12,6,8,7,2] [11] [] t222815 = true := by
  dsimp only [t222815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226960_ok]
  decide +kernel
def t222814 : CertTree := (.conflictDup 0 4 7 10)
theorem t222814_ok : checkTreeNode 11 72 15 [1,4,14,3,8,10,6,13,7,2] [12] [] t222814 = true := by
  decide +kernel
def t222813 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222813_ok : checkTreeNode 11 72 15 [1,4,0,3,8,10,6,13,7,2] [14,12] [] t222813 = true := by
  decide +kernel
def t222812 : CertTree := (.conflictDup 4 7 7 9)
theorem t222812_ok : checkTreeNode 11 72 15 [1,4,0,3,9,7,6,14,8,2] [11] [] t222812 = true := by
  decide +kernel
def t222811 : CertTree := (.conflictDup 0 4 4 7)
theorem t222811_ok : checkTreeNode 11 72 15 [1,4,14,3,9,7,6,0,8,2] [11] [] t222811 = true := by
  decide +kernel
def t222810 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222810_ok : checkTreeNode 11 72 15 [1,4,0,3,9,7,6,0,8,2] [14,11] [] t222810 = true := by
  decide +kernel
def t213123 : CertTree := (.advance 3 5 t222821)
theorem t213123_ok : checkTreeNode 11 72 14 [1,4,0,3,11,8,10,6,7,2] [12] [] t213123 = true := by
  dsimp only [t213123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222821_ok]
  decide +kernel
def t213122 : CertTree := (.advance 3 5 t222820)
theorem t213122_ok : checkTreeNode 11 72 14 [1,4,0,3,11,8,12,6,7,2] [10] [] t213122 = true := by
  dsimp only [t213122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222820_ok]
  decide +kernel
def t213121 : CertTree := (.branch false t222817 [(2,t222818),(6,t222819)])
theorem t213121_ok : checkTreeNode 11 72 14 [1,4,0,3,8,10,0,6,7,2] [12] [] t213121 = true := by
  dsimp only [t213121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222817_ok,t222818_ok,t222819_ok]
  decide +kernel
def t213120 : CertTree := (.conflictDup 1 3 7 10)
theorem t213120_ok : checkTreeNode 11 72 14 [1,4,13,3,7,12,8,6,9,2] [] [] t213120 = true := by
  decide +kernel
def t213119 : CertTree := (.advance 6 8 t222816)
theorem t213119_ok : checkTreeNode 11 72 14 [1,4,0,3,7,12,8,6,9,2] [13] [] t213119 = true := by
  dsimp only [t213119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222816_ok]
  decide +kernel
def t213118 : CertTree := (.conflictDup 3 6 6 9)
theorem t213118_ok : checkTreeNode 11 72 14 [1,4,0,3,7,13,8,6,9,2] [12] [] t213118 = true := by
  decide +kernel
def t213117 : CertTree := (.conflictDup 1 3 7 10)
theorem t213117_ok : checkTreeNode 11 72 14 [1,4,13,3,7,0,8,6,9,2] [12] [] t213117 = true := by
  decide +kernel
def t213116 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213116_ok : checkTreeNode 11 72 14 [1,4,0,3,7,0,8,6,9,2] [13,12] [] t213116 = true := by
  decide +kernel
def t213115 : CertTree := (.advance 6 8 t222815)
theorem t213115_ok : checkTreeNode 11 72 14 [1,4,0,3,10,12,6,8,7,2] [11] [] t213115 = true := by
  dsimp only [t213115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222815_ok]
  decide +kernel
def t213114 : CertTree := (.conflictDup 5 7 7 10)
theorem t213114_ok : checkTreeNode 11 72 14 [1,4,0,3,8,13,6,10,7,2] [12] [] t213114 = true := by
  decide +kernel
def t213113 : CertTree := (.conflictDup 1 3 7 9)
theorem t213113_ok : checkTreeNode 11 72 14 [1,4,13,3,8,0,6,10,7,2] [12] [] t213113 = true := by
  decide +kernel
def t213112 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213112_ok : checkTreeNode 11 72 14 [1,4,0,3,8,0,6,10,7,2] [13,12] [] t213112 = true := by
  decide +kernel
def t213111 : CertTree := (.branch false t222813 [(2,t222814)])
theorem t213111_ok : checkTreeNode 11 72 14 [1,4,0,3,8,10,6,13,7,2] [12] [] t213111 = true := by
  dsimp only [t213111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222813_ok,t222814_ok]
  decide +kernel
def t213110 : CertTree := (.conflictDup 2 4 5 7)
theorem t213110_ok : checkTreeNode 11 72 14 [1,4,13,3,8,10,6,0,7,2] [12] [] t213110 = true := by
  decide +kernel
def t213109 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213109_ok : checkTreeNode 11 72 14 [1,4,0,3,8,10,6,0,7,2] [13,12] [] t213109 = true := by
  decide +kernel
def t213108 : CertTree := (.branch false t222810 [(2,t222811),(7,t222812)])
theorem t213108_ok : checkTreeNode 11 72 14 [1,4,0,3,9,7,6,0,8,2] [11] [] t213108 = true := by
  dsimp only [t213108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222810_ok,t222811_ok,t222812_ok]
  decide +kernel
def t213107 : CertTree := (.conflictDup 5 7 7 10)
theorem t213107_ok : checkTreeNode 11 72 14 [1,4,0,3,7,13,6,8,9,2] [12] [] t213107 = true := by
  decide +kernel
def t213106 : CertTree := (.conflictDup 1 3 7 9)
theorem t213106_ok : checkTreeNode 11 72 14 [1,4,13,3,7,0,6,8,9,2] [12] [] t213106 = true := by
  decide +kernel
def t213105 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213105_ok : checkTreeNode 11 72 14 [1,4,0,3,7,0,6,8,9,2] [13,12] [] t213105 = true := by
  decide +kernel
def t213104 : CertTree := (.conflictDup 3 7 7 10)
theorem t213104_ok : checkTreeNode 11 72 14 [1,4,0,3,7,8,6,13,9,2] [12] [] t213104 = true := by
  decide +kernel
def t213103 : CertTree := (.conflictDup 0 4 4 7)
theorem t213103_ok : checkTreeNode 11 72 14 [1,4,13,3,7,8,6,0,9,2] [12] [] t213103 = true := by
  decide +kernel
def t213102 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213102_ok : checkTreeNode 11 72 14 [1,4,0,3,7,8,6,0,9,2] [13,12] [] t213102 = true := by
  decide +kernel
def t194022 : CertTree := (.conflictDup 2 4 7 10)
theorem t194022_ok : checkTreeNode 11 72 13 [1,4,12,3,11,8,10,6,7,2] [] [] t194022 = true := by
  decide +kernel
def t194021 : CertTree := (.advance 7 9 t213123)
theorem t194021_ok : checkTreeNode 11 72 13 [1,4,0,3,11,8,10,6,7,2] [12] [] t194021 = true := by
  dsimp only [t194021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213123_ok]
  decide +kernel
def t194020 : CertTree := (.advance 7 9 t213122)
theorem t194020_ok : checkTreeNode 11 72 13 [1,4,0,3,11,8,12,6,7,2] [10] [] t194020 = true := by
  dsimp only [t194020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213122_ok]
  decide +kernel
def t194019 : CertTree := (.conflictDup 2 4 7 10)
theorem t194019_ok : checkTreeNode 11 72 13 [1,4,12,3,11,8,0,6,7,2] [10] [] t194019 = true := by
  decide +kernel
def t194018 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t194018_ok : checkTreeNode 11 72 13 [1,4,0,3,11,8,0,6,7,2] [12,10] [] t194018 = true := by
  decide +kernel
def t194017 : CertTree := (.conflictDup 3 6 6 9)
theorem t194017_ok : checkTreeNode 11 72 13 [1,4,0,3,8,12,10,6,7,2] [] [] t194017 = true := by
  decide +kernel
def t194016 : CertTree := (.conflictDup 2 4 7 10)
theorem t194016_ok : checkTreeNode 11 72 13 [1,4,12,3,8,0,10,6,7,2] [] [] t194016 = true := by
  decide +kernel
def t194015 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t194015_ok : checkTreeNode 11 72 13 [1,4,0,3,8,0,10,6,7,2] [12] [] t194015 = true := by
  decide +kernel
def t194014 : CertTree := (.conflictDup 4 6 6 8)
theorem t194014_ok : checkTreeNode 11 72 13 [1,4,0,3,8,10,12,6,7,2] [] [] t194014 = true := by
  decide +kernel
def t194013 : CertTree := (.conflictDup 2 4 7 10)
theorem t194013_ok : checkTreeNode 11 72 13 [1,4,12,3,8,10,0,6,7,2] [] [] t194013 = true := by
  decide +kernel
def t194012 : CertTree := (.advance 7 9 t213121)
theorem t194012_ok : checkTreeNode 11 72 13 [1,4,0,3,8,10,0,6,7,2] [12] [] t194012 = true := by
  dsimp only [t194012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213121_ok]
  decide +kernel
def t194011 : CertTree := (.branch false t213119 [(2,t213120)])
theorem t194011_ok : checkTreeNode 11 72 13 [1,4,0,3,7,12,8,6,9,2] [] [] t194011 = true := by
  dsimp only [t194011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213119_ok,t213120_ok]
  decide +kernel
def t194010 : CertTree := (.conflictDup 0 3 7 10)
theorem t194010_ok : checkTreeNode 11 72 13 [1,4,12,3,7,0,8,6,9,2] [] [] t194010 = true := by
  decide +kernel
def t194009 : CertTree := (.branch false t213116 [(2,t213117),(5,t213118)])
theorem t194009_ok : checkTreeNode 11 72 13 [1,4,0,3,7,0,8,6,9,2] [12] [] t194009 = true := by
  dsimp only [t194009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213116_ok,t213117_ok,t213118_ok]
  decide +kernel
def t194008 : CertTree := (.advance 3 5 t213115)
theorem t194008_ok : checkTreeNode 11 72 13 [1,4,0,3,10,12,6,8,7,2] [11] [] t194008 = true := by
  dsimp only [t194008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213115_ok]
  decide +kernel
def t194007 : CertTree := (.conflictDup 0 3 7 10)
theorem t194007_ok : checkTreeNode 11 72 13 [1,4,12,3,10,0,6,8,7,2] [11] [] t194007 = true := by
  decide +kernel
def t194006 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194006_ok : checkTreeNode 11 72 13 [1,4,0,3,10,0,6,8,7,2] [12,11] [] t194006 = true := by
  decide +kernel
def t194005 : CertTree := (.conflictDup 3 6 7 10)
theorem t194005_ok : checkTreeNode 11 72 13 [1,4,0,3,10,8,6,12,7,2] [11] [] t194005 = true := by
  decide +kernel
def t194004 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t194004_ok : checkTreeNode 11 72 13 [1,4,12,3,10,8,6,0,7,2] [11] [] t194004 = true := by
  decide +kernel
def t194003 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194003_ok : checkTreeNode 11 72 13 [1,4,0,3,10,8,6,0,7,2] [12,11] [] t194003 = true := by
  decide +kernel
def t194002 : CertTree := (.conflictDup 3 6 6 9)
theorem t194002_ok : checkTreeNode 11 72 13 [1,4,0,3,8,12,6,10,7,2] [] [] t194002 = true := by
  decide +kernel
def t194001 : CertTree := (.conflictDup 1 4 7 10)
theorem t194001_ok : checkTreeNode 11 72 13 [1,4,12,3,8,0,6,10,7,2] [] [] t194001 = true := by
  decide +kernel
def t194000 : CertTree := (.branch false t213112 [(2,t213113),(5,t213114)])
theorem t194000_ok : checkTreeNode 11 72 13 [1,4,0,3,8,0,6,10,7,2] [12] [] t194000 = true := by
  dsimp only [t194000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213112_ok,t213113_ok,t213114_ok]
  decide +kernel
def t193999 : CertTree := (.conflictDup 3 6 7 10)
theorem t193999_ok : checkTreeNode 11 72 13 [1,4,0,3,8,10,6,12,7,2] [] [] t193999 = true := by
  decide +kernel
def t193998 : CertTree := (.conflictDup 1 3 5 7)
theorem t193998_ok : checkTreeNode 11 72 13 [1,4,12,3,8,10,6,0,7,2] [] [] t193998 = true := by
  decide +kernel
def t193997 : CertTree := (.branch false t213109 [(2,t213110),(7,t213111)])
theorem t193997_ok : checkTreeNode 11 72 13 [1,4,0,3,8,10,6,0,7,2] [12] [] t193997 = true := by
  dsimp only [t193997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213109_ok,t213110_ok,t213111_ok]
  decide +kernel
def t193996 : CertTree := (.conflictDup 2 5 7 10)
theorem t193996_ok : checkTreeNode 11 72 13 [1,4,10,3,8,0,6,12,7,2] [] [] t193996 = true := by
  decide +kernel
def t193995 : CertTree := (.conflictDup 0 4 5 7)
theorem t193995_ok : checkTreeNode 11 72 13 [1,4,10,3,8,12,6,0,7,2] [] [] t193995 = true := by
  decide +kernel
def t193994 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t193994_ok : checkTreeNode 11 72 13 [1,4,10,3,8,0,6,0,7,2] [12] [] t193994 = true := by
  decide +kernel
def t193993 : CertTree := (.conflictDup 1 4 7 10)
theorem t193993_ok : checkTreeNode 11 72 13 [1,4,12,3,11,7,6,9,8,2] [] [] t193993 = true := by
  decide +kernel
def t193992 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t193992_ok : checkTreeNode 11 72 13 [1,4,0,3,11,7,6,9,8,2] [12] [] t193992 = true := by
  decide +kernel
def t193991 : CertTree := (.advance 5 7 t213108)
theorem t193991_ok : checkTreeNode 11 72 13 [1,4,0,3,9,7,6,0,8,2] [11] [] t193991 = true := by
  dsimp only [t193991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213108_ok]
  decide +kernel
def t193990 : CertTree := (.conflictDup 4 6 7 10)
theorem t193990_ok : checkTreeNode 11 72 13 [1,4,0,3,7,12,6,8,9,2] [] [] t193990 = true := by
  decide +kernel
def t193989 : CertTree := (.conflictDup 1 4 7 10)
theorem t193989_ok : checkTreeNode 11 72 13 [1,4,12,3,7,0,6,8,9,2] [] [] t193989 = true := by
  decide +kernel
def t193988 : CertTree := (.branch false t213105 [(2,t213106),(5,t213107)])
theorem t193988_ok : checkTreeNode 11 72 13 [1,4,0,3,7,0,6,8,9,2] [12] [] t193988 = true := by
  dsimp only [t193988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213105_ok,t213106_ok,t213107_ok]
  decide +kernel
def t193987 : CertTree := (.conflictDup 4 7 7 9)
theorem t193987_ok : checkTreeNode 11 72 13 [1,4,0,3,7,8,6,12,9,2] [] [] t193987 = true := by
  decide +kernel
def t193986 : CertTree := (.conflictDup 2 4 4 6)
theorem t193986_ok : checkTreeNode 11 72 13 [1,4,12,3,7,8,6,0,9,2] [] [] t193986 = true := by
  decide +kernel
def t193985 : CertTree := (.branch false t213102 [(2,t213103),(7,t213104)])
theorem t193985_ok : checkTreeNode 11 72 13 [1,4,0,3,7,8,6,0,9,2] [12] [] t193985 = true := by
  dsimp only [t193985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213102_ok,t213103_ok,t213104_ok]
  decide +kernel
def t165065 : CertTree := (.conflictDup 4 6 6 9)
theorem t165065_ok : checkTreeNode 11 72 12 [1,4,0,3,11,10,8,6,7,2] [] [] t165065 = true := by
  decide +kernel
def t165064 : CertTree := (.conflictDup 1 3 7 10)
theorem t165064_ok : checkTreeNode 11 72 12 [1,4,11,3,0,10,8,6,7,2] [] [] t165064 = true := by
  decide +kernel
def t165063 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t165063_ok : checkTreeNode 11 72 12 [1,4,0,3,0,10,8,6,7,2] [11] [] t165063 = true := by
  decide +kernel
def t165062 : CertTree := (.branch false t194021 [(2,t194022)])
theorem t165062_ok : checkTreeNode 11 72 12 [1,4,0,3,11,8,10,6,7,2] [] [] t165062 = true := by
  dsimp only [t165062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194021_ok,t194022_ok]
  decide +kernel
def t165061 : CertTree := (.conflictDup 1 3 7 10)
theorem t165061_ok : checkTreeNode 11 72 12 [1,4,11,3,0,8,10,6,7,2] [] [] t165061 = true := by
  decide +kernel
def t165060 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t165060_ok : checkTreeNode 11 72 12 [1,4,0,3,0,8,10,6,7,2] [11] [] t165060 = true := by
  decide +kernel
def t165059 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t165059_ok : checkTreeNode 11 72 12 [1,4,0,3,0,8,11,6,7,2] [10] [] t165059 = true := by
  decide +kernel
def t165058 : CertTree := (.branch false t194018 [(2,t194019),(6,t194020)])
theorem t165058_ok : checkTreeNode 11 72 12 [1,4,0,3,11,8,0,6,7,2] [10] [] t165058 = true := by
  dsimp only [t165058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194018_ok,t194019_ok,t194020_ok]
  decide +kernel
def t165057 : CertTree := (.conflictDup 1 3 7 10)
theorem t165057_ok : checkTreeNode 11 72 12 [1,4,11,3,0,8,0,6,7,2] [10] [] t165057 = true := by
  decide +kernel
def t165056 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165056_ok : checkTreeNode 11 72 12 [1,4,0,3,0,8,0,6,7,2] [11,10] [] t165056 = true := by
  decide +kernel
def t165055 : CertTree := (.branch false t194015 [(2,t194016),(5,t194017)])
theorem t165055_ok : checkTreeNode 11 72 12 [1,4,0,3,8,0,10,6,7,2] [] [] t165055 = true := by
  dsimp only [t165055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194015_ok,t194016_ok,t194017_ok]
  decide +kernel
def t165054 : CertTree := (.branch false t194012 [(2,t194013),(6,t194014)])
theorem t165054_ok : checkTreeNode 11 72 12 [1,4,0,3,8,10,0,6,7,2] [] [] t165054 = true := by
  dsimp only [t165054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194012_ok,t194013_ok,t194014_ok]
  decide +kernel
def t165053 : CertTree := (.conflictDup 3 6 6 10)
theorem t165053_ok : checkTreeNode 11 72 12 [1,4,0,3,9,11,7,6,8,2] [] [] t165053 = true := by
  decide +kernel
def t165052 : CertTree := (.conflictDup 0 3 7 10)
theorem t165052_ok : checkTreeNode 11 72 12 [1,4,11,3,9,0,7,6,8,2] [] [] t165052 = true := by
  decide +kernel
def t165051 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t165051_ok : checkTreeNode 11 72 12 [1,4,0,3,9,0,7,6,8,2] [11] [] t165051 = true := by
  decide +kernel
def t165050 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t165050_ok : checkTreeNode 11 72 12 [1,4,0,3,0,7,11,6,8,2] [9] [] t165050 = true := by
  decide +kernel
def t165049 : CertTree := (.conflictDup 3 5 7 9)
theorem t165049_ok : checkTreeNode 11 72 12 [1,4,0,3,11,7,0,6,8,2] [9] [] t165049 = true := by
  decide +kernel
def t165048 : CertTree := (.conflictDup 0 3 7 10)
theorem t165048_ok : checkTreeNode 11 72 12 [1,4,11,3,0,7,0,6,8,2] [9] [] t165048 = true := by
  decide +kernel
def t165047 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165047_ok : checkTreeNode 11 72 12 [1,4,0,3,0,7,0,6,8,2] [11,9] [] t165047 = true := by
  decide +kernel
def t165046 : CertTree := (.branch false t194009 [(2,t194010),(5,t194011)])
theorem t165046_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,8,6,9,2] [] [] t165046 = true := by
  dsimp only [t165046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194009_ok,t194010_ok,t194011_ok]
  decide +kernel
def t165045 : CertTree := (.conflictDup 3 6 7 10)
theorem t165045_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,8,6,11,2] [] [] t165045 = true := by
  decide +kernel
def t165044 : CertTree := (.conflictDup 2 4 6 8)
theorem t165044_ok : checkTreeNode 11 72 12 [1,4,11,3,7,9,8,6,0,2] [] [] t165044 = true := by
  decide +kernel
def t165043 : CertTree := (.dual 10002 [(1333,p 0x54a4a0524e2c418820c2),(334,p 0x2a525029270e18c4)] [])
theorem t165043_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,8,6,0,2] [11] [] t165043 = true := by
  decide +kernel
def t165042 : CertTree := (.conflictDup 4 6 6 9)
theorem t165042_ok : checkTreeNode 11 72 12 [1,4,0,3,11,10,6,8,7,2] [] [] t165042 = true := by
  decide +kernel
def t165041 : CertTree := (.conflictDup 1 3 7 9)
theorem t165041_ok : checkTreeNode 11 72 12 [1,4,11,3,0,10,6,8,7,2] [] [] t165041 = true := by
  decide +kernel
def t165040 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t165040_ok : checkTreeNode 11 72 12 [1,4,0,3,0,10,6,8,7,2] [11] [] t165040 = true := by
  decide +kernel
def t165039 : CertTree := (.conflictDup 5 7 7 10)
theorem t165039_ok : checkTreeNode 11 72 12 [1,4,0,3,10,11,6,8,7,2] [] [] t165039 = true := by
  decide +kernel
def t165038 : CertTree := (.conflictDup 1 3 7 9)
theorem t165038_ok : checkTreeNode 11 72 12 [1,4,11,3,10,0,6,8,7,2] [] [] t165038 = true := by
  decide +kernel
def t165037 : CertTree := (.branch false t194006 [(2,t194007),(5,t194008)])
theorem t165037_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,6,8,7,2] [11] [] t165037 = true := by
  dsimp only [t165037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194006_ok,t194007_ok,t194008_ok]
  decide +kernel
def t165036 : CertTree := (.conflictDup 4 6 7 10)
theorem t165036_ok : checkTreeNode 11 72 12 [1,4,0,3,11,8,6,10,7,2] [] [] t165036 = true := by
  decide +kernel
def t165035 : CertTree := (.conflictDup 0 4 7 10)
theorem t165035_ok : checkTreeNode 11 72 12 [1,4,11,3,0,8,6,10,7,2] [] [] t165035 = true := by
  decide +kernel
def t165034 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t165034_ok : checkTreeNode 11 72 12 [1,4,0,3,0,8,6,10,7,2] [11] [] t165034 = true := by
  decide +kernel
def t165033 : CertTree := (.conflictDup 4 6 7 9)
theorem t165033_ok : checkTreeNode 11 72 12 [1,4,0,3,10,8,6,11,7,2] [] [] t165033 = true := by
  decide +kernel
def t165032 : CertTree := (.conflictDup 2 4 5 7)
theorem t165032_ok : checkTreeNode 11 72 12 [1,4,11,3,10,8,6,0,7,2] [] [] t165032 = true := by
  decide +kernel
def t165031 : CertTree := (.branch false t194003 [(2,t194004),(7,t194005)])
theorem t165031_ok : checkTreeNode 11 72 12 [1,4,0,3,10,8,6,0,7,2] [11] [] t165031 = true := by
  dsimp only [t165031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194003_ok,t194004_ok,t194005_ok]
  decide +kernel
def t165030 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t165030_ok : checkTreeNode 11 72 12 [1,4,0,3,0,8,6,11,7,2] [10] [] t165030 = true := by
  decide +kernel
def t165029 : CertTree := (.conflictDup 3 5 5 7)
theorem t165029_ok : checkTreeNode 11 72 12 [1,4,0,3,11,8,6,0,7,2] [10] [] t165029 = true := by
  decide +kernel
def t165028 : CertTree := (.conflictDup 2 4 5 7)
theorem t165028_ok : checkTreeNode 11 72 12 [1,4,11,3,0,8,6,0,7,2] [10] [] t165028 = true := by
  decide +kernel
def t165027 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165027_ok : checkTreeNode 11 72 12 [1,4,0,3,0,8,6,0,7,2] [11,10] [] t165027 = true := by
  decide +kernel
def t165026 : CertTree := (.branch false t194000 [(2,t194001),(5,t194002)])
theorem t165026_ok : checkTreeNode 11 72 12 [1,4,0,3,8,0,6,10,7,2] [] [] t165026 = true := by
  dsimp only [t165026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194000_ok,t194001_ok,t194002_ok]
  decide +kernel
def t165025 : CertTree := (.branch false t193997 [(2,t193998),(7,t193999)])
theorem t165025_ok : checkTreeNode 11 72 12 [1,4,0,3,8,10,6,0,7,2] [] [] t165025 = true := by
  dsimp only [t165025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193997_ok,t193998_ok,t193999_ok]
  decide +kernel
def t165024 : CertTree := (.branch false t193994 [(5,t193995),(7,t193996)])
theorem t165024_ok : checkTreeNode 11 72 12 [1,4,10,3,8,0,6,0,7,2] [] [] t165024 = true := by
  dsimp only [t165024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193994_ok,t193995_ok,t193996_ok]
  decide +kernel
def t165023 : CertTree := (.conflictDup 5 7 7 10)
theorem t165023_ok : checkTreeNode 11 72 12 [1,4,0,3,9,11,6,7,8,2] [] [] t165023 = true := by
  decide +kernel
def t165022 : CertTree := (.conflictDup 1 3 7 9)
theorem t165022_ok : checkTreeNode 11 72 12 [1,4,11,3,9,0,6,7,8,2] [] [] t165022 = true := by
  decide +kernel
def t165021 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t165021_ok : checkTreeNode 11 72 12 [1,4,0,3,9,0,6,7,8,2] [11] [] t165021 = true := by
  decide +kernel
def t165020 : CertTree := (.branch false t193992 [(2,t193993)])
theorem t165020_ok : checkTreeNode 11 72 12 [1,4,0,3,11,7,6,9,8,2] [] [] t165020 = true := by
  dsimp only [t165020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193992_ok,t193993_ok]
  decide +kernel
def t165019 : CertTree := (.conflictDup 0 4 7 10)
theorem t165019_ok : checkTreeNode 11 72 12 [1,4,11,3,0,7,6,9,8,2] [] [] t165019 = true := by
  decide +kernel
def t165018 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t165018_ok : checkTreeNode 11 72 12 [1,4,0,3,0,7,6,9,8,2] [11] [] t165018 = true := by
  decide +kernel
def t165017 : CertTree := (.conflictDup 3 6 7 9)
theorem t165017_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,6,11,8,2] [] [] t165017 = true := by
  decide +kernel
def t165016 : CertTree := (.conflictDup 0 3 4 6)
theorem t165016_ok : checkTreeNode 11 72 12 [1,4,11,3,9,7,6,0,8,2] [] [] t165016 = true := by
  decide +kernel
def t165015 : CertTree := (.advance 3 5 t193991)
theorem t165015_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,6,0,8,2] [11] [] t165015 = true := by
  dsimp only [t165015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193991_ok]
  decide +kernel
def t165014 : CertTree := (.branch false t193988 [(2,t193989),(5,t193990)])
theorem t165014_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,6,8,9,2] [] [] t165014 = true := by
  dsimp only [t165014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193988_ok,t193989_ok,t193990_ok]
  decide +kernel
def t165013 : CertTree := (.conflictDup 3 6 7 9)
theorem t165013_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,6,8,11,2] [] [] t165013 = true := by
  decide +kernel
def t165012 : CertTree := (.conflictDup 2 4 6 8)
theorem t165012_ok : checkTreeNode 11 72 12 [1,4,11,3,7,9,6,8,0,2] [] [] t165012 = true := by
  decide +kernel
def t165011 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165011_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,6,8,0,2] [11] [] t165011 = true := by
  decide +kernel
def t165010 : CertTree := (.branch false t193985 [(2,t193986),(7,t193987)])
theorem t165010_ok : checkTreeNode 11 72 12 [1,4,0,3,7,8,6,0,9,2] [] [] t165010 = true := by
  dsimp only [t165010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193985_ok,t193986_ok,t193987_ok]
  decide +kernel
def t128506 : CertTree := (.branch false t165063 [(2,t165064),(4,t165065)])
theorem t128506_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,8,6,7,2] [] [] t128506 = true := by
  dsimp only [t128506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165063_ok,t165064_ok,t165065_ok]
  decide +kernel
def t128505 : CertTree := (.conflictDup 3 5 7 9)
theorem t128505_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,8,6,7,2] [] [] t128505 = true := by
  decide +kernel
def t128504 : CertTree := (.conflictDup 0 3 7 10)
theorem t128504_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,8,6,7,2] [] [] t128504 = true := by
  decide +kernel
def t128503 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t128503_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,8,6,7,2] [10] [] t128503 = true := by
  decide +kernel
def t128502 : CertTree := (.branch false t165060 [(2,t165061),(4,t165062)])
theorem t128502_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,10,6,7,2] [] [] t128502 = true := by
  dsimp only [t128502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165060_ok,t165061_ok,t165062_ok]
  decide +kernel
def t128501 : CertTree := (.conflictDup 3 5 7 9)
theorem t128501_ok : checkTreeNode 11 72 11 [1,4,0,3,10,8,0,6,7,2] [] [] t128501 = true := by
  decide +kernel
def t128500 : CertTree := (.conflictDup 0 3 7 10)
theorem t128500_ok : checkTreeNode 11 72 11 [1,4,10,3,0,8,0,6,7,2] [] [] t128500 = true := by
  decide +kernel
def t128499 : CertTree := (.branch false t165056 [(2,t165057),(4,t165058),(6,t165059)])
theorem t128499_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,0,6,7,2] [10] [] t128499 = true := by
  dsimp only [t128499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165056_ok,t165057_ok,t165058_ok,t165059_ok]
  decide +kernel
def t128498 : CertTree := (.advance 3 5 t165055)
theorem t128498_ok : checkTreeNode 11 72 11 [1,4,0,3,8,0,10,6,7,2] [] [] t128498 = true := by
  dsimp only [t128498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165055_ok]
  decide +kernel
def t128497 : CertTree := (.advance 3 5 t165054)
theorem t128497_ok : checkTreeNode 11 72 11 [1,4,0,3,8,10,0,6,7,2] [] [] t128497 = true := by
  dsimp only [t128497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165054_ok]
  decide +kernel
def t128496 : CertTree := (.conflictDup 0 3 7 10)
theorem t128496_ok : checkTreeNode 11 72 11 [1,4,10,3,8,0,0,6,7,2] [] [] t128496 = true := by
  decide +kernel
def t128495 : CertTree := (.dual 10002 [(1667,p 0x89e318a24418820c2),(5000,p 0x1e318c)] [])
theorem t128495_ok : checkTreeNode 11 72 11 [1,4,0,3,8,0,0,6,7,2] [10] [] t128495 = true := by
  decide +kernel
def t128494 : CertTree := (.branch false t165051 [(2,t165052),(5,t165053)])
theorem t128494_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,7,6,8,2] [] [] t128494 = true := by
  dsimp only [t128494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165051_ok,t165052_ok,t165053_ok]
  decide +kernel
def t128493 : CertTree := (.conflictDup 3 5 8 10)
theorem t128493_ok : checkTreeNode 11 72 11 [1,4,0,3,9,8,7,6,10,2] [] [] t128493 = true := by
  decide +kernel
def t128492 : CertTree := (.conflictDup 2 4 6 8)
theorem t128492_ok : checkTreeNode 11 72 11 [1,4,10,3,9,8,7,6,0,2] [] [] t128492 = true := by
  decide +kernel
def t128491 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128491_ok : checkTreeNode 11 72 11 [1,4,0,3,9,8,7,6,0,2] [10] [] t128491 = true := by
  decide +kernel
def t128490 : CertTree := (.conflictDup 5 7 7 9)
theorem t128490_ok : checkTreeNode 11 72 11 [1,4,0,3,8,9,7,6,10,2] [] [] t128490 = true := by
  decide +kernel
def t128489 : CertTree := (.conflictDup 2 4 6 8)
theorem t128489_ok : checkTreeNode 11 72 11 [1,4,10,3,8,9,7,6,0,2] [] [] t128489 = true := by
  decide +kernel
def t128488 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128488_ok : checkTreeNode 11 72 11 [1,4,0,3,8,9,7,6,0,2] [10] [] t128488 = true := by
  decide +kernel
def t128487 : CertTree := (.branch false t165047 [(2,t165048),(4,t165049),(6,t165050)])
theorem t128487_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,0,6,8,2] [9] [] t128487 = true := by
  dsimp only [t128487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165047_ok,t165048_ok,t165049_ok,t165050_ok]
  decide +kernel
def t128486 : CertTree := (.conflictDup 3 5 8 10)
theorem t128486_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,8,6,10,2] [] [] t128486 = true := by
  decide +kernel
def t128485 : CertTree := (.conflictDup 1 3 6 8)
theorem t128485_ok : checkTreeNode 11 72 11 [1,4,10,3,9,7,8,6,0,2] [] [] t128485 = true := by
  decide +kernel
def t128484 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128484_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,8,6,0,2] [10] [] t128484 = true := by
  decide +kernel
def t128483 : CertTree := (.conflictDup 3 6 7 10)
theorem t128483_ok : checkTreeNode 11 72 11 [1,4,0,3,8,7,0,6,10,2] [9] [] t128483 = true := by
  decide +kernel
def t128482 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t128482_ok : checkTreeNode 11 72 11 [1,4,0,3,8,7,10,6,0,2] [9] [] t128482 = true := by
  decide +kernel
def t128481 : CertTree := (.conflictDup 0 3 4 6)
theorem t128481_ok : checkTreeNode 11 72 11 [1,4,10,3,8,7,0,6,0,2] [9] [] t128481 = true := by
  decide +kernel
def t128480 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t128480_ok : checkTreeNode 11 72 11 [1,4,0,3,8,7,0,6,0,2] [10,9] [] t128480 = true := by
  decide +kernel
def t128479 : CertTree := (.conflictDup 5 7 7 10)
theorem t128479_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,10,6,9,2] [8] [] t128479 = true := by
  decide +kernel
def t128478 : CertTree := (.conflictDup 4 6 7 10)
theorem t128478_ok : checkTreeNode 11 72 11 [1,4,0,3,10,7,0,6,9,2] [8] [] t128478 = true := by
  decide +kernel
def t128477 : CertTree := (.conflictDup 1 4 7 10)
theorem t128477_ok : checkTreeNode 11 72 11 [1,4,10,3,0,7,0,6,9,2] [8] [] t128477 = true := by
  decide +kernel
def t128476 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t128476_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,0,6,9,2] [10,8] [] t128476 = true := by
  decide +kernel
def t128475 : CertTree := (.conflictDup 3 5 8 10)
theorem t128475_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,0,6,10,2] [8] [] t128475 = true := by
  decide +kernel
def t128474 : CertTree := (.conflictDup 4 6 6 8)
theorem t128474_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,10,6,0,2] [8] [] t128474 = true := by
  decide +kernel
def t128473 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t128473_ok : checkTreeNode 11 72 11 [1,4,10,3,9,7,0,6,0,2] [8] [] t128473 = true := by
  decide +kernel
def t128472 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t128472_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,0,6,0,2] [10,8] [] t128472 = true := by
  decide +kernel
def t128471 : CertTree := (.advance 8 10 t165046)
theorem t128471_ok : checkTreeNode 11 72 11 [1,4,0,3,7,0,8,6,9,2] [] [] t128471 = true := by
  dsimp only [t128471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165046_ok]
  decide +kernel
def t128470 : CertTree := (.branch false t165043 [(2,t165044),(8,t165045)])
theorem t128470_ok : checkTreeNode 11 72 11 [1,4,0,3,7,9,8,6,0,2] [] [] t128470 = true := by
  dsimp only [t128470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165043_ok,t165044_ok,t165045_ok]
  decide +kernel
def t128469 : CertTree := (.branch false t165040 [(2,t165041),(4,t165042)])
theorem t128469_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,6,8,7,2] [] [] t128469 = true := by
  dsimp only [t128469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165040_ok,t165041_ok,t165042_ok]
  decide +kernel
def t128468 : CertTree := (.branch false t165037 [(2,t165038),(5,t165039)])
theorem t128468_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,6,8,7,2] [] [] t128468 = true := by
  dsimp only [t128468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165037_ok,t165038_ok,t165039_ok]
  decide +kernel
def t128467 : CertTree := (.conflictDup 1 4 7 10)
theorem t128467_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,6,8,7,2] [] [] t128467 = true := by
  decide +kernel
def t128466 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t128466_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,6,8,7,2] [10] [] t128466 = true := by
  decide +kernel
def t128465 : CertTree := (.branch false t165034 [(2,t165035),(4,t165036)])
theorem t128465_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,6,10,7,2] [] [] t128465 = true := by
  dsimp only [t128465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165034_ok,t165035_ok,t165036_ok]
  decide +kernel
def t128464 : CertTree := (.branch false t165031 [(2,t165032),(7,t165033)])
theorem t128464_ok : checkTreeNode 11 72 11 [1,4,0,3,10,8,6,0,7,2] [] [] t128464 = true := by
  dsimp only [t128464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165031_ok,t165032_ok,t165033_ok]
  decide +kernel
def t128463 : CertTree := (.conflictDup 1 3 5 7)
theorem t128463_ok : checkTreeNode 11 72 11 [1,4,10,3,0,8,6,0,7,2] [] [] t128463 = true := by
  decide +kernel
def t128462 : CertTree := (.branch false t165027 [(2,t165028),(4,t165029),(7,t165030)])
theorem t128462_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,6,0,7,2] [10] [] t128462 = true := by
  dsimp only [t128462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165027_ok,t165028_ok,t165029_ok,t165030_ok]
  decide +kernel
def t128461 : CertTree := (.advance 3 5 t165026)
theorem t128461_ok : checkTreeNode 11 72 11 [1,4,0,3,8,0,6,10,7,2] [] [] t128461 = true := by
  dsimp only [t128461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165026_ok]
  decide +kernel
def t128460 : CertTree := (.advance 3 5 t165025)
theorem t128460_ok : checkTreeNode 11 72 11 [1,4,0,3,8,10,6,0,7,2] [] [] t128460 = true := by
  dsimp only [t128460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165025_ok]
  decide +kernel
def t128459 : CertTree := (.advance 3 5 t165024)
theorem t128459_ok : checkTreeNode 11 72 11 [1,4,10,3,8,0,6,0,7,2] [] [] t128459 = true := by
  dsimp only [t128459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165024_ok]
  decide +kernel
def t128458 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t128458_ok : checkTreeNode 11 72 11 [1,4,0,3,8,0,6,0,7,2] [10] [] t128458 = true := by
  decide +kernel
def t128457 : CertTree := (.branch false t165021 [(2,t165022),(5,t165023)])
theorem t128457_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,6,7,8,2] [] [] t128457 = true := by
  dsimp only [t128457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165021_ok,t165022_ok,t165023_ok]
  decide +kernel
def t128456 : CertTree := (.conflictDup 4 6 7 10)
theorem t128456_ok : checkTreeNode 11 72 11 [1,4,0,3,10,8,6,7,9,2] [] [] t128456 = true := by
  decide +kernel
def t128455 : CertTree := (.conflictDup 0 4 7 10)
theorem t128455_ok : checkTreeNode 11 72 11 [1,4,10,3,0,8,6,7,9,2] [] [] t128455 = true := by
  decide +kernel
def t128454 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t128454_ok : checkTreeNode 11 72 11 [1,4,0,3,0,8,6,7,9,2] [10] [] t128454 = true := by
  decide +kernel
def t128453 : CertTree := (.conflictDup 3 5 8 10)
theorem t128453_ok : checkTreeNode 11 72 11 [1,4,0,3,9,8,6,7,10,2] [] [] t128453 = true := by
  decide +kernel
def t128452 : CertTree := (.conflictDup 2 4 6 8)
theorem t128452_ok : checkTreeNode 11 72 11 [1,4,10,3,9,8,6,7,0,2] [] [] t128452 = true := by
  decide +kernel
def t128451 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128451_ok : checkTreeNode 11 72 11 [1,4,0,3,9,8,6,7,0,2] [10] [] t128451 = true := by
  decide +kernel
def t128450 : CertTree := (.conflictDup 4 6 7 9)
theorem t128450_ok : checkTreeNode 11 72 11 [1,4,0,3,8,9,6,7,10,2] [] [] t128450 = true := by
  decide +kernel
def t128449 : CertTree := (.conflictDup 2 4 6 8)
theorem t128449_ok : checkTreeNode 11 72 11 [1,4,10,3,8,9,6,7,0,2] [] [] t128449 = true := by
  decide +kernel
def t128448 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128448_ok : checkTreeNode 11 72 11 [1,4,0,3,8,9,6,7,0,2] [10] [] t128448 = true := by
  decide +kernel
def t128447 : CertTree := (.branch false t165018 [(2,t165019),(4,t165020)])
theorem t128447_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,6,9,8,2] [] [] t128447 = true := by
  dsimp only [t128447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165018_ok,t165019_ok,t165020_ok]
  decide +kernel
def t128446 : CertTree := (.branch false t165015 [(2,t165016),(7,t165017)])
theorem t128446_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,6,0,8,2] [] [] t128446 = true := by
  dsimp only [t128446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165015_ok,t165016_ok,t165017_ok]
  decide +kernel
def t128445 : CertTree := (.conflictDup 4 6 7 9)
theorem t128445_ok : checkTreeNode 11 72 11 [1,4,0,3,10,7,6,8,9,2] [] [] t128445 = true := by
  decide +kernel
def t128444 : CertTree := (.conflictDup 1 4 7 9)
theorem t128444_ok : checkTreeNode 11 72 11 [1,4,10,3,0,7,6,8,9,2] [] [] t128444 = true := by
  decide +kernel
def t128443 : CertTree := (.dual 8 [(1,p 0x1e39482c418820c2),(1,p 0x529418c6)] [])
theorem t128443_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,6,8,9,2] [10] [] t128443 = true := by
  decide +kernel
def t128442 : CertTree := (.conflictDup 3 5 8 10)
theorem t128442_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,6,8,10,2] [] [] t128442 = true := by
  decide +kernel
def t128441 : CertTree := (.conflictDup 1 3 6 8)
theorem t128441_ok : checkTreeNode 11 72 11 [1,4,10,3,9,7,6,8,0,2] [] [] t128441 = true := by
  decide +kernel
def t128440 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128440_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,6,8,0,2] [10] [] t128440 = true := by
  decide +kernel
def t128439 : CertTree := (.advance 8 10 t165014)
theorem t128439_ok : checkTreeNode 11 72 11 [1,4,0,3,7,0,6,8,9,2] [] [] t128439 = true := by
  dsimp only [t128439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165014_ok]
  decide +kernel
def t128438 : CertTree := (.branch false t165011 [(2,t165012),(8,t165013)])
theorem t128438_ok : checkTreeNode 11 72 11 [1,4,0,3,7,9,6,8,0,2] [] [] t128438 = true := by
  dsimp only [t128438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165011_ok,t165012_ok,t165013_ok]
  decide +kernel
def t128437 : CertTree := (.advance 8 10 t165010)
theorem t128437_ok : checkTreeNode 11 72 11 [1,4,0,3,7,8,6,0,9,2] [] [] t128437 = true := by
  dsimp only [t128437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165010_ok]
  decide +kernel
def t89049 : CertTree := (.branch false t128503 [(2,t128504),(4,t128505),(5,t128506)])
theorem t89049_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,8,6,7,2] [] [] t89049 = true := by
  dsimp only [t89049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128503_ok,t128504_ok,t128505_ok,t128506_ok]
  decide +kernel
def t89048 : CertTree := (.branch false t128499 [(2,t128500),(4,t128501),(6,t128502)])
theorem t89048_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,0,6,7,2] [] [] t89048 = true := by
  dsimp only [t89048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128499_ok,t128500_ok,t128501_ok,t128502_ok]
  decide +kernel
def t89047 : CertTree := (.branch false t128495 [(2,t128496),(5,t128497),(6,t128498)])
theorem t89047_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,0,6,7,2] [] [] t89047 = true := by
  dsimp only [t89047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128495_ok,t128496_ok,t128497_ok,t128498_ok]
  decide +kernel
def t89046 : CertTree := (.conflictDup 5 7 7 10)
theorem t89046_ok : checkTreeNode 11 72 10 [1,4,0,3,0,9,7,6,8,2] [] [] t89046 = true := by
  decide +kernel
def t89045 : CertTree := (.advance 8 10 t128494)
theorem t89045_ok : checkTreeNode 11 72 10 [1,4,0,3,9,0,7,6,8,2] [] [] t89045 = true := by
  dsimp only [t89045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128494_ok]
  decide +kernel
def t89044 : CertTree := (.conflictDup 1 4 7 10)
theorem t89044_ok : checkTreeNode 11 72 10 [1,4,9,3,0,0,7,6,8,2] [] [] t89044 = true := by
  decide +kernel
def t89043 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t89043_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,7,6,8,2] [9] [] t89043 = true := by
  decide +kernel
def t89042 : CertTree := (.conflictDup 5 7 7 9)
theorem t89042_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,7,6,9,2] [] [] t89042 = true := by
  decide +kernel
def t89041 : CertTree := (.branch false t128491 [(2,t128492),(8,t128493)])
theorem t89041_ok : checkTreeNode 11 72 10 [1,4,0,3,9,8,7,6,0,2] [] [] t89041 = true := by
  dsimp only [t89041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128491_ok,t128492_ok,t128493_ok]
  decide +kernel
def t89040 : CertTree := (.conflictDup 1 3 6 8)
theorem t89040_ok : checkTreeNode 11 72 10 [1,4,9,3,0,8,7,6,0,2] [] [] t89040 = true := by
  decide +kernel
def t89039 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t89039_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,7,6,0,2] [9] [] t89039 = true := by
  decide +kernel
def t89038 : CertTree := (.conflictDup 3 5 8 10)
theorem t89038_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,7,6,9,2] [] [] t89038 = true := by
  decide +kernel
def t89037 : CertTree := (.branch false t128488 [(2,t128489),(8,t128490)])
theorem t89037_ok : checkTreeNode 11 72 10 [1,4,0,3,8,9,7,6,0,2] [] [] t89037 = true := by
  dsimp only [t89037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128488_ok,t128489_ok,t128490_ok]
  decide +kernel
def t89036 : CertTree := (.conflictDup 1 3 6 8)
theorem t89036_ok : checkTreeNode 11 72 10 [1,4,9,3,8,0,7,6,0,2] [] [] t89036 = true := by
  decide +kernel
def t89035 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t89035_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,7,6,0,2] [9] [] t89035 = true := by
  decide +kernel
def t89034 : CertTree := (.conflictDup 5 7 7 10)
theorem t89034_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,9,6,8,2] [] [] t89034 = true := by
  decide +kernel
def t89033 : CertTree := (.conflictDup 4 6 7 10)
theorem t89033_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,0,6,8,2] [] [] t89033 = true := by
  decide +kernel
def t89032 : CertTree := (.conflictDup 1 4 7 10)
theorem t89032_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,0,6,8,2] [] [] t89032 = true := by
  decide +kernel
def t89031 : CertTree := (.advance 8 10 t128487)
theorem t89031_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,6,8,2] [9] [] t89031 = true := by
  dsimp only [t89031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128487_ok]
  decide +kernel
def t89030 : CertTree := (.conflictDup 5 7 7 9)
theorem t89030_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,8,6,9,2] [] [] t89030 = true := by
  decide +kernel
def t89029 : CertTree := (.branch false t128484 [(2,t128485),(8,t128486)])
theorem t89029_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,8,6,0,2] [] [] t89029 = true := by
  dsimp only [t89029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128484_ok,t128485_ok,t128486_ok]
  decide +kernel
def t89028 : CertTree := (.conflictDup 0 3 6 8)
theorem t89028_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,8,6,0,2] [] [] t89028 = true := by
  decide +kernel
def t89027 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e25261e39482c518820c2),(666,p 0x2a525029271e39482c418820c2),(1334,p 0x4a52)] [])
theorem t89027_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,8,6,0,2] [9] [] t89027 = true := by
  decide +kernel
def t89026 : CertTree := (.conflictDup 3 5 8 10)
theorem t89026_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,0,6,9,2] [] [] t89026 = true := by
  decide +kernel
def t89025 : CertTree := (.conflictDup 4 6 6 8)
theorem t89025_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,9,6,0,2] [] [] t89025 = true := by
  decide +kernel
def t89024 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t89024_ok : checkTreeNode 11 72 10 [1,4,9,3,8,7,0,6,0,2] [] [] t89024 = true := by
  decide +kernel
def t89023 : CertTree := (.branch false t128480 [(2,t128481),(6,t128482),(8,t128483)])
theorem t89023_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,0,6,0,2] [9] [] t89023 = true := by
  dsimp only [t89023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128480_ok,t128481_ok,t128482_ok,t128483_ok]
  decide +kernel
def t89022 : CertTree := (.conflictDup 2 4 8 10)
theorem t89022_ok : checkTreeNode 11 72 10 [1,4,8,3,0,7,0,6,9,2] [] [] t89022 = true := by
  decide +kernel
def t89021 : CertTree := (.conflictDup 1 4 6 8)
theorem t89021_ok : checkTreeNode 11 72 10 [1,4,8,3,0,7,9,6,0,2] [] [] t89021 = true := by
  decide +kernel
def t89020 : CertTree := (.conflictDup 0 4 4 6)
theorem t89020_ok : checkTreeNode 11 72 10 [1,4,8,3,9,7,0,6,0,2] [] [] t89020 = true := by
  decide +kernel
def t89019 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t89019_ok : checkTreeNode 11 72 10 [1,4,8,3,0,7,0,6,0,2] [9] [] t89019 = true := by
  decide +kernel
def t89018 : CertTree := (.branch false t128476 [(2,t128477),(4,t128478),(6,t128479)])
theorem t89018_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,6,9,2] [8] [] t89018 = true := by
  dsimp only [t89018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128476_ok,t128477_ok,t128478_ok,t128479_ok]
  decide +kernel
def t89017 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t89017_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,9,6,0,2] [8] [] t89017 = true := by
  decide +kernel
def t89016 : CertTree := (.branch false t128472 [(2,t128473),(6,t128474),(8,t128475)])
theorem t89016_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,0,6,0,2] [8] [] t89016 = true := by
  dsimp only [t89016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128472_ok,t128473_ok,t128474_ok,t128475_ok]
  decide +kernel
def t89015 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t89015_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,0,6,0,2] [8] [] t89015 = true := by
  decide +kernel
def t89014 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t89014_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,6,0,2] [9,8] [] t89014 = true := by
  decide +kernel
def t89013 : CertTree := (.advance 3 5 t128471)
theorem t89013_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,8,6,9,2] [] [] t89013 = true := by
  dsimp only [t89013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128471_ok]
  decide +kernel
def t89012 : CertTree := (.advance 3 5 t128470)
theorem t89012_ok : checkTreeNode 11 72 10 [1,4,0,3,7,9,8,6,0,2] [] [] t89012 = true := by
  dsimp only [t89012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128470_ok]
  decide +kernel
def t89011 : CertTree := (.conflictDup 0 3 6 8)
theorem t89011_ok : checkTreeNode 11 72 10 [1,4,9,3,7,0,8,6,0,2] [] [] t89011 = true := by
  decide +kernel
def t89010 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t89010_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,8,6,0,2] [9] [] t89010 = true := by
  decide +kernel
def t89009 : CertTree := (.conflictDup 4 6 7 9)
theorem t89009_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,0,6,9,2] [] [] t89009 = true := by
  decide +kernel
def t89008 : CertTree := (.conflictDup 4 6 6 8)
theorem t89008_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,9,6,0,2] [] [] t89008 = true := by
  decide +kernel
def t89007 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t89007_ok : checkTreeNode 11 72 10 [1,4,9,3,7,8,0,6,0,2] [] [] t89007 = true := by
  decide +kernel
def t89006 : CertTree := (.dual 10001 [(781,p 0x54a4a0a90730839439c834518828c2),(313,p 0x1529282239cc2c418820c2),(2031,p 0xa4a439ce)] [])
theorem t89006_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,0,6,0,2] [9] [] t89006 = true := by
  decide +kernel
def t89005 : CertTree := (.branch false t128466 [(2,t128467),(4,t128468),(5,t128469)])
theorem t89005_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,6,8,7,2] [] [] t89005 = true := by
  dsimp only [t89005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128466_ok,t128467_ok,t128468_ok,t128469_ok]
  decide +kernel
def t89004 : CertTree := (.branch false t128462 [(2,t128463),(4,t128464),(7,t128465)])
theorem t89004_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,6,0,7,2] [] [] t89004 = true := by
  dsimp only [t89004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128462_ok,t128463_ok,t128464_ok,t128465_ok]
  decide +kernel
def t89003 : CertTree := (.branch false t128458 [(2,t128459),(5,t128460),(7,t128461)])
theorem t89003_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,6,0,7,2] [] [] t89003 = true := by
  dsimp only [t89003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128458_ok,t128459_ok,t128460_ok,t128461_ok]
  decide +kernel
def t89002 : CertTree := (.conflictDup 5 7 7 9)
theorem t89002_ok : checkTreeNode 11 72 10 [1,4,0,3,0,9,6,7,8,2] [] [] t89002 = true := by
  decide +kernel
def t89001 : CertTree := (.advance 8 10 t128457)
theorem t89001_ok : checkTreeNode 11 72 10 [1,4,0,3,9,0,6,7,8,2] [] [] t89001 = true := by
  dsimp only [t89001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128457_ok]
  decide +kernel
def t89000 : CertTree := (.conflictDup 0 4 7 10)
theorem t89000_ok : checkTreeNode 11 72 10 [1,4,9,3,0,0,6,7,8,2] [] [] t89000 = true := by
  decide +kernel
def t88999 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t88999_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,6,7,8,2] [9] [] t88999 = true := by
  decide +kernel
def t88998 : CertTree := (.branch false t128454 [(2,t128455),(4,t128456)])
theorem t88998_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,6,7,9,2] [] [] t88998 = true := by
  dsimp only [t88998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128454_ok,t128455_ok,t128456_ok]
  decide +kernel
def t88997 : CertTree := (.branch false t128451 [(2,t128452),(8,t128453)])
theorem t88997_ok : checkTreeNode 11 72 10 [1,4,0,3,9,8,6,7,0,2] [] [] t88997 = true := by
  dsimp only [t88997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128451_ok,t128452_ok,t128453_ok]
  decide +kernel
def t88996 : CertTree := (.conflictDup 1 3 6 8)
theorem t88996_ok : checkTreeNode 11 72 10 [1,4,9,3,0,8,6,7,0,2] [] [] t88996 = true := by
  decide +kernel
def t88995 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t88995_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,6,7,0,2] [9] [] t88995 = true := by
  decide +kernel
def t88994 : CertTree := (.conflictDup 3 5 8 10)
theorem t88994_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,6,7,9,2] [] [] t88994 = true := by
  decide +kernel
def t88993 : CertTree := (.branch false t128448 [(2,t128449),(8,t128450)])
theorem t88993_ok : checkTreeNode 11 72 10 [1,4,0,3,8,9,6,7,0,2] [] [] t88993 = true := by
  dsimp only [t88993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128448_ok,t128449_ok,t128450_ok]
  decide +kernel
def t88992 : CertTree := (.conflictDup 1 3 6 8)
theorem t88992_ok : checkTreeNode 11 72 10 [1,4,9,3,8,0,6,7,0,2] [] [] t88992 = true := by
  decide +kernel
def t88991 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t88991_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,6,7,0,2] [9] [] t88991 = true := by
  decide +kernel
def t88990 : CertTree := (.advance 8 10 t128447)
theorem t88990_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,6,9,8,2] [] [] t88990 = true := by
  dsimp only [t88990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128447_ok]
  decide +kernel
def t88989 : CertTree := (.advance 8 10 t128446)
theorem t88989_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,6,0,8,2] [] [] t88989 = true := by
  dsimp only [t88989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128446_ok]
  decide +kernel
def t88988 : CertTree := (.conflictDup 1 3 5 7)
theorem t88988_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,6,0,8,2] [] [] t88988 = true := by
  decide +kernel
def t88987 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t88987_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,6,0,8,2] [9] [] t88987 = true := by
  decide +kernel
def t88986 : CertTree := (.branch false t128443 [(2,t128444),(4,t128445)])
theorem t88986_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,6,8,9,2] [] [] t88986 = true := by
  dsimp only [t88986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128443_ok,t128444_ok,t128445_ok]
  decide +kernel
def t88985 : CertTree := (.branch false t128440 [(2,t128441),(8,t128442)])
theorem t88985_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,6,8,0,2] [] [] t88985 = true := by
  dsimp only [t88985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128440_ok,t128441_ok,t128442_ok]
  decide +kernel
def t88984 : CertTree := (.conflictDup 0 3 6 8)
theorem t88984_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,6,8,0,2] [] [] t88984 = true := by
  decide +kernel
def t88983 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e25261e39482c518820c2),(666,p 0x2a525029271e39482c418820c2),(1334,p 0x4a52)] [])
theorem t88983_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,6,8,0,2] [9] [] t88983 = true := by
  decide +kernel
def t88982 : CertTree := (.conflictDup 3 5 8 10)
theorem t88982_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,6,0,9,2] [] [] t88982 = true := by
  decide +kernel
def t88981 : CertTree := (.conflictDup 4 6 6 8)
theorem t88981_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,6,9,0,2] [] [] t88981 = true := by
  decide +kernel
def t88980 : CertTree := (.conflictDup 1 3 5 7)
theorem t88980_ok : checkTreeNode 11 72 10 [1,4,9,3,8,7,6,0,0,2] [] [] t88980 = true := by
  decide +kernel
def t88979 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t88979_ok : checkTreeNode 11 72 10 [1,4,0,3,8,7,6,0,0,2] [9] [] t88979 = true := by
  decide +kernel
def t88978 : CertTree := (.advance 3 5 t128439)
theorem t88978_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,6,8,9,2] [] [] t88978 = true := by
  dsimp only [t88978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128439_ok]
  decide +kernel
def t88977 : CertTree := (.advance 3 5 t128438)
theorem t88977_ok : checkTreeNode 11 72 10 [1,4,0,3,7,9,6,8,0,2] [] [] t88977 = true := by
  dsimp only [t88977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128438_ok]
  decide +kernel
def t88976 : CertTree := (.conflictDup 0 3 6 8)
theorem t88976_ok : checkTreeNode 11 72 10 [1,4,9,3,7,0,6,8,0,2] [] [] t88976 = true := by
  decide +kernel
def t88975 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t88975_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,6,8,0,2] [9] [] t88975 = true := by
  decide +kernel
def t88974 : CertTree := (.advance 3 5 t128437)
theorem t88974_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,6,0,9,2] [] [] t88974 = true := by
  dsimp only [t88974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128437_ok]
  decide +kernel
def t88973 : CertTree := (.conflictDup 4 6 6 8)
theorem t88973_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,6,9,0,2] [] [] t88973 = true := by
  decide +kernel
def t88972 : CertTree := (.conflictDup 0 3 5 7)
theorem t88972_ok : checkTreeNode 11 72 10 [1,4,9,3,7,8,6,0,0,2] [] [] t88972 = true := by
  decide +kernel
def t88971 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t88971_ok : checkTreeNode 11 72 10 [1,4,0,3,7,8,6,0,0,2] [9] [] t88971 = true := by
  decide +kernel
def t53509 : CertTree := (.advance 8 10 t89049)
theorem t53509_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,8,6,7,2] [] [] t53509 = true := by
  dsimp only [t53509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89049_ok]
  decide +kernel
def t53508 : CertTree := (.advance 8 10 t89048)
theorem t53508_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,0,6,7,2] [] [] t53508 = true := by
  dsimp only [t53508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89048_ok]
  decide +kernel
def t53507 : CertTree := (.advance 8 10 t89047)
theorem t53507_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,0,6,7,2] [] [] t53507 = true := by
  dsimp only [t53507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89047_ok]
  decide +kernel
def t53506 : CertTree := (.conflictDup 1 4 7 10)
theorem t53506_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,0,6,7,2] [] [] t53506 = true := by
  decide +kernel
def t53505 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t53505_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,0,6,7,2] [8] [] t53505 = true := by
  decide +kernel
def t53504 : CertTree := (.branch false t89043 [(2,t89044),(4,t89045),(5,t89046)])
theorem t53504_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,7,6,8,2] [] [] t53504 = true := by
  dsimp only [t53504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89043_ok,t89044_ok,t89045_ok,t89046_ok]
  decide +kernel
def t53503 : CertTree := (.branch false t89039 [(2,t89040),(4,t89041),(8,t89042)])
theorem t53503_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,7,6,0,2] [] [] t53503 = true := by
  dsimp only [t53503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89039_ok,t89040_ok,t89041_ok,t89042_ok]
  decide +kernel
def t53502 : CertTree := (.branch false t89035 [(2,t89036),(5,t89037),(8,t89038)])
theorem t53502_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,7,6,0,2] [] [] t53502 = true := by
  dsimp only [t53502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89035_ok,t89036_ok,t89037_ok,t89038_ok]
  decide +kernel
def t53501 : CertTree := (.conflictDup 0 3 6 8)
theorem t53501_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,7,6,0,2] [] [] t53501 = true := by
  decide +kernel
def t53500 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t53500_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,7,6,0,2] [8] [] t53500 = true := by
  decide +kernel
def t53499 : CertTree := (.branch false t89031 [(2,t89032),(4,t89033),(6,t89034)])
theorem t53499_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,0,6,8,2] [] [] t53499 = true := by
  dsimp only [t53499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89031_ok,t89032_ok,t89033_ok,t89034_ok]
  decide +kernel
def t53498 : CertTree := (.branch false t89027 [(2,t89028),(4,t89029),(8,t89030)])
theorem t53498_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,8,6,0,2] [] [] t53498 = true := by
  dsimp only [t53498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89027_ok,t89028_ok,t89029_ok,t89030_ok]
  decide +kernel
def t53497 : CertTree := (.branch false t89023 [(2,t89024),(6,t89025),(8,t89026)])
theorem t53497_ok : checkTreeNode 11 72 9 [1,4,0,3,8,7,0,6,0,2] [] [] t53497 = true := by
  dsimp only [t53497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89023_ok,t89024_ok,t89025_ok,t89026_ok]
  decide +kernel
def t53496 : CertTree := (.branch false t89019 [(4,t89020),(6,t89021),(8,t89022)])
theorem t53496_ok : checkTreeNode 11 72 9 [1,4,8,3,0,7,0,6,0,2] [] [] t53496 = true := by
  dsimp only [t53496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89019_ok,t89020_ok,t89021_ok,t89022_ok]
  decide +kernel
def t53495 : CertTree := (.branch false t89014 [(2,t89015),(4,t89016),(6,t89017),(8,t89018)])
theorem t53495_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,0,6,0,2] [8] [] t53495 = true := by
  dsimp only [t53495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89014_ok,t89015_ok,t89016_ok,t89017_ok,t89018_ok]
  decide +kernel
def t53494 : CertTree := (.conflictDup 3 5 8 10)
theorem t53494_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,0,6,8,2] [] [] t53494 = true := by
  decide +kernel
def t53493 : CertTree := (.branch false t89010 [(2,t89011),(5,t89012),(8,t89013)])
theorem t53493_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,8,6,0,2] [] [] t53493 = true := by
  dsimp only [t53493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89010_ok,t89011_ok,t89012_ok,t89013_ok]
  decide +kernel
def t53492 : CertTree := (.branch false t89006 [(2,t89007),(6,t89008),(8,t89009)])
theorem t53492_ok : checkTreeNode 11 72 9 [1,4,0,3,7,8,0,6,0,2] [] [] t53492 = true := by
  dsimp only [t53492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89006_ok,t89007_ok,t89008_ok,t89009_ok]
  decide +kernel
def t53491 : CertTree := (.dual 5001 [(379,p 0xa9494154483143988),(227,p 0xa9494113c63143188),(909,p 0x29291e318c)] [])
theorem t53491_ok : checkTreeNode 11 72 9 [1,4,8,3,7,0,0,6,0,2] [] [] t53491 = true := by
  decide +kernel
def t53490 : CertTree := (.dual 5001 [(379,p 0xa94941544831439882c518828c2),(227,p 0xa9494113c631431882c418820c2),(909,p 0x29291e318c)] [])
theorem t53490_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,0,6,0,2] [8] [] t53490 = true := by
  decide +kernel
def t53489 : CertTree := (.advance 8 10 t89005)
theorem t53489_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,6,8,7,2] [] [] t53489 = true := by
  dsimp only [t53489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89005_ok]
  decide +kernel
def t53488 : CertTree := (.advance 8 10 t89004)
theorem t53488_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,6,0,7,2] [] [] t53488 = true := by
  dsimp only [t53488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89004_ok]
  decide +kernel
def t53487 : CertTree := (.advance 8 10 t89003)
theorem t53487_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,6,0,7,2] [] [] t53487 = true := by
  dsimp only [t53487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89003_ok]
  decide +kernel
def t53486 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t53486_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,6,0,7,2] [] [] t53486 = true := by
  decide +kernel
def t53485 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t53485_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,6,0,7,2] [8] [] t53485 = true := by
  decide +kernel
def t53484 : CertTree := (.branch false t88999 [(2,t89000),(4,t89001),(5,t89002)])
theorem t53484_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,6,7,8,2] [] [] t53484 = true := by
  dsimp only [t53484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88999_ok,t89000_ok,t89001_ok,t89002_ok]
  decide +kernel
def t53483 : CertTree := (.branch false t88995 [(2,t88996),(4,t88997),(8,t88998)])
theorem t53483_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,6,7,0,2] [] [] t53483 = true := by
  dsimp only [t53483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88995_ok,t88996_ok,t88997_ok,t88998_ok]
  decide +kernel
def t53482 : CertTree := (.branch false t88991 [(2,t88992),(5,t88993),(8,t88994)])
theorem t53482_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,6,7,0,2] [] [] t53482 = true := by
  dsimp only [t53482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88991_ok,t88992_ok,t88993_ok,t88994_ok]
  decide +kernel
def t53481 : CertTree := (.conflictDup 0 3 6 8)
theorem t53481_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,6,7,0,2] [] [] t53481 = true := by
  decide +kernel
def t53480 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t53480_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,6,7,0,2] [8] [] t53480 = true := by
  decide +kernel
def t53479 : CertTree := (.branch false t88987 [(2,t88988),(4,t88989),(7,t88990)])
theorem t53479_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,6,0,8,2] [] [] t53479 = true := by
  dsimp only [t53479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88987_ok,t88988_ok,t88989_ok,t88990_ok]
  decide +kernel
def t53478 : CertTree := (.branch false t88983 [(2,t88984),(4,t88985),(8,t88986)])
theorem t53478_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,6,8,0,2] [] [] t53478 = true := by
  dsimp only [t53478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88983_ok,t88984_ok,t88985_ok,t88986_ok]
  decide +kernel
def t53477 : CertTree := (.branch false t88979 [(2,t88980),(7,t88981),(8,t88982)])
theorem t53477_ok : checkTreeNode 11 72 9 [1,4,0,3,8,7,6,0,0,2] [] [] t53477 = true := by
  dsimp only [t53477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88979_ok,t88980_ok,t88981_ok,t88982_ok]
  decide +kernel
def t53476 : CertTree := (.conflictDup 0 3 5 7)
theorem t53476_ok : checkTreeNode 11 72 9 [1,4,8,3,0,7,6,0,0,2] [] [] t53476 = true := by
  decide +kernel
def t53475 : CertTree := (.dual 7 [(1,p 0xaaa520e21061e39482c418820c2)] [])
theorem t53475_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,6,0,0,2] [8] [] t53475 = true := by
  decide +kernel
def t53474 : CertTree := (.conflictDup 3 5 8 10)
theorem t53474_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,6,0,8,2] [] [] t53474 = true := by
  decide +kernel
def t53473 : CertTree := (.branch false t88975 [(2,t88976),(5,t88977),(8,t88978)])
theorem t53473_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,6,8,0,2] [] [] t53473 = true := by
  dsimp only [t53473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88975_ok,t88976_ok,t88977_ok,t88978_ok]
  decide +kernel
def t53472 : CertTree := (.branch false t88971 [(2,t88972),(7,t88973),(8,t88974)])
theorem t53472_ok : checkTreeNode 11 72 9 [1,4,0,3,7,8,6,0,0,2] [] [] t53472 = true := by
  dsimp only [t53472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88971_ok,t88972_ok,t88973_ok,t88974_ok]
  decide +kernel
def t53471 : CertTree := (.dual 4 [(1,p 0x55121071e318a),(1,p 0x1544841c318c)] [])
theorem t53471_ok : checkTreeNode 11 72 9 [1,4,8,3,7,0,6,0,0,2] [] [] t53471 = true := by
  decide +kernel
def t53470 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t53470_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,6,0,0,2] [8] [] t53470 = true := by
  decide +kernel
def t27424 : CertTree := (.branch false t53505 [(2,t53506),(4,t53507),(5,t53508),(6,t53509)])
theorem t27424_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,6,7,2] [] [] t27424 = true := by
  dsimp only [t27424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53505_ok,t53506_ok,t53507_ok,t53508_ok,t53509_ok]
  decide +kernel
def t27423 : CertTree := (.branch false t53500 [(2,t53501),(4,t53502),(5,t53503),(8,t53504)])
theorem t27423_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,7,6,0,2] [] [] t27423 = true := by
  dsimp only [t27423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53500_ok,t53501_ok,t53502_ok,t53503_ok,t53504_ok]
  decide +kernel
def t27422 : CertTree := (.branch false t53495 [(2,t53496),(4,t53497),(6,t53498),(8,t53499)])
theorem t27422_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,0,6,0,2] [] [] t27422 = true := by
  dsimp only [t27422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53495_ok,t53496_ok,t53497_ok,t53498_ok,t53499_ok]
  decide +kernel
def t27421 : CertTree := (.branch false t53490 [(2,t53491),(5,t53492),(6,t53493),(8,t53494)])
theorem t27421_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,0,6,0,2] [] [] t27421 = true := by
  dsimp only [t27421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53490_ok,t53491_ok,t53492_ok,t53493_ok,t53494_ok]
  decide +kernel
def t27420 : CertTree := (.dual 3 [(1,p 0x1525282279a2948)] [])
theorem t27420_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,0,6,0,2] [] [] t27420 = true := by
  decide +kernel
def t27419 : CertTree := (.dual 10003 [(1429,p 0x1529282a89e31482c418820c2),(714,p 0xa4a46962948)] [])
theorem t27419_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,6,0,2] [7] [] t27419 = true := by
  decide +kernel
def t27418 : CertTree := (.branch false t53485 [(2,t53486),(4,t53487),(5,t53488),(7,t53489)])
theorem t27418_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,6,0,7,2] [] [] t27418 = true := by
  dsimp only [t27418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53485_ok,t53486_ok,t53487_ok,t53488_ok,t53489_ok]
  decide +kernel
def t27417 : CertTree := (.branch false t53480 [(2,t53481),(4,t53482),(5,t53483),(8,t53484)])
theorem t27417_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,6,7,0,2] [] [] t27417 = true := by
  dsimp only [t27417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53480_ok,t53481_ok,t53482_ok,t53483_ok,t53484_ok]
  decide +kernel
def t27416 : CertTree := (.branch false t53475 [(2,t53476),(4,t53477),(7,t53478),(8,t53479)])
theorem t27416_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,6,0,0,2] [] [] t27416 = true := by
  dsimp only [t27416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53475_ok,t53476_ok,t53477_ok,t53478_ok,t53479_ok]
  decide +kernel
def t27415 : CertTree := (.branch false t53470 [(2,t53471),(5,t53472),(7,t53473),(8,t53474)])
theorem t27415_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,6,0,0,2] [] [] t27415 = true := by
  dsimp only [t27415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53470_ok,t53471_ok,t53472_ok,t53473_ok,t53474_ok]
  decide +kernel
def t27414 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t27414_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,6,0,0,2] [] [] t27414 = true := by
  decide +kernel
def t27413 : CertTree := (.dual 10003 [(714,p 0x1554a41c89e39482c418820c2),(715,p 0x1554a41c89e31482c418820c2),(714,p 0x29291a294a)] [])
theorem t27413_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,6,0,0,2] [7] [] t27413 = true := by
  decide +kernel
def t11273 : CertTree := (.branch false t27419 [(2,t27420),(4,t27421),(5,t27422),(6,t27423),(8,t27424)])
theorem t11273_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,0,6,0,2] [] [] t11273 = true := by
  dsimp only [t11273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27419_ok,t27420_ok,t27421_ok,t27422_ok,t27423_ok,t27424_ok]
  decide +kernel
def t11272 : CertTree := (.branch false t27413 [(2,t27414),(4,t27415),(5,t27416),(7,t27417),(8,t27418)])
theorem t11272_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,6,0,0,2] [] [] t11272 = true := by
  dsimp only [t11272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27413_ok,t27414_ok,t27415_ok,t27416_ok,t27417_ok,t27418_ok]
  decide +kernel
end Pure11L72
