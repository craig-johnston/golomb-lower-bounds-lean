import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229347 : CertTree := (.conflictDup 2 5 6 9)
theorem t229347_ok : checkTreeNode 11 72 17 [1,7,16,6,4,9,11,12,3,2] [14] [] t229347 = true := by
  decide +kernel
def t229346 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229346_ok : checkTreeNode 11 72 17 [1,7,0,6,4,9,11,12,3,2] [16,14] [] t229346 = true := by
  decide +kernel
def t229345 : CertTree := (.conflictDup 1 5 5 9)
theorem t229345_ok : checkTreeNode 11 72 17 [1,8,6,16,4,13,11,7,3,2] [] [] t229345 = true := by
  decide +kernel
def t229344 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t229344_ok : checkTreeNode 11 72 17 [1,8,6,0,4,13,11,7,3,2] [16] [] t229344 = true := by
  decide +kernel
def t227376 : CertTree := (.conflictDup 0 4 6 10)
theorem t227376_ok : checkTreeNode 11 72 16 [1,8,15,6,4,7,12,13,3,2] [14] [] t227376 = true := by
  decide +kernel
def t227375 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227375_ok : checkTreeNode 11 72 16 [1,8,0,6,4,7,12,13,3,2] [15,14] [] t227375 = true := by
  decide +kernel
def t227374 : CertTree := (.conflictDup 1 4 6 10)
theorem t227374_ok : checkTreeNode 11 72 16 [1,7,15,6,4,9,12,11,3,2] [] [] t227374 = true := by
  decide +kernel
def t227373 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227373_ok : checkTreeNode 11 72 16 [1,7,0,6,4,9,12,11,3,2] [15] [] t227373 = true := by
  decide +kernel
def t227372 : CertTree := (.branch false t229346 [(2,t229347)])
theorem t227372_ok : checkTreeNode 11 72 16 [1,7,0,6,4,9,11,12,3,2] [14] [] t227372 = true := by
  dsimp only [t227372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229346_ok,t229347_ok]
  decide +kernel
def t227371 : CertTree := (.branch false t229344 [(3,t229345)])
theorem t227371_ok : checkTreeNode 11 72 16 [1,8,6,0,4,13,11,7,3,2] [] [] t227371 = true := by
  dsimp only [t227371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229344_ok,t229345_ok]
  decide +kernel
def t223729 : CertTree := (.conflictDup 1 4 6 9)
theorem t223729_ok : checkTreeNode 11 72 15 [1,8,14,6,4,7,12,13,3,2] [] [] t223729 = true := by
  decide +kernel
def t223728 : CertTree := (.branch false t227375 [(2,t227376)])
theorem t223728_ok : checkTreeNode 11 72 15 [1,8,0,6,4,7,12,13,3,2] [14] [] t223728 = true := by
  dsimp only [t223728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227375_ok,t227376_ok]
  decide +kernel
def t223727 : CertTree := (.conflictDup 1 4 6 10)
theorem t223727_ok : checkTreeNode 11 72 15 [1,7,14,6,4,11,9,13,3,2] [12] [] t223727 = true := by
  decide +kernel
def t223726 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223726_ok : checkTreeNode 11 72 15 [1,7,0,6,4,11,9,13,3,2] [14,12] [] t223726 = true := by
  decide +kernel
def t223725 : CertTree := (.branch false t227373 [(2,t227374)])
theorem t223725_ok : checkTreeNode 11 72 15 [1,7,0,6,4,9,12,11,3,2] [] [] t223725 = true := by
  dsimp only [t223725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227373_ok,t227374_ok]
  decide +kernel
def t223724 : CertTree := (.conflictDup 0 4 6 10)
theorem t223724_ok : checkTreeNode 11 72 15 [1,7,14,6,4,9,11,12,3,2] [] [] t223724 = true := by
  decide +kernel
def t223723 : CertTree := (.advance 7 9 t227372)
theorem t223723_ok : checkTreeNode 11 72 15 [1,7,0,6,4,9,11,12,3,2] [14] [] t223723 = true := by
  dsimp only [t223723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227372_ok]
  decide +kernel
def t223722 : CertTree := (.advance 0 3 t227371)
theorem t223722_ok : checkTreeNode 11 72 15 [1,8,6,0,4,13,11,7,3,2] [] [] t223722 = true := by
  dsimp only [t223722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227371_ok]
  decide +kernel
def t215013 : CertTree := (.conflictDup 3 6 6 10)
theorem t215013_ok : checkTreeNode 11 72 14 [1,8,0,6,4,13,7,11,3,2] [12] [] t215013 = true := by
  decide +kernel
def t215012 : CertTree := (.conflictDup 2 5 6 10)
theorem t215012_ok : checkTreeNode 11 72 14 [1,8,13,6,4,0,7,11,3,2] [12] [] t215012 = true := by
  decide +kernel
def t215011 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215011_ok : checkTreeNode 11 72 14 [1,8,0,6,4,0,7,11,3,2] [13,12] [] t215011 = true := by
  decide +kernel
def t215010 : CertTree := (.conflictDup 5 7 7 10)
theorem t215010_ok : checkTreeNode 11 72 14 [1,8,0,6,4,11,7,13,3,2] [12] [] t215010 = true := by
  decide +kernel
def t215009 : CertTree := (.conflictDup 0 3 4 7)
theorem t215009_ok : checkTreeNode 11 72 14 [1,8,13,6,4,11,7,0,3,2] [12] [] t215009 = true := by
  decide +kernel
def t215008 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215008_ok : checkTreeNode 11 72 14 [1,8,0,6,4,11,7,0,3,2] [13,12] [] t215008 = true := by
  decide +kernel
def t215007 : CertTree := (.conflictDup 4 6 7 10)
theorem t215007_ok : checkTreeNode 11 72 14 [1,8,0,6,4,13,7,12,3,2] [11] [] t215007 = true := by
  decide +kernel
def t215006 : CertTree := (.conflictDup 0 3 6 9)
theorem t215006_ok : checkTreeNode 11 72 14 [1,8,13,6,4,0,7,12,3,2] [11] [] t215006 = true := by
  decide +kernel
def t215005 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215005_ok : checkTreeNode 11 72 14 [1,8,0,6,4,0,7,12,3,2] [13,11] [] t215005 = true := by
  decide +kernel
def t215004 : CertTree := (.conflictDup 4 6 7 9)
theorem t215004_ok : checkTreeNode 11 72 14 [1,8,0,6,4,12,7,13,3,2] [11] [] t215004 = true := by
  decide +kernel
def t215003 : CertTree := (.conflictDup 2 4 5 7)
theorem t215003_ok : checkTreeNode 11 72 14 [1,8,13,6,4,12,7,0,3,2] [11] [] t215003 = true := by
  decide +kernel
def t215002 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215002_ok : checkTreeNode 11 72 14 [1,8,0,6,4,12,7,0,3,2] [13,11] [] t215002 = true := by
  decide +kernel
def t215001 : CertTree := (.branch false t223728 [(2,t223729)])
theorem t215001_ok : checkTreeNode 11 72 14 [1,8,0,6,4,7,12,13,3,2] [] [] t215001 = true := by
  dsimp only [t215001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223728_ok,t223729_ok]
  decide +kernel
def t215000 : CertTree := (.conflictDup 2 4 5 7)
theorem t215000_ok : checkTreeNode 11 72 14 [1,8,13,6,4,7,12,0,3,2] [] [] t215000 = true := by
  decide +kernel
def t214999 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t214999_ok : checkTreeNode 11 72 14 [1,8,0,6,4,7,12,0,3,2] [13] [] t214999 = true := by
  decide +kernel
def t214998 : CertTree := (.conflictDup 2 4 7 10)
theorem t214998_ok : checkTreeNode 11 72 14 [1,8,12,6,4,7,0,13,3,2] [] [] t214998 = true := by
  decide +kernel
def t214997 : CertTree := (.conflictDup 1 3 5 7)
theorem t214997_ok : checkTreeNode 11 72 14 [1,8,12,6,4,7,13,0,3,2] [] [] t214997 = true := by
  decide +kernel
def t214996 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t214996_ok : checkTreeNode 11 72 14 [1,8,12,6,4,7,0,0,3,2] [13] [] t214996 = true := by
  decide +kernel
def t214995 : CertTree := (.conflictDup 3 6 6 9)
theorem t214995_ok : checkTreeNode 11 72 14 [1,7,0,6,4,13,11,9,3,2] [] [] t214995 = true := by
  decide +kernel
def t214994 : CertTree := (.conflictDup 2 5 6 9)
theorem t214994_ok : checkTreeNode 11 72 14 [1,7,13,6,4,0,11,9,3,2] [] [] t214994 = true := by
  decide +kernel
def t214993 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t214993_ok : checkTreeNode 11 72 14 [1,7,0,6,4,0,11,9,3,2] [13] [] t214993 = true := by
  decide +kernel
def t214992 : CertTree := (.conflictDup 0 4 6 9)
theorem t214992_ok : checkTreeNode 11 72 14 [1,7,11,6,4,0,13,9,3,2] [] [] t214992 = true := by
  decide +kernel
def t214991 : CertTree := (.conflictDup 2 4 4 6)
theorem t214991_ok : checkTreeNode 11 72 14 [1,7,11,6,4,13,0,9,3,2] [] [] t214991 = true := by
  decide +kernel
def t214990 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t214990_ok : checkTreeNode 11 72 14 [1,7,11,6,4,0,0,9,3,2] [13] [] t214990 = true := by
  decide +kernel
def t214989 : CertTree := (.conflictDup 3 6 6 9)
theorem t214989_ok : checkTreeNode 11 72 14 [1,7,0,6,4,13,9,11,3,2] [12] [] t214989 = true := by
  decide +kernel
def t214988 : CertTree := (.conflictDup 2 5 6 9)
theorem t214988_ok : checkTreeNode 11 72 14 [1,7,13,6,4,0,9,11,3,2] [12] [] t214988 = true := by
  decide +kernel
def t214987 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214987_ok : checkTreeNode 11 72 14 [1,7,0,6,4,0,9,11,3,2] [13,12] [] t214987 = true := by
  decide +kernel
def t214986 : CertTree := (.branch false t223726 [(2,t223727)])
theorem t214986_ok : checkTreeNode 11 72 14 [1,7,0,6,4,11,9,13,3,2] [12] [] t214986 = true := by
  dsimp only [t214986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223726_ok,t223727_ok]
  decide +kernel
def t214985 : CertTree := (.conflictDup 1 3 5 7)
theorem t214985_ok : checkTreeNode 11 72 14 [1,7,13,6,4,11,9,0,3,2] [12] [] t214985 = true := by
  decide +kernel
def t214984 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214984_ok : checkTreeNode 11 72 14 [1,7,0,6,4,11,9,0,3,2] [13,12] [] t214984 = true := by
  decide +kernel
def t214983 : CertTree := (.conflictDup 4 6 7 10)
theorem t214983_ok : checkTreeNode 11 72 14 [1,7,0,6,4,13,9,12,3,2] [11] [] t214983 = true := by
  decide +kernel
def t214982 : CertTree := (.conflictDup 1 4 6 10)
theorem t214982_ok : checkTreeNode 11 72 14 [1,7,13,6,4,0,9,12,3,2] [11] [] t214982 = true := by
  decide +kernel
def t214981 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214981_ok : checkTreeNode 11 72 14 [1,7,0,6,4,0,9,12,3,2] [13,11] [] t214981 = true := by
  decide +kernel
def t214980 : CertTree := (.conflictDup 4 6 7 9)
theorem t214980_ok : checkTreeNode 11 72 14 [1,7,0,6,4,12,9,13,3,2] [11] [] t214980 = true := by
  decide +kernel
def t214979 : CertTree := (.conflictDup 0 3 5 7)
theorem t214979_ok : checkTreeNode 11 72 14 [1,7,13,6,4,12,9,0,3,2] [11] [] t214979 = true := by
  decide +kernel
def t214978 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214978_ok : checkTreeNode 11 72 14 [1,7,0,6,4,12,9,0,3,2] [13,11] [] t214978 = true := by
  decide +kernel
def t214977 : CertTree := (.advance 7 9 t223725)
theorem t214977_ok : checkTreeNode 11 72 14 [1,7,0,6,4,9,12,11,3,2] [] [] t214977 = true := by
  dsimp only [t214977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223725_ok]
  decide +kernel
def t214976 : CertTree := (.branch false t223723 [(2,t223724)])
theorem t214976_ok : checkTreeNode 11 72 14 [1,7,0,6,4,9,11,12,3,2] [] [] t214976 = true := by
  dsimp only [t214976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223723_ok,t223724_ok]
  decide +kernel
def t214975 : CertTree := (.advance 1 3 t223722)
theorem t214975_ok : checkTreeNode 11 72 14 [1,8,6,0,4,13,11,7,3,2] [] [] t214975 = true := by
  dsimp only [t214975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223722_ok]
  decide +kernel
def t214974 : CertTree := (.conflictDup 2 5 6 10)
theorem t214974_ok : checkTreeNode 11 72 14 [1,8,6,13,4,0,11,7,3,2] [] [] t214974 = true := by
  decide +kernel
def t214973 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t214973_ok : checkTreeNode 11 72 14 [1,8,6,0,4,0,11,7,3,2] [13] [] t214973 = true := by
  decide +kernel
def t214972 : CertTree := (.conflictDup 1 3 7 9)
theorem t214972_ok : checkTreeNode 11 72 14 [1,10,6,0,4,8,7,13,3,2] [9] [] t214972 = true := by
  decide +kernel
def t214971 : CertTree := (.conflictDup 2 4 4 7)
theorem t214971_ok : checkTreeNode 11 72 14 [1,10,6,13,4,8,7,0,3,2] [9] [] t214971 = true := by
  decide +kernel
def t214970 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t214970_ok : checkTreeNode 11 72 14 [1,10,6,0,4,8,7,0,3,2] [13,9] [] t214970 = true := by
  decide +kernel
def t214969 : CertTree := (.conflictDup 2 5 7 10)
theorem t214969_ok : checkTreeNode 11 72 14 [1,9,6,8,4,7,0,13,3,2] [] [] t214969 = true := by
  decide +kernel
def t214968 : CertTree := (.conflictDup 0 4 4 7)
theorem t214968_ok : checkTreeNode 11 72 14 [1,9,6,8,4,7,13,0,3,2] [] [] t214968 = true := by
  decide +kernel
def t214967 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t214967_ok : checkTreeNode 11 72 14 [1,9,6,8,4,7,0,0,3,2] [13] [] t214967 = true := by
  decide +kernel
def t214966 : CertTree := (.conflictDup 2 4 7 10)
theorem t214966_ok : checkTreeNode 11 72 14 [1,8,6,12,4,7,10,13,3,2] [] [] t214966 = true := by
  decide +kernel
def t214965 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t214965_ok : checkTreeNode 11 72 14 [1,8,6,12,4,7,10,0,3,2] [13] [] t214965 = true := by
  decide +kernel
def t214964 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t214964_ok : checkTreeNode 11 72 14 [1,8,6,0,4,7,10,13,3,2] [12] [] t214964 = true := by
  decide +kernel
def t214963 : CertTree := (.conflictDup 3 5 5 7)
theorem t214963_ok : checkTreeNode 11 72 14 [1,8,6,13,4,7,10,0,3,2] [12] [] t214963 = true := by
  decide +kernel
def t214962 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t214962_ok : checkTreeNode 11 72 14 [1,8,6,0,4,7,10,0,3,2] [13,12] [] t214962 = true := by
  decide +kernel
def t197115 : CertTree := (.conflictDup 4 6 7 10)
theorem t197115_ok : checkTreeNode 11 72 13 [1,8,0,6,4,12,7,11,3,2] [] [] t197115 = true := by
  decide +kernel
def t197114 : CertTree := (.conflictDup 0 3 6 9)
theorem t197114_ok : checkTreeNode 11 72 13 [1,8,12,6,4,0,7,11,3,2] [] [] t197114 = true := by
  decide +kernel
def t197113 : CertTree := (.branch false t215011 [(2,t215012),(5,t215013)])
theorem t197113_ok : checkTreeNode 11 72 13 [1,8,0,6,4,0,7,11,3,2] [12] [] t197113 = true := by
  dsimp only [t197113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215011_ok,t215012_ok,t215013_ok]
  decide +kernel
def t197112 : CertTree := (.conflictDup 4 6 7 9)
theorem t197112_ok : checkTreeNode 11 72 13 [1,8,0,6,4,11,7,12,3,2] [] [] t197112 = true := by
  decide +kernel
def t197111 : CertTree := (.conflictDup 2 4 5 7)
theorem t197111_ok : checkTreeNode 11 72 13 [1,8,12,6,4,11,7,0,3,2] [] [] t197111 = true := by
  decide +kernel
def t197110 : CertTree := (.branch false t215008 [(2,t215009),(7,t215010)])
theorem t197110_ok : checkTreeNode 11 72 13 [1,8,0,6,4,11,7,0,3,2] [12] [] t197110 = true := by
  dsimp only [t197110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215008_ok,t215009_ok,t215010_ok]
  decide +kernel
def t197109 : CertTree := (.conflictDup 2 4 7 10)
theorem t197109_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,7,12,3,2] [] [] t197109 = true := by
  decide +kernel
def t197108 : CertTree := (.conflictDup 1 3 5 7)
theorem t197108_ok : checkTreeNode 11 72 13 [1,8,11,6,4,12,7,0,3,2] [] [] t197108 = true := by
  decide +kernel
def t197107 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t197107_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,7,0,3,2] [12] [] t197107 = true := by
  decide +kernel
def t197106 : CertTree := (.branch false t215005 [(2,t215006),(5,t215007)])
theorem t197106_ok : checkTreeNode 11 72 13 [1,8,0,6,4,0,7,12,3,2] [11] [] t197106 = true := by
  dsimp only [t197106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215005_ok,t215006_ok,t215007_ok]
  decide +kernel
def t197105 : CertTree := (.branch false t215002 [(2,t215003),(7,t215004)])
theorem t197105_ok : checkTreeNode 11 72 13 [1,8,0,6,4,12,7,0,3,2] [11] [] t197105 = true := by
  dsimp only [t197105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215002_ok,t215003_ok,t215004_ok]
  decide +kernel
def t197104 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t197104_ok : checkTreeNode 11 72 13 [1,8,12,6,4,0,7,0,3,2] [11] [] t197104 = true := by
  decide +kernel
def t197103 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t197103_ok : checkTreeNode 11 72 13 [1,8,0,6,4,0,7,0,3,2] [12,11] [] t197103 = true := by
  decide +kernel
def t197102 : CertTree := (.conflictDup 3 6 7 10)
theorem t197102_ok : checkTreeNode 11 72 13 [1,0,8,6,4,7,9,12,3,2] [] [] t197102 = true := by
  decide +kernel
def t197101 : CertTree := (.conflictDup 1 3 4 7)
theorem t197101_ok : checkTreeNode 11 72 13 [1,12,8,6,4,7,9,0,3,2] [] [] t197101 = true := by
  decide +kernel
def t197100 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t197100_ok : checkTreeNode 11 72 13 [1,0,8,6,4,7,9,0,3,2] [12] [] t197100 = true := by
  decide +kernel
def t197099 : CertTree := (.conflictDup 3 6 7 10)
theorem t197099_ok : checkTreeNode 11 72 13 [1,8,0,6,4,7,0,12,3,2] [] [] t197099 = true := by
  decide +kernel
def t197098 : CertTree := (.branch false t214999 [(2,t215000),(7,t215001)])
theorem t197098_ok : checkTreeNode 11 72 13 [1,8,0,6,4,7,12,0,3,2] [] [] t197098 = true := by
  dsimp only [t197098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214999_ok,t215000_ok,t215001_ok]
  decide +kernel
def t197097 : CertTree := (.branch false t214996 [(6,t214997),(7,t214998)])
theorem t197097_ok : checkTreeNode 11 72 13 [1,8,12,6,4,7,0,0,3,2] [] [] t197097 = true := by
  dsimp only [t197097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214996_ok,t214997_ok,t214998_ok]
  decide +kernel
def t197096 : CertTree := (.dual 2 [(1,p 0x4c739c18c6)] [])
theorem t197096_ok : checkTreeNode 11 72 13 [1,8,0,6,4,7,0,0,3,2] [12] [] t197096 = true := by
  decide +kernel
def t197095 : CertTree := (.conflictDup 2 5 7 10)
theorem t197095_ok : checkTreeNode 11 72 13 [1,8,7,6,4,0,11,12,3,2] [] [] t197095 = true := by
  decide +kernel
def t197094 : CertTree := (.conflictDup 0 3 4 6)
theorem t197094_ok : checkTreeNode 11 72 13 [1,8,7,6,4,12,11,0,3,2] [] [] t197094 = true := by
  decide +kernel
def t197093 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197093_ok : checkTreeNode 11 72 13 [1,8,7,6,4,0,11,0,3,2] [12] [] t197093 = true := by
  decide +kernel
def t197092 : CertTree := (.branch false t214993 [(2,t214994),(5,t214995)])
theorem t197092_ok : checkTreeNode 11 72 13 [1,7,0,6,4,0,11,9,3,2] [] [] t197092 = true := by
  dsimp only [t197092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214993_ok,t214994_ok,t214995_ok]
  decide +kernel
def t197091 : CertTree := (.branch false t214990 [(5,t214991),(6,t214992)])
theorem t197091_ok : checkTreeNode 11 72 13 [1,7,11,6,4,0,0,9,3,2] [] [] t197091 = true := by
  dsimp only [t197091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214990_ok,t214991_ok,t214992_ok]
  decide +kernel
def t197090 : CertTree := (.conflictDup 4 6 7 10)
theorem t197090_ok : checkTreeNode 11 72 13 [1,7,0,6,4,12,9,11,3,2] [] [] t197090 = true := by
  decide +kernel
def t197089 : CertTree := (.conflictDup 1 4 6 10)
theorem t197089_ok : checkTreeNode 11 72 13 [1,7,12,6,4,0,9,11,3,2] [] [] t197089 = true := by
  decide +kernel
def t197088 : CertTree := (.branch false t214987 [(2,t214988),(5,t214989)])
theorem t197088_ok : checkTreeNode 11 72 13 [1,7,0,6,4,0,9,11,3,2] [12] [] t197088 = true := by
  dsimp only [t197088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214987_ok,t214988_ok,t214989_ok]
  decide +kernel
def t197087 : CertTree := (.conflictDup 4 6 7 9)
theorem t197087_ok : checkTreeNode 11 72 13 [1,7,0,6,4,11,9,12,3,2] [] [] t197087 = true := by
  decide +kernel
def t197086 : CertTree := (.conflictDup 0 3 5 7)
theorem t197086_ok : checkTreeNode 11 72 13 [1,7,12,6,4,11,9,0,3,2] [] [] t197086 = true := by
  decide +kernel
def t197085 : CertTree := (.branch false t214984 [(2,t214985),(7,t214986)])
theorem t197085_ok : checkTreeNode 11 72 13 [1,7,0,6,4,11,9,0,3,2] [12] [] t197085 = true := by
  dsimp only [t197085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214984_ok,t214985_ok,t214986_ok]
  decide +kernel
def t197084 : CertTree := (.conflictDup 2 4 7 10)
theorem t197084_ok : checkTreeNode 11 72 13 [1,7,11,6,4,0,9,12,3,2] [] [] t197084 = true := by
  decide +kernel
def t197083 : CertTree := (.conflictDup 2 5 5 7)
theorem t197083_ok : checkTreeNode 11 72 13 [1,7,11,6,4,12,9,0,3,2] [] [] t197083 = true := by
  decide +kernel
def t197082 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t197082_ok : checkTreeNode 11 72 13 [1,7,11,6,4,0,9,0,3,2] [12] [] t197082 = true := by
  decide +kernel
def t197081 : CertTree := (.branch false t214981 [(2,t214982),(5,t214983)])
theorem t197081_ok : checkTreeNode 11 72 13 [1,7,0,6,4,0,9,12,3,2] [11] [] t197081 = true := by
  dsimp only [t197081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214981_ok,t214982_ok,t214983_ok]
  decide +kernel
def t197080 : CertTree := (.branch false t214978 [(2,t214979),(7,t214980)])
theorem t197080_ok : checkTreeNode 11 72 13 [1,7,0,6,4,12,9,0,3,2] [11] [] t197080 = true := by
  dsimp only [t197080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214978_ok,t214979_ok,t214980_ok]
  decide +kernel
def t197079 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t197079_ok : checkTreeNode 11 72 13 [1,7,12,6,4,0,9,0,3,2] [11] [] t197079 = true := by
  decide +kernel
def t197078 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t197078_ok : checkTreeNode 11 72 13 [1,7,0,6,4,0,9,0,3,2] [12,11] [] t197078 = true := by
  decide +kernel
def t197077 : CertTree := (.advance 4 6 t214977)
theorem t197077_ok : checkTreeNode 11 72 13 [1,7,0,6,4,9,12,11,3,2] [] [] t197077 = true := by
  dsimp only [t197077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214977_ok]
  decide +kernel
def t197076 : CertTree := (.conflictDup 1 3 3 6)
theorem t197076_ok : checkTreeNode 11 72 13 [1,7,12,6,4,9,0,11,3,2] [] [] t197076 = true := by
  decide +kernel
def t197075 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t197075_ok : checkTreeNode 11 72 13 [1,7,0,6,4,9,0,11,3,2] [12] [] t197075 = true := by
  decide +kernel
def t197074 : CertTree := (.advance 4 6 t214976)
theorem t197074_ok : checkTreeNode 11 72 13 [1,7,0,6,4,9,11,12,3,2] [] [] t197074 = true := by
  dsimp only [t197074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214976_ok]
  decide +kernel
def t197073 : CertTree := (.conflictDup 0 3 5 7)
theorem t197073_ok : checkTreeNode 11 72 13 [1,7,12,6,4,9,11,0,3,2] [] [] t197073 = true := by
  decide +kernel
def t197072 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t197072_ok : checkTreeNode 11 72 13 [1,7,0,6,4,9,11,0,3,2] [12] [] t197072 = true := by
  decide +kernel
def t197071 : CertTree := (.conflictDup 0 3 7 10)
theorem t197071_ok : checkTreeNode 11 72 13 [1,7,9,6,4,0,11,12,3,2] [] [] t197071 = true := by
  decide +kernel
def t197070 : CertTree := (.conflictDup 0 4 5 7)
theorem t197070_ok : checkTreeNode 11 72 13 [1,7,9,6,4,12,11,0,3,2] [] [] t197070 = true := by
  decide +kernel
def t197069 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t197069_ok : checkTreeNode 11 72 13 [1,7,9,6,4,0,11,0,3,2] [12] [] t197069 = true := by
  decide +kernel
def t197068 : CertTree := (.branch false t214973 [(3,t214974),(5,t214975)])
theorem t197068_ok : checkTreeNode 11 72 13 [1,8,6,0,4,0,11,7,3,2] [] [] t197068 = true := by
  dsimp only [t197068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214973_ok,t214974_ok,t214975_ok]
  decide +kernel
def t197067 : CertTree := (.branch false t214970 [(3,t214971),(7,t214972)])
theorem t197067_ok : checkTreeNode 11 72 13 [1,10,6,0,4,8,7,0,3,2] [9] [] t197067 = true := by
  dsimp only [t197067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214970_ok,t214971_ok,t214972_ok]
  decide +kernel
def t197066 : CertTree := (.branch false t214967 [(6,t214968),(7,t214969)])
theorem t197066_ok : checkTreeNode 11 72 13 [1,9,6,8,4,7,0,0,3,2] [] [] t197066 = true := by
  dsimp only [t197066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214967_ok,t214968_ok,t214969_ok]
  decide +kernel
def t197065 : CertTree := (.conflictDup 5 7 7 10)
theorem t197065_ok : checkTreeNode 11 72 13 [1,8,6,0,4,7,10,12,3,2] [] [] t197065 = true := by
  decide +kernel
def t197064 : CertTree := (.branch false t214965 [(7,t214966)])
theorem t197064_ok : checkTreeNode 11 72 13 [1,8,6,12,4,7,10,0,3,2] [] [] t197064 = true := by
  dsimp only [t197064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214965_ok,t214966_ok]
  decide +kernel
def t197063 : CertTree := (.branch false t214962 [(3,t214963),(7,t214964)])
theorem t197063_ok : checkTreeNode 11 72 13 [1,8,6,0,4,7,10,0,3,2] [12] [] t197063 = true := by
  dsimp only [t197063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214962_ok,t214963_ok,t214964_ok]
  decide +kernel
def t197062 : CertTree := (.conflictDup 2 5 7 10)
theorem t197062_ok : checkTreeNode 11 72 13 [1,9,6,7,4,0,8,12,3,2] [] [] t197062 = true := by
  decide +kernel
def t197061 : CertTree := (.conflictDup 0 3 4 6)
theorem t197061_ok : checkTreeNode 11 72 13 [1,9,6,7,4,12,8,0,3,2] [] [] t197061 = true := by
  decide +kernel
def t197060 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197060_ok : checkTreeNode 11 72 13 [1,9,6,7,4,0,8,0,3,2] [12] [] t197060 = true := by
  decide +kernel
def t197059 : CertTree := (.conflictDup 2 5 7 10)
theorem t197059_ok : checkTreeNode 11 72 13 [1,8,6,7,4,0,10,12,3,2] [] [] t197059 = true := by
  decide +kernel
def t197058 : CertTree := (.conflictDup 0 4 5 7)
theorem t197058_ok : checkTreeNode 11 72 13 [1,8,6,7,4,12,10,0,3,2] [] [] t197058 = true := by
  decide +kernel
def t197057 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197057_ok : checkTreeNode 11 72 13 [1,8,6,7,4,0,10,0,3,2] [12] [] t197057 = true := by
  decide +kernel
def t168808 : CertTree := (.conflictDup 5 7 7 10)
theorem t168808_ok : checkTreeNode 11 72 12 [1,0,8,6,4,9,7,11,3,2] [] [] t168808 = true := by
  decide +kernel
def t168807 : CertTree := (.conflictDup 0 3 4 7)
theorem t168807_ok : checkTreeNode 11 72 12 [1,11,8,6,4,9,7,0,3,2] [] [] t168807 = true := by
  decide +kernel
def t168806 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168806_ok : checkTreeNode 11 72 12 [1,0,8,6,4,9,7,0,3,2] [11] [] t168806 = true := by
  decide +kernel
def t168805 : CertTree := (.branch false t197113 [(2,t197114),(5,t197115)])
theorem t168805_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,7,11,3,2] [] [] t168805 = true := by
  dsimp only [t168805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197113_ok,t197114_ok,t197115_ok]
  decide +kernel
def t168804 : CertTree := (.branch false t197110 [(2,t197111),(7,t197112)])
theorem t168804_ok : checkTreeNode 11 72 12 [1,8,0,6,4,11,7,0,3,2] [] [] t168804 = true := by
  dsimp only [t168804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197110_ok,t197111_ok,t197112_ok]
  decide +kernel
def t168803 : CertTree := (.branch false t197107 [(5,t197108),(7,t197109)])
theorem t168803_ok : checkTreeNode 11 72 12 [1,8,11,6,4,0,7,0,3,2] [] [] t168803 = true := by
  dsimp only [t168803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197107_ok,t197108_ok,t197109_ok]
  decide +kernel
def t168802 : CertTree := (.branch false t197103 [(2,t197104),(5,t197105),(7,t197106)])
theorem t168802_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,7,0,3,2] [11] [] t168802 = true := by
  dsimp only [t168802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197103_ok,t197104_ok,t197105_ok,t197106_ok]
  decide +kernel
def t168801 : CertTree := (.branch false t197100 [(1,t197101),(7,t197102)])
theorem t168801_ok : checkTreeNode 11 72 12 [1,0,8,6,4,7,9,0,3,2] [] [] t168801 = true := by
  dsimp only [t168801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197100_ok,t197101_ok,t197102_ok]
  decide +kernel
def t168800 : CertTree := (.branch false t197096 [(2,t197097),(6,t197098),(7,t197099)])
theorem t168800_ok : checkTreeNode 11 72 12 [1,8,0,6,4,7,0,0,3,2] [] [] t168800 = true := by
  dsimp only [t168800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197096_ok,t197097_ok,t197098_ok,t197099_ok]
  decide +kernel
def t168799 : CertTree := (.conflictDup 0 3 7 10)
theorem t168799_ok : checkTreeNode 11 72 12 [1,8,7,6,4,0,0,11,3,2] [] [] t168799 = true := by
  decide +kernel
def t168798 : CertTree := (.branch false t197093 [(5,t197094),(7,t197095)])
theorem t168798_ok : checkTreeNode 11 72 12 [1,8,7,6,4,0,11,0,3,2] [] [] t168798 = true := by
  dsimp only [t168798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197093_ok,t197094_ok,t197095_ok]
  decide +kernel
def t168797 : CertTree := (.conflictDup 1 3 4 6)
theorem t168797_ok : checkTreeNode 11 72 12 [1,8,7,6,4,11,0,0,3,2] [] [] t168797 = true := by
  decide +kernel
def t168796 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t168796_ok : checkTreeNode 11 72 12 [1,8,7,6,4,0,0,0,3,2] [11] [] t168796 = true := by
  decide +kernel
def t168795 : CertTree := (.advance 7 9 t197092)
theorem t168795_ok : checkTreeNode 11 72 12 [1,7,0,6,4,0,11,9,3,2] [] [] t168795 = true := by
  dsimp only [t168795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197092_ok]
  decide +kernel
def t168794 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t168794_ok : checkTreeNode 11 72 12 [1,7,0,6,4,11,0,9,3,2] [] [] t168794 = true := by
  decide +kernel
def t168793 : CertTree := (.advance 7 9 t197091)
theorem t168793_ok : checkTreeNode 11 72 12 [1,7,11,6,4,0,0,9,3,2] [] [] t168793 = true := by
  dsimp only [t168793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197091_ok]
  decide +kernel
def t168792 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t168792_ok : checkTreeNode 11 72 12 [1,7,0,6,4,0,0,9,3,2] [11] [] t168792 = true := by
  decide +kernel
def t168791 : CertTree := (.branch false t197088 [(2,t197089),(5,t197090)])
theorem t168791_ok : checkTreeNode 11 72 12 [1,7,0,6,4,0,9,11,3,2] [] [] t168791 = true := by
  dsimp only [t168791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197088_ok,t197089_ok,t197090_ok]
  decide +kernel
def t168790 : CertTree := (.branch false t197085 [(2,t197086),(7,t197087)])
theorem t168790_ok : checkTreeNode 11 72 12 [1,7,0,6,4,11,9,0,3,2] [] [] t168790 = true := by
  dsimp only [t168790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197085_ok,t197086_ok,t197087_ok]
  decide +kernel
def t168789 : CertTree := (.branch false t197082 [(5,t197083),(7,t197084)])
theorem t168789_ok : checkTreeNode 11 72 12 [1,7,11,6,4,0,9,0,3,2] [] [] t168789 = true := by
  dsimp only [t168789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197082_ok,t197083_ok,t197084_ok]
  decide +kernel
def t168788 : CertTree := (.branch false t197078 [(2,t197079),(5,t197080),(7,t197081)])
theorem t168788_ok : checkTreeNode 11 72 12 [1,7,0,6,4,0,9,0,3,2] [11] [] t168788 = true := by
  dsimp only [t168788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197078_ok,t197079_ok,t197080_ok,t197081_ok]
  decide +kernel
def t168787 : CertTree := (.branch false t197075 [(2,t197076),(6,t197077)])
theorem t168787_ok : checkTreeNode 11 72 12 [1,7,0,6,4,9,0,11,3,2] [] [] t168787 = true := by
  dsimp only [t168787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197075_ok,t197076_ok,t197077_ok]
  decide +kernel
def t168786 : CertTree := (.branch false t197072 [(2,t197073),(7,t197074)])
theorem t168786_ok : checkTreeNode 11 72 12 [1,7,0,6,4,9,11,0,3,2] [] [] t168786 = true := by
  dsimp only [t168786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197072_ok,t197073_ok,t197074_ok]
  decide +kernel
def t168785 : CertTree := (.conflictDup 0 3 3 6)
theorem t168785_ok : checkTreeNode 11 72 12 [1,7,11,6,4,9,0,0,3,2] [] [] t168785 = true := by
  decide +kernel
def t168784 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t168784_ok : checkTreeNode 11 72 12 [1,7,0,6,4,9,0,0,3,2] [11] [] t168784 = true := by
  decide +kernel
def t168783 : CertTree := (.conflictDup 1 3 7 10)
theorem t168783_ok : checkTreeNode 11 72 12 [1,7,9,6,4,0,0,11,3,2] [] [] t168783 = true := by
  decide +kernel
def t168782 : CertTree := (.branch false t197069 [(5,t197070),(7,t197071)])
theorem t168782_ok : checkTreeNode 11 72 12 [1,7,9,6,4,0,11,0,3,2] [] [] t168782 = true := by
  dsimp only [t168782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197069_ok,t197070_ok,t197071_ok]
  decide +kernel
def t168781 : CertTree := (.conflictDup 2 4 4 6)
theorem t168781_ok : checkTreeNode 11 72 12 [1,7,9,6,4,11,0,0,3,2] [] [] t168781 = true := by
  decide +kernel
def t168780 : CertTree := (.dual 10000 [(294,p 0x2aa9e398a),(1471,p 0x2a89e398a),(588,p 0x2a79e318a),(294,p 0x99e318c),(882,p 0x1e318c)] [])
theorem t168780_ok : checkTreeNode 11 72 12 [1,7,9,6,4,0,0,0,3,2] [11] [] t168780 = true := by
  decide +kernel
def t168779 : CertTree := (.conflictDup 3 5 6 8)
theorem t168779_ok : checkTreeNode 11 72 12 [1,0,6,11,4,9,8,7,3,2] [] [] t168779 = true := by
  decide +kernel
def t168778 : CertTree := (.conflictDup 0 2 7 10)
theorem t168778_ok : checkTreeNode 11 72 12 [1,11,6,0,4,9,8,7,3,2] [] [] t168778 = true := by
  decide +kernel
def t168777 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t168777_ok : checkTreeNode 11 72 12 [1,0,6,0,4,9,8,7,3,2] [11] [] t168777 = true := by
  decide +kernel
def t168776 : CertTree := (.advance 7 10 t197068)
theorem t168776_ok : checkTreeNode 11 72 12 [1,8,6,0,4,0,11,7,3,2] [] [] t168776 = true := by
  dsimp only [t168776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197068_ok]
  decide +kernel
def t168775 : CertTree := (.conflictDup 0 3 4 6)
theorem t168775_ok : checkTreeNode 11 72 12 [1,8,6,0,4,11,0,7,3,2] [] [] t168775 = true := by
  decide +kernel
def t168774 : CertTree := (.conflictDup 0 3 3 5)
theorem t168774_ok : checkTreeNode 11 72 12 [1,8,6,11,4,0,0,7,3,2] [] [] t168774 = true := by
  decide +kernel
def t168773 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t168773_ok : checkTreeNode 11 72 12 [1,8,6,0,4,0,0,7,3,2] [11] [] t168773 = true := by
  decide +kernel
def t168772 : CertTree := (.advance 4 6 t197067)
theorem t168772_ok : checkTreeNode 11 72 12 [1,10,6,0,4,8,7,0,3,2] [9] [] t168772 = true := by
  dsimp only [t168772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197067_ok]
  decide +kernel
def t168771 : CertTree := (.conflictDup 0 3 7 10)
theorem t168771_ok : checkTreeNode 11 72 12 [1,9,6,8,4,0,7,11,3,2] [] [] t168771 = true := by
  decide +kernel
def t168770 : CertTree := (.conflictDup 2 5 5 7)
theorem t168770_ok : checkTreeNode 11 72 12 [1,9,6,8,4,11,7,0,3,2] [] [] t168770 = true := by
  decide +kernel
def t168769 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t168769_ok : checkTreeNode 11 72 12 [1,9,6,8,4,0,7,0,3,2] [11] [] t168769 = true := by
  decide +kernel
def t168768 : CertTree := (.conflictDup 1 3 7 9)
theorem t168768_ok : checkTreeNode 11 72 12 [1,8,6,0,4,0,7,11,3,2] [10] [] t168768 = true := by
  decide +kernel
def t168767 : CertTree := (.conflictDup 0 3 4 6)
theorem t168767_ok : checkTreeNode 11 72 12 [1,8,6,0,4,11,7,0,3,2] [10] [] t168767 = true := by
  decide +kernel
def t168766 : CertTree := (.conflictDup 0 3 3 5)
theorem t168766_ok : checkTreeNode 11 72 12 [1,8,6,11,4,0,7,0,3,2] [10] [] t168766 = true := by
  decide +kernel
def t168765 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t168765_ok : checkTreeNode 11 72 12 [1,8,6,0,4,0,7,0,3,2] [11,10] [] t168765 = true := by
  decide +kernel
def t168764 : CertTree := (.advance 3 5 t197066)
theorem t168764_ok : checkTreeNode 11 72 12 [1,9,6,8,4,7,0,0,3,2] [] [] t168764 = true := by
  dsimp only [t168764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197066_ok]
  decide +kernel
def t168763 : CertTree := (.branch false t197063 [(3,t197064),(7,t197065)])
theorem t168763_ok : checkTreeNode 11 72 12 [1,8,6,0,4,7,10,0,3,2] [] [] t168763 = true := by
  dsimp only [t168763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197063_ok,t197064_ok,t197065_ok]
  decide +kernel
def t168762 : CertTree := (.branch false t197060 [(5,t197061),(7,t197062)])
theorem t168762_ok : checkTreeNode 11 72 12 [1,9,6,7,4,0,8,0,3,2] [] [] t168762 = true := by
  dsimp only [t168762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197060_ok,t197061_ok,t197062_ok]
  decide +kernel
def t168761 : CertTree := (.branch false t197057 [(5,t197058),(7,t197059)])
theorem t168761_ok : checkTreeNode 11 72 12 [1,8,6,7,4,0,10,0,3,2] [] [] t168761 = true := by
  dsimp only [t168761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197057_ok,t197058_ok,t197059_ok]
  decide +kernel
def t132182 : CertTree := (.branch false t168806 [(1,t168807),(7,t168808)])
theorem t132182_ok : checkTreeNode 11 72 11 [1,0,8,6,4,9,7,0,3,2] [] [] t132182 = true := by
  dsimp only [t132182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168806_ok,t168807_ok,t168808_ok]
  decide +kernel
def t132181 : CertTree := (.branch false t168802 [(2,t168803),(5,t168804),(7,t168805)])
theorem t132181_ok : checkTreeNode 11 72 11 [1,8,0,6,4,0,7,0,3,2] [] [] t132181 = true := by
  dsimp only [t132181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168802_ok,t168803_ok,t168804_ok,t168805_ok]
  decide +kernel
def t132180 : CertTree := (.advance 4 6 t168801)
theorem t132180_ok : checkTreeNode 11 72 11 [1,0,8,6,4,7,9,0,3,2] [] [] t132180 = true := by
  dsimp only [t132180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168801_ok]
  decide +kernel
def t132179 : CertTree := (.advance 4 6 t168800)
theorem t132179_ok : checkTreeNode 11 72 11 [1,8,0,6,4,7,0,0,3,2] [] [] t132179 = true := by
  dsimp only [t132179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168800_ok]
  decide +kernel
def t132178 : CertTree := (.branch false t168796 [(5,t168797),(6,t168798),(7,t168799)])
theorem t132178_ok : checkTreeNode 11 72 11 [1,8,7,6,4,0,0,0,3,2] [] [] t132178 = true := by
  dsimp only [t132178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168796_ok,t168797_ok,t168798_ok,t168799_ok]
  decide +kernel
def t132177 : CertTree := (.branch false t168792 [(2,t168793),(5,t168794),(6,t168795)])
theorem t132177_ok : checkTreeNode 11 72 11 [1,7,0,6,4,0,0,9,3,2] [] [] t132177 = true := by
  dsimp only [t132177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168792_ok,t168793_ok,t168794_ok,t168795_ok]
  decide +kernel
def t132176 : CertTree := (.branch false t168788 [(2,t168789),(5,t168790),(7,t168791)])
theorem t132176_ok : checkTreeNode 11 72 11 [1,7,0,6,4,0,9,0,3,2] [] [] t132176 = true := by
  dsimp only [t132176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168788_ok,t168789_ok,t168790_ok,t168791_ok]
  decide +kernel
def t132175 : CertTree := (.branch false t168784 [(2,t168785),(6,t168786),(7,t168787)])
theorem t132175_ok : checkTreeNode 11 72 11 [1,7,0,6,4,9,0,0,3,2] [] [] t132175 = true := by
  dsimp only [t132175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168784_ok,t168785_ok,t168786_ok,t168787_ok]
  decide +kernel
def t132174 : CertTree := (.branch false t168780 [(5,t168781),(6,t168782),(7,t168783)])
theorem t132174_ok : checkTreeNode 11 72 11 [1,7,9,6,4,0,0,0,3,2] [] [] t132174 = true := by
  dsimp only [t132174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168780_ok,t168781_ok,t168782_ok,t168783_ok]
  decide +kernel
def t132173 : CertTree := (.branch false t168777 [(1,t168778),(3,t168779)])
theorem t132173_ok : checkTreeNode 11 72 11 [1,0,6,0,4,9,8,7,3,2] [] [] t132173 = true := by
  dsimp only [t132173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168777_ok,t168778_ok,t168779_ok]
  decide +kernel
def t132172 : CertTree := (.branch false t168773 [(3,t168774),(5,t168775),(6,t168776)])
theorem t132172_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,0,7,3,2] [] [] t132172 = true := by
  dsimp only [t132172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168773_ok,t168774_ok,t168775_ok,t168776_ok]
  decide +kernel
def t132171 : CertTree := (.conflictDup 5 7 7 10)
theorem t132171_ok : checkTreeNode 11 72 11 [1,0,6,0,4,8,7,10,3,2] [9] [] t132171 = true := by
  decide +kernel
def t132170 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132170_ok : checkTreeNode 11 72 11 [1,0,6,10,4,8,7,0,3,2] [9] [] t132170 = true := by
  decide +kernel
def t132169 : CertTree := (.advance 0 2 t168772)
theorem t132169_ok : checkTreeNode 11 72 11 [1,10,6,0,4,8,7,0,3,2] [9] [] t132169 = true := by
  dsimp only [t132169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168772_ok]
  decide +kernel
def t132168 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132168_ok : checkTreeNode 11 72 11 [1,0,6,0,4,8,7,0,3,2] [10,9] [] t132168 = true := by
  decide +kernel
def t132167 : CertTree := (.conflictDup 4 6 7 9)
theorem t132167_ok : checkTreeNode 11 72 11 [1,0,6,8,4,9,7,10,3,2] [] [] t132167 = true := by
  decide +kernel
def t132166 : CertTree := (.conflictDup 1 3 5 7)
theorem t132166_ok : checkTreeNode 11 72 11 [1,10,6,8,4,9,7,0,3,2] [] [] t132166 = true := by
  decide +kernel
def t132165 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132165_ok : checkTreeNode 11 72 11 [1,0,6,8,4,9,7,0,3,2] [10] [] t132165 = true := by
  decide +kernel
def t132164 : CertTree := (.branch false t168769 [(5,t168770),(7,t168771)])
theorem t132164_ok : checkTreeNode 11 72 11 [1,9,6,8,4,0,7,0,3,2] [] [] t132164 = true := by
  dsimp only [t132164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168769_ok,t168770_ok,t168771_ok]
  decide +kernel
def t132163 : CertTree := (.conflictDup 0 3 7 10)
theorem t132163_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,7,10,3,2] [] [] t132163 = true := by
  decide +kernel
def t132162 : CertTree := (.conflictDup 1 3 4 6)
theorem t132162_ok : checkTreeNode 11 72 11 [1,8,6,0,4,10,7,0,3,2] [] [] t132162 = true := by
  decide +kernel
def t132161 : CertTree := (.conflictDup 1 3 3 5)
theorem t132161_ok : checkTreeNode 11 72 11 [1,8,6,10,4,0,7,0,3,2] [] [] t132161 = true := by
  decide +kernel
def t132160 : CertTree := (.branch false t168765 [(3,t168766),(5,t168767),(7,t168768)])
theorem t132160_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,7,0,3,2] [10] [] t132160 = true := by
  dsimp only [t132160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168765_ok,t168766_ok,t168767_ok,t168768_ok]
  decide +kernel
def t132159 : CertTree := (.conflictDup 3 5 7 10)
theorem t132159_ok : checkTreeNode 11 72 11 [1,0,6,10,4,7,8,9,3,2] [] [] t132159 = true := by
  decide +kernel
def t132158 : CertTree := (.conflictDup 0 3 6 8)
theorem t132158_ok : checkTreeNode 11 72 11 [1,10,6,0,4,7,8,9,3,2] [] [] t132158 = true := by
  decide +kernel
def t132157 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t132157_ok : checkTreeNode 11 72 11 [1,0,6,0,4,7,8,9,3,2] [10] [] t132157 = true := by
  decide +kernel
def t132156 : CertTree := (.conflictDup 5 7 7 10)
theorem t132156_ok : checkTreeNode 11 72 11 [1,0,6,0,4,7,8,10,3,2] [9] [] t132156 = true := by
  decide +kernel
def t132155 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132155_ok : checkTreeNode 11 72 11 [1,0,6,10,4,7,8,0,3,2] [9] [] t132155 = true := by
  decide +kernel
def t132154 : CertTree := (.conflictDup 0 2 4 6)
theorem t132154_ok : checkTreeNode 11 72 11 [1,10,6,0,4,7,8,0,3,2] [9] [] t132154 = true := by
  decide +kernel
def t132153 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132153_ok : checkTreeNode 11 72 11 [1,0,6,0,4,7,8,0,3,2] [10,9] [] t132153 = true := by
  decide +kernel
def t132152 : CertTree := (.conflictDup 3 6 6 8)
theorem t132152_ok : checkTreeNode 11 72 11 [1,0,6,8,4,7,9,10,3,2] [] [] t132152 = true := by
  decide +kernel
def t132151 : CertTree := (.conflictDup 1 3 5 7)
theorem t132151_ok : checkTreeNode 11 72 11 [1,10,6,8,4,7,9,0,3,2] [] [] t132151 = true := by
  decide +kernel
def t132150 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132150_ok : checkTreeNode 11 72 11 [1,0,6,8,4,7,9,0,3,2] [10] [] t132150 = true := by
  decide +kernel
def t132149 : CertTree := (.advance 4 6 t168764)
theorem t132149_ok : checkTreeNode 11 72 11 [1,9,6,8,4,7,0,0,3,2] [] [] t132149 = true := by
  dsimp only [t132149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168764_ok]
  decide +kernel
def t132148 : CertTree := (.conflictDup 0 3 7 10)
theorem t132148_ok : checkTreeNode 11 72 11 [1,8,6,0,4,7,0,10,3,2] [] [] t132148 = true := by
  decide +kernel
def t132147 : CertTree := (.advance 4 6 t168763)
theorem t132147_ok : checkTreeNode 11 72 11 [1,8,6,0,4,7,10,0,3,2] [] [] t132147 = true := by
  dsimp only [t132147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168763_ok]
  decide +kernel
def t132146 : CertTree := (.conflictDup 1 3 3 5)
theorem t132146_ok : checkTreeNode 11 72 11 [1,8,6,10,4,7,0,0,3,2] [] [] t132146 = true := by
  decide +kernel
def t132145 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t132145_ok : checkTreeNode 11 72 11 [1,8,6,0,4,7,0,0,3,2] [10] [] t132145 = true := by
  decide +kernel
def t132144 : CertTree := (.advance 3 5 t168762)
theorem t132144_ok : checkTreeNode 11 72 11 [1,9,6,7,4,0,8,0,3,2] [] [] t132144 = true := by
  dsimp only [t132144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168762_ok]
  decide +kernel
def t132143 : CertTree := (.conflictDup 0 3 7 10)
theorem t132143_ok : checkTreeNode 11 72 11 [1,8,6,7,4,0,0,10,3,2] [] [] t132143 = true := by
  decide +kernel
def t132142 : CertTree := (.advance 3 5 t168761)
theorem t132142_ok : checkTreeNode 11 72 11 [1,8,6,7,4,0,10,0,3,2] [] [] t132142 = true := by
  dsimp only [t132142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168761_ok]
  decide +kernel
def t132141 : CertTree := (.conflictDup 1 3 4 6)
theorem t132141_ok : checkTreeNode 11 72 11 [1,8,6,7,4,10,0,0,3,2] [] [] t132141 = true := by
  decide +kernel
def t132140 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t132140_ok : checkTreeNode 11 72 11 [1,8,6,7,4,0,0,0,3,2] [10] [] t132140 = true := by
  decide +kernel
def t132139 : CertTree := (.conflictDup 1 3 7 9)
theorem t132139_ok : checkTreeNode 11 72 11 [1,7,6,0,4,0,9,10,3,2] [] [] t132139 = true := by
  decide +kernel
def t132138 : CertTree := (.conflictDup 0 3 4 6)
theorem t132138_ok : checkTreeNode 11 72 11 [1,7,6,0,4,10,9,0,3,2] [] [] t132138 = true := by
  decide +kernel
def t132137 : CertTree := (.conflictDup 0 3 3 5)
theorem t132137_ok : checkTreeNode 11 72 11 [1,7,6,10,4,0,9,0,3,2] [] [] t132137 = true := by
  decide +kernel
def t132136 : CertTree := (.dual 3 [(1,p 0x14840f18c5162106)] [])
theorem t132136_ok : checkTreeNode 11 72 11 [1,7,6,0,4,0,9,0,3,2] [10] [] t132136 = true := by
  decide +kernel
def t92499 : CertTree := (.conflictDup 4 6 7 10)
theorem t92499_ok : checkTreeNode 11 72 10 [1,0,0,6,4,9,7,8,3,2] [] [] t92499 = true := by
  decide +kernel
def t92498 : CertTree := (.conflictDup 2 4 6 8)
theorem t92498_ok : checkTreeNode 11 72 10 [1,0,9,6,4,0,7,8,3,2] [] [] t92498 = true := by
  decide +kernel
def t92497 : CertTree := (.conflictDup 0 2 3 5)
theorem t92497_ok : checkTreeNode 11 72 10 [1,9,0,6,4,0,7,8,3,2] [] [] t92497 = true := by
  decide +kernel
def t92496 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t92496_ok : checkTreeNode 11 72 10 [1,0,0,6,4,0,7,8,3,2] [9] [] t92496 = true := by
  decide +kernel
def t92495 : CertTree := (.conflictDup 4 6 7 9)
theorem t92495_ok : checkTreeNode 11 72 10 [1,0,0,6,4,8,7,9,3,2] [] [] t92495 = true := by
  decide +kernel
def t92494 : CertTree := (.conflictDup 2 4 5 7)
theorem t92494_ok : checkTreeNode 11 72 10 [1,0,9,6,4,8,7,0,3,2] [] [] t92494 = true := by
  decide +kernel
def t92493 : CertTree := (.conflictDup 0 2 3 5)
theorem t92493_ok : checkTreeNode 11 72 10 [1,9,0,6,4,8,7,0,3,2] [] [] t92493 = true := by
  decide +kernel
def t92492 : CertTree := (.dual 10002 [(833,p 0x54a41c5922082),(834,p 0x54a41c58e1882),(833,p 0xa1082)] [])
theorem t92492_ok : checkTreeNode 11 72 10 [1,0,0,6,4,8,7,0,3,2] [9] [] t92492 = true := by
  decide +kernel
def t92491 : CertTree := (.conflictDup 2 4 7 10)
theorem t92491_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,7,9,3,2] [] [] t92491 = true := by
  decide +kernel
def t92490 : CertTree := (.advance 3 5 t132182)
theorem t92490_ok : checkTreeNode 11 72 10 [1,0,8,6,4,9,7,0,3,2] [] [] t92490 = true := by
  dsimp only [t92490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132182_ok]
  decide +kernel
def t92489 : CertTree := (.conflictDup 0 2 3 5)
theorem t92489_ok : checkTreeNode 11 72 10 [1,9,8,6,4,0,7,0,3,2] [] [] t92489 = true := by
  decide +kernel
def t92488 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t92488_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,7,0,3,2] [9] [] t92488 = true := by
  decide +kernel
def t92487 : CertTree := (.advance 3 5 t132181)
theorem t92487_ok : checkTreeNode 11 72 10 [1,8,0,6,4,0,7,0,3,2] [] [] t92487 = true := by
  dsimp only [t92487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132181_ok]
  decide +kernel
def t92486 : CertTree := (.conflictDup 3 6 6 8)
theorem t92486_ok : checkTreeNode 11 72 10 [1,0,0,6,4,7,8,9,3,2] [] [] t92486 = true := by
  decide +kernel
def t92485 : CertTree := (.conflictDup 2 4 5 7)
theorem t92485_ok : checkTreeNode 11 72 10 [1,0,9,6,4,7,8,0,3,2] [] [] t92485 = true := by
  decide +kernel
def t92484 : CertTree := (.conflictDup 0 2 3 5)
theorem t92484_ok : checkTreeNode 11 72 10 [1,9,0,6,4,7,8,0,3,2] [] [] t92484 = true := by
  decide +kernel
def t92483 : CertTree := (.dual 10002 [(833,p 0x54a41c5922082),(834,p 0x54a41c58e1882),(833,p 0xa1082)] [])
theorem t92483_ok : checkTreeNode 11 72 10 [1,0,0,6,4,7,8,0,3,2] [9] [] t92483 = true := by
  decide +kernel
def t92482 : CertTree := (.conflictDup 2 4 7 10)
theorem t92482_ok : checkTreeNode 11 72 10 [1,0,8,6,4,7,0,9,3,2] [] [] t92482 = true := by
  decide +kernel
def t92481 : CertTree := (.advance 3 5 t132180)
theorem t92481_ok : checkTreeNode 11 72 10 [1,0,8,6,4,7,9,0,3,2] [] [] t92481 = true := by
  dsimp only [t92481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132180_ok]
  decide +kernel
def t92480 : CertTree := (.conflictDup 1 3 3 6)
theorem t92480_ok : checkTreeNode 11 72 10 [1,9,8,6,4,7,0,0,3,2] [] [] t92480 = true := by
  decide +kernel
def t92479 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92479_ok : checkTreeNode 11 72 10 [1,0,8,6,4,7,0,0,3,2] [9] [] t92479 = true := by
  decide +kernel
def t92478 : CertTree := (.advance 3 5 t132179)
theorem t92478_ok : checkTreeNode 11 72 10 [1,8,0,6,4,7,0,0,3,2] [] [] t92478 = true := by
  dsimp only [t92478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132179_ok]
  decide +kernel
def t92477 : CertTree := (.conflictDup 2 5 6 8)
theorem t92477_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,8,9,3,2] [] [] t92477 = true := by
  decide +kernel
def t92476 : CertTree := (.conflictDup 2 5 5 7)
theorem t92476_ok : checkTreeNode 11 72 10 [1,0,7,6,4,9,8,0,3,2] [] [] t92476 = true := by
  decide +kernel
def t92475 : CertTree := (.conflictDup 0 2 3 5)
theorem t92475_ok : checkTreeNode 11 72 10 [1,9,7,6,4,0,8,0,3,2] [] [] t92475 = true := by
  decide +kernel
def t92474 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t92474_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,8,0,3,2] [9] [] t92474 = true := by
  decide +kernel
def t92473 : CertTree := (.conflictDup 4 6 7 9)
theorem t92473_ok : checkTreeNode 11 72 10 [1,0,7,6,4,8,0,9,3,2] [] [] t92473 = true := by
  decide +kernel
def t92472 : CertTree := (.conflictDup 2 5 5 7)
theorem t92472_ok : checkTreeNode 11 72 10 [1,0,7,6,4,8,9,0,3,2] [] [] t92472 = true := by
  decide +kernel
def t92471 : CertTree := (.conflictDup 0 2 3 5)
theorem t92471_ok : checkTreeNode 11 72 10 [1,9,7,6,4,8,0,0,3,2] [] [] t92471 = true := by
  decide +kernel
def t92470 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92470_ok : checkTreeNode 11 72 10 [1,0,7,6,4,8,0,0,3,2] [9] [] t92470 = true := by
  decide +kernel
def t92469 : CertTree := (.advance 3 5 t132178)
theorem t92469_ok : checkTreeNode 11 72 10 [1,8,7,6,4,0,0,0,3,2] [] [] t92469 = true := by
  dsimp only [t92469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132178_ok]
  decide +kernel
def t92468 : CertTree := (.advance 3 5 t132177)
theorem t92468_ok : checkTreeNode 11 72 10 [1,7,0,6,4,0,0,9,3,2] [] [] t92468 = true := by
  dsimp only [t92468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132177_ok]
  decide +kernel
def t92467 : CertTree := (.advance 3 5 t132176)
theorem t92467_ok : checkTreeNode 11 72 10 [1,7,0,6,4,0,9,0,3,2] [] [] t92467 = true := by
  dsimp only [t92467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132176_ok]
  decide +kernel
def t92466 : CertTree := (.advance 3 5 t132175)
theorem t92466_ok : checkTreeNode 11 72 10 [1,7,0,6,4,9,0,0,3,2] [] [] t92466 = true := by
  dsimp only [t92466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132175_ok]
  decide +kernel
def t92465 : CertTree := (.advance 3 5 t132174)
theorem t92465_ok : checkTreeNode 11 72 10 [1,7,9,6,4,0,0,0,3,2] [] [] t92465 = true := by
  dsimp only [t92465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132174_ok]
  decide +kernel
def t92464 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t92464_ok : checkTreeNode 11 72 10 [1,7,0,6,4,0,0,0,3,2] [9] [] t92464 = true := by
  decide +kernel
def t92463 : CertTree := (.advance 7 9 t132173)
theorem t92463_ok : checkTreeNode 11 72 10 [1,0,6,0,4,9,8,7,3,2] [] [] t92463 = true := by
  dsimp only [t92463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132173_ok]
  decide +kernel
def t92462 : CertTree := (.conflictDup 2 4 6 8)
theorem t92462_ok : checkTreeNode 11 72 10 [1,0,6,9,4,0,8,7,3,2] [] [] t92462 = true := by
  decide +kernel
def t92461 : CertTree := (.conflictDup 0 2 7 9)
theorem t92461_ok : checkTreeNode 11 72 10 [1,9,6,0,4,0,8,7,3,2] [] [] t92461 = true := by
  decide +kernel
def t92460 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92460_ok : checkTreeNode 11 72 10 [1,0,6,0,4,0,8,7,3,2] [9] [] t92460 = true := by
  decide +kernel
def t92459 : CertTree := (.advance 7 9 t132172)
theorem t92459_ok : checkTreeNode 11 72 10 [1,8,6,0,4,0,0,7,3,2] [] [] t92459 = true := by
  dsimp only [t92459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132172_ok]
  decide +kernel
def t92458 : CertTree := (.conflictDup 4 6 7 10)
theorem t92458_ok : checkTreeNode 11 72 10 [1,0,6,0,4,9,7,8,3,2] [] [] t92458 = true := by
  decide +kernel
def t92457 : CertTree := (.conflictDup 3 5 7 10)
theorem t92457_ok : checkTreeNode 11 72 10 [1,0,6,9,4,0,7,8,3,2] [] [] t92457 = true := by
  decide +kernel
def t92456 : CertTree := (.conflictDup 1 3 6 8)
theorem t92456_ok : checkTreeNode 11 72 10 [1,9,6,0,4,0,7,8,3,2] [] [] t92456 = true := by
  decide +kernel
def t92455 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92455_ok : checkTreeNode 11 72 10 [1,0,6,0,4,0,7,8,3,2] [9] [] t92455 = true := by
  decide +kernel
def t92454 : CertTree := (.conflictDup 4 6 7 9)
theorem t92454_ok : checkTreeNode 11 72 10 [1,0,6,0,4,8,7,9,3,2] [] [] t92454 = true := by
  decide +kernel
def t92453 : CertTree := (.conflictDup 2 4 5 7)
theorem t92453_ok : checkTreeNode 11 72 10 [1,0,6,9,4,8,7,0,3,2] [] [] t92453 = true := by
  decide +kernel
def t92452 : CertTree := (.conflictDup 1 3 5 7)
theorem t92452_ok : checkTreeNode 11 72 10 [1,9,6,0,4,8,7,0,3,2] [] [] t92452 = true := by
  decide +kernel
def t92451 : CertTree := (.branch false t132168 [(1,t132169),(3,t132170),(7,t132171)])
theorem t92451_ok : checkTreeNode 11 72 10 [1,0,6,0,4,8,7,0,3,2] [9] [] t92451 = true := by
  dsimp only [t92451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132168_ok,t132169_ok,t132170_ok,t132171_ok]
  decide +kernel
def t92450 : CertTree := (.conflictDup 2 4 7 10)
theorem t92450_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,7,9,3,2] [] [] t92450 = true := by
  decide +kernel
def t92449 : CertTree := (.branch false t132165 [(1,t132166),(7,t132167)])
theorem t92449_ok : checkTreeNode 11 72 10 [1,0,6,8,4,9,7,0,3,2] [] [] t92449 = true := by
  dsimp only [t92449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132165_ok,t132166_ok,t132167_ok]
  decide +kernel
def t92448 : CertTree := (.advance 0 2 t132164)
theorem t92448_ok : checkTreeNode 11 72 10 [1,9,6,8,4,0,7,0,3,2] [] [] t92448 = true := by
  dsimp only [t92448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132164_ok]
  decide +kernel
def t92447 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t92447_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,7,0,3,2] [9] [] t92447 = true := by
  decide +kernel
def t92446 : CertTree := (.branch false t132160 [(3,t132161),(5,t132162),(7,t132163)])
theorem t92446_ok : checkTreeNode 11 72 10 [1,8,6,0,4,0,7,0,3,2] [] [] t92446 = true := by
  dsimp only [t92446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132160_ok,t132161_ok,t132162_ok,t132163_ok]
  decide +kernel
def t92445 : CertTree := (.branch false t132157 [(1,t132158),(3,t132159)])
theorem t92445_ok : checkTreeNode 11 72 10 [1,0,6,0,4,7,8,9,3,2] [] [] t92445 = true := by
  dsimp only [t92445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132157_ok,t132158_ok,t132159_ok]
  decide +kernel
def t92444 : CertTree := (.conflictDup 2 4 5 7)
theorem t92444_ok : checkTreeNode 11 72 10 [1,0,6,9,4,7,8,0,3,2] [] [] t92444 = true := by
  decide +kernel
def t92443 : CertTree := (.conflictDup 1 3 5 7)
theorem t92443_ok : checkTreeNode 11 72 10 [1,9,6,0,4,7,8,0,3,2] [] [] t92443 = true := by
  decide +kernel
def t92442 : CertTree := (.branch false t132153 [(1,t132154),(3,t132155),(7,t132156)])
theorem t92442_ok : checkTreeNode 11 72 10 [1,0,6,0,4,7,8,0,3,2] [9] [] t92442 = true := by
  dsimp only [t92442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132153_ok,t132154_ok,t132155_ok,t132156_ok]
  decide +kernel
def t92441 : CertTree := (.conflictDup 2 4 7 10)
theorem t92441_ok : checkTreeNode 11 72 10 [1,0,6,8,4,7,0,9,3,2] [] [] t92441 = true := by
  decide +kernel
def t92440 : CertTree := (.branch false t132150 [(1,t132151),(7,t132152)])
theorem t92440_ok : checkTreeNode 11 72 10 [1,0,6,8,4,7,9,0,3,2] [] [] t92440 = true := by
  dsimp only [t92440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132150_ok,t132151_ok,t132152_ok]
  decide +kernel
def t92439 : CertTree := (.advance 0 2 t132149)
theorem t92439_ok : checkTreeNode 11 72 10 [1,9,6,8,4,7,0,0,3,2] [] [] t92439 = true := by
  dsimp only [t92439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132149_ok]
  decide +kernel
def t92438 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92438_ok : checkTreeNode 11 72 10 [1,0,6,8,4,7,0,0,3,2] [9] [] t92438 = true := by
  decide +kernel
def t92437 : CertTree := (.branch false t132145 [(3,t132146),(6,t132147),(7,t132148)])
theorem t92437_ok : checkTreeNode 11 72 10 [1,8,6,0,4,7,0,0,3,2] [] [] t92437 = true := by
  dsimp only [t92437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132145_ok,t132146_ok,t132147_ok,t132148_ok]
  decide +kernel
def t92436 : CertTree := (.conflictDup 2 5 6 8)
theorem t92436_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,8,9,3,2] [] [] t92436 = true := by
  decide +kernel
def t92435 : CertTree := (.conflictDup 2 5 5 7)
theorem t92435_ok : checkTreeNode 11 72 10 [1,0,6,7,4,9,8,0,3,2] [] [] t92435 = true := by
  decide +kernel
def t92434 : CertTree := (.advance 0 2 t132144)
theorem t92434_ok : checkTreeNode 11 72 10 [1,9,6,7,4,0,8,0,3,2] [] [] t92434 = true := by
  dsimp only [t92434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132144_ok]
  decide +kernel
def t92433 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t92433_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,8,0,3,2] [9] [] t92433 = true := by
  decide +kernel
def t92432 : CertTree := (.conflictDup 4 6 7 9)
theorem t92432_ok : checkTreeNode 11 72 10 [1,0,6,7,4,8,0,9,3,2] [] [] t92432 = true := by
  decide +kernel
def t92431 : CertTree := (.conflictDup 2 5 5 7)
theorem t92431_ok : checkTreeNode 11 72 10 [1,0,6,7,4,8,9,0,3,2] [] [] t92431 = true := by
  decide +kernel
def t92430 : CertTree := (.dual 2 [(2,p 0x2239ce)] [])
theorem t92430_ok : checkTreeNode 11 72 10 [1,9,6,7,4,8,0,0,3,2] [] [] t92430 = true := by
  decide +kernel
def t92429 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92429_ok : checkTreeNode 11 72 10 [1,0,6,7,4,8,0,0,3,2] [9] [] t92429 = true := by
  decide +kernel
def t92428 : CertTree := (.branch false t132140 [(5,t132141),(6,t132142),(7,t132143)])
theorem t92428_ok : checkTreeNode 11 72 10 [1,8,6,7,4,0,0,0,3,2] [] [] t92428 = true := by
  dsimp only [t92428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132140_ok,t132141_ok,t132142_ok,t132143_ok]
  decide +kernel
def t92427 : CertTree := (.conflictDup 0 3 7 10)
theorem t92427_ok : checkTreeNode 11 72 10 [1,7,6,0,4,0,0,9,3,2] [] [] t92427 = true := by
  decide +kernel
def t92426 : CertTree := (.branch false t132136 [(3,t132137),(5,t132138),(7,t132139)])
theorem t92426_ok : checkTreeNode 11 72 10 [1,7,6,0,4,0,9,0,3,2] [] [] t92426 = true := by
  dsimp only [t92426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132136_ok,t132137_ok,t132138_ok,t132139_ok]
  decide +kernel
def t92425 : CertTree := (.conflictDup 1 3 4 6)
theorem t92425_ok : checkTreeNode 11 72 10 [1,7,6,0,4,9,0,0,3,2] [] [] t92425 = true := by
  decide +kernel
def t92424 : CertTree := (.conflictDup 1 3 3 5)
theorem t92424_ok : checkTreeNode 11 72 10 [1,7,6,9,4,0,0,0,3,2] [] [] t92424 = true := by
  decide +kernel
def t92423 : CertTree := (.dual 10000 [(1667,p 0x153cf18c5162106),(1666,p 0x54f3463142908),(1667,p 0x3c63182108)] [])
theorem t92423_ok : checkTreeNode 11 72 10 [1,7,6,0,4,0,0,0,3,2] [9] [] t92423 = true := by
  decide +kernel
def t55955 : CertTree := (.branch false t92496 [(1,t92497),(2,t92498),(5,t92499)])
theorem t55955_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,7,8,3,2] [] [] t55955 = true := by
  dsimp only [t55955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92496_ok,t92497_ok,t92498_ok,t92499_ok]
  decide +kernel
def t55954 : CertTree := (.branch false t92492 [(1,t92493),(2,t92494),(7,t92495)])
theorem t55954_ok : checkTreeNode 11 72 9 [1,0,0,6,4,8,7,0,3,2] [] [] t55954 = true := by
  dsimp only [t55954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92492_ok,t92493_ok,t92494_ok,t92495_ok]
  decide +kernel
def t55953 : CertTree := (.branch false t92488 [(1,t92489),(5,t92490),(7,t92491)])
theorem t55953_ok : checkTreeNode 11 72 9 [1,0,8,6,4,0,7,0,3,2] [] [] t55953 = true := by
  dsimp only [t55953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92488_ok,t92489_ok,t92490_ok,t92491_ok]
  decide +kernel
def t55952 : CertTree := (.advance 0 2 t92487)
theorem t55952_ok : checkTreeNode 11 72 9 [1,8,0,6,4,0,7,0,3,2] [] [] t55952 = true := by
  dsimp only [t55952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92487_ok]
  decide +kernel
def t55951 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t55951_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,7,0,3,2] [8] [] t55951 = true := by
  decide +kernel
def t55950 : CertTree := (.conflictDup 4 6 7 9)
theorem t55950_ok : checkTreeNode 11 72 9 [1,0,0,6,4,7,0,8,3,2] [] [] t55950 = true := by
  decide +kernel
def t55949 : CertTree := (.branch false t92483 [(1,t92484),(2,t92485),(7,t92486)])
theorem t55949_ok : checkTreeNode 11 72 9 [1,0,0,6,4,7,8,0,3,2] [] [] t55949 = true := by
  dsimp only [t55949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92483_ok,t92484_ok,t92485_ok,t92486_ok]
  decide +kernel
def t55948 : CertTree := (.branch false t92479 [(1,t92480),(6,t92481),(7,t92482)])
theorem t55948_ok : checkTreeNode 11 72 9 [1,0,8,6,4,7,0,0,3,2] [] [] t55948 = true := by
  dsimp only [t55948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92479_ok,t92480_ok,t92481_ok,t92482_ok]
  decide +kernel
def t55947 : CertTree := (.advance 0 2 t92478)
theorem t55947_ok : checkTreeNode 11 72 9 [1,8,0,6,4,7,0,0,3,2] [] [] t55947 = true := by
  dsimp only [t55947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92478_ok]
  decide +kernel
def t55946 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t55946_ok : checkTreeNode 11 72 9 [1,0,0,6,4,7,0,0,3,2] [8] [] t55946 = true := by
  decide +kernel
def t55945 : CertTree := (.conflictDup 2 4 7 10)
theorem t55945_ok : checkTreeNode 11 72 9 [1,0,7,6,4,0,0,8,3,2] [] [] t55945 = true := by
  decide +kernel
def t55944 : CertTree := (.branch false t92474 [(1,t92475),(5,t92476),(7,t92477)])
theorem t55944_ok : checkTreeNode 11 72 9 [1,0,7,6,4,0,8,0,3,2] [] [] t55944 = true := by
  dsimp only [t55944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92474_ok,t92475_ok,t92476_ok,t92477_ok]
  decide +kernel
def t55943 : CertTree := (.branch false t92470 [(1,t92471),(6,t92472),(7,t92473)])
theorem t55943_ok : checkTreeNode 11 72 9 [1,0,7,6,4,8,0,0,3,2] [] [] t55943 = true := by
  dsimp only [t55943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92470_ok,t92471_ok,t92472_ok,t92473_ok]
  decide +kernel
def t55942 : CertTree := (.advance 0 2 t92469)
theorem t55942_ok : checkTreeNode 11 72 9 [1,8,7,6,4,0,0,0,3,2] [] [] t55942 = true := by
  dsimp only [t55942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92469_ok]
  decide +kernel
def t55941 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t55941_ok : checkTreeNode 11 72 9 [1,0,7,6,4,0,0,0,3,2] [8] [] t55941 = true := by
  decide +kernel
def t55940 : CertTree := (.branch false t92464 [(2,t92465),(5,t92466),(6,t92467),(7,t92468)])
theorem t55940_ok : checkTreeNode 11 72 9 [1,7,0,6,4,0,0,0,3,2] [] [] t55940 = true := by
  dsimp only [t55940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92464_ok,t92465_ok,t92466_ok,t92467_ok,t92468_ok]
  decide +kernel
def t55939 : CertTree := (.branch false t92460 [(1,t92461),(3,t92462),(5,t92463)])
theorem t55939_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,8,7,3,2] [] [] t55939 = true := by
  dsimp only [t55939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92460_ok,t92461_ok,t92462_ok,t92463_ok]
  decide +kernel
def t55938 : CertTree := (.conflictDup 4 6 7 10)
theorem t55938_ok : checkTreeNode 11 72 9 [1,0,6,0,4,8,0,7,3,2] [] [] t55938 = true := by
  decide +kernel
def t55937 : CertTree := (.conflictDup 3 5 7 10)
theorem t55937_ok : checkTreeNode 11 72 9 [1,0,6,8,4,0,0,7,3,2] [] [] t55937 = true := by
  decide +kernel
def t55936 : CertTree := (.advance 0 2 t92459)
theorem t55936_ok : checkTreeNode 11 72 9 [1,8,6,0,4,0,0,7,3,2] [] [] t55936 = true := by
  dsimp only [t55936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92459_ok]
  decide +kernel
def t55935 : CertTree := (.dual 20 [(2,p 0x2a78e628d14830e1882),(2,p 0x2278c628b14830e1882),(1,p 0x79e318a14840e1882)] [])
theorem t55935_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,0,7,3,2] [8] [] t55935 = true := by
  decide +kernel
def t55934 : CertTree := (.branch false t92455 [(1,t92456),(3,t92457),(5,t92458)])
theorem t55934_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,7,8,3,2] [] [] t55934 = true := by
  dsimp only [t55934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92455_ok,t92456_ok,t92457_ok,t92458_ok]
  decide +kernel
def t55933 : CertTree := (.branch false t92451 [(1,t92452),(3,t92453),(7,t92454)])
theorem t55933_ok : checkTreeNode 11 72 9 [1,0,6,0,4,8,7,0,3,2] [] [] t55933 = true := by
  dsimp only [t55933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92451_ok,t92452_ok,t92453_ok,t92454_ok]
  decide +kernel
def t55932 : CertTree := (.branch false t92447 [(1,t92448),(5,t92449),(7,t92450)])
theorem t55932_ok : checkTreeNode 11 72 9 [1,0,6,8,4,0,7,0,3,2] [] [] t55932 = true := by
  dsimp only [t55932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92447_ok,t92448_ok,t92449_ok,t92450_ok]
  decide +kernel
def t55931 : CertTree := (.advance 0 2 t92446)
theorem t55931_ok : checkTreeNode 11 72 9 [1,8,6,0,4,0,7,0,3,2] [] [] t55931 = true := by
  dsimp only [t55931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92446_ok]
  decide +kernel
def t55930 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t55930_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,7,0,3,2] [8] [] t55930 = true := by
  decide +kernel
def t55929 : CertTree := (.conflictDup 4 6 7 9)
theorem t55929_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,0,8,3,2] [] [] t55929 = true := by
  decide +kernel
def t55928 : CertTree := (.branch false t92442 [(1,t92443),(3,t92444),(7,t92445)])
theorem t55928_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,8,0,3,2] [] [] t55928 = true := by
  dsimp only [t55928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92442_ok,t92443_ok,t92444_ok,t92445_ok]
  decide +kernel
def t55927 : CertTree := (.branch false t92438 [(1,t92439),(6,t92440),(7,t92441)])
theorem t55927_ok : checkTreeNode 11 72 9 [1,0,6,8,4,7,0,0,3,2] [] [] t55927 = true := by
  dsimp only [t55927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92438_ok,t92439_ok,t92440_ok,t92441_ok]
  decide +kernel
def t55926 : CertTree := (.advance 0 2 t92437)
theorem t55926_ok : checkTreeNode 11 72 9 [1,8,6,0,4,7,0,0,3,2] [] [] t55926 = true := by
  dsimp only [t55926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92437_ok]
  decide +kernel
def t55925 : CertTree := (.dual 10001 [(417,p 0x55520e60e728d14830e1882),(833,p 0x5511ce60e728d14830e1882),(1250,p 0x54f1ce60e728b10830e1882)] [])
theorem t55925_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,0,0,3,2] [8] [] t55925 = true := by
  decide +kernel
def t55924 : CertTree := (.conflictDup 2 4 7 10)
theorem t55924_ok : checkTreeNode 11 72 9 [1,0,6,7,4,0,0,8,3,2] [] [] t55924 = true := by
  decide +kernel
def t55923 : CertTree := (.branch false t92433 [(1,t92434),(5,t92435),(7,t92436)])
theorem t55923_ok : checkTreeNode 11 72 9 [1,0,6,7,4,0,8,0,3,2] [] [] t55923 = true := by
  dsimp only [t55923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92433_ok,t92434_ok,t92435_ok,t92436_ok]
  decide +kernel
def t55922 : CertTree := (.branch false t92429 [(1,t92430),(6,t92431),(7,t92432)])
theorem t55922_ok : checkTreeNode 11 72 9 [1,0,6,7,4,8,0,0,3,2] [] [] t55922 = true := by
  dsimp only [t55922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92429_ok,t92430_ok,t92431_ok,t92432_ok]
  decide +kernel
def t55921 : CertTree := (.advance 0 2 t92428)
theorem t55921_ok : checkTreeNode 11 72 9 [1,8,6,7,4,0,0,0,3,2] [] [] t55921 = true := by
  dsimp only [t55921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92428_ok]
  decide +kernel
def t55920 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t55920_ok : checkTreeNode 11 72 9 [1,0,6,7,4,0,0,0,3,2] [8] [] t55920 = true := by
  decide +kernel
def t55919 : CertTree := (.branch false t92423 [(3,t92424),(5,t92425),(6,t92426),(7,t92427)])
theorem t55919_ok : checkTreeNode 11 72 9 [1,7,6,0,4,0,0,0,3,2] [] [] t55919 = true := by
  dsimp only [t55919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92423_ok,t92424_ok,t92425_ok,t92426_ok,t92427_ok]
  decide +kernel
def t28882 : CertTree := (.conflictDup 3 5 7 9)
theorem t28882_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,0,7,3,2] [] [] t28882 = true := by
  decide +kernel
def t28881 : CertTree := (.branch false t55951 [(1,t55952),(2,t55953),(5,t55954),(7,t55955)])
theorem t28881_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,7,0,3,2] [] [] t28881 = true := by
  dsimp only [t28881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55951_ok,t55952_ok,t55953_ok,t55954_ok,t55955_ok]
  decide +kernel
def t28880 : CertTree := (.branch false t55946 [(1,t55947),(2,t55948),(6,t55949),(7,t55950)])
theorem t28880_ok : checkTreeNode 11 72 8 [1,0,0,6,4,7,0,0,3,2] [] [] t28880 = true := by
  dsimp only [t28880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55946_ok,t55947_ok,t55948_ok,t55949_ok,t55950_ok]
  decide +kernel
def t28879 : CertTree := (.branch false t55941 [(1,t55942),(5,t55943),(6,t55944),(7,t55945)])
theorem t28879_ok : checkTreeNode 11 72 8 [1,0,7,6,4,0,0,0,3,2] [] [] t28879 = true := by
  dsimp only [t28879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55941_ok,t55942_ok,t55943_ok,t55944_ok,t55945_ok]
  decide +kernel
def t28878 : CertTree := (.advance 0 2 t55940)
theorem t28878_ok : checkTreeNode 11 72 8 [1,7,0,6,4,0,0,0,3,2] [] [] t28878 = true := by
  dsimp only [t28878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55940_ok]
  decide +kernel
def t28877 : CertTree := (.dual 16 [(2,p 0xaaa78e62873105922082),(1,p 0x54f34631438a1082),(1,p 0x44f34631438a1082)] [])
theorem t28877_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,0,0,3,2] [7] [] t28877 = true := by
  decide +kernel
def t28876 : CertTree := (.branch false t55935 [(1,t55936),(3,t55937),(5,t55938),(6,t55939)])
theorem t28876_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,0,7,3,2] [] [] t28876 = true := by
  dsimp only [t28876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55935_ok,t55936_ok,t55937_ok,t55938_ok,t55939_ok]
  decide +kernel
def t28875 : CertTree := (.branch false t55930 [(1,t55931),(3,t55932),(5,t55933),(7,t55934)])
theorem t28875_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,7,0,3,2] [] [] t28875 = true := by
  dsimp only [t28875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55930_ok,t55931_ok,t55932_ok,t55933_ok,t55934_ok]
  decide +kernel
def t28874 : CertTree := (.branch false t55925 [(1,t55926),(3,t55927),(6,t55928),(7,t55929)])
theorem t28874_ok : checkTreeNode 11 72 8 [1,0,6,0,4,7,0,0,3,2] [] [] t28874 = true := by
  dsimp only [t28874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55925_ok,t55926_ok,t55927_ok,t55928_ok,t55929_ok]
  decide +kernel
def t28873 : CertTree := (.branch false t55920 [(1,t55921),(5,t55922),(6,t55923),(7,t55924)])
theorem t28873_ok : checkTreeNode 11 72 8 [1,0,6,7,4,0,0,0,3,2] [] [] t28873 = true := by
  dsimp only [t28873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55920_ok,t55921_ok,t55922_ok,t55923_ok,t55924_ok]
  decide +kernel
def t28872 : CertTree := (.advance 0 2 t55919)
theorem t28872_ok : checkTreeNode 11 72 8 [1,7,6,0,4,0,0,0,3,2] [] [] t28872 = true := by
  dsimp only [t28872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55919_ok]
  decide +kernel
def t28871 : CertTree := (.dual 10000 [(161,p 0xaaa78e628d1483122082),(807,p 0xaa678e628d14830e1882),(161,p 0xaa678e628b14830e1882),(806,p 0xaa278e628b14830e1882),(323,p 0x2a79e318a14840e1882),(323,p 0x1e318c10840a1082)] [])
theorem t28871_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,0,0,3,2] [7] [] t28871 = true := by
  decide +kernel
def t12063 : CertTree := (.branch false t28877 [(1,t28878),(2,t28879),(5,t28880),(6,t28881),(7,t28882)])
theorem t12063_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,0,0,3,2] [] [] t12063 = true := by
  dsimp only [t12063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28877_ok,t28878_ok,t28879_ok,t28880_ok,t28881_ok,t28882_ok]
  decide +kernel
def t12062 : CertTree := (.branch false t28871 [(1,t28872),(3,t28873),(5,t28874),(6,t28875),(7,t28876)])
theorem t12062_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,0,0,3,2] [] [] t12062 = true := by
  dsimp only [t12062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28871_ok,t28872_ok,t28873_ok,t28874_ok,t28875_ok,t28876_ok]
  decide +kernel
end Pure11L72
