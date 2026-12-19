import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227734 : CertTree := (.conflictDup 0 3 7 10)
theorem t227734_ok : checkTreeNode 11 72 16 [8,1,11,14,7,6,4,15,2,3] [] [] t227734 = true := by
  decide +kernel
def t227733 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227733_ok : checkTreeNode 11 72 16 [8,1,11,14,7,6,4,0,2,3] [15] [] t227733 = true := by
  decide +kernel
def t224399 : CertTree := (.conflictDup 1 3 7 9)
theorem t224399_ok : checkTreeNode 11 72 15 [3,1,14,5,6,10,12,8,7,2] [13] [] t224399 = true := by
  decide +kernel
def t224398 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224398_ok : checkTreeNode 11 72 15 [3,1,0,5,6,10,12,8,7,2] [14,13] [] t224398 = true := by
  decide +kernel
def t224397 : CertTree := (.conflictDup 1 3 7 9)
theorem t224397_ok : checkTreeNode 11 72 15 [3,1,14,5,6,12,9,7,8,2] [13] [] t224397 = true := by
  decide +kernel
def t224396 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224396_ok : checkTreeNode 11 72 15 [3,1,0,5,6,12,9,7,8,2] [14,13] [] t224396 = true := by
  decide +kernel
def t224395 : CertTree := (.conflictDup 0 3 6 9)
theorem t224395_ok : checkTreeNode 11 72 15 [8,1,11,0,7,6,4,14,2,3] [] [] t224395 = true := by
  decide +kernel
def t224394 : CertTree := (.branch false t227733 [(7,t227734)])
theorem t224394_ok : checkTreeNode 11 72 15 [8,1,11,14,7,6,4,0,2,3] [] [] t224394 = true := by
  dsimp only [t224394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227733_ok,t227734_ok]
  decide +kernel
def t224393 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t224393_ok : checkTreeNode 11 72 15 [8,1,11,0,7,6,4,0,2,3] [14] [] t224393 = true := by
  decide +kernel
def t216751 : CertTree := (.conflictDup 0 3 7 10)
theorem t216751_ok : checkTreeNode 11 72 14 [3,1,13,5,6,10,12,8,7,2] [] [] t216751 = true := by
  decide +kernel
def t216750 : CertTree := (.branch false t224398 [(2,t224399)])
theorem t216750_ok : checkTreeNode 11 72 14 [3,1,0,5,6,10,12,8,7,2] [13] [] t216750 = true := by
  dsimp only [t216750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224398_ok,t224399_ok]
  decide +kernel
def t216749 : CertTree := (.conflictDup 3 6 6 8)
theorem t216749_ok : checkTreeNode 11 72 14 [3,1,0,5,6,10,13,8,7,2] [12] [] t216749 = true := by
  decide +kernel
def t216748 : CertTree := (.conflictDup 0 3 7 10)
theorem t216748_ok : checkTreeNode 11 72 14 [3,1,13,5,6,10,0,8,7,2] [12] [] t216748 = true := by
  decide +kernel
def t216747 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216747_ok : checkTreeNode 11 72 14 [3,1,0,5,6,10,0,8,7,2] [13,12] [] t216747 = true := by
  decide +kernel
def t216746 : CertTree := (.conflictDup 0 3 7 10)
theorem t216746_ok : checkTreeNode 11 72 14 [3,1,13,5,6,12,9,7,8,2] [] [] t216746 = true := by
  decide +kernel
def t216745 : CertTree := (.branch false t224396 [(2,t224397)])
theorem t216745_ok : checkTreeNode 11 72 14 [3,1,0,5,6,12,9,7,8,2] [13] [] t216745 = true := by
  dsimp only [t216745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224396_ok,t224397_ok]
  decide +kernel
def t216744 : CertTree := (.branch false t224393 [(3,t224394),(7,t224395)])
theorem t216744_ok : checkTreeNode 11 72 14 [8,1,11,0,7,6,4,0,2,3] [] [] t216744 = true := by
  dsimp only [t216744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224393_ok,t224394_ok,t224395_ok]
  decide +kernel
def t216743 : CertTree := (.conflictDup 2 4 7 10)
theorem t216743_ok : checkTreeNode 11 72 14 [8,1,11,7,0,6,4,13,2,3] [] [] t216743 = true := by
  decide +kernel
def t216742 : CertTree := (.conflictDup 1 4 4 6)
theorem t216742_ok : checkTreeNode 11 72 14 [8,1,11,7,13,6,4,0,2,3] [] [] t216742 = true := by
  decide +kernel
def t216741 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216741_ok : checkTreeNode 11 72 14 [8,1,11,7,0,6,4,0,2,3] [13] [] t216741 = true := by
  decide +kernel
def t216740 : CertTree := (.conflictDup 0 3 6 9)
theorem t216740_ok : checkTreeNode 11 72 14 [7,1,11,9,0,6,4,13,2,3] [] [] t216740 = true := by
  decide +kernel
def t216739 : CertTree := (.conflictDup 0 3 4 6)
theorem t216739_ok : checkTreeNode 11 72 14 [7,1,11,9,13,6,4,0,2,3] [] [] t216739 = true := by
  decide +kernel
def t216738 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216738_ok : checkTreeNode 11 72 14 [7,1,11,9,0,6,4,0,2,3] [13] [] t216738 = true := by
  decide +kernel
def t201004 : CertTree := (.conflictDup 4 6 6 8)
theorem t201004_ok : checkTreeNode 11 72 13 [3,1,0,5,6,12,10,8,7,2] [] [] t201004 = true := by
  decide +kernel
def t201003 : CertTree := (.conflictDup 2 4 7 10)
theorem t201003_ok : checkTreeNode 11 72 13 [3,1,12,5,6,0,10,8,7,2] [] [] t201003 = true := by
  decide +kernel
def t201002 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t201002_ok : checkTreeNode 11 72 13 [3,1,0,5,6,0,10,8,7,2] [12] [] t201002 = true := by
  decide +kernel
def t201001 : CertTree := (.branch false t216750 [(2,t216751)])
theorem t201001_ok : checkTreeNode 11 72 13 [3,1,0,5,6,10,12,8,7,2] [] [] t201001 = true := by
  dsimp only [t201001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216750_ok,t216751_ok]
  decide +kernel
def t201000 : CertTree := (.conflictDup 2 4 7 10)
theorem t201000_ok : checkTreeNode 11 72 13 [3,1,12,5,6,10,0,8,7,2] [] [] t201000 = true := by
  decide +kernel
def t200999 : CertTree := (.branch false t216747 [(2,t216748),(6,t216749)])
theorem t200999_ok : checkTreeNode 11 72 13 [3,1,0,5,6,10,0,8,7,2] [12] [] t200999 = true := by
  dsimp only [t200999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216747_ok,t216748_ok,t216749_ok]
  decide +kernel
def t200998 : CertTree := (.conflictDup 4 6 6 8)
theorem t200998_ok : checkTreeNode 11 72 13 [3,1,0,5,6,12,8,10,7,2] [] [] t200998 = true := by
  decide +kernel
def t200997 : CertTree := (.conflictDup 2 4 7 9)
theorem t200997_ok : checkTreeNode 11 72 13 [3,1,12,5,6,0,8,10,7,2] [] [] t200997 = true := by
  decide +kernel
def t200996 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t200996_ok : checkTreeNode 11 72 13 [3,1,0,5,6,0,8,10,7,2] [12] [] t200996 = true := by
  decide +kernel
def t200995 : CertTree := (.conflictDup 3 6 7 10)
theorem t200995_ok : checkTreeNode 11 72 13 [3,1,0,5,6,10,8,12,7,2] [] [] t200995 = true := by
  decide +kernel
def t200994 : CertTree := (.conflictDup 1 4 5 7)
theorem t200994_ok : checkTreeNode 11 72 13 [3,1,12,5,6,10,8,0,7,2] [] [] t200994 = true := by
  decide +kernel
def t200993 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2)] [])
theorem t200993_ok : checkTreeNode 11 72 13 [3,1,0,5,6,10,8,0,7,2] [12] [] t200993 = true := by
  decide +kernel
def t200992 : CertTree := (.conflictDup 3 6 7 9)
theorem t200992_ok : checkTreeNode 11 72 13 [3,1,0,5,6,8,10,12,7,2] [] [] t200992 = true := by
  decide +kernel
def t200991 : CertTree := (.conflictDup 1 4 5 7)
theorem t200991_ok : checkTreeNode 11 72 13 [3,1,12,5,6,8,10,0,7,2] [] [] t200991 = true := by
  decide +kernel
def t200990 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2)] [])
theorem t200990_ok : checkTreeNode 11 72 13 [3,1,0,5,6,8,10,0,7,2] [12] [] t200990 = true := by
  decide +kernel
def t200989 : CertTree := (.branch false t216745 [(2,t216746)])
theorem t200989_ok : checkTreeNode 11 72 13 [3,1,0,5,6,12,9,7,8,2] [] [] t200989 = true := by
  dsimp only [t200989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216745_ok,t216746_ok]
  decide +kernel
def t200988 : CertTree := (.conflictDup 2 4 7 10)
theorem t200988_ok : checkTreeNode 11 72 13 [3,1,12,5,6,0,9,7,8,2] [] [] t200988 = true := by
  decide +kernel
def t200987 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t200987_ok : checkTreeNode 11 72 13 [3,1,0,5,6,0,9,7,8,2] [12] [] t200987 = true := by
  decide +kernel
def t200986 : CertTree := (.conflictDup 5 7 7 10)
theorem t200986_ok : checkTreeNode 11 72 13 [3,1,0,5,6,12,7,9,8,2] [] [] t200986 = true := by
  decide +kernel
def t200985 : CertTree := (.conflictDup 2 4 7 9)
theorem t200985_ok : checkTreeNode 11 72 13 [3,1,12,5,6,0,7,9,8,2] [] [] t200985 = true := by
  decide +kernel
def t200984 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t200984_ok : checkTreeNode 11 72 13 [3,1,0,5,6,0,7,9,8,2] [12] [] t200984 = true := by
  decide +kernel
def t200983 : CertTree := (.conflictDup 4 7 7 10)
theorem t200983_ok : checkTreeNode 11 72 13 [3,1,0,5,6,9,7,12,8,2] [] [] t200983 = true := by
  decide +kernel
def t200982 : CertTree := (.conflictDup 0 3 5 7)
theorem t200982_ok : checkTreeNode 11 72 13 [3,1,12,5,6,9,7,0,8,2] [] [] t200982 = true := by
  decide +kernel
def t200981 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t200981_ok : checkTreeNode 11 72 13 [3,1,0,5,6,9,7,0,8,2] [12] [] t200981 = true := by
  decide +kernel
def t200980 : CertTree := (.conflictDup 5 7 7 10)
theorem t200980_ok : checkTreeNode 11 72 13 [3,1,0,5,6,7,12,9,8,2] [] [] t200980 = true := by
  decide +kernel
def t200979 : CertTree := (.conflictDup 2 4 7 9)
theorem t200979_ok : checkTreeNode 11 72 13 [3,1,12,5,6,7,0,9,8,2] [] [] t200979 = true := by
  decide +kernel
def t200978 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t200978_ok : checkTreeNode 11 72 13 [3,1,0,5,6,7,0,9,8,2] [12] [] t200978 = true := by
  decide +kernel
def t200977 : CertTree := (.conflictDup 4 7 7 10)
theorem t200977_ok : checkTreeNode 11 72 13 [3,1,0,5,6,7,9,12,8,2] [] [] t200977 = true := by
  decide +kernel
def t200976 : CertTree := (.conflictDup 0 3 5 7)
theorem t200976_ok : checkTreeNode 11 72 13 [3,1,12,5,6,7,9,0,8,2] [] [] t200976 = true := by
  decide +kernel
def t200975 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t200975_ok : checkTreeNode 11 72 13 [3,1,0,5,6,7,9,0,8,2] [12] [] t200975 = true := by
  decide +kernel
def t200974 : CertTree := (.conflictDup 4 7 7 10)
theorem t200974_ok : checkTreeNode 11 72 13 [8,1,0,11,7,6,4,12,2,3] [] [] t200974 = true := by
  decide +kernel
def t200973 : CertTree := (.conflictDup 1 3 4 6)
theorem t200973_ok : checkTreeNode 11 72 13 [8,1,12,11,7,6,4,0,2,3] [] [] t200973 = true := by
  decide +kernel
def t200972 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200972_ok : checkTreeNode 11 72 13 [8,1,0,11,7,6,4,0,2,3] [12] [] t200972 = true := by
  decide +kernel
def t200971 : CertTree := (.advance 4 6 t216744)
theorem t200971_ok : checkTreeNode 11 72 13 [8,1,11,0,7,6,4,0,2,3] [] [] t200971 = true := by
  dsimp only [t200971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216744_ok]
  decide +kernel
def t200970 : CertTree := (.conflictDup 4 6 7 10)
theorem t200970_ok : checkTreeNode 11 72 13 [8,1,0,7,11,6,4,12,2,3] [] [] t200970 = true := by
  decide +kernel
def t200969 : CertTree := (.conflictDup 0 3 4 7)
theorem t200969_ok : checkTreeNode 11 72 13 [8,1,12,7,11,6,4,0,2,3] [] [] t200969 = true := by
  decide +kernel
def t200968 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200968_ok : checkTreeNode 11 72 13 [8,1,0,7,11,6,4,0,2,3] [12] [] t200968 = true := by
  decide +kernel
def t200967 : CertTree := (.branch false t216741 [(4,t216742),(7,t216743)])
theorem t200967_ok : checkTreeNode 11 72 13 [8,1,11,7,0,6,4,0,2,3] [] [] t200967 = true := by
  dsimp only [t200967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216741_ok,t216742_ok,t216743_ok]
  decide +kernel
def t200966 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t200966_ok : checkTreeNode 11 72 13 [7,1,0,11,9,6,4,12,2,3] [] [] t200966 = true := by
  decide +kernel
def t200965 : CertTree := (.conflictDup 0 3 3 5)
theorem t200965_ok : checkTreeNode 11 72 13 [7,1,12,11,9,6,4,0,2,3] [] [] t200965 = true := by
  decide +kernel
def t200964 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200964_ok : checkTreeNode 11 72 13 [7,1,0,11,9,6,4,0,2,3] [12] [] t200964 = true := by
  decide +kernel
def t200963 : CertTree := (.conflictDup 4 6 7 10)
theorem t200963_ok : checkTreeNode 11 72 13 [7,1,0,9,11,6,4,12,2,3] [] [] t200963 = true := by
  decide +kernel
def t200962 : CertTree := (.conflictDup 2 4 4 7)
theorem t200962_ok : checkTreeNode 11 72 13 [7,1,12,9,11,6,4,0,2,3] [] [] t200962 = true := by
  decide +kernel
def t200961 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200961_ok : checkTreeNode 11 72 13 [7,1,0,9,11,6,4,0,2,3] [12] [] t200961 = true := by
  decide +kernel
def t200960 : CertTree := (.branch false t216738 [(4,t216739),(7,t216740)])
theorem t200960_ok : checkTreeNode 11 72 13 [7,1,11,9,0,6,4,0,2,3] [] [] t200960 = true := by
  dsimp only [t200960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216738_ok,t216739_ok,t216740_ok]
  decide +kernel
def t200959 : CertTree := (.conflictDup 4 7 7 10)
theorem t200959_ok : checkTreeNode 11 72 13 [8,1,0,10,6,7,4,12,2,3] [] [] t200959 = true := by
  decide +kernel
def t200958 : CertTree := (.conflictDup 1 3 4 6)
theorem t200958_ok : checkTreeNode 11 72 13 [8,1,12,10,6,7,4,0,2,3] [] [] t200958 = true := by
  decide +kernel
def t200957 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200957_ok : checkTreeNode 11 72 13 [8,1,0,10,6,7,4,0,2,3] [12] [] t200957 = true := by
  decide +kernel
def t200956 : CertTree := (.conflictDup 0 3 6 9)
theorem t200956_ok : checkTreeNode 11 72 13 [10,1,7,0,6,9,4,12,2,3] [] [] t200956 = true := by
  decide +kernel
def t200955 : CertTree := (.conflictDup 2 4 4 7)
theorem t200955_ok : checkTreeNode 11 72 13 [10,1,7,12,6,9,4,0,2,3] [] [] t200955 = true := by
  decide +kernel
def t200954 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200954_ok : checkTreeNode 11 72 13 [10,1,7,0,6,9,4,0,2,3] [12] [] t200954 = true := by
  decide +kernel
def t200953 : CertTree := (.conflictDup 0 3 6 9)
theorem t200953_ok : checkTreeNode 11 72 13 [7,1,10,0,6,9,4,12,2,3] [] [] t200953 = true := by
  decide +kernel
def t200952 : CertTree := (.conflictDup 0 3 3 5)
theorem t200952_ok : checkTreeNode 11 72 13 [7,1,10,12,6,9,4,0,2,3] [] [] t200952 = true := by
  decide +kernel
def t200951 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200951_ok : checkTreeNode 11 72 13 [7,1,10,0,6,9,4,0,2,3] [12] [] t200951 = true := by
  decide +kernel
def t200950 : CertTree := (.conflictDup 0 3 6 9)
theorem t200950_ok : checkTreeNode 11 72 13 [7,1,10,9,6,0,4,12,2,3] [] [] t200950 = true := by
  decide +kernel
def t200949 : CertTree := (.conflictDup 0 3 4 6)
theorem t200949_ok : checkTreeNode 11 72 13 [7,1,10,9,6,12,4,0,2,3] [] [] t200949 = true := by
  decide +kernel
def t200948 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200948_ok : checkTreeNode 11 72 13 [7,1,10,9,6,0,4,0,2,3] [12] [] t200948 = true := by
  decide +kernel
def t174359 : CertTree := (.branch false t201002 [(2,t201003),(5,t201004)])
theorem t174359_ok : checkTreeNode 11 72 12 [3,1,0,5,6,0,10,8,7,2] [] [] t174359 = true := by
  dsimp only [t174359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201002_ok,t201003_ok,t201004_ok]
  decide +kernel
def t174358 : CertTree := (.branch false t200999 [(2,t201000),(6,t201001)])
theorem t174358_ok : checkTreeNode 11 72 12 [3,1,0,5,6,10,0,8,7,2] [] [] t174358 = true := by
  dsimp only [t174358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200999_ok,t201000_ok,t201001_ok]
  decide +kernel
def t174357 : CertTree := (.branch false t200996 [(2,t200997),(5,t200998)])
theorem t174357_ok : checkTreeNode 11 72 12 [3,1,0,5,6,0,8,10,7,2] [] [] t174357 = true := by
  dsimp only [t174357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200996_ok,t200997_ok,t200998_ok]
  decide +kernel
def t174356 : CertTree := (.branch false t200993 [(2,t200994),(7,t200995)])
theorem t174356_ok : checkTreeNode 11 72 12 [3,1,0,5,6,10,8,0,7,2] [] [] t174356 = true := by
  dsimp only [t174356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200993_ok,t200994_ok,t200995_ok]
  decide +kernel
def t174355 : CertTree := (.branch false t200990 [(2,t200991),(7,t200992)])
theorem t174355_ok : checkTreeNode 11 72 12 [3,1,0,5,6,8,10,0,7,2] [] [] t174355 = true := by
  dsimp only [t174355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200990_ok,t200991_ok,t200992_ok]
  decide +kernel
def t174354 : CertTree := (.branch false t200987 [(2,t200988),(5,t200989)])
theorem t174354_ok : checkTreeNode 11 72 12 [3,1,0,5,6,0,9,7,8,2] [] [] t174354 = true := by
  dsimp only [t174354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200987_ok,t200988_ok,t200989_ok]
  decide +kernel
def t174353 : CertTree := (.branch false t200984 [(2,t200985),(5,t200986)])
theorem t174353_ok : checkTreeNode 11 72 12 [3,1,0,5,6,0,7,9,8,2] [] [] t174353 = true := by
  dsimp only [t174353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200984_ok,t200985_ok,t200986_ok]
  decide +kernel
def t174352 : CertTree := (.branch false t200981 [(2,t200982),(7,t200983)])
theorem t174352_ok : checkTreeNode 11 72 12 [3,1,0,5,6,9,7,0,8,2] [] [] t174352 = true := by
  dsimp only [t174352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200981_ok,t200982_ok,t200983_ok]
  decide +kernel
def t174351 : CertTree := (.branch false t200978 [(2,t200979),(6,t200980)])
theorem t174351_ok : checkTreeNode 11 72 12 [3,1,0,5,6,7,0,9,8,2] [] [] t174351 = true := by
  dsimp only [t174351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200978_ok,t200979_ok,t200980_ok]
  decide +kernel
def t174350 : CertTree := (.branch false t200975 [(2,t200976),(7,t200977)])
theorem t174350_ok : checkTreeNode 11 72 12 [3,1,0,5,6,7,9,0,8,2] [] [] t174350 = true := by
  dsimp only [t174350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200975_ok,t200976_ok,t200977_ok]
  decide +kernel
def t174349 : CertTree := (.conflictDup 4 6 7 9)
theorem t174349_ok : checkTreeNode 11 72 12 [8,1,0,0,7,6,4,11,2,3] [] [] t174349 = true := by
  decide +kernel
def t174348 : CertTree := (.branch false t200972 [(2,t200973),(7,t200974)])
theorem t174348_ok : checkTreeNode 11 72 12 [8,1,0,11,7,6,4,0,2,3] [] [] t174348 = true := by
  dsimp only [t174348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200972_ok,t200973_ok,t200974_ok]
  decide +kernel
def t174347 : CertTree := (.advance 1 3 t200971)
theorem t174347_ok : checkTreeNode 11 72 12 [8,1,11,0,7,6,4,0,2,3] [] [] t174347 = true := by
  dsimp only [t174347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200971_ok]
  decide +kernel
def t174346 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174346_ok : checkTreeNode 11 72 12 [8,1,0,0,7,6,4,0,2,3] [11] [] t174346 = true := by
  decide +kernel
def t174345 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174345_ok : checkTreeNode 11 72 12 [8,1,0,7,0,6,4,11,2,3] [] [] t174345 = true := by
  decide +kernel
def t174344 : CertTree := (.branch false t200968 [(2,t200969),(7,t200970)])
theorem t174344_ok : checkTreeNode 11 72 12 [8,1,0,7,11,6,4,0,2,3] [] [] t174344 = true := by
  dsimp only [t174344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200968_ok,t200969_ok,t200970_ok]
  decide +kernel
def t174343 : CertTree := (.advance 1 3 t200967)
theorem t174343_ok : checkTreeNode 11 72 12 [8,1,11,7,0,6,4,0,2,3] [] [] t174343 = true := by
  dsimp only [t174343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200967_ok]
  decide +kernel
def t174342 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174342_ok : checkTreeNode 11 72 12 [8,1,0,7,0,6,4,0,2,3] [11] [] t174342 = true := by
  decide +kernel
def t174341 : CertTree := (.conflictDup 4 6 6 8)
theorem t174341_ok : checkTreeNode 11 72 12 [7,1,0,0,9,6,4,11,2,3] [] [] t174341 = true := by
  decide +kernel
def t174340 : CertTree := (.branch false t200964 [(2,t200965),(7,t200966)])
theorem t174340_ok : checkTreeNode 11 72 12 [7,1,0,11,9,6,4,0,2,3] [] [] t174340 = true := by
  dsimp only [t174340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200964_ok,t200965_ok,t200966_ok]
  decide +kernel
def t174339 : CertTree := (.conflictDup 0 3 4 7)
theorem t174339_ok : checkTreeNode 11 72 12 [7,1,11,0,9,6,4,0,2,3] [] [] t174339 = true := by
  decide +kernel
def t174338 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174338_ok : checkTreeNode 11 72 12 [7,1,0,0,9,6,4,0,2,3] [11] [] t174338 = true := by
  decide +kernel
def t174337 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174337_ok : checkTreeNode 11 72 12 [7,1,0,9,0,6,4,11,2,3] [] [] t174337 = true := by
  decide +kernel
def t174336 : CertTree := (.branch false t200961 [(2,t200962),(7,t200963)])
theorem t174336_ok : checkTreeNode 11 72 12 [7,1,0,9,11,6,4,0,2,3] [] [] t174336 = true := by
  dsimp only [t174336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200961_ok,t200962_ok,t200963_ok]
  decide +kernel
def t174335 : CertTree := (.advance 1 3 t200960)
theorem t174335_ok : checkTreeNode 11 72 12 [7,1,11,9,0,6,4,0,2,3] [] [] t174335 = true := by
  dsimp only [t174335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200960_ok]
  decide +kernel
def t174334 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174334_ok : checkTreeNode 11 72 12 [7,1,0,9,0,6,4,0,2,3] [11] [] t174334 = true := by
  decide +kernel
def t174333 : CertTree := (.branch false t200957 [(2,t200958),(7,t200959)])
theorem t174333_ok : checkTreeNode 11 72 12 [8,1,0,10,6,7,4,0,2,3] [] [] t174333 = true := by
  dsimp only [t174333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200957_ok,t200958_ok,t200959_ok]
  decide +kernel
def t174332 : CertTree := (.conflictDup 3 5 7 9)
theorem t174332_ok : checkTreeNode 11 72 12 [9,1,0,7,6,8,4,11,2,3] [] [] t174332 = true := by
  decide +kernel
def t174331 : CertTree := (.conflictDup 1 3 5 7)
theorem t174331_ok : checkTreeNode 11 72 12 [9,1,11,7,6,8,4,0,2,3] [] [] t174331 = true := by
  decide +kernel
def t174330 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174330_ok : checkTreeNode 11 72 12 [9,1,0,7,6,8,4,0,2,3] [11] [] t174330 = true := by
  decide +kernel
def t174329 : CertTree := (.conflictDup 4 6 7 10)
theorem t174329_ok : checkTreeNode 11 72 12 [8,1,0,7,6,10,4,11,2,3] [] [] t174329 = true := by
  decide +kernel
def t174328 : CertTree := (.conflictDup 0 3 4 7)
theorem t174328_ok : checkTreeNode 11 72 12 [8,1,11,7,6,10,4,0,2,3] [] [] t174328 = true := by
  decide +kernel
def t174327 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174327_ok : checkTreeNode 11 72 12 [8,1,0,7,6,10,4,0,2,3] [11] [] t174327 = true := by
  decide +kernel
def t174326 : CertTree := (.branch false t200954 [(3,t200955),(7,t200956)])
theorem t174326_ok : checkTreeNode 11 72 12 [10,1,7,0,6,9,4,0,2,3] [] [] t174326 = true := by
  dsimp only [t174326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200954_ok,t200955_ok,t200956_ok]
  decide +kernel
def t174325 : CertTree := (.conflictDup 0 3 6 9)
theorem t174325_ok : checkTreeNode 11 72 12 [9,1,7,0,6,0,4,11,2,3] [] [] t174325 = true := by
  decide +kernel
def t174324 : CertTree := (.conflictDup 0 3 4 6)
theorem t174324_ok : checkTreeNode 11 72 12 [9,1,7,0,6,11,4,0,2,3] [] [] t174324 = true := by
  decide +kernel
def t174323 : CertTree := (.conflictDup 0 3 3 5)
theorem t174323_ok : checkTreeNode 11 72 12 [9,1,7,11,6,0,4,0,2,3] [] [] t174323 = true := by
  decide +kernel
def t174322 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t174322_ok : checkTreeNode 11 72 12 [9,1,7,0,6,0,4,0,2,3] [11] [] t174322 = true := by
  decide +kernel
def t174321 : CertTree := (.conflictDup 3 5 7 10)
theorem t174321_ok : checkTreeNode 11 72 12 [7,1,0,10,6,9,4,11,2,3] [] [] t174321 = true := by
  decide +kernel
def t174320 : CertTree := (.conflictDup 0 3 4 7)
theorem t174320_ok : checkTreeNode 11 72 12 [7,1,11,10,6,9,4,0,2,3] [] [] t174320 = true := by
  decide +kernel
def t174319 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174319_ok : checkTreeNode 11 72 12 [7,1,0,10,6,9,4,0,2,3] [11] [] t174319 = true := by
  decide +kernel
def t174318 : CertTree := (.branch false t200951 [(3,t200952),(7,t200953)])
theorem t174318_ok : checkTreeNode 11 72 12 [7,1,10,0,6,9,4,0,2,3] [] [] t174318 = true := by
  dsimp only [t174318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200951_ok,t200952_ok,t200953_ok]
  decide +kernel
def t174317 : CertTree := (.conflictDup 4 6 7 10)
theorem t174317_ok : checkTreeNode 11 72 12 [7,1,0,9,6,10,4,11,2,3] [] [] t174317 = true := by
  decide +kernel
def t174316 : CertTree := (.conflictDup 2 4 4 7)
theorem t174316_ok : checkTreeNode 11 72 12 [7,1,11,9,6,10,4,0,2,3] [] [] t174316 = true := by
  decide +kernel
def t174315 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174315_ok : checkTreeNode 11 72 12 [7,1,0,9,6,10,4,0,2,3] [11] [] t174315 = true := by
  decide +kernel
def t174314 : CertTree := (.branch false t200948 [(5,t200949),(7,t200950)])
theorem t174314_ok : checkTreeNode 11 72 12 [7,1,10,9,6,0,4,0,2,3] [] [] t174314 = true := by
  dsimp only [t174314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200948_ok,t200949_ok,t200950_ok]
  decide +kernel
def t174313 : CertTree := (.conflictDup 0 3 6 9)
theorem t174313_ok : checkTreeNode 11 72 12 [7,1,9,0,6,0,4,11,2,3] [] [] t174313 = true := by
  decide +kernel
def t174312 : CertTree := (.conflictDup 0 3 4 6)
theorem t174312_ok : checkTreeNode 11 72 12 [7,1,9,0,6,11,4,0,2,3] [] [] t174312 = true := by
  decide +kernel
def t174311 : CertTree := (.conflictDup 0 3 3 5)
theorem t174311_ok : checkTreeNode 11 72 12 [7,1,9,11,6,0,4,0,2,3] [] [] t174311 = true := by
  decide +kernel
def t174310 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t174310_ok : checkTreeNode 11 72 12 [7,1,9,0,6,0,4,0,2,3] [11] [] t174310 = true := by
  decide +kernel
def t139595 : CertTree := (.advance 3 5 t174359)
theorem t139595_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,10,8,7,2] [] [] t139595 = true := by
  dsimp only [t139595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174359_ok]
  decide +kernel
def t139594 : CertTree := (.advance 3 5 t174358)
theorem t139594_ok : checkTreeNode 11 72 11 [3,1,0,5,6,10,0,8,7,2] [] [] t139594 = true := by
  dsimp only [t139594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174358_ok]
  decide +kernel
def t139593 : CertTree := (.conflictDup 2 4 7 9)
theorem t139593_ok : checkTreeNode 11 72 11 [3,1,10,5,6,0,0,8,7,2] [] [] t139593 = true := by
  decide +kernel
def t139592 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t139592_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,0,8,7,2] [10] [] t139592 = true := by
  decide +kernel
def t139591 : CertTree := (.advance 3 5 t174357)
theorem t139591_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,8,10,7,2] [] [] t139591 = true := by
  dsimp only [t139591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174357_ok]
  decide +kernel
def t139590 : CertTree := (.advance 3 5 t174356)
theorem t139590_ok : checkTreeNode 11 72 11 [3,1,0,5,6,10,8,0,7,2] [] [] t139590 = true := by
  dsimp only [t139590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174356_ok]
  decide +kernel
def t139589 : CertTree := (.conflictDup 1 3 3 5)
theorem t139589_ok : checkTreeNode 11 72 11 [3,1,10,5,6,0,8,0,7,2] [] [] t139589 = true := by
  decide +kernel
def t139588 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t139588_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,8,0,7,2] [10] [] t139588 = true := by
  decide +kernel
def t139587 : CertTree := (.conflictDup 3 6 7 10)
theorem t139587_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,0,10,7,2] [] [] t139587 = true := by
  decide +kernel
def t139586 : CertTree := (.advance 3 5 t174355)
theorem t139586_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,10,0,7,2] [] [] t139586 = true := by
  dsimp only [t139586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174355_ok]
  decide +kernel
def t139585 : CertTree := (.conflictDup 0 3 4 6)
theorem t139585_ok : checkTreeNode 11 72 11 [3,1,10,5,6,8,0,0,7,2] [] [] t139585 = true := by
  decide +kernel
def t139584 : CertTree := (.dual 8 [(1,p 0x1544739839ca2c518820c2),(4,p 0x2239ce)] [])
theorem t139584_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,0,0,7,2] [10] [] t139584 = true := by
  decide +kernel
def t139583 : CertTree := (.advance 3 5 t174354)
theorem t139583_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,9,7,8,2] [] [] t139583 = true := by
  dsimp only [t139583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174354_ok]
  decide +kernel
def t139582 : CertTree := (.conflictDup 3 6 7 10)
theorem t139582_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,9,7,10,2] [] [] t139582 = true := by
  decide +kernel
def t139581 : CertTree := (.conflictDup 1 4 6 8)
theorem t139581_ok : checkTreeNode 11 72 11 [3,1,10,5,6,8,9,7,0,2] [] [] t139581 = true := by
  decide +kernel
def t139580 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139580_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,9,7,0,2] [10] [] t139580 = true := by
  decide +kernel
def t139579 : CertTree := (.advance 3 5 t174353)
theorem t139579_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,7,9,8,2] [] [] t139579 = true := by
  dsimp only [t139579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174353_ok]
  decide +kernel
def t139578 : CertTree := (.advance 3 5 t174352)
theorem t139578_ok : checkTreeNode 11 72 11 [3,1,0,5,6,9,7,0,8,2] [] [] t139578 = true := by
  dsimp only [t139578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174352_ok]
  decide +kernel
def t139577 : CertTree := (.conflictDup 4 7 7 10)
theorem t139577_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,7,9,10,2] [] [] t139577 = true := by
  decide +kernel
def t139576 : CertTree := (.conflictDup 1 4 6 8)
theorem t139576_ok : checkTreeNode 11 72 11 [3,1,10,5,6,8,7,9,0,2] [] [] t139576 = true := by
  decide +kernel
def t139575 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139575_ok : checkTreeNode 11 72 11 [3,1,0,5,6,8,7,9,0,2] [10] [] t139575 = true := by
  decide +kernel
def t139574 : CertTree := (.advance 3 5 t174351)
theorem t139574_ok : checkTreeNode 11 72 11 [3,1,0,5,6,7,0,9,8,2] [] [] t139574 = true := by
  dsimp only [t139574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174351_ok]
  decide +kernel
def t139573 : CertTree := (.advance 3 5 t174350)
theorem t139573_ok : checkTreeNode 11 72 11 [3,1,0,5,6,7,9,0,8,2] [] [] t139573 = true := by
  dsimp only [t139573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174350_ok]
  decide +kernel
def t139572 : CertTree := (.conflictDup 3 6 7 9)
theorem t139572_ok : checkTreeNode 11 72 11 [3,1,0,5,6,7,9,8,10,2] [] [] t139572 = true := by
  decide +kernel
def t139571 : CertTree := (.conflictDup 1 4 5 7)
theorem t139571_ok : checkTreeNode 11 72 11 [3,1,10,5,6,7,9,8,0,2] [] [] t139571 = true := by
  decide +kernel
def t139570 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139570_ok : checkTreeNode 11 72 11 [3,1,0,5,6,7,9,8,0,2] [10] [] t139570 = true := by
  decide +kernel
def t139569 : CertTree := (.conflictDup 4 7 7 10)
theorem t139569_ok : checkTreeNode 11 72 11 [3,1,0,5,6,7,8,9,10,2] [] [] t139569 = true := by
  decide +kernel
def t139568 : CertTree := (.conflictDup 2 4 5 7)
theorem t139568_ok : checkTreeNode 11 72 11 [3,1,10,5,6,7,8,9,0,2] [] [] t139568 = true := by
  decide +kernel
def t139567 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139567_ok : checkTreeNode 11 72 11 [3,1,0,5,6,7,8,9,0,2] [10] [] t139567 = true := by
  decide +kernel
def t139566 : CertTree := (.branch false t174346 [(2,t174347),(3,t174348),(7,t174349)])
theorem t139566_ok : checkTreeNode 11 72 11 [8,1,0,0,7,6,4,0,2,3] [] [] t139566 = true := by
  dsimp only [t139566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174346_ok,t174347_ok,t174348_ok,t174349_ok]
  decide +kernel
def t139565 : CertTree := (.branch false t174342 [(2,t174343),(4,t174344),(7,t174345)])
theorem t139565_ok : checkTreeNode 11 72 11 [8,1,0,7,0,6,4,0,2,3] [] [] t139565 = true := by
  dsimp only [t139565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174342_ok,t174343_ok,t174344_ok,t174345_ok]
  decide +kernel
def t139564 : CertTree := (.branch false t174338 [(2,t174339),(3,t174340),(7,t174341)])
theorem t139564_ok : checkTreeNode 11 72 11 [7,1,0,0,9,6,4,0,2,3] [] [] t139564 = true := by
  dsimp only [t139564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174338_ok,t174339_ok,t174340_ok,t174341_ok]
  decide +kernel
def t139563 : CertTree := (.branch false t174334 [(2,t174335),(4,t174336),(7,t174337)])
theorem t139563_ok : checkTreeNode 11 72 11 [7,1,0,9,0,6,4,0,2,3] [] [] t139563 = true := by
  dsimp only [t139563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174334_ok,t174335_ok,t174336_ok,t174337_ok]
  decide +kernel
def t139562 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t139562_ok : checkTreeNode 11 72 11 [8,1,0,0,6,7,4,10,2,3] [] [] t139562 = true := by
  decide +kernel
def t139561 : CertTree := (.advance 5 7 t174333)
theorem t139561_ok : checkTreeNode 11 72 11 [8,1,0,10,6,7,4,0,2,3] [] [] t139561 = true := by
  dsimp only [t139561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174333_ok]
  decide +kernel
def t139560 : CertTree := (.conflictDup 1 3 5 7)
theorem t139560_ok : checkTreeNode 11 72 11 [8,1,10,0,6,7,4,0,2,3] [] [] t139560 = true := by
  decide +kernel
def t139559 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139559_ok : checkTreeNode 11 72 11 [8,1,0,0,6,7,4,0,2,3] [10] [] t139559 = true := by
  decide +kernel
def t139558 : CertTree := (.branch false t174330 [(2,t174331),(7,t174332)])
theorem t139558_ok : checkTreeNode 11 72 11 [9,1,0,7,6,8,4,0,2,3] [] [] t139558 = true := by
  dsimp only [t139558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174330_ok,t174331_ok,t174332_ok]
  decide +kernel
def t139557 : CertTree := (.dual 2 [(1,p 0x1cc60e18c4)] [])
theorem t139557_ok : checkTreeNode 11 72 11 [8,1,0,7,6,0,4,10,2,3] [] [] t139557 = true := by
  decide +kernel
def t139556 : CertTree := (.branch false t174327 [(2,t174328),(7,t174329)])
theorem t139556_ok : checkTreeNode 11 72 11 [8,1,0,7,6,10,4,0,2,3] [] [] t139556 = true := by
  dsimp only [t139556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174327_ok,t174328_ok,t174329_ok]
  decide +kernel
def t139555 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t139555_ok : checkTreeNode 11 72 11 [8,1,10,7,6,0,4,0,2,3] [] [] t139555 = true := by
  decide +kernel
def t139554 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139554_ok : checkTreeNode 11 72 11 [8,1,0,7,6,0,4,0,2,3] [10] [] t139554 = true := by
  decide +kernel
def t139553 : CertTree := (.conflictDup 4 6 7 10)
theorem t139553_ok : checkTreeNode 11 72 11 [0,1,7,0,6,9,4,10,2,3] [] [] t139553 = true := by
  decide +kernel
def t139552 : CertTree := (.dual 30 [(1,p 0x2a520e290610828b),(2,p 0x152907108309),(2,p 0x148407),(1,p 0x5),(9,p 0x3)] [])
theorem t139552_ok : checkTreeNode 11 72 11 [0,1,7,10,6,9,4,0,2,3] [] [] t139552 = true := by
  decide +kernel
def t139551 : CertTree := (.advance 0 2 t174326)
theorem t139551_ok : checkTreeNode 11 72 11 [10,1,7,0,6,9,4,0,2,3] [] [] t139551 = true := by
  dsimp only [t139551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174326_ok]
  decide +kernel
def t139550 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t139550_ok : checkTreeNode 11 72 11 [0,1,7,0,6,9,4,0,2,3] [10] [] t139550 = true := by
  decide +kernel
def t139549 : CertTree := (.branch false t174322 [(3,t174323),(5,t174324),(7,t174325)])
theorem t139549_ok : checkTreeNode 11 72 11 [9,1,7,0,6,0,4,0,2,3] [] [] t139549 = true := by
  dsimp only [t139549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174322_ok,t174323_ok,t174324_ok,t174325_ok]
  decide +kernel
def t139548 : CertTree := (.conflictDup 4 6 7 10)
theorem t139548_ok : checkTreeNode 11 72 11 [7,1,0,0,6,9,4,10,2,3] [] [] t139548 = true := by
  decide +kernel
def t139547 : CertTree := (.branch false t174319 [(2,t174320),(7,t174321)])
theorem t139547_ok : checkTreeNode 11 72 11 [7,1,0,10,6,9,4,0,2,3] [] [] t139547 = true := by
  dsimp only [t139547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174319_ok,t174320_ok,t174321_ok]
  decide +kernel
def t139546 : CertTree := (.advance 1 3 t174318)
theorem t139546_ok : checkTreeNode 11 72 11 [7,1,10,0,6,9,4,0,2,3] [] [] t139546 = true := by
  dsimp only [t139546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174318_ok]
  decide +kernel
def t139545 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139545_ok : checkTreeNode 11 72 11 [7,1,0,0,6,9,4,0,2,3] [10] [] t139545 = true := by
  decide +kernel
def t139544 : CertTree := (.conflictDup 3 5 7 10)
theorem t139544_ok : checkTreeNode 11 72 11 [7,1,0,9,6,0,4,10,2,3] [] [] t139544 = true := by
  decide +kernel
def t139543 : CertTree := (.branch false t174315 [(2,t174316),(7,t174317)])
theorem t139543_ok : checkTreeNode 11 72 11 [7,1,0,9,6,10,4,0,2,3] [] [] t139543 = true := by
  dsimp only [t139543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174315_ok,t174316_ok,t174317_ok]
  decide +kernel
def t139542 : CertTree := (.advance 1 3 t174314)
theorem t139542_ok : checkTreeNode 11 72 11 [7,1,10,9,6,0,4,0,2,3] [] [] t139542 = true := by
  dsimp only [t139542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174314_ok]
  decide +kernel
def t139541 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139541_ok : checkTreeNode 11 72 11 [7,1,0,9,6,0,4,0,2,3] [10] [] t139541 = true := by
  decide +kernel
def t139540 : CertTree := (.branch false t174310 [(3,t174311),(5,t174312),(7,t174313)])
theorem t139540_ok : checkTreeNode 11 72 11 [7,1,9,0,6,0,4,0,2,3] [] [] t139540 = true := by
  dsimp only [t139540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174310_ok,t174311_ok,t174312_ok,t174313_ok]
  decide +kernel
def t100485 : CertTree := (.branch false t139592 [(2,t139593),(5,t139594),(6,t139595)])
theorem t100485_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,0,8,7,2] [] [] t100485 = true := by
  dsimp only [t100485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139592_ok,t139593_ok,t139594_ok,t139595_ok]
  decide +kernel
def t100484 : CertTree := (.branch false t139588 [(2,t139589),(5,t139590),(7,t139591)])
theorem t100484_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,8,0,7,2] [] [] t100484 = true := by
  dsimp only [t100484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139588_ok,t139589_ok,t139590_ok,t139591_ok]
  decide +kernel
def t100483 : CertTree := (.branch false t139584 [(2,t139585),(6,t139586),(7,t139587)])
theorem t100483_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,0,0,7,2] [] [] t100483 = true := by
  dsimp only [t100483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139584_ok,t139585_ok,t139586_ok,t139587_ok]
  decide +kernel
def t100482 : CertTree := (.advance 8 10 t139583)
theorem t100482_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,9,7,8,2] [] [] t100482 = true := by
  dsimp only [t100482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139583_ok]
  decide +kernel
def t100481 : CertTree := (.conflictDup 4 6 7 9)
theorem t100481_ok : checkTreeNode 11 72 10 [3,1,0,5,6,9,0,7,8,2] [] [] t100481 = true := by
  decide +kernel
def t100480 : CertTree := (.conflictDup 1 3 8 10)
theorem t100480_ok : checkTreeNode 11 72 10 [3,1,9,5,6,0,0,7,8,2] [] [] t100480 = true := by
  decide +kernel
def t100479 : CertTree := (.dual 2 [(1,p 0xf18c60e18c4),(1,p 0x1e318c)] [])
theorem t100479_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,0,7,8,2] [9] [] t100479 = true := by
  decide +kernel
def t100478 : CertTree := (.conflictDup 3 5 8 10)
theorem t100478_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,8,7,9,2] [] [] t100478 = true := by
  decide +kernel
def t100477 : CertTree := (.conflictDup 4 6 6 8)
theorem t100477_ok : checkTreeNode 11 72 10 [3,1,0,5,6,9,8,7,0,2] [] [] t100477 = true := by
  decide +kernel
def t100476 : CertTree := (.conflictDup 1 4 6 8)
theorem t100476_ok : checkTreeNode 11 72 10 [3,1,9,5,6,0,8,7,0,2] [] [] t100476 = true := by
  decide +kernel
def t100475 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t100475_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,8,7,0,2] [9] [] t100475 = true := by
  decide +kernel
def t100474 : CertTree := (.conflictDup 3 5 8 10)
theorem t100474_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,0,7,9,2] [] [] t100474 = true := by
  decide +kernel
def t100473 : CertTree := (.branch false t139580 [(2,t139581),(8,t139582)])
theorem t100473_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,9,7,0,2] [] [] t100473 = true := by
  dsimp only [t100473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139580_ok,t139581_ok,t139582_ok]
  decide +kernel
def t100472 : CertTree := (.conflictDup 2 4 4 6)
theorem t100472_ok : checkTreeNode 11 72 10 [3,1,9,5,6,8,0,7,0,2] [] [] t100472 = true := by
  decide +kernel
def t100471 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t100471_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,0,7,0,2] [9] [] t100471 = true := by
  decide +kernel
def t100470 : CertTree := (.advance 8 10 t139579)
theorem t100470_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,7,9,8,2] [] [] t100470 = true := by
  dsimp only [t100470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139579_ok]
  decide +kernel
def t100469 : CertTree := (.advance 8 10 t139578)
theorem t100469_ok : checkTreeNode 11 72 10 [3,1,0,5,6,9,7,0,8,2] [] [] t100469 = true := by
  dsimp only [t100469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139578_ok]
  decide +kernel
def t100468 : CertTree := (.conflictDup 1 3 8 10)
theorem t100468_ok : checkTreeNode 11 72 10 [3,1,9,5,6,0,7,0,8,2] [] [] t100468 = true := by
  decide +kernel
def t100467 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t100467_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,7,0,8,2] [9] [] t100467 = true := by
  decide +kernel
def t100466 : CertTree := (.conflictDup 3 5 8 10)
theorem t100466_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,7,8,9,2] [] [] t100466 = true := by
  decide +kernel
def t100465 : CertTree := (.conflictDup 4 6 6 8)
theorem t100465_ok : checkTreeNode 11 72 10 [3,1,0,5,6,9,7,8,0,2] [] [] t100465 = true := by
  decide +kernel
def t100464 : CertTree := (.conflictDup 1 4 6 8)
theorem t100464_ok : checkTreeNode 11 72 10 [3,1,9,5,6,0,7,8,0,2] [] [] t100464 = true := by
  decide +kernel
def t100463 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t100463_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,7,8,0,2] [9] [] t100463 = true := by
  decide +kernel
def t100462 : CertTree := (.conflictDup 3 5 8 10)
theorem t100462_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,7,0,9,2] [] [] t100462 = true := by
  decide +kernel
def t100461 : CertTree := (.branch false t139575 [(2,t139576),(8,t139577)])
theorem t100461_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,7,9,0,2] [] [] t100461 = true := by
  dsimp only [t100461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139575_ok,t139576_ok,t139577_ok]
  decide +kernel
def t100460 : CertTree := (.conflictDup 1 4 5 7)
theorem t100460_ok : checkTreeNode 11 72 10 [3,1,9,5,6,8,7,0,0,2] [] [] t100460 = true := by
  decide +kernel
def t100459 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t100459_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,7,0,0,2] [9] [] t100459 = true := by
  decide +kernel
def t100458 : CertTree := (.advance 8 10 t139574)
theorem t100458_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,0,9,8,2] [] [] t100458 = true := by
  dsimp only [t100458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139574_ok]
  decide +kernel
def t100457 : CertTree := (.advance 8 10 t139573)
theorem t100457_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,9,0,8,2] [] [] t100457 = true := by
  dsimp only [t100457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139573_ok]
  decide +kernel
def t100456 : CertTree := (.conflictDup 1 3 8 10)
theorem t100456_ok : checkTreeNode 11 72 10 [3,1,9,5,6,7,0,0,8,2] [] [] t100456 = true := by
  decide +kernel
def t100455 : CertTree := (.dual 9998 [(714,p 0x2aa92730939439c834618830c2),(715,p 0x131ce70e18c4),(1428,p 0x2239ce)] [])
theorem t100455_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,0,0,8,2] [9] [] t100455 = true := by
  decide +kernel
def t100454 : CertTree := (.conflictDup 3 5 8 10)
theorem t100454_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,0,8,9,2] [] [] t100454 = true := by
  decide +kernel
def t100453 : CertTree := (.branch false t139570 [(2,t139571),(8,t139572)])
theorem t100453_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,9,8,0,2] [] [] t100453 = true := by
  dsimp only [t100453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139570_ok,t139571_ok,t139572_ok]
  decide +kernel
def t100452 : CertTree := (.conflictDup 0 3 4 6)
theorem t100452_ok : checkTreeNode 11 72 10 [3,1,9,5,6,7,0,8,0,2] [] [] t100452 = true := by
  decide +kernel
def t100451 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t100451_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,0,8,0,2] [9] [] t100451 = true := by
  decide +kernel
def t100450 : CertTree := (.conflictDup 3 5 8 10)
theorem t100450_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,8,0,9,2] [] [] t100450 = true := by
  decide +kernel
def t100449 : CertTree := (.branch false t139567 [(2,t139568),(8,t139569)])
theorem t100449_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,8,9,0,2] [] [] t100449 = true := by
  dsimp only [t100449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139567_ok,t139568_ok,t139569_ok]
  decide +kernel
def t100448 : CertTree := (.conflictDup 1 4 5 7)
theorem t100448_ok : checkTreeNode 11 72 10 [3,1,9,5,6,7,8,0,0,2] [] [] t100448 = true := by
  decide +kernel
def t100447 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t100447_ok : checkTreeNode 11 72 10 [3,1,0,5,6,7,8,0,0,2] [9] [] t100447 = true := by
  decide +kernel
def t100446 : CertTree := (.advance 5 7 t139566)
theorem t100446_ok : checkTreeNode 11 72 10 [8,1,0,0,7,6,4,0,2,3] [] [] t100446 = true := by
  dsimp only [t100446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139566_ok]
  decide +kernel
def t100445 : CertTree := (.advance 5 7 t139565)
theorem t100445_ok : checkTreeNode 11 72 10 [8,1,0,7,0,6,4,0,2,3] [] [] t100445 = true := by
  dsimp only [t100445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139565_ok]
  decide +kernel
def t100444 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t100444_ok : checkTreeNode 11 72 10 [7,1,0,0,0,6,4,9,2,3] [] [] t100444 = true := by
  decide +kernel
def t100443 : CertTree := (.advance 5 7 t139564)
theorem t100443_ok : checkTreeNode 11 72 10 [7,1,0,0,9,6,4,0,2,3] [] [] t100443 = true := by
  dsimp only [t100443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139564_ok]
  decide +kernel
def t100442 : CertTree := (.advance 5 7 t139563)
theorem t100442_ok : checkTreeNode 11 72 10 [7,1,0,9,0,6,4,0,2,3] [] [] t100442 = true := by
  dsimp only [t100442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139563_ok]
  decide +kernel
def t100441 : CertTree := (.conflictDup 1 3 5 7)
theorem t100441_ok : checkTreeNode 11 72 10 [7,1,9,0,0,6,4,0,2,3] [] [] t100441 = true := by
  decide +kernel
def t100440 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t100440_ok : checkTreeNode 11 72 10 [7,1,0,0,0,6,4,0,2,3] [9] [] t100440 = true := by
  decide +kernel
def t100439 : CertTree := (.branch false t139559 [(2,t139560),(3,t139561),(7,t139562)])
theorem t100439_ok : checkTreeNode 11 72 10 [8,1,0,0,6,7,4,0,2,3] [] [] t100439 = true := by
  dsimp only [t100439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139559_ok,t139560_ok,t139561_ok,t139562_ok]
  decide +kernel
def t100438 : CertTree := (.conflictDup 4 6 7 10)
theorem t100438_ok : checkTreeNode 11 72 10 [0,1,0,7,6,8,4,9,2,3] [] [] t100438 = true := by
  decide +kernel
def t100437 : CertTree := (.dual 30 [(1,p 0x2a520e290610828b),(2,p 0x152907108309),(2,p 0x148407),(1,p 0x5),(9,p 0x3)] [])
theorem t100437_ok : checkTreeNode 11 72 10 [0,1,9,7,6,8,4,0,2,3] [] [] t100437 = true := by
  decide +kernel
def t100436 : CertTree := (.advance 0 2 t139558)
theorem t100436_ok : checkTreeNode 11 72 10 [9,1,0,7,6,8,4,0,2,3] [] [] t100436 = true := by
  dsimp only [t100436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139558_ok]
  decide +kernel
def t100435 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t100435_ok : checkTreeNode 11 72 10 [0,1,0,7,6,8,4,0,2,3] [9] [] t100435 = true := by
  decide +kernel
def t100434 : CertTree := (.branch false t139554 [(2,t139555),(5,t139556),(7,t139557)])
theorem t100434_ok : checkTreeNode 11 72 10 [8,1,0,7,6,0,4,0,2,3] [] [] t100434 = true := by
  dsimp only [t100434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139554_ok,t139555_ok,t139556_ok,t139557_ok]
  decide +kernel
def t100433 : CertTree := (.dual 30 [(1,p 0xa90628f18830a410b),(2,p 0x88e628d1483084109),(2,p 0xf18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t100433_ok : checkTreeNode 11 72 10 [0,1,7,0,6,0,4,9,2,3] [] [] t100433 = true := by
  decide +kernel
def t100432 : CertTree := (.branch false t139550 [(0,t139551),(3,t139552),(7,t139553)])
theorem t100432_ok : checkTreeNode 11 72 10 [0,1,7,0,6,9,4,0,2,3] [] [] t100432 = true := by
  dsimp only [t100432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139550_ok,t139551_ok,t139552_ok,t139553_ok]
  decide +kernel
def t100431 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e6209),(666,p 0xa9483911cc50e6209),(4667,p 0x3)] [])
theorem t100431_ok : checkTreeNode 11 72 10 [0,1,7,9,6,0,4,0,2,3] [] [] t100431 = true := by
  decide +kernel
def t100430 : CertTree := (.advance 0 2 t139549)
theorem t100430_ok : checkTreeNode 11 72 10 [9,1,7,0,6,0,4,0,2,3] [] [] t100430 = true := by
  dsimp only [t100430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139549_ok]
  decide +kernel
def t100429 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t100429_ok : checkTreeNode 11 72 10 [0,1,7,0,6,0,4,0,2,3] [9] [] t100429 = true := by
  decide +kernel
def t100428 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t100428_ok : checkTreeNode 11 72 10 [7,1,0,0,6,0,4,9,2,3] [] [] t100428 = true := by
  decide +kernel
def t100427 : CertTree := (.branch false t139545 [(2,t139546),(3,t139547),(7,t139548)])
theorem t100427_ok : checkTreeNode 11 72 10 [7,1,0,0,6,9,4,0,2,3] [] [] t100427 = true := by
  dsimp only [t100427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139545_ok,t139546_ok,t139547_ok,t139548_ok]
  decide +kernel
def t100426 : CertTree := (.branch false t139541 [(2,t139542),(5,t139543),(7,t139544)])
theorem t100426_ok : checkTreeNode 11 72 10 [7,1,0,9,6,0,4,0,2,3] [] [] t100426 = true := by
  dsimp only [t100426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139541_ok,t139542_ok,t139543_ok,t139544_ok]
  decide +kernel
def t100425 : CertTree := (.advance 1 3 t139540)
theorem t100425_ok : checkTreeNode 11 72 10 [7,1,9,0,6,0,4,0,2,3] [] [] t100425 = true := by
  dsimp only [t100425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139540_ok]
  decide +kernel
def t100424 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100424_ok : checkTreeNode 11 72 10 [7,1,0,0,6,0,4,0,2,3] [9] [] t100424 = true := by
  decide +kernel
def t62075 : CertTree := (.advance 8 10 t100485)
theorem t62075_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,8,7,2] [] [] t62075 = true := by
  dsimp only [t62075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100485_ok]
  decide +kernel
def t62074 : CertTree := (.advance 8 10 t100484)
theorem t62074_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,8,0,7,2] [] [] t62074 = true := by
  dsimp only [t62074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100484_ok]
  decide +kernel
def t62073 : CertTree := (.advance 8 10 t100483)
theorem t62073_ok : checkTreeNode 11 72 9 [3,1,0,5,6,8,0,0,7,2] [] [] t62073 = true := by
  dsimp only [t62073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100483_ok]
  decide +kernel
def t62072 : CertTree := (.conflictDup 1 3 8 10)
theorem t62072_ok : checkTreeNode 11 72 9 [3,1,8,5,6,0,0,0,7,2] [] [] t62072 = true := by
  decide +kernel
def t62071 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t62071_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,0,7,2] [8] [] t62071 = true := by
  decide +kernel
def t62070 : CertTree := (.branch false t100479 [(2,t100480),(5,t100481),(6,t100482)])
theorem t62070_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,7,8,2] [] [] t62070 = true := by
  dsimp only [t62070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100479_ok,t100480_ok,t100481_ok,t100482_ok]
  decide +kernel
def t62069 : CertTree := (.branch false t100475 [(2,t100476),(5,t100477),(8,t100478)])
theorem t62069_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,8,7,0,2] [] [] t62069 = true := by
  dsimp only [t62069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100475_ok,t100476_ok,t100477_ok,t100478_ok]
  decide +kernel
def t62068 : CertTree := (.branch false t100471 [(2,t100472),(6,t100473),(8,t100474)])
theorem t62068_ok : checkTreeNode 11 72 9 [3,1,0,5,6,8,0,7,0,2] [] [] t62068 = true := by
  dsimp only [t62068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100471_ok,t100472_ok,t100473_ok,t100474_ok]
  decide +kernel
def t62067 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t62067_ok : checkTreeNode 11 72 9 [3,1,8,5,6,0,0,7,0,2] [] [] t62067 = true := by
  decide +kernel
def t62066 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t62066_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,7,0,2] [8] [] t62066 = true := by
  decide +kernel
def t62065 : CertTree := (.branch false t100467 [(2,t100468),(5,t100469),(7,t100470)])
theorem t62065_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,7,0,8,2] [] [] t62065 = true := by
  dsimp only [t62065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100467_ok,t100468_ok,t100469_ok,t100470_ok]
  decide +kernel
def t62064 : CertTree := (.branch false t100463 [(2,t100464),(5,t100465),(8,t100466)])
theorem t62064_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,7,8,0,2] [] [] t62064 = true := by
  dsimp only [t62064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100463_ok,t100464_ok,t100465_ok,t100466_ok]
  decide +kernel
def t62063 : CertTree := (.branch false t100459 [(2,t100460),(7,t100461),(8,t100462)])
theorem t62063_ok : checkTreeNode 11 72 9 [3,1,0,5,6,8,7,0,0,2] [] [] t62063 = true := by
  dsimp only [t62063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100459_ok,t100460_ok,t100461_ok,t100462_ok]
  decide +kernel
def t62062 : CertTree := (.dual 2 [(1,p 0x1544841c398c)] [])
theorem t62062_ok : checkTreeNode 11 72 9 [3,1,8,5,6,0,7,0,0,2] [] [] t62062 = true := by
  decide +kernel
def t62061 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t62061_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,7,0,0,2] [8] [] t62061 = true := by
  decide +kernel
def t62060 : CertTree := (.branch false t100455 [(2,t100456),(6,t100457),(7,t100458)])
theorem t62060_ok : checkTreeNode 11 72 9 [3,1,0,5,6,7,0,0,8,2] [] [] t62060 = true := by
  dsimp only [t62060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100455_ok,t100456_ok,t100457_ok,t100458_ok]
  decide +kernel
def t62059 : CertTree := (.branch false t100451 [(2,t100452),(6,t100453),(8,t100454)])
theorem t62059_ok : checkTreeNode 11 72 9 [3,1,0,5,6,7,0,8,0,2] [] [] t62059 = true := by
  dsimp only [t62059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100451_ok,t100452_ok,t100453_ok,t100454_ok]
  decide +kernel
def t62058 : CertTree := (.branch false t100447 [(2,t100448),(7,t100449),(8,t100450)])
theorem t62058_ok : checkTreeNode 11 72 9 [3,1,0,5,6,7,8,0,0,2] [] [] t62058 = true := by
  dsimp only [t62058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100447_ok,t100448_ok,t100449_ok,t100450_ok]
  decide +kernel
def t62057 : CertTree := (.conflictDup 2 4 4 6)
theorem t62057_ok : checkTreeNode 11 72 9 [3,1,8,5,6,7,0,0,0,2] [] [] t62057 = true := by
  decide +kernel
def t62056 : CertTree := (.dual 9996 [(694,p 0xaaaa94730939441c834618830c2),(139,p 0xaaa890730839439c834618830c2),(834,p 0x264210)] [])
theorem t62056_ok : checkTreeNode 11 72 9 [3,1,0,5,6,7,0,0,0,2] [8] [] t62056 = true := by
  decide +kernel
def t62055 : CertTree := (.conflictDup 4 6 7 10)
theorem t62055_ok : checkTreeNode 11 72 9 [0,1,0,0,7,6,4,8,2,3] [] [] t62055 = true := by
  decide +kernel
def t62054 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t62054_ok : checkTreeNode 11 72 9 [0,1,0,8,7,6,4,0,2,3] [] [] t62054 = true := by
  decide +kernel
def t62053 : CertTree := (.dual 10001 [(513,p 0x15290714830d14830a4109),(769,p 0x15290710830b1083084107),(2821,p 0x84205)] [])
theorem t62053_ok : checkTreeNode 11 72 9 [0,1,8,0,7,6,4,0,2,3] [] [] t62053 = true := by
  decide +kernel
def t62052 : CertTree := (.advance 0 2 t100446)
theorem t62052_ok : checkTreeNode 11 72 9 [8,1,0,0,7,6,4,0,2,3] [] [] t62052 = true := by
  dsimp only [t62052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100446_ok]
  decide +kernel
def t62051 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t62051_ok : checkTreeNode 11 72 9 [0,1,0,0,7,6,4,0,2,3] [8] [] t62051 = true := by
  decide +kernel
def t62050 : CertTree := (.conflictDup 5 7 7 9)
theorem t62050_ok : checkTreeNode 11 72 9 [0,1,0,7,0,6,4,8,2,3] [] [] t62050 = true := by
  decide +kernel
def t62049 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t62049_ok : checkTreeNode 11 72 9 [0,1,0,7,8,6,4,0,2,3] [] [] t62049 = true := by
  decide +kernel
def t62048 : CertTree := (.dual 10001 [(513,p 0x2a520e29061e314814a30a5109),(769,p 0xa94838841878a5207),(2821,p 0xa5285)] [])
theorem t62048_ok : checkTreeNode 11 72 9 [0,1,8,7,0,6,4,0,2,3] [] [] t62048 = true := by
  decide +kernel
def t62047 : CertTree := (.advance 0 2 t100445)
theorem t62047_ok : checkTreeNode 11 72 9 [8,1,0,7,0,6,4,0,2,3] [] [] t62047 = true := by
  dsimp only [t62047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100445_ok]
  decide +kernel
def t62046 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62046_ok : checkTreeNode 11 72 9 [0,1,0,7,0,6,4,0,2,3] [8] [] t62046 = true := by
  decide +kernel
def t62045 : CertTree := (.branch false t100440 [(2,t100441),(3,t100442),(4,t100443),(7,t100444)])
theorem t62045_ok : checkTreeNode 11 72 9 [7,1,0,0,0,6,4,0,2,3] [] [] t62045 = true := by
  dsimp only [t62045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100440_ok,t100441_ok,t100442_ok,t100443_ok,t100444_ok]
  decide +kernel
def t62044 : CertTree := (.conflictDup 4 6 7 10)
theorem t62044_ok : checkTreeNode 11 72 9 [0,1,0,0,6,7,4,8,2,3] [] [] t62044 = true := by
  decide +kernel
def t62043 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t62043_ok : checkTreeNode 11 72 9 [0,1,0,8,6,7,4,0,2,3] [] [] t62043 = true := by
  decide +kernel
def t62042 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(2917,p 0x5)] [])
theorem t62042_ok : checkTreeNode 11 72 9 [0,1,8,0,6,7,4,0,2,3] [] [] t62042 = true := by
  decide +kernel
def t62041 : CertTree := (.advance 0 2 t100439)
theorem t62041_ok : checkTreeNode 11 72 9 [8,1,0,0,6,7,4,0,2,3] [] [] t62041 = true := by
  dsimp only [t62041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100439_ok]
  decide +kernel
def t62040 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t62040_ok : checkTreeNode 11 72 9 [0,1,0,0,6,7,4,0,2,3] [8] [] t62040 = true := by
  decide +kernel
def t62039 : CertTree := (.conflictDup 3 5 7 10)
theorem t62039_ok : checkTreeNode 11 72 9 [0,1,0,7,6,0,4,8,2,3] [] [] t62039 = true := by
  decide +kernel
def t62038 : CertTree := (.branch false t100435 [(0,t100436),(2,t100437),(7,t100438)])
theorem t62038_ok : checkTreeNode 11 72 9 [0,1,0,7,6,8,4,0,2,3] [] [] t62038 = true := by
  dsimp only [t62038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100435_ok,t100436_ok,t100437_ok,t100438_ok]
  decide +kernel
def t62037 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62037_ok : checkTreeNode 11 72 9 [0,1,8,7,6,0,4,0,2,3] [] [] t62037 = true := by
  decide +kernel
def t62036 : CertTree := (.advance 0 2 t100434)
theorem t62036_ok : checkTreeNode 11 72 9 [8,1,0,7,6,0,4,0,2,3] [] [] t62036 = true := by
  dsimp only [t62036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100434_ok]
  decide +kernel
def t62035 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62035_ok : checkTreeNode 11 72 9 [0,1,0,7,6,0,4,0,2,3] [8] [] t62035 = true := by
  decide +kernel
def t62034 : CertTree := (.branch false t100429 [(0,t100430),(3,t100431),(5,t100432),(7,t100433)])
theorem t62034_ok : checkTreeNode 11 72 9 [0,1,7,0,6,0,4,0,2,3] [] [] t62034 = true := by
  dsimp only [t62034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100429_ok,t100430_ok,t100431_ok,t100432_ok,t100433_ok]
  decide +kernel
def t62033 : CertTree := (.branch false t100424 [(2,t100425),(3,t100426),(5,t100427),(7,t100428)])
theorem t62033_ok : checkTreeNode 11 72 9 [7,1,0,0,6,0,4,0,2,3] [] [] t62033 = true := by
  dsimp only [t62033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100424_ok,t100425_ok,t100426_ok,t100427_ok,t100428_ok]
  decide +kernel
def t31753 : CertTree := (.branch false t62071 [(2,t62072),(5,t62073),(6,t62074),(7,t62075)])
theorem t31753_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,0,0,7,2] [] [] t31753 = true := by
  dsimp only [t31753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62071_ok,t62072_ok,t62073_ok,t62074_ok,t62075_ok]
  decide +kernel
def t31752 : CertTree := (.branch false t62066 [(2,t62067),(5,t62068),(6,t62069),(8,t62070)])
theorem t31752_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,0,7,0,2] [] [] t31752 = true := by
  dsimp only [t31752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62066_ok,t62067_ok,t62068_ok,t62069_ok,t62070_ok]
  decide +kernel
def t31751 : CertTree := (.branch false t62061 [(2,t62062),(5,t62063),(7,t62064),(8,t62065)])
theorem t31751_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,7,0,0,2] [] [] t31751 = true := by
  dsimp only [t31751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62061_ok,t62062_ok,t62063_ok,t62064_ok,t62065_ok]
  decide +kernel
def t31750 : CertTree := (.branch false t62056 [(2,t62057),(6,t62058),(7,t62059),(8,t62060)])
theorem t31750_ok : checkTreeNode 11 72 8 [3,1,0,5,6,7,0,0,0,2] [] [] t31750 = true := by
  dsimp only [t31750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62056_ok,t62057_ok,t62058_ok,t62059_ok,t62060_ok]
  decide +kernel
def t31749 : CertTree := (.conflictDup 0 3 3 5)
theorem t31749_ok : checkTreeNode 11 72 8 [3,1,7,5,6,0,0,0,0,2] [] [] t31749 = true := by
  decide +kernel
def t31748 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t31748_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,0,0,0,2] [7] [] t31748 = true := by
  decide +kernel
def t31747 : CertTree := (.dual 30 [(1,p 0x89e68a310b),(2,p 0x79a5883109),(2,p 0x6963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t31747_ok : checkTreeNode 11 72 8 [0,1,0,0,0,6,4,7,2,3] [] [] t31747 = true := by
  decide +kernel
def t31746 : CertTree := (.branch false t62051 [(0,t62052),(2,t62053),(3,t62054),(7,t62055)])
theorem t31746_ok : checkTreeNode 11 72 8 [0,1,0,0,7,6,4,0,2,3] [] [] t31746 = true := by
  dsimp only [t31746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62051_ok,t62052_ok,t62053_ok,t62054_ok,t62055_ok]
  decide +kernel
def t31745 : CertTree := (.branch false t62046 [(0,t62047),(2,t62048),(4,t62049),(7,t62050)])
theorem t31745_ok : checkTreeNode 11 72 8 [0,1,0,7,0,6,4,0,2,3] [] [] t31745 = true := by
  dsimp only [t31745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62046_ok,t62047_ok,t62048_ok,t62049_ok,t62050_ok]
  decide +kernel
def t31744 : CertTree := (.dual 100 [(1,p 0x54a41c520c4cf18830c4109),(1,p 0x54a41c520c3cd14830a4109),(10,p 0x54a41c4a0c3cd1083084107),(31,p 0x5884205)] [])
theorem t31744_ok : checkTreeNode 11 72 8 [0,1,7,0,0,6,4,0,2,3] [] [] t31744 = true := by
  decide +kernel
def t31743 : CertTree := (.advance 0 2 t62045)
theorem t31743_ok : checkTreeNode 11 72 8 [7,1,0,0,0,6,4,0,2,3] [] [] t31743 = true := by
  dsimp only [t31743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62045_ok]
  decide +kernel
def t31742 : CertTree := (.dual 30 [(1,p 0xa94838a41889e68a310b),(2,p 0xa94838841879a5883109),(2,p 0xa4206963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t31742_ok : checkTreeNode 11 72 8 [0,1,0,0,0,6,4,0,2,3] [7] [] t31742 = true := by
  decide +kernel
def t31741 : CertTree := (.dual 16 [(1,p 0x1324c51a68a310b),(2,p 0xd18c5163863105),(1,p 0x3463145863185),(1,p 0x63183),(2,p 0x3)] [])
theorem t31741_ok : checkTreeNode 11 72 8 [0,1,0,0,6,0,4,7,2,3] [] [] t31741 = true := by
  decide +kernel
def t31740 : CertTree := (.branch false t62040 [(0,t62041),(2,t62042),(3,t62043),(7,t62044)])
theorem t31740_ok : checkTreeNode 11 72 8 [0,1,0,0,6,7,4,0,2,3] [] [] t31740 = true := by
  dsimp only [t31740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62040_ok,t62041_ok,t62042_ok,t62043_ok,t62044_ok]
  decide +kernel
def t31739 : CertTree := (.branch false t62035 [(0,t62036),(2,t62037),(5,t62038),(7,t62039)])
theorem t31739_ok : checkTreeNode 11 72 8 [0,1,0,7,6,0,4,0,2,3] [] [] t31739 = true := by
  dsimp only [t31739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62035_ok,t62036_ok,t62037_ok,t62038_ok,t62039_ok]
  decide +kernel
def t31738 : CertTree := (.advance 1 3 t62034)
theorem t31738_ok : checkTreeNode 11 72 8 [0,1,7,0,6,0,4,0,2,3] [] [] t31738 = true := by
  dsimp only [t31738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62034_ok]
  decide +kernel
def t31737 : CertTree := (.advance 0 2 t62033)
theorem t31737_ok : checkTreeNode 11 72 8 [7,1,0,0,6,0,4,0,2,3] [] [] t31737 = true := by
  dsimp only [t31737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62033_ok]
  decide +kernel
def t31736 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t31736_ok : checkTreeNode 11 72 8 [0,1,0,0,6,0,4,0,2,3] [7] [] t31736 = true := by
  decide +kernel
def t13318 : CertTree := (.branch false t31748 [(2,t31749),(5,t31750),(6,t31751),(7,t31752),(8,t31753)])
theorem t13318_ok : checkTreeNode 11 72 7 [3,1,0,5,6,0,0,0,0,2] [] [] t13318 = true := by
  dsimp only [t13318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31748_ok,t31749_ok,t31750_ok,t31751_ok,t31752_ok,t31753_ok]
  decide +kernel
def t13317 : CertTree := (.dual 10002 [(1429,p 0x5554d13c62902946),(1428,p 0xaa279a294a)] [])
theorem t13317_ok : checkTreeNode 11 72 7 [3,1,6,5,0,0,0,0,0,2] [] [] t13317 = true := by
  decide +kernel
def t13316 : CertTree := (.dual 10003 [(1429,p 0x2aaa689e31482c418820c2),(1428,p 0xaa279a294a)] [])
theorem t13316_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,0,0,0,2] [6] [] t13316 = true := by
  decide +kernel
def t13315 : CertTree := (.dual 30 [(1,p 0x2a89e68a310b),(2,p 0x2279a5883109),(2,p 0x1e6963863107),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t13315_ok : checkTreeNode 11 72 7 [0,1,0,0,0,0,4,6,2,3] [] [] t13315 = true := by
  decide +kernel
def t13314 : CertTree := (.branch false t31742 [(0,t31743),(2,t31744),(3,t31745),(4,t31746),(7,t31747)])
theorem t13314_ok : checkTreeNode 11 72 7 [0,1,0,0,0,6,4,0,2,3] [] [] t13314 = true := by
  dsimp only [t13314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31742_ok,t31743_ok,t31744_ok,t31745_ok,t31746_ok,t31747_ok]
  decide +kernel
def t13313 : CertTree := (.branch false t31736 [(0,t31737),(2,t31738),(3,t31739),(5,t31740),(7,t31741)])
theorem t13313_ok : checkTreeNode 11 72 7 [0,1,0,0,6,0,4,0,2,3] [] [] t13313 = true := by
  dsimp only [t13313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31736_ok,t31737_ok,t31738_ok,t31739_ok,t31740_ok,t31741_ok]
  decide +kernel
end Pure11L72
