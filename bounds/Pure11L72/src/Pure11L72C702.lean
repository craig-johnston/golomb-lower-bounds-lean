import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228873 : CertTree := (.conflictDup 0 4 7 10)
theorem t228873_ok : checkTreeNode 11 72 17 [1,3,9,10,11,6,8,16,2,5] [15] [] t228873 = true := by
  decide +kernel
def t228872 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228872_ok : checkTreeNode 11 72 17 [1,3,9,10,11,6,8,0,2,5] [16,15] [] t228872 = true := by
  decide +kernel
def t226512 : CertTree := (.conflictDup 1 4 7 10)
theorem t226512_ok : checkTreeNode 11 72 16 [1,3,9,10,11,6,8,15,2,5] [] [] t226512 = true := by
  decide +kernel
def t226511 : CertTree := (.branch false t228872 [(7,t228873)])
theorem t226511_ok : checkTreeNode 11 72 16 [1,3,9,10,11,6,8,0,2,5] [15] [] t226511 = true := by
  dsimp only [t226511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228872_ok,t228873_ok]
  decide +kernel
def t226510 : CertTree := (.conflictDup 1 4 7 10)
theorem t226510_ok : checkTreeNode 11 72 16 [1,3,9,10,8,6,11,15,2,5] [] [] t226510 = true := by
  decide +kernel
def t226509 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t226509_ok : checkTreeNode 11 72 16 [1,3,9,10,8,6,11,0,2,5] [15] [] t226509 = true := by
  decide +kernel
def t221887 : CertTree := (.branch false t226511 [(7,t226512)])
theorem t221887_ok : checkTreeNode 11 72 15 [1,3,9,10,11,6,8,0,2,5] [] [] t221887 = true := by
  dsimp only [t221887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226511_ok,t226512_ok]
  decide +kernel
def t221886 : CertTree := (.branch false t226509 [(7,t226510)])
theorem t221886_ok : checkTreeNode 11 72 15 [1,3,9,10,8,6,11,0,2,5] [] [] t221886 = true := by
  dsimp only [t221886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226509_ok,t226510_ok]
  decide +kernel
def t221885 : CertTree := (.conflictDup 1 4 7 10)
theorem t221885_ok : checkTreeNode 11 72 15 [1,3,8,10,13,6,9,14,2,5] [] [] t221885 = true := by
  decide +kernel
def t221884 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t221884_ok : checkTreeNode 11 72 15 [1,3,8,10,13,6,9,0,2,5] [14] [] t221884 = true := by
  decide +kernel
def t221883 : CertTree := (.conflictDup 0 4 7 10)
theorem t221883_ok : checkTreeNode 11 72 15 [1,3,8,9,13,6,10,14,2,5] [] [] t221883 = true := by
  decide +kernel
def t221882 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t221882_ok : checkTreeNode 11 72 15 [1,3,8,9,13,6,10,0,2,5] [14] [] t221882 = true := by
  decide +kernel
def t211074 : CertTree := (.conflictDup 1 3 7 10)
theorem t211074_ok : checkTreeNode 11 72 14 [1,3,13,10,12,6,8,9,2,5] [] [] t211074 = true := by
  decide +kernel
def t211073 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211073_ok : checkTreeNode 11 72 14 [1,3,0,10,12,6,8,9,2,5] [13] [] t211073 = true := by
  decide +kernel
def t211072 : CertTree := (.advance 5 7 t221887)
theorem t211072_ok : checkTreeNode 11 72 14 [1,3,9,10,11,6,8,0,2,5] [] [] t211072 = true := by
  dsimp only [t211072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221887_ok]
  decide +kernel
def t211071 : CertTree := (.advance 4 6 t221886)
theorem t211071_ok : checkTreeNode 11 72 14 [1,3,9,10,8,6,11,0,2,5] [] [] t211071 = true := by
  dsimp only [t211071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221886_ok]
  decide +kernel
def t211070 : CertTree := (.conflictDup 2 4 6 8)
theorem t211070_ok : checkTreeNode 11 72 14 [1,3,13,8,10,6,9,12,2,5] [11] [] t211070 = true := by
  decide +kernel
def t211069 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211069_ok : checkTreeNode 11 72 14 [1,3,0,8,10,6,9,12,2,5] [13,11] [] t211069 = true := by
  decide +kernel
def t211068 : CertTree := (.conflictDup 1 4 6 9)
theorem t211068_ok : checkTreeNode 11 72 14 [1,3,13,8,9,6,10,12,2,5] [11] [] t211068 = true := by
  decide +kernel
def t211067 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211067_ok : checkTreeNode 11 72 14 [1,3,0,8,9,6,10,12,2,5] [13,11] [] t211067 = true := by
  decide +kernel
def t211066 : CertTree := (.conflictDup 5 7 7 9)
theorem t211066_ok : checkTreeNode 11 72 14 [1,3,8,10,0,6,9,13,2,5] [] [] t211066 = true := by
  decide +kernel
def t211065 : CertTree := (.branch false t221884 [(7,t221885)])
theorem t211065_ok : checkTreeNode 11 72 14 [1,3,8,10,13,6,9,0,2,5] [] [] t211065 = true := by
  dsimp only [t211065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221884_ok,t221885_ok]
  decide +kernel
def t211064 : CertTree := (.dual 1 [] [])
theorem t211064_ok : checkTreeNode 11 72 14 [1,3,8,10,0,6,9,0,2,5] [13] [] t211064 = true := by
  decide +kernel
def t211063 : CertTree := (.conflictDup 4 6 7 9)
theorem t211063_ok : checkTreeNode 11 72 14 [1,3,8,10,9,6,0,13,2,5] [] [] t211063 = true := by
  decide +kernel
def t211062 : CertTree := (.conflictDup 3 5 5 7)
theorem t211062_ok : checkTreeNode 11 72 14 [1,3,8,10,9,6,13,0,2,5] [] [] t211062 = true := by
  decide +kernel
def t211061 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211061_ok : checkTreeNode 11 72 14 [1,3,8,10,9,6,0,0,2,5] [13] [] t211061 = true := by
  decide +kernel
def t211060 : CertTree := (.conflictDup 1 4 7 10)
theorem t211060_ok : checkTreeNode 11 72 14 [1,3,8,9,0,6,10,13,2,5] [] [] t211060 = true := by
  decide +kernel
def t211059 : CertTree := (.branch false t221882 [(7,t221883)])
theorem t211059_ok : checkTreeNode 11 72 14 [1,3,8,9,13,6,10,0,2,5] [] [] t211059 = true := by
  dsimp only [t211059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221882_ok,t221883_ok]
  decide +kernel
def t211058 : CertTree := (.dual 1 [] [])
theorem t211058_ok : checkTreeNode 11 72 14 [1,3,8,9,0,6,10,0,2,5] [13] [] t211058 = true := by
  decide +kernel
def t211057 : CertTree := (.conflictDup 1 4 7 10)
theorem t211057_ok : checkTreeNode 11 72 14 [1,3,8,9,10,6,0,13,2,5] [] [] t211057 = true := by
  decide +kernel
def t211056 : CertTree := (.conflictDup 3 5 5 7)
theorem t211056_ok : checkTreeNode 11 72 14 [1,3,8,9,10,6,13,0,2,5] [] [] t211056 = true := by
  decide +kernel
def t211055 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211055_ok : checkTreeNode 11 72 14 [1,3,8,9,10,6,0,0,2,5] [13] [] t211055 = true := by
  decide +kernel
def t190015 : CertTree := (.conflictDup 3 5 6 9)
theorem t190015_ok : checkTreeNode 11 72 13 [1,3,0,9,12,6,11,8,2,5] [] [] t190015 = true := by
  decide +kernel
def t190014 : CertTree := (.conflictDup 1 3 7 10)
theorem t190014_ok : checkTreeNode 11 72 13 [1,3,12,9,0,6,11,8,2,5] [] [] t190014 = true := by
  decide +kernel
def t190013 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t190013_ok : checkTreeNode 11 72 13 [1,3,0,9,0,6,11,8,2,5] [12] [] t190013 = true := by
  decide +kernel
def t190012 : CertTree := (.conflictDup 3 5 6 8)
theorem t190012_ok : checkTreeNode 11 72 13 [1,3,0,9,11,6,12,8,2,5] [] [] t190012 = true := by
  decide +kernel
def t190011 : CertTree := (.conflictDup 1 3 7 10)
theorem t190011_ok : checkTreeNode 11 72 13 [1,3,12,9,11,6,0,8,2,5] [] [] t190011 = true := by
  decide +kernel
def t190010 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t190010_ok : checkTreeNode 11 72 13 [1,3,0,9,11,6,0,8,2,5] [12] [] t190010 = true := by
  decide +kernel
def t190009 : CertTree := (.branch false t211073 [(2,t211074)])
theorem t190009_ok : checkTreeNode 11 72 13 [1,3,0,10,12,6,8,9,2,5] [] [] t190009 = true := by
  dsimp only [t190009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211073_ok,t211074_ok]
  decide +kernel
def t190008 : CertTree := (.conflictDup 0 3 7 10)
theorem t190008_ok : checkTreeNode 11 72 13 [1,3,12,10,0,6,8,9,2,5] [] [] t190008 = true := by
  decide +kernel
def t190007 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190007_ok : checkTreeNode 11 72 13 [1,3,0,10,0,6,8,9,2,5] [12] [] t190007 = true := by
  decide +kernel
def t190006 : CertTree := (.conflictDup 3 5 7 10)
theorem t190006_ok : checkTreeNode 11 72 13 [1,3,0,10,9,6,8,12,2,5] [11] [] t190006 = true := by
  decide +kernel
def t190005 : CertTree := (.conflictDup 1 3 4 6)
theorem t190005_ok : checkTreeNode 11 72 13 [1,3,12,10,9,6,8,0,2,5] [11] [] t190005 = true := by
  decide +kernel
def t190004 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190004_ok : checkTreeNode 11 72 13 [1,3,0,10,9,6,8,0,2,5] [12,11] [] t190004 = true := by
  decide +kernel
def t190003 : CertTree := (.conflictDup 3 5 7 10)
theorem t190003_ok : checkTreeNode 11 72 13 [1,3,0,9,10,6,8,12,2,5] [11] [] t190003 = true := by
  decide +kernel
def t190002 : CertTree := (.conflictDup 1 4 4 7)
theorem t190002_ok : checkTreeNode 11 72 13 [1,3,12,9,10,6,8,0,2,5] [11] [] t190002 = true := by
  decide +kernel
def t190001 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190001_ok : checkTreeNode 11 72 13 [1,3,0,9,10,6,8,0,2,5] [12,11] [] t190001 = true := by
  decide +kernel
def t190000 : CertTree := (.advance 0 3 t211072)
theorem t190000_ok : checkTreeNode 11 72 13 [1,3,9,10,11,6,8,0,2,5] [] [] t190000 = true := by
  dsimp only [t190000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211072_ok]
  decide +kernel
def t189999 : CertTree := (.conflictDup 3 5 5 7)
theorem t189999_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,12,9,2,5] [] [] t189999 = true := by
  decide +kernel
def t189998 : CertTree := (.conflictDup 0 3 7 10)
theorem t189998_ok : checkTreeNode 11 72 13 [1,3,12,10,8,6,0,9,2,5] [] [] t189998 = true := by
  decide +kernel
def t189997 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t189997_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,0,9,2,5] [12] [] t189997 = true := by
  decide +kernel
def t189996 : CertTree := (.conflictDup 4 6 7 9)
theorem t189996_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,9,12,2,5] [11] [] t189996 = true := by
  decide +kernel
def t189995 : CertTree := (.conflictDup 1 3 5 7)
theorem t189995_ok : checkTreeNode 11 72 13 [1,3,12,10,8,6,9,0,2,5] [11] [] t189995 = true := by
  decide +kernel
def t189994 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189994_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,9,0,2,5] [12,11] [] t189994 = true := by
  decide +kernel
def t189993 : CertTree := (.conflictDup 4 6 7 9)
theorem t189993_ok : checkTreeNode 11 72 13 [1,3,0,9,8,6,10,12,2,5] [11] [] t189993 = true := by
  decide +kernel
def t189992 : CertTree := (.conflictDup 0 3 5 7)
theorem t189992_ok : checkTreeNode 11 72 13 [1,3,12,9,8,6,10,0,2,5] [11] [] t189992 = true := by
  decide +kernel
def t189991 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189991_ok : checkTreeNode 11 72 13 [1,3,0,9,8,6,10,0,2,5] [12,11] [] t189991 = true := by
  decide +kernel
def t189990 : CertTree := (.advance 0 3 t211071)
theorem t189990_ok : checkTreeNode 11 72 13 [1,3,9,10,8,6,11,0,2,5] [] [] t189990 = true := by
  dsimp only [t189990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211071_ok]
  decide +kernel
def t189989 : CertTree := (.conflictDup 1 4 6 8)
theorem t189989_ok : checkTreeNode 11 72 13 [1,3,10,8,0,6,12,9,2,5] [] [] t189989 = true := by
  decide +kernel
def t189988 : CertTree := (.conflictDup 2 4 4 6)
theorem t189988_ok : checkTreeNode 11 72 13 [1,3,10,8,12,6,0,9,2,5] [] [] t189988 = true := by
  decide +kernel
def t189987 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t189987_ok : checkTreeNode 11 72 13 [1,3,10,8,0,6,0,9,2,5] [12] [] t189987 = true := by
  decide +kernel
def t189986 : CertTree := (.branch false t211069 [(2,t211070)])
theorem t189986_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,9,12,2,5] [11] [] t189986 = true := by
  dsimp only [t189986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211069_ok,t211070_ok]
  decide +kernel
def t189985 : CertTree := (.conflictDup 1 3 5 7)
theorem t189985_ok : checkTreeNode 11 72 13 [1,3,12,8,10,6,9,0,2,5] [11] [] t189985 = true := by
  decide +kernel
def t189984 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189984_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,9,0,2,5] [12,11] [] t189984 = true := by
  decide +kernel
def t189983 : CertTree := (.conflictDup 3 5 7 10)
theorem t189983_ok : checkTreeNode 11 72 13 [1,3,10,8,11,6,9,12,2,5] [] [] t189983 = true := by
  decide +kernel
def t189982 : CertTree := (.dual 9 [(3,p 0x5210)] [])
theorem t189982_ok : checkTreeNode 11 72 13 [1,3,10,8,11,6,9,0,2,5] [12] [] t189982 = true := by
  decide +kernel
def t189981 : CertTree := (.conflictDup 3 5 7 10)
theorem t189981_ok : checkTreeNode 11 72 13 [1,3,0,8,11,6,9,12,2,5] [10] [] t189981 = true := by
  decide +kernel
def t189980 : CertTree := (.conflictDup 1 3 5 7)
theorem t189980_ok : checkTreeNode 11 72 13 [1,3,12,8,11,6,9,0,2,5] [10] [] t189980 = true := by
  decide +kernel
def t189979 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189979_ok : checkTreeNode 11 72 13 [1,3,0,8,11,6,9,0,2,5] [12,10] [] t189979 = true := by
  decide +kernel
def t189978 : CertTree := (.branch false t211067 [(2,t211068)])
theorem t189978_ok : checkTreeNode 11 72 13 [1,3,0,8,9,6,10,12,2,5] [11] [] t189978 = true := by
  dsimp only [t189978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211067_ok,t211068_ok]
  decide +kernel
def t189977 : CertTree := (.conflictDup 0 3 5 7)
theorem t189977_ok : checkTreeNode 11 72 13 [1,3,12,8,9,6,10,0,2,5] [11] [] t189977 = true := by
  decide +kernel
def t189976 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189976_ok : checkTreeNode 11 72 13 [1,3,0,8,9,6,10,0,2,5] [12,11] [] t189976 = true := by
  decide +kernel
def t189975 : CertTree := (.branch false t211064 [(4,t211065),(7,t211066)])
theorem t189975_ok : checkTreeNode 11 72 13 [1,3,8,10,0,6,9,0,2,5] [] [] t189975 = true := by
  dsimp only [t189975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211064_ok,t211065_ok,t211066_ok]
  decide +kernel
def t189974 : CertTree := (.branch false t211061 [(6,t211062),(7,t211063)])
theorem t189974_ok : checkTreeNode 11 72 13 [1,3,8,10,9,6,0,0,2,5] [] [] t189974 = true := by
  dsimp only [t189974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211061_ok,t211062_ok,t211063_ok]
  decide +kernel
def t189973 : CertTree := (.branch false t211058 [(4,t211059),(7,t211060)])
theorem t189973_ok : checkTreeNode 11 72 13 [1,3,8,9,0,6,10,0,2,5] [] [] t189973 = true := by
  dsimp only [t189973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211058_ok,t211059_ok,t211060_ok]
  decide +kernel
def t189972 : CertTree := (.branch false t211055 [(6,t211056),(7,t211057)])
theorem t189972_ok : checkTreeNode 11 72 13 [1,3,8,9,10,6,0,0,2,5] [] [] t189972 = true := by
  dsimp only [t189972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211055_ok,t211056_ok,t211057_ok]
  decide +kernel
def t160172 : CertTree := (.branch false t190013 [(2,t190014),(4,t190015)])
theorem t160172_ok : checkTreeNode 11 72 12 [1,3,0,9,0,6,11,8,2,5] [] [] t160172 = true := by
  dsimp only [t160172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190013_ok,t190014_ok,t190015_ok]
  decide +kernel
def t160171 : CertTree := (.branch false t190010 [(2,t190011),(6,t190012)])
theorem t160171_ok : checkTreeNode 11 72 12 [1,3,0,9,11,6,0,8,2,5] [] [] t160171 = true := by
  dsimp only [t160171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190010_ok,t190011_ok,t190012_ok]
  decide +kernel
def t160170 : CertTree := (.conflictDup 0 3 7 10)
theorem t160170_ok : checkTreeNode 11 72 12 [1,3,11,9,0,6,0,8,2,5] [] [] t160170 = true := by
  decide +kernel
def t160169 : CertTree := (.dual 10003 [(667,p 0x1528e61e314824418820c2),(2000,p 0xf1ce61a29481c318818c2)] [])
theorem t160169_ok : checkTreeNode 11 72 12 [1,3,0,9,0,6,0,8,2,5] [11] [] t160169 = true := by
  decide +kernel
def t160168 : CertTree := (.branch false t190007 [(2,t190008),(4,t190009)])
theorem t160168_ok : checkTreeNode 11 72 12 [1,3,0,10,0,6,8,9,2,5] [] [] t160168 = true := by
  dsimp only [t160168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190007_ok,t190008_ok,t190009_ok]
  decide +kernel
def t160167 : CertTree := (.conflictDup 3 5 6 9)
theorem t160167_ok : checkTreeNode 11 72 12 [1,3,0,11,9,6,8,10,2,5] [] [] t160167 = true := by
  decide +kernel
def t160166 : CertTree := (.conflictDup 1 3 5 7)
theorem t160166_ok : checkTreeNode 11 72 12 [1,3,11,0,9,6,8,10,2,5] [] [] t160166 = true := by
  decide +kernel
def t160165 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t160165_ok : checkTreeNode 11 72 12 [1,3,0,0,9,6,8,10,2,5] [11] [] t160165 = true := by
  decide +kernel
def t160164 : CertTree := (.conflictDup 3 5 6 8)
theorem t160164_ok : checkTreeNode 11 72 12 [1,3,0,10,9,6,8,11,2,5] [] [] t160164 = true := by
  decide +kernel
def t160163 : CertTree := (.conflictDup 1 3 5 7)
theorem t160163_ok : checkTreeNode 11 72 12 [1,3,11,10,9,6,8,0,2,5] [] [] t160163 = true := by
  decide +kernel
def t160162 : CertTree := (.branch false t190004 [(2,t190005),(7,t190006)])
theorem t160162_ok : checkTreeNode 11 72 12 [1,3,0,10,9,6,8,0,2,5] [11] [] t160162 = true := by
  dsimp only [t160162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190004_ok,t190005_ok,t190006_ok]
  decide +kernel
def t160161 : CertTree := (.conflictDup 4 6 7 10)
theorem t160161_ok : checkTreeNode 11 72 12 [1,3,0,9,11,6,8,10,2,5] [] [] t160161 = true := by
  decide +kernel
def t160160 : CertTree := (.conflictDup 2 4 6 9)
theorem t160160_ok : checkTreeNode 11 72 12 [1,3,11,9,0,6,8,10,2,5] [] [] t160160 = true := by
  decide +kernel
def t160159 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160159_ok : checkTreeNode 11 72 12 [1,3,0,9,0,6,8,10,2,5] [11] [] t160159 = true := by
  decide +kernel
def t160158 : CertTree := (.conflictDup 3 5 6 8)
theorem t160158_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,8,11,2,5] [] [] t160158 = true := by
  decide +kernel
def t160157 : CertTree := (.conflictDup 1 3 5 7)
theorem t160157_ok : checkTreeNode 11 72 12 [1,3,11,9,10,6,8,0,2,5] [] [] t160157 = true := by
  decide +kernel
def t160156 : CertTree := (.branch false t190001 [(2,t190002),(7,t190003)])
theorem t160156_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,8,0,2,5] [11] [] t160156 = true := by
  dsimp only [t160156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190001_ok,t190002_ok,t190003_ok]
  decide +kernel
def t160155 : CertTree := (.conflictDup 0 3 7 9)
theorem t160155_ok : checkTreeNode 11 72 12 [1,3,9,0,10,6,8,11,2,5] [] [] t160155 = true := by
  decide +kernel
def t160154 : CertTree := (.conflictDup 0 4 4 7)
theorem t160154_ok : checkTreeNode 11 72 12 [1,3,9,11,10,6,8,0,2,5] [] [] t160154 = true := by
  decide +kernel
def t160153 : CertTree := (.dual 10002 [(1667,p 0x152907162106),(5000,p 0x2108)] [])
theorem t160153_ok : checkTreeNode 11 72 12 [1,3,9,0,10,6,8,0,2,5] [11] [] t160153 = true := by
  decide +kernel
def t160152 : CertTree := (.conflictDup 0 3 7 9)
theorem t160152_ok : checkTreeNode 11 72 12 [1,3,9,10,0,6,8,11,2,5] [] [] t160152 = true := by
  decide +kernel
def t160151 : CertTree := (.advance 1 3 t190000)
theorem t160151_ok : checkTreeNode 11 72 12 [1,3,9,10,11,6,8,0,2,5] [] [] t160151 = true := by
  dsimp only [t160151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190000_ok]
  decide +kernel
def t160150 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t160150_ok : checkTreeNode 11 72 12 [1,3,9,10,0,6,8,0,2,5] [11] [] t160150 = true := by
  decide +kernel
def t160149 : CertTree := (.branch false t189997 [(2,t189998),(6,t189999)])
theorem t160149_ok : checkTreeNode 11 72 12 [1,3,0,10,8,6,0,9,2,5] [] [] t160149 = true := by
  dsimp only [t160149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189997_ok,t189998_ok,t189999_ok]
  decide +kernel
def t160148 : CertTree := (.conflictDup 3 5 6 8)
theorem t160148_ok : checkTreeNode 11 72 12 [1,3,0,11,8,6,9,10,2,5] [] [] t160148 = true := by
  decide +kernel
def t160147 : CertTree := (.conflictDup 0 3 5 7)
theorem t160147_ok : checkTreeNode 11 72 12 [1,3,11,0,8,6,9,10,2,5] [] [] t160147 = true := by
  decide +kernel
def t160146 : CertTree := (.dual 10001 [(1429,p 0xb24318818c2),(4285,p 0x1218c6)] [])
theorem t160146_ok : checkTreeNode 11 72 12 [1,3,0,0,8,6,9,10,2,5] [11] [] t160146 = true := by
  decide +kernel
def t160145 : CertTree := (.conflictDup 3 5 7 10)
theorem t160145_ok : checkTreeNode 11 72 12 [1,3,0,10,8,6,9,11,2,5] [] [] t160145 = true := by
  decide +kernel
def t160144 : CertTree := (.conflictDup 0 3 5 7)
theorem t160144_ok : checkTreeNode 11 72 12 [1,3,11,10,8,6,9,0,2,5] [] [] t160144 = true := by
  decide +kernel
def t160143 : CertTree := (.branch false t189994 [(2,t189995),(7,t189996)])
theorem t160143_ok : checkTreeNode 11 72 12 [1,3,0,10,8,6,9,0,2,5] [11] [] t160143 = true := by
  dsimp only [t160143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189994_ok,t189995_ok,t189996_ok]
  decide +kernel
def t160142 : CertTree := (.conflictDup 3 6 6 9)
theorem t160142_ok : checkTreeNode 11 72 12 [1,3,0,9,8,6,10,11,2,5] [] [] t160142 = true := by
  decide +kernel
def t160141 : CertTree := (.conflictDup 0 4 4 7)
theorem t160141_ok : checkTreeNode 11 72 12 [1,3,11,9,8,6,10,0,2,5] [] [] t160141 = true := by
  decide +kernel
def t160140 : CertTree := (.branch false t189991 [(2,t189992),(7,t189993)])
theorem t160140_ok : checkTreeNode 11 72 12 [1,3,0,9,8,6,10,0,2,5] [11] [] t160140 = true := by
  dsimp only [t160140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189991_ok,t189992_ok,t189993_ok]
  decide +kernel
def t160139 : CertTree := (.conflictDup 0 3 7 9)
theorem t160139_ok : checkTreeNode 11 72 12 [1,3,9,0,8,6,10,11,2,5] [] [] t160139 = true := by
  decide +kernel
def t160138 : CertTree := (.conflictDup 0 4 4 7)
theorem t160138_ok : checkTreeNode 11 72 12 [1,3,9,11,8,6,10,0,2,5] [] [] t160138 = true := by
  decide +kernel
def t160137 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t160137_ok : checkTreeNode 11 72 12 [1,3,9,0,8,6,10,0,2,5] [11] [] t160137 = true := by
  decide +kernel
def t160136 : CertTree := (.conflictDup 3 5 7 10)
theorem t160136_ok : checkTreeNode 11 72 12 [1,3,9,10,8,6,0,11,2,5] [] [] t160136 = true := by
  decide +kernel
def t160135 : CertTree := (.advance 1 3 t189990)
theorem t160135_ok : checkTreeNode 11 72 12 [1,3,9,10,8,6,11,0,2,5] [] [] t160135 = true := by
  dsimp only [t160135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189990_ok]
  decide +kernel
def t160134 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t160134_ok : checkTreeNode 11 72 12 [1,3,9,10,8,6,0,0,2,5] [11] [] t160134 = true := by
  decide +kernel
def t160133 : CertTree := (.branch false t189987 [(4,t189988),(6,t189989)])
theorem t160133_ok : checkTreeNode 11 72 12 [1,3,10,8,0,6,0,9,2,5] [] [] t160133 = true := by
  dsimp only [t160133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189987_ok,t189988_ok,t189989_ok]
  decide +kernel
def t160132 : CertTree := (.conflictDup 4 6 7 10)
theorem t160132_ok : checkTreeNode 11 72 12 [1,3,0,8,11,6,9,10,2,5] [] [] t160132 = true := by
  decide +kernel
def t160131 : CertTree := (.conflictDup 2 4 6 8)
theorem t160131_ok : checkTreeNode 11 72 12 [1,3,11,8,0,6,9,10,2,5] [] [] t160131 = true := by
  decide +kernel
def t160130 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t160130_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,9,10,2,5] [11] [] t160130 = true := by
  decide +kernel
def t160129 : CertTree := (.conflictDup 3 5 7 10)
theorem t160129_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,9,11,2,5] [] [] t160129 = true := by
  decide +kernel
def t160128 : CertTree := (.conflictDup 0 3 5 7)
theorem t160128_ok : checkTreeNode 11 72 12 [1,3,11,8,10,6,9,0,2,5] [] [] t160128 = true := by
  decide +kernel
def t160127 : CertTree := (.branch false t189984 [(2,t189985),(7,t189986)])
theorem t160127_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,9,0,2,5] [11] [] t160127 = true := by
  dsimp only [t160127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189984_ok,t189985_ok,t189986_ok]
  decide +kernel
def t160126 : CertTree := (.conflictDup 2 4 7 10)
theorem t160126_ok : checkTreeNode 11 72 12 [1,3,10,8,0,6,9,11,2,5] [] [] t160126 = true := by
  decide +kernel
def t160125 : CertTree := (.branch false t189982 [(7,t189983)])
theorem t160125_ok : checkTreeNode 11 72 12 [1,3,10,8,11,6,9,0,2,5] [] [] t160125 = true := by
  dsimp only [t160125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189982_ok,t189983_ok]
  decide +kernel
def t160124 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t160124_ok : checkTreeNode 11 72 12 [1,3,10,8,0,6,9,0,2,5] [11] [] t160124 = true := by
  decide +kernel
def t160123 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t160123_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,9,11,2,5] [10] [] t160123 = true := by
  decide +kernel
def t160122 : CertTree := (.branch false t189979 [(2,t189980),(7,t189981)])
theorem t160122_ok : checkTreeNode 11 72 12 [1,3,0,8,11,6,9,0,2,5] [10] [] t160122 = true := by
  dsimp only [t160122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189979_ok,t189980_ok,t189981_ok]
  decide +kernel
def t160121 : CertTree := (.conflictDup 0 3 5 7)
theorem t160121_ok : checkTreeNode 11 72 12 [1,3,11,8,0,6,9,0,2,5] [10] [] t160121 = true := by
  decide +kernel
def t160120 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t160120_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,9,0,2,5] [11,10] [] t160120 = true := by
  decide +kernel
def t160119 : CertTree := (.conflictDup 3 6 6 9)
theorem t160119_ok : checkTreeNode 11 72 12 [1,3,0,8,9,6,10,11,2,5] [] [] t160119 = true := by
  decide +kernel
def t160118 : CertTree := (.conflictDup 0 3 4 6)
theorem t160118_ok : checkTreeNode 11 72 12 [1,3,11,8,9,6,10,0,2,5] [] [] t160118 = true := by
  decide +kernel
def t160117 : CertTree := (.branch false t189976 [(2,t189977),(7,t189978)])
theorem t160117_ok : checkTreeNode 11 72 12 [1,3,0,8,9,6,10,0,2,5] [11] [] t160117 = true := by
  dsimp only [t160117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189976_ok,t189977_ok,t189978_ok]
  decide +kernel
def t160116 : CertTree := (.conflictDup 2 4 7 10)
theorem t160116_ok : checkTreeNode 11 72 12 [1,3,10,8,9,6,0,11,2,5] [] [] t160116 = true := by
  decide +kernel
def t160115 : CertTree := (.conflictDup 3 5 5 7)
theorem t160115_ok : checkTreeNode 11 72 12 [1,3,10,8,9,6,11,0,2,5] [] [] t160115 = true := by
  decide +kernel
def t160114 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t160114_ok : checkTreeNode 11 72 12 [1,3,10,8,9,6,0,0,2,5] [11] [] t160114 = true := by
  decide +kernel
def t160113 : CertTree := (.conflictDup 0 3 7 9)
theorem t160113_ok : checkTreeNode 11 72 12 [1,3,9,8,0,6,10,11,2,5] [] [] t160113 = true := by
  decide +kernel
def t160112 : CertTree := (.conflictDup 2 4 4 6)
theorem t160112_ok : checkTreeNode 11 72 12 [1,3,9,8,11,6,10,0,2,5] [] [] t160112 = true := by
  decide +kernel
def t160111 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t160111_ok : checkTreeNode 11 72 12 [1,3,9,8,0,6,10,0,2,5] [11] [] t160111 = true := by
  decide +kernel
def t160110 : CertTree := (.conflictDup 3 5 7 10)
theorem t160110_ok : checkTreeNode 11 72 12 [1,3,9,8,10,6,0,11,2,5] [] [] t160110 = true := by
  decide +kernel
def t160109 : CertTree := (.conflictDup 2 4 5 7)
theorem t160109_ok : checkTreeNode 11 72 12 [1,3,9,8,10,6,11,0,2,5] [] [] t160109 = true := by
  decide +kernel
def t160108 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t160108_ok : checkTreeNode 11 72 12 [1,3,9,8,10,6,0,0,2,5] [11] [] t160108 = true := by
  decide +kernel
def t160107 : CertTree := (.advance 0 3 t189975)
theorem t160107_ok : checkTreeNode 11 72 12 [1,3,8,10,0,6,9,0,2,5] [] [] t160107 = true := by
  dsimp only [t160107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189975_ok]
  decide +kernel
def t160106 : CertTree := (.advance 0 3 t189974)
theorem t160106_ok : checkTreeNode 11 72 12 [1,3,8,10,9,6,0,0,2,5] [] [] t160106 = true := by
  dsimp only [t160106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189974_ok]
  decide +kernel
def t160105 : CertTree := (.advance 0 3 t189973)
theorem t160105_ok : checkTreeNode 11 72 12 [1,3,8,9,0,6,10,0,2,5] [] [] t160105 = true := by
  dsimp only [t160105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189973_ok]
  decide +kernel
def t160104 : CertTree := (.advance 0 3 t189972)
theorem t160104_ok : checkTreeNode 11 72 12 [1,3,8,9,10,6,0,0,2,5] [] [] t160104 = true := by
  dsimp only [t160104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189972_ok]
  decide +kernel
def t123823 : CertTree := (.branch false t160169 [(2,t160170),(4,t160171),(6,t160172)])
theorem t123823_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,0,8,2,5] [] [] t123823 = true := by
  dsimp only [t123823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160169_ok,t160170_ok,t160171_ok,t160172_ok]
  decide +kernel
def t123822 : CertTree := (.conflictDup 4 6 7 10)
theorem t123822_ok : checkTreeNode 11 72 11 [1,3,0,0,10,6,8,9,2,5] [] [] t123822 = true := by
  decide +kernel
def t123821 : CertTree := (.advance 7 9 t160168)
theorem t123821_ok : checkTreeNode 11 72 11 [1,3,0,10,0,6,8,9,2,5] [] [] t123821 = true := by
  dsimp only [t123821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160168_ok]
  decide +kernel
def t123820 : CertTree := (.conflictDup 0 3 5 7)
theorem t123820_ok : checkTreeNode 11 72 11 [1,3,10,0,0,6,8,9,2,5] [] [] t123820 = true := by
  decide +kernel
def t123819 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t123819_ok : checkTreeNode 11 72 11 [1,3,0,0,0,6,8,9,2,5] [10] [] t123819 = true := by
  decide +kernel
def t123818 : CertTree := (.branch false t160165 [(2,t160166),(3,t160167)])
theorem t123818_ok : checkTreeNode 11 72 11 [1,3,0,0,9,6,8,10,2,5] [] [] t123818 = true := by
  dsimp only [t123818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160165_ok,t160166_ok,t160167_ok]
  decide +kernel
def t123817 : CertTree := (.branch false t160162 [(2,t160163),(7,t160164)])
theorem t123817_ok : checkTreeNode 11 72 11 [1,3,0,10,9,6,8,0,2,5] [] [] t123817 = true := by
  dsimp only [t123817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160162_ok,t160163_ok,t160164_ok]
  decide +kernel
def t123816 : CertTree := (.conflictDup 0 3 5 7)
theorem t123816_ok : checkTreeNode 11 72 11 [1,3,10,0,9,6,8,0,2,5] [] [] t123816 = true := by
  decide +kernel
def t123815 : CertTree := (.dual 3 [(1,p 0x14840b1c318818c2)] [])
theorem t123815_ok : checkTreeNode 11 72 11 [1,3,0,0,9,6,8,0,2,5] [10] [] t123815 = true := by
  decide +kernel
def t123814 : CertTree := (.branch false t160159 [(2,t160160),(4,t160161)])
theorem t123814_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,8,10,2,5] [] [] t123814 = true := by
  dsimp only [t123814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160159_ok,t160160_ok,t160161_ok]
  decide +kernel
def t123813 : CertTree := (.branch false t160156 [(2,t160157),(7,t160158)])
theorem t123813_ok : checkTreeNode 11 72 11 [1,3,0,9,10,6,8,0,2,5] [] [] t123813 = true := by
  dsimp only [t123813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160156_ok,t160157_ok,t160158_ok]
  decide +kernel
def t123812 : CertTree := (.conflictDup 0 3 5 7)
theorem t123812_ok : checkTreeNode 11 72 11 [1,3,10,9,0,6,8,0,2,5] [] [] t123812 = true := by
  decide +kernel
def t123811 : CertTree := (.dual 9999 [(833,p 0x2a520e25061e314824418820c2),(1667,p 0x9420314a1c318818c2)] [])
theorem t123811_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,8,0,2,5] [10] [] t123811 = true := by
  decide +kernel
def t123810 : CertTree := (.conflictDup 1 3 7 9)
theorem t123810_ok : checkTreeNode 11 72 11 [1,3,9,0,0,6,8,10,2,5] [] [] t123810 = true := by
  decide +kernel
def t123809 : CertTree := (.branch false t160153 [(3,t160154),(7,t160155)])
theorem t123809_ok : checkTreeNode 11 72 11 [1,3,9,0,10,6,8,0,2,5] [] [] t123809 = true := by
  dsimp only [t123809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160153_ok,t160154_ok,t160155_ok]
  decide +kernel
def t123808 : CertTree := (.branch false t160150 [(4,t160151),(7,t160152)])
theorem t123808_ok : checkTreeNode 11 72 11 [1,3,9,10,0,6,8,0,2,5] [] [] t123808 = true := by
  dsimp only [t123808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160150_ok,t160151_ok,t160152_ok]
  decide +kernel
def t123807 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t123807_ok : checkTreeNode 11 72 11 [1,3,9,0,0,6,8,0,2,5] [10] [] t123807 = true := by
  decide +kernel
def t123806 : CertTree := (.conflictDup 5 7 7 10)
theorem t123806_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,10,9,2,5] [] [] t123806 = true := by
  decide +kernel
def t123805 : CertTree := (.advance 7 9 t160149)
theorem t123805_ok : checkTreeNode 11 72 11 [1,3,0,10,8,6,0,9,2,5] [] [] t123805 = true := by
  dsimp only [t123805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160149_ok]
  decide +kernel
def t123804 : CertTree := (.conflictDup 0 3 4 6)
theorem t123804_ok : checkTreeNode 11 72 11 [1,3,10,0,8,6,0,9,2,5] [] [] t123804 = true := by
  decide +kernel
def t123803 : CertTree := (.dual 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730b1c318818c2)] [])
theorem t123803_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,0,9,2,5] [10] [] t123803 = true := by
  decide +kernel
def t123802 : CertTree := (.branch false t160146 [(2,t160147),(3,t160148)])
theorem t123802_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,9,10,2,5] [] [] t123802 = true := by
  dsimp only [t123802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160146_ok,t160147_ok,t160148_ok]
  decide +kernel
def t123801 : CertTree := (.branch false t160143 [(2,t160144),(7,t160145)])
theorem t123801_ok : checkTreeNode 11 72 11 [1,3,0,10,8,6,9,0,2,5] [] [] t123801 = true := by
  dsimp only [t123801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160143_ok,t160144_ok,t160145_ok]
  decide +kernel
def t123800 : CertTree := (.conflictDup 0 3 4 6)
theorem t123800_ok : checkTreeNode 11 72 11 [1,3,10,0,8,6,9,0,2,5] [] [] t123800 = true := by
  decide +kernel
def t123799 : CertTree := (.dual 3 [(1,p 0x14840b1c318818c2)] [])
theorem t123799_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,9,0,2,5] [10] [] t123799 = true := by
  decide +kernel
def t123798 : CertTree := (.conflictDup 3 5 7 10)
theorem t123798_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,0,10,2,5] [] [] t123798 = true := by
  decide +kernel
def t123797 : CertTree := (.branch false t160140 [(2,t160141),(7,t160142)])
theorem t123797_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,10,0,2,5] [] [] t123797 = true := by
  dsimp only [t123797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160140_ok,t160141_ok,t160142_ok]
  decide +kernel
def t123796 : CertTree := (.conflictDup 0 3 4 6)
theorem t123796_ok : checkTreeNode 11 72 11 [1,3,10,9,8,6,0,0,2,5] [] [] t123796 = true := by
  decide +kernel
def t123795 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t123795_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,0,0,2,5] [10] [] t123795 = true := by
  decide +kernel
def t123794 : CertTree := (.conflictDup 1 3 7 9)
theorem t123794_ok : checkTreeNode 11 72 11 [1,3,9,0,8,6,0,10,2,5] [] [] t123794 = true := by
  decide +kernel
def t123793 : CertTree := (.branch false t160137 [(3,t160138),(7,t160139)])
theorem t123793_ok : checkTreeNode 11 72 11 [1,3,9,0,8,6,10,0,2,5] [] [] t123793 = true := by
  dsimp only [t123793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160137_ok,t160138_ok,t160139_ok]
  decide +kernel
def t123792 : CertTree := (.branch false t160134 [(6,t160135),(7,t160136)])
theorem t123792_ok : checkTreeNode 11 72 11 [1,3,9,10,8,6,0,0,2,5] [] [] t123792 = true := by
  dsimp only [t123792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160134_ok,t160135_ok,t160136_ok]
  decide +kernel
def t123791 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t123791_ok : checkTreeNode 11 72 11 [1,3,9,0,8,6,0,0,2,5] [10] [] t123791 = true := by
  decide +kernel
def t123790 : CertTree := (.conflictDup 5 7 7 10)
theorem t123790_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,10,9,2,5] [] [] t123790 = true := by
  decide +kernel
def t123789 : CertTree := (.conflictDup 4 6 7 10)
theorem t123789_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,0,9,2,5] [] [] t123789 = true := by
  decide +kernel
def t123788 : CertTree := (.advance 7 9 t160133)
theorem t123788_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,0,9,2,5] [] [] t123788 = true := by
  dsimp only [t123788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160133_ok]
  decide +kernel
def t123787 : CertTree := (.dual 10 [(1,p 0x1520e61e31482c418820c2),(1,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123787_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,0,9,2,5] [10] [] t123787 = true := by
  decide +kernel
def t123786 : CertTree := (.branch false t160130 [(2,t160131),(4,t160132)])
theorem t123786_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,9,10,2,5] [] [] t123786 = true := by
  dsimp only [t123786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160130_ok,t160131_ok,t160132_ok]
  decide +kernel
def t123785 : CertTree := (.branch false t160127 [(2,t160128),(7,t160129)])
theorem t123785_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,9,0,2,5] [] [] t123785 = true := by
  dsimp only [t123785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160127_ok,t160128_ok,t160129_ok]
  decide +kernel
def t123784 : CertTree := (.branch false t160124 [(4,t160125),(7,t160126)])
theorem t123784_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,9,0,2,5] [] [] t123784 = true := by
  dsimp only [t123784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160124_ok,t160125_ok,t160126_ok]
  decide +kernel
def t123783 : CertTree := (.branch false t160120 [(2,t160121),(4,t160122),(7,t160123)])
theorem t123783_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,9,0,2,5] [10] [] t123783 = true := by
  dsimp only [t123783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160120_ok,t160121_ok,t160122_ok,t160123_ok]
  decide +kernel
def t123782 : CertTree := (.conflictDup 3 5 7 10)
theorem t123782_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,0,10,2,5] [] [] t123782 = true := by
  decide +kernel
def t123781 : CertTree := (.branch false t160117 [(2,t160118),(7,t160119)])
theorem t123781_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,10,0,2,5] [] [] t123781 = true := by
  dsimp only [t123781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160117_ok,t160118_ok,t160119_ok]
  decide +kernel
def t123780 : CertTree := (.branch false t160114 [(6,t160115),(7,t160116)])
theorem t123780_ok : checkTreeNode 11 72 11 [1,3,10,8,9,6,0,0,2,5] [] [] t123780 = true := by
  dsimp only [t123780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160114_ok,t160115_ok,t160116_ok]
  decide +kernel
def t123779 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t123779_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,0,0,2,5] [10] [] t123779 = true := by
  decide +kernel
def t123778 : CertTree := (.conflictDup 2 4 7 10)
theorem t123778_ok : checkTreeNode 11 72 11 [1,3,9,8,0,6,0,10,2,5] [] [] t123778 = true := by
  decide +kernel
def t123777 : CertTree := (.branch false t160111 [(4,t160112),(7,t160113)])
theorem t123777_ok : checkTreeNode 11 72 11 [1,3,9,8,0,6,10,0,2,5] [] [] t123777 = true := by
  dsimp only [t123777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160111_ok,t160112_ok,t160113_ok]
  decide +kernel
def t123776 : CertTree := (.branch false t160108 [(6,t160109),(7,t160110)])
theorem t123776_ok : checkTreeNode 11 72 11 [1,3,9,8,10,6,0,0,2,5] [] [] t123776 = true := by
  dsimp only [t123776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160108_ok,t160109_ok,t160110_ok]
  decide +kernel
def t123775 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t123775_ok : checkTreeNode 11 72 11 [1,3,9,8,0,6,0,0,2,5] [10] [] t123775 = true := by
  decide +kernel
def t123774 : CertTree := (.conflictDup 0 3 7 9)
theorem t123774_ok : checkTreeNode 11 72 11 [1,3,8,0,0,6,9,10,2,5] [] [] t123774 = true := by
  decide +kernel
def t123773 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t123773_ok : checkTreeNode 11 72 11 [1,3,8,0,10,6,9,0,2,5] [] [] t123773 = true := by
  decide +kernel
def t123772 : CertTree := (.advance 1 3 t160107)
theorem t123772_ok : checkTreeNode 11 72 11 [1,3,8,10,0,6,9,0,2,5] [] [] t123772 = true := by
  dsimp only [t123772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160107_ok]
  decide +kernel
def t123771 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t123771_ok : checkTreeNode 11 72 11 [1,3,8,0,0,6,9,0,2,5] [10] [] t123771 = true := by
  decide +kernel
def t123770 : CertTree := (.conflictDup 0 3 7 9)
theorem t123770_ok : checkTreeNode 11 72 11 [1,3,8,0,9,6,0,10,2,5] [] [] t123770 = true := by
  decide +kernel
def t123769 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t123769_ok : checkTreeNode 11 72 11 [1,3,8,0,9,6,10,0,2,5] [] [] t123769 = true := by
  decide +kernel
def t123768 : CertTree := (.advance 1 3 t160106)
theorem t123768_ok : checkTreeNode 11 72 11 [1,3,8,10,9,6,0,0,2,5] [] [] t123768 = true := by
  dsimp only [t123768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160106_ok]
  decide +kernel
def t123767 : CertTree := (.dual 2 [(1,p 0x2639ce),(1,p 0x39ce)] [])
theorem t123767_ok : checkTreeNode 11 72 11 [1,3,8,0,9,6,0,0,2,5] [10] [] t123767 = true := by
  decide +kernel
def t123766 : CertTree := (.conflictDup 2 4 7 10)
theorem t123766_ok : checkTreeNode 11 72 11 [1,3,8,9,0,6,0,10,2,5] [] [] t123766 = true := by
  decide +kernel
def t123765 : CertTree := (.advance 1 3 t160105)
theorem t123765_ok : checkTreeNode 11 72 11 [1,3,8,9,0,6,10,0,2,5] [] [] t123765 = true := by
  dsimp only [t123765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160105_ok]
  decide +kernel
def t123764 : CertTree := (.advance 1 3 t160104)
theorem t123764_ok : checkTreeNode 11 72 11 [1,3,8,9,10,6,0,0,2,5] [] [] t123764 = true := by
  dsimp only [t123764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160104_ok]
  decide +kernel
def t123763 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t123763_ok : checkTreeNode 11 72 11 [1,3,8,9,0,6,0,0,2,5] [10] [] t123763 = true := by
  decide +kernel
def t84965 : CertTree := (.conflictDup 5 7 7 10)
theorem t84965_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,9,8,2,5] [] [] t84965 = true := by
  decide +kernel
def t84964 : CertTree := (.conflictDup 4 6 7 10)
theorem t84964_ok : checkTreeNode 11 72 10 [1,3,0,0,9,6,0,8,2,5] [] [] t84964 = true := by
  decide +kernel
def t84963 : CertTree := (.advance 7 9 t123823)
theorem t84963_ok : checkTreeNode 11 72 10 [1,3,0,9,0,6,0,8,2,5] [] [] t84963 = true := by
  dsimp only [t84963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123823_ok]
  decide +kernel
def t84962 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t84962_ok : checkTreeNode 11 72 10 [1,3,9,0,0,6,0,8,2,5] [] [] t84962 = true := by
  decide +kernel
def t84961 : CertTree := (.dual 4 [(1,p 0x1e39cc34b1c318818c2),(1,p 0x3c739859218c6)] [])
theorem t84961_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,0,8,2,5] [9] [] t84961 = true := by
  decide +kernel
def t84960 : CertTree := (.branch false t123819 [(2,t123820),(3,t123821),(4,t123822)])
theorem t84960_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,8,9,2,5] [] [] t84960 = true := by
  dsimp only [t84960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123819_ok,t123820_ok,t123821_ok,t123822_ok]
  decide +kernel
def t84959 : CertTree := (.branch false t123815 [(2,t123816),(3,t123817),(7,t123818)])
theorem t84959_ok : checkTreeNode 11 72 10 [1,3,0,0,9,6,8,0,2,5] [] [] t84959 = true := by
  dsimp only [t84959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123815_ok,t123816_ok,t123817_ok,t123818_ok]
  decide +kernel
def t84958 : CertTree := (.branch false t123811 [(2,t123812),(4,t123813),(7,t123814)])
theorem t84958_ok : checkTreeNode 11 72 10 [1,3,0,9,0,6,8,0,2,5] [] [] t84958 = true := by
  dsimp only [t84958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123811_ok,t123812_ok,t123813_ok,t123814_ok]
  decide +kernel
def t84957 : CertTree := (.branch false t123807 [(3,t123808),(4,t123809),(7,t123810)])
theorem t84957_ok : checkTreeNode 11 72 10 [1,3,9,0,0,6,8,0,2,5] [] [] t84957 = true := by
  dsimp only [t84957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123807_ok,t123808_ok,t123809_ok,t123810_ok]
  decide +kernel
def t84956 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t84956_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,8,0,2,5] [9] [] t84956 = true := by
  decide +kernel
def t84955 : CertTree := (.branch false t123803 [(2,t123804),(3,t123805),(6,t123806)])
theorem t84955_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,0,9,2,5] [] [] t84955 = true := by
  dsimp only [t84955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123803_ok,t123804_ok,t123805_ok,t123806_ok]
  decide +kernel
def t84954 : CertTree := (.branch false t123799 [(2,t123800),(3,t123801),(7,t123802)])
theorem t84954_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,9,0,2,5] [] [] t84954 = true := by
  dsimp only [t84954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123799_ok,t123800_ok,t123801_ok,t123802_ok]
  decide +kernel
def t84953 : CertTree := (.branch false t123795 [(2,t123796),(6,t123797),(7,t123798)])
theorem t84953_ok : checkTreeNode 11 72 10 [1,3,0,9,8,6,0,0,2,5] [] [] t84953 = true := by
  dsimp only [t84953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123795_ok,t123796_ok,t123797_ok,t123798_ok]
  decide +kernel
def t84952 : CertTree := (.branch false t123791 [(3,t123792),(6,t123793),(7,t123794)])
theorem t84952_ok : checkTreeNode 11 72 10 [1,3,9,0,8,6,0,0,2,5] [] [] t84952 = true := by
  dsimp only [t84952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123791_ok,t123792_ok,t123793_ok,t123794_ok]
  decide +kernel
def t84951 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t84951_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,0,0,2,5] [9] [] t84951 = true := by
  decide +kernel
def t84950 : CertTree := (.branch false t123787 [(2,t123788),(4,t123789),(6,t123790)])
theorem t84950_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,0,9,2,5] [] [] t84950 = true := by
  dsimp only [t84950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123787_ok,t123788_ok,t123789_ok,t123790_ok]
  decide +kernel
def t84949 : CertTree := (.branch false t123783 [(2,t123784),(4,t123785),(7,t123786)])
theorem t84949_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,9,0,2,5] [] [] t84949 = true := by
  dsimp only [t84949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123783_ok,t123784_ok,t123785_ok,t123786_ok]
  decide +kernel
def t84948 : CertTree := (.branch false t123779 [(2,t123780),(6,t123781),(7,t123782)])
theorem t84948_ok : checkTreeNode 11 72 10 [1,3,0,8,9,6,0,0,2,5] [] [] t84948 = true := by
  dsimp only [t84948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123779_ok,t123780_ok,t123781_ok,t123782_ok]
  decide +kernel
def t84947 : CertTree := (.branch false t123775 [(4,t123776),(6,t123777),(7,t123778)])
theorem t84947_ok : checkTreeNode 11 72 10 [1,3,9,8,0,6,0,0,2,5] [] [] t84947 = true := by
  dsimp only [t84947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123775_ok,t123776_ok,t123777_ok,t123778_ok]
  decide +kernel
def t84946 : CertTree := (.dual 10002 [(1667,p 0x5531ce61a314824418820c2),(1666,p 0x44739c294a),(1667,p 0x739c294a)] [])
theorem t84946_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,0,0,2,5] [9] [] t84946 = true := by
  decide +kernel
def t84945 : CertTree := (.conflictDup 1 3 7 9)
theorem t84945_ok : checkTreeNode 11 72 10 [1,3,8,0,0,6,0,9,2,5] [] [] t84945 = true := by
  decide +kernel
def t84944 : CertTree := (.branch false t123771 [(3,t123772),(4,t123773),(7,t123774)])
theorem t84944_ok : checkTreeNode 11 72 10 [1,3,8,0,0,6,9,0,2,5] [] [] t84944 = true := by
  dsimp only [t84944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123771_ok,t123772_ok,t123773_ok,t123774_ok]
  decide +kernel
def t84943 : CertTree := (.branch false t123767 [(3,t123768),(6,t123769),(7,t123770)])
theorem t84943_ok : checkTreeNode 11 72 10 [1,3,8,0,9,6,0,0,2,5] [] [] t84943 = true := by
  dsimp only [t84943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123767_ok,t123768_ok,t123769_ok,t123770_ok]
  decide +kernel
def t84942 : CertTree := (.branch false t123763 [(4,t123764),(6,t123765),(7,t123766)])
theorem t84942_ok : checkTreeNode 11 72 10 [1,3,8,9,0,6,0,0,2,5] [] [] t84942 = true := by
  dsimp only [t84942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123763_ok,t123764_ok,t123765_ok,t123766_ok]
  decide +kernel
def t84941 : CertTree := (.dual 10000 [(294,p 0x5551ce61e58a41852082102),(1471,p 0x2a88e730f2c420c2104),(588,p 0x2a78e730d24420c2104),(294,p 0x131ce7162108),(882,p 0x739c294a)] [])
theorem t84941_ok : checkTreeNode 11 72 10 [1,3,8,0,0,6,0,0,2,5] [9] [] t84941 = true := by
  decide +kernel
def t50782 : CertTree := (.branch false t84961 [(2,t84962),(3,t84963),(4,t84964),(6,t84965)])
theorem t50782_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,0,8,2,5] [] [] t50782 = true := by
  dsimp only [t50782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84961_ok,t84962_ok,t84963_ok,t84964_ok,t84965_ok]
  decide +kernel
def t50781 : CertTree := (.branch false t84956 [(2,t84957),(3,t84958),(4,t84959),(7,t84960)])
theorem t50781_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,8,0,2,5] [] [] t50781 = true := by
  dsimp only [t50781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84956_ok,t84957_ok,t84958_ok,t84959_ok,t84960_ok]
  decide +kernel
def t50780 : CertTree := (.branch false t84951 [(2,t84952),(3,t84953),(6,t84954),(7,t84955)])
theorem t50780_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,0,0,2,5] [] [] t50780 = true := by
  dsimp only [t50780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84951_ok,t84952_ok,t84953_ok,t84954_ok,t84955_ok]
  decide +kernel
def t50779 : CertTree := (.branch false t84946 [(2,t84947),(4,t84948),(6,t84949),(7,t84950)])
theorem t50779_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,0,0,2,5] [] [] t50779 = true := by
  dsimp only [t50779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84946_ok,t84947_ok,t84948_ok,t84949_ok,t84950_ok]
  decide +kernel
def t50778 : CertTree := (.branch false t84941 [(3,t84942),(4,t84943),(6,t84944),(7,t84945)])
theorem t50778_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,0,0,2,5] [] [] t50778 = true := by
  dsimp only [t50778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84941_ok,t84942_ok,t84943_ok,t84944_ok,t84945_ok]
  decide +kernel
def t50777 : CertTree := (.dual 10002 [(286,p 0xaaa51cc3cd24418820c2),(1143,p 0xa9e39cc34b1c318818c2),(1142,p 0x99e39cc3491c318818c2),(286,p 0x133c739869218c6),(1143,p 0x113c739869218c6)] [])
theorem t50777_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,0,0,2,5] [8] [] t50777 = true := by
  decide +kernel
def t26000 : CertTree := (.branch false t50777 [(2,t50778),(3,t50779),(4,t50780),(6,t50781),(7,t50782)])
theorem t26000_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,0,0,2,5] [] [] t26000 = true := by
  dsimp only [t26000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50777_ok,t50778_ok,t50779_ok,t50780_ok,t50781_ok,t50782_ok]
  decide +kernel
def t10544 : CertTree := (.advance 8 10 t26000)
theorem t10544_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,0,0,2,5] [] [] t10544 = true := by
  dsimp only [t10544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26000_ok]
  decide +kernel
end Pure11L72
