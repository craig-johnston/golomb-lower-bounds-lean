import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199499 : CertTree := (.conflictDup 3 7 7 10)
theorem t199499_ok : checkTreeNode 11 72 13 [3,1,0,10,9,2,5,12,8,6] [] [] t199499 = true := by
  decide +kernel
def t199498 : CertTree := (.conflictDup 0 3 4 7)
theorem t199498_ok : checkTreeNode 11 72 13 [3,1,12,10,9,2,5,0,8,6] [] [] t199498 = true := by
  decide +kernel
def t199497 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199497_ok : checkTreeNode 11 72 13 [3,1,0,10,9,2,5,0,8,6] [12] [] t199497 = true := by
  decide +kernel
def t199496 : CertTree := (.conflictDup 1 4 5 8)
theorem t199496_ok : checkTreeNode 11 72 13 [3,1,10,8,0,2,5,12,9,6] [] [] t199496 = true := by
  decide +kernel
def t199495 : CertTree := (.conflictDup 1 4 4 7)
theorem t199495_ok : checkTreeNode 11 72 13 [3,1,10,8,12,2,5,0,9,6] [] [] t199495 = true := by
  decide +kernel
def t199494 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t199494_ok : checkTreeNode 11 72 13 [3,1,10,8,0,2,5,0,9,6] [12] [] t199494 = true := by
  decide +kernel
def t199493 : CertTree := (.conflictDup 0 3 5 7)
theorem t199493_ok : checkTreeNode 11 72 13 [3,1,10,0,5,2,12,8,9,6] [] [] t199493 = true := by
  decide +kernel
def t199492 : CertTree := (.conflictDup 1 4 7 10)
theorem t199492_ok : checkTreeNode 11 72 13 [3,1,10,12,5,2,0,8,9,6] [] [] t199492 = true := by
  decide +kernel
def t199491 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t199491_ok : checkTreeNode 11 72 13 [3,1,10,0,5,2,0,8,9,6] [12] [] t199491 = true := by
  decide +kernel
def t199490 : CertTree := (.conflictDup 4 7 7 9)
theorem t199490_ok : checkTreeNode 11 72 13 [3,1,0,5,9,2,8,12,7,6] [] [] t199490 = true := by
  decide +kernel
def t199489 : CertTree := (.conflictDup 1 3 8 10)
theorem t199489_ok : checkTreeNode 11 72 13 [3,1,12,5,9,2,8,0,7,6] [] [] t199489 = true := by
  decide +kernel
def t199488 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199488_ok : checkTreeNode 11 72 13 [3,1,0,5,9,2,8,0,7,6] [12] [] t199488 = true := by
  decide +kernel
def t172255 : CertTree := (.branch false t199497 [(2,t199498),(7,t199499)])
theorem t172255_ok : checkTreeNode 11 72 12 [3,1,0,10,9,2,5,0,8,6] [] [] t172255 = true := by
  dsimp only [t172255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199497_ok,t199498_ok,t199499_ok]
  decide +kernel
def t172254 : CertTree := (.conflictDup 3 5 7 9)
theorem t172254_ok : checkTreeNode 11 72 12 [3,1,0,9,10,2,5,11,8,6] [] [] t172254 = true := by
  decide +kernel
def t172253 : CertTree := (.conflictDup 1 3 4 6)
theorem t172253_ok : checkTreeNode 11 72 12 [3,1,11,9,10,2,5,0,8,6] [] [] t172253 = true := by
  decide +kernel
def t172252 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172252_ok : checkTreeNode 11 72 12 [3,1,0,9,10,2,5,0,8,6] [11] [] t172252 = true := by
  decide +kernel
def t172251 : CertTree := (.branch false t199494 [(4,t199495),(7,t199496)])
theorem t172251_ok : checkTreeNode 11 72 12 [3,1,10,8,0,2,5,0,9,6] [] [] t172251 = true := by
  dsimp only [t172251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199494_ok,t199495_ok,t199496_ok]
  decide +kernel
def t172250 : CertTree := (.branch false t199491 [(3,t199492),(6,t199493)])
theorem t172250_ok : checkTreeNode 11 72 12 [3,1,10,0,5,2,0,8,9,6] [] [] t172250 = true := by
  dsimp only [t172250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199491_ok,t199492_ok,t199493_ok]
  decide +kernel
def t172249 : CertTree := (.conflictDup 4 6 8 10)
theorem t172249_ok : checkTreeNode 11 72 12 [3,1,0,5,11,2,8,9,7,6] [] [] t172249 = true := by
  decide +kernel
def t172248 : CertTree := (.conflictDup 2 4 7 9)
theorem t172248_ok : checkTreeNode 11 72 12 [3,1,11,5,0,2,8,9,7,6] [] [] t172248 = true := by
  decide +kernel
def t172247 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172247_ok : checkTreeNode 11 72 12 [3,1,0,5,0,2,8,9,7,6] [11] [] t172247 = true := by
  decide +kernel
def t172246 : CertTree := (.branch false t199488 [(2,t199489),(7,t199490)])
theorem t172246_ok : checkTreeNode 11 72 12 [3,1,0,5,9,2,8,0,7,6] [] [] t172246 = true := by
  dsimp only [t172246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199488_ok,t199489_ok,t199490_ok]
  decide +kernel
def t172245 : CertTree := (.conflictDup 3 6 7 9)
theorem t172245_ok : checkTreeNode 11 72 12 [3,1,0,5,11,2,7,10,8,6] [] [] t172245 = true := by
  decide +kernel
def t172244 : CertTree := (.conflictDup 1 4 6 8)
theorem t172244_ok : checkTreeNode 11 72 12 [3,1,11,5,0,2,7,10,8,6] [] [] t172244 = true := by
  decide +kernel
def t172243 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172243_ok : checkTreeNode 11 72 12 [3,1,0,5,0,2,7,10,8,6] [11] [] t172243 = true := by
  decide +kernel
def t137018 : CertTree := (.dual 9 [(3,p 0xb1c318818c2)] [])
theorem t137018_ok : checkTreeNode 11 72 11 [3,1,0,0,9,2,5,10,8,6] [] [] t137018 = true := by
  decide +kernel
def t137017 : CertTree := (.advance 4 6 t172255)
theorem t137017_ok : checkTreeNode 11 72 11 [3,1,0,10,9,2,5,0,8,6] [] [] t137017 = true := by
  dsimp only [t137017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172255_ok]
  decide +kernel
def t137016 : CertTree := (.conflictDup 0 3 8 10)
theorem t137016_ok : checkTreeNode 11 72 11 [3,1,10,0,9,2,5,0,8,6] [] [] t137016 = true := by
  decide +kernel
def t137015 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137015_ok : checkTreeNode 11 72 11 [3,1,0,0,9,2,5,0,8,6] [10] [] t137015 = true := by
  decide +kernel
def t137014 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t137014_ok : checkTreeNode 11 72 11 [3,1,0,9,0,2,5,10,8,6] [] [] t137014 = true := by
  decide +kernel
def t137013 : CertTree := (.branch false t172252 [(2,t172253),(7,t172254)])
theorem t137013_ok : checkTreeNode 11 72 11 [3,1,0,9,10,2,5,0,8,6] [] [] t137013 = true := by
  dsimp only [t137013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172252_ok,t172253_ok,t172254_ok]
  decide +kernel
def t137012 : CertTree := (.conflictDup 0 3 8 10)
theorem t137012_ok : checkTreeNode 11 72 11 [3,1,10,9,0,2,5,0,8,6] [] [] t137012 = true := by
  decide +kernel
def t137011 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137011_ok : checkTreeNode 11 72 11 [3,1,0,9,0,2,5,0,8,6] [10] [] t137011 = true := by
  decide +kernel
def t137010 : CertTree := (.conflictDup 6 8 8 10)
theorem t137010_ok : checkTreeNode 11 72 11 [3,1,0,8,0,2,5,10,9,6] [] [] t137010 = true := by
  decide +kernel
def t137009 : CertTree := (.dual 20 [(1,p 0x15290714830941442083c718830c2),(1,p 0xa928389418420a24418820c2)] [])
theorem t137009_ok : checkTreeNode 11 72 11 [3,1,0,8,10,2,5,0,9,6] [] [] t137009 = true := by
  decide +kernel
def t137008 : CertTree := (.advance 1 3 t172251)
theorem t137008_ok : checkTreeNode 11 72 11 [3,1,10,8,0,2,5,0,9,6] [] [] t137008 = true := by
  dsimp only [t137008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172251_ok]
  decide +kernel
def t137007 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137007_ok : checkTreeNode 11 72 11 [3,1,0,8,0,2,5,0,9,6] [10] [] t137007 = true := by
  decide +kernel
def t137006 : CertTree := (.conflictDup 4 7 7 9)
theorem t137006_ok : checkTreeNode 11 72 11 [3,1,0,0,5,2,10,9,8,6] [] [] t137006 = true := by
  decide +kernel
def t137005 : CertTree := (.conflictDup 3 6 7 9)
theorem t137005_ok : checkTreeNode 11 72 11 [3,1,0,10,5,2,0,9,8,6] [] [] t137005 = true := by
  decide +kernel
def t137004 : CertTree := (.conflictDup 0 3 8 10)
theorem t137004_ok : checkTreeNode 11 72 11 [3,1,10,0,5,2,0,9,8,6] [] [] t137004 = true := by
  decide +kernel
def t137003 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137003_ok : checkTreeNode 11 72 11 [3,1,0,0,5,2,0,9,8,6] [10] [] t137003 = true := by
  decide +kernel
def t137002 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t137002_ok : checkTreeNode 11 72 11 [3,1,0,0,5,2,9,10,8,6] [] [] t137002 = true := by
  decide +kernel
def t137001 : CertTree := (.dual 9997 [(714,p 0x15290714830a41442083c718830c2),(715,p 0x4210)] [])
theorem t137001_ok : checkTreeNode 11 72 11 [3,1,0,10,5,2,9,0,8,6] [] [] t137001 = true := by
  decide +kernel
def t137000 : CertTree := (.conflictDup 0 3 8 10)
theorem t137000_ok : checkTreeNode 11 72 11 [3,1,10,0,5,2,9,0,8,6] [] [] t137000 = true := by
  decide +kernel
def t136999 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136999_ok : checkTreeNode 11 72 11 [3,1,0,0,5,2,9,0,8,6] [10] [] t136999 = true := by
  decide +kernel
def t136998 : CertTree := (.conflictDup 4 7 7 9)
theorem t136998_ok : checkTreeNode 11 72 11 [3,1,0,0,5,2,10,8,9,6] [] [] t136998 = true := by
  decide +kernel
def t136997 : CertTree := (.conflictDup 3 5 8 10)
theorem t136997_ok : checkTreeNode 11 72 11 [3,1,0,10,5,2,0,8,9,6] [] [] t136997 = true := by
  decide +kernel
def t136996 : CertTree := (.advance 1 3 t172250)
theorem t136996_ok : checkTreeNode 11 72 11 [3,1,10,0,5,2,0,8,9,6] [] [] t136996 = true := by
  dsimp only [t136996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172250_ok]
  decide +kernel
def t136995 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136995_ok : checkTreeNode 11 72 11 [3,1,0,0,5,2,0,8,9,6] [10] [] t136995 = true := by
  decide +kernel
def t136994 : CertTree := (.conflictDup 4 7 7 10)
theorem t136994_ok : checkTreeNode 11 72 11 [3,1,0,5,10,2,9,8,7,6] [] [] t136994 = true := by
  decide +kernel
def t136993 : CertTree := (.conflictDup 2 4 7 9)
theorem t136993_ok : checkTreeNode 11 72 11 [3,1,10,5,0,2,9,8,7,6] [] [] t136993 = true := by
  decide +kernel
def t136992 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136992_ok : checkTreeNode 11 72 11 [3,1,0,5,0,2,9,8,7,6] [10] [] t136992 = true := by
  decide +kernel
def t136991 : CertTree := (.conflictDup 4 7 7 10)
theorem t136991_ok : checkTreeNode 11 72 11 [3,1,0,5,9,2,10,8,7,6] [] [] t136991 = true := by
  decide +kernel
def t136990 : CertTree := (.conflictDup 2 4 7 9)
theorem t136990_ok : checkTreeNode 11 72 11 [3,1,10,5,9,2,0,8,7,6] [] [] t136990 = true := by
  decide +kernel
def t136989 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t136989_ok : checkTreeNode 11 72 11 [3,1,0,5,9,2,0,8,7,6] [10] [] t136989 = true := by
  decide +kernel
def t136988 : CertTree := (.branch false t172247 [(2,t172248),(4,t172249)])
theorem t136988_ok : checkTreeNode 11 72 11 [3,1,0,5,0,2,8,9,7,6] [] [] t136988 = true := by
  dsimp only [t136988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172247_ok,t172248_ok,t172249_ok]
  decide +kernel
def t136987 : CertTree := (.advance 4 6 t172246)
theorem t136987_ok : checkTreeNode 11 72 11 [3,1,0,5,9,2,8,0,7,6] [] [] t136987 = true := by
  dsimp only [t136987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172246_ok]
  decide +kernel
def t136986 : CertTree := (.conflictDup 4 7 7 10)
theorem t136986_ok : checkTreeNode 11 72 11 [3,1,0,5,10,2,9,7,8,6] [] [] t136986 = true := by
  decide +kernel
def t136985 : CertTree := (.conflictDup 0 3 8 10)
theorem t136985_ok : checkTreeNode 11 72 11 [3,1,10,5,0,2,9,7,8,6] [] [] t136985 = true := by
  decide +kernel
def t136984 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136984_ok : checkTreeNode 11 72 11 [3,1,0,5,0,2,9,7,8,6] [10] [] t136984 = true := by
  decide +kernel
def t136983 : CertTree := (.branch false t172243 [(2,t172244),(4,t172245)])
theorem t136983_ok : checkTreeNode 11 72 11 [3,1,0,5,0,2,7,10,8,6] [] [] t136983 = true := by
  dsimp only [t136983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172243_ok,t172244_ok,t172245_ok]
  decide +kernel
def t136982 : CertTree := (.dual 12 [(1,p 0x152907148309414420834618830c2)] [])
theorem t136982_ok : checkTreeNode 11 72 11 [3,1,0,5,10,2,7,0,8,6] [] [] t136982 = true := by
  decide +kernel
def t136981 : CertTree := (.conflictDup 0 3 8 10)
theorem t136981_ok : checkTreeNode 11 72 11 [3,1,10,5,0,2,7,0,8,6] [] [] t136981 = true := by
  decide +kernel
def t136980 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136980_ok : checkTreeNode 11 72 11 [3,1,0,5,0,2,7,0,8,6] [10] [] t136980 = true := by
  decide +kernel
def t98085 : CertTree := (.conflictDup 6 8 8 10)
theorem t98085_ok : checkTreeNode 11 72 10 [3,1,0,0,0,2,5,9,8,6] [] [] t98085 = true := by
  decide +kernel
def t98084 : CertTree := (.branch false t137015 [(2,t137016),(3,t137017),(7,t137018)])
theorem t98084_ok : checkTreeNode 11 72 10 [3,1,0,0,9,2,5,0,8,6] [] [] t98084 = true := by
  dsimp only [t98084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137015_ok,t137016_ok,t137017_ok,t137018_ok]
  decide +kernel
def t98083 : CertTree := (.branch false t137011 [(2,t137012),(4,t137013),(7,t137014)])
theorem t98083_ok : checkTreeNode 11 72 10 [3,1,0,9,0,2,5,0,8,6] [] [] t98083 = true := by
  dsimp only [t98083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137011_ok,t137012_ok,t137013_ok,t137014_ok]
  decide +kernel
def t98082 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t98082_ok : checkTreeNode 11 72 10 [3,1,9,0,0,2,5,0,8,6] [] [] t98082 = true := by
  decide +kernel
def t98081 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98081_ok : checkTreeNode 11 72 10 [3,1,0,0,0,2,5,0,8,6] [9] [] t98081 = true := by
  decide +kernel
def t98080 : CertTree := (.branch false t137007 [(2,t137008),(4,t137009),(7,t137010)])
theorem t98080_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,5,0,9,6] [] [] t98080 = true := by
  dsimp only [t98080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137007_ok,t137008_ok,t137009_ok,t137010_ok]
  decide +kernel
def t98079 : CertTree := (.dual 10001 [(116,p 0x54a4a0524e29262a41483c718830c2),(465,p 0x54a4a0524e252622394824418820c2),(931,p 0x54a4a04a4e25261e314824418820c2)] [])
theorem t98079_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,5,9,0,6] [] [] t98079 = true := by
  decide +kernel
def t98078 : CertTree := (.dual 15 [(1,p 0x555290714830941442083c718838c2)] [])
theorem t98078_ok : checkTreeNode 11 72 10 [3,1,0,8,9,2,5,0,0,6] [] [] t98078 = true := by
  decide +kernel
def t98077 : CertTree := (.dual 5 [(1,p 0xaa6420e21061e3148),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t98077_ok : checkTreeNode 11 72 10 [3,1,9,8,0,2,5,0,0,6] [] [] t98077 = true := by
  decide +kernel
def t98076 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98076_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,5,0,0,6] [9] [] t98076 = true := by
  decide +kernel
def t98075 : CertTree := (.branch false t137003 [(2,t137004),(3,t137005),(6,t137006)])
theorem t98075_ok : checkTreeNode 11 72 10 [3,1,0,0,5,2,0,9,8,6] [] [] t98075 = true := by
  dsimp only [t98075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137003_ok,t137004_ok,t137005_ok,t137006_ok]
  decide +kernel
def t98074 : CertTree := (.branch false t136999 [(2,t137000),(3,t137001),(7,t137002)])
theorem t98074_ok : checkTreeNode 11 72 10 [3,1,0,0,5,2,9,0,8,6] [] [] t98074 = true := by
  dsimp only [t98074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136999_ok,t137000_ok,t137001_ok,t137002_ok]
  decide +kernel
def t98073 : CertTree := (.conflictDup 3 5 8 10)
theorem t98073_ok : checkTreeNode 11 72 10 [3,1,0,9,5,2,0,0,8,6] [] [] t98073 = true := by
  decide +kernel
def t98072 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t98072_ok : checkTreeNode 11 72 10 [3,1,9,0,5,2,0,0,8,6] [] [] t98072 = true := by
  decide +kernel
def t98071 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98071_ok : checkTreeNode 11 72 10 [3,1,0,0,5,2,0,0,8,6] [9] [] t98071 = true := by
  decide +kernel
def t98070 : CertTree := (.branch false t136995 [(2,t136996),(3,t136997),(6,t136998)])
theorem t98070_ok : checkTreeNode 11 72 10 [3,1,0,0,5,2,0,8,9,6] [] [] t98070 = true := by
  dsimp only [t98070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136995_ok,t136996_ok,t136997_ok,t136998_ok]
  decide +kernel
def t98069 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t98069_ok : checkTreeNode 11 72 10 [3,1,0,0,5,2,9,8,0,6] [] [] t98069 = true := by
  decide +kernel
def t98068 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t98068_ok : checkTreeNode 11 72 10 [3,1,0,9,5,2,0,8,0,6] [] [] t98068 = true := by
  decide +kernel
def t98067 : CertTree := (.dual 9999 [(588,p 0x54a4a0992730839478c41862083102),(2353,p 0x4a523c73982108),(4118,p 0x4a52)] [])
theorem t98067_ok : checkTreeNode 11 72 10 [3,1,9,0,5,2,0,8,0,6] [] [] t98067 = true := by
  decide +kernel
def t98066 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t98066_ok : checkTreeNode 11 72 10 [3,1,0,0,5,2,0,8,0,6] [9] [] t98066 = true := by
  decide +kernel
def t98065 : CertTree := (.branch false t136992 [(2,t136993),(4,t136994)])
theorem t98065_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,9,8,7,6] [] [] t98065 = true := by
  dsimp only [t98065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136992_ok,t136993_ok,t136994_ok]
  decide +kernel
def t98064 : CertTree := (.branch false t136989 [(2,t136990),(6,t136991)])
theorem t98064_ok : checkTreeNode 11 72 10 [3,1,0,5,9,2,0,8,7,6] [] [] t98064 = true := by
  dsimp only [t98064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136989_ok,t136990_ok,t136991_ok]
  decide +kernel
def t98063 : CertTree := (.conflictDup 0 3 8 10)
theorem t98063_ok : checkTreeNode 11 72 10 [3,1,9,5,0,2,0,8,7,6] [] [] t98063 = true := by
  decide +kernel
def t98062 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98062_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,0,8,7,6] [9] [] t98062 = true := by
  decide +kernel
def t98061 : CertTree := (.advance 5 7 t136988)
theorem t98061_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,8,9,7,6] [] [] t98061 = true := by
  dsimp only [t98061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136988_ok]
  decide +kernel
def t98060 : CertTree := (.advance 5 7 t136987)
theorem t98060_ok : checkTreeNode 11 72 10 [3,1,0,5,9,2,8,0,7,6] [] [] t98060 = true := by
  dsimp only [t98060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136987_ok]
  decide +kernel
def t98059 : CertTree := (.conflictDup 0 3 8 10)
theorem t98059_ok : checkTreeNode 11 72 10 [3,1,9,5,0,2,8,0,7,6] [] [] t98059 = true := by
  decide +kernel
def t98058 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98058_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,8,0,7,6] [9] [] t98058 = true := by
  decide +kernel
def t98057 : CertTree := (.branch false t136984 [(2,t136985),(4,t136986)])
theorem t98057_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,9,7,8,6] [] [] t98057 = true := by
  dsimp only [t98057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136984_ok,t136985_ok,t136986_ok]
  decide +kernel
def t98056 : CertTree := (.conflictDup 3 5 8 10)
theorem t98056_ok : checkTreeNode 11 72 10 [3,1,0,5,9,2,0,7,8,6] [] [] t98056 = true := by
  decide +kernel
def t98055 : CertTree := (.conflictDup 2 4 8 10)
theorem t98055_ok : checkTreeNode 11 72 10 [3,1,9,5,0,2,0,7,8,6] [] [] t98055 = true := by
  decide +kernel
def t98054 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98054_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,0,7,8,6] [9] [] t98054 = true := by
  decide +kernel
def t98053 : CertTree := (.branch false t136980 [(2,t136981),(4,t136982),(7,t136983)])
theorem t98053_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,7,0,8,6] [] [] t98053 = true := by
  dsimp only [t98053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136980_ok,t136981_ok,t136982_ok,t136983_ok]
  decide +kernel
def t98052 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t98052_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,9,8,6,7] [] [] t98052 = true := by
  decide +kernel
def t98051 : CertTree := (.conflictDup 3 5 7 9)
theorem t98051_ok : checkTreeNode 11 72 10 [3,1,0,5,9,2,0,8,6,7] [] [] t98051 = true := by
  decide +kernel
def t98050 : CertTree := (.conflictDup 0 3 8 10)
theorem t98050_ok : checkTreeNode 11 72 10 [3,1,9,5,0,2,0,8,6,7] [] [] t98050 = true := by
  decide +kernel
def t98049 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98049_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,0,8,6,7] [9] [] t98049 = true := by
  decide +kernel
def t98048 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t98048_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,8,9,6,7] [] [] t98048 = true := by
  decide +kernel
def t98047 : CertTree := (.dual 12 [(1,p 0x152907148309414420834618830c2)] [])
theorem t98047_ok : checkTreeNode 11 72 10 [3,1,0,5,9,2,8,0,6,7] [] [] t98047 = true := by
  decide +kernel
def t98046 : CertTree := (.conflictDup 0 3 8 10)
theorem t98046_ok : checkTreeNode 11 72 10 [3,1,9,5,0,2,8,0,6,7] [] [] t98046 = true := by
  decide +kernel
def t98045 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98045_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,8,0,6,7] [9] [] t98045 = true := by
  decide +kernel
def t98044 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t98044_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,9,7,6,8] [] [] t98044 = true := by
  decide +kernel
def t98043 : CertTree := (.conflictDup 3 5 8 10)
theorem t98043_ok : checkTreeNode 11 72 10 [3,1,0,5,9,2,0,7,6,8] [] [] t98043 = true := by
  decide +kernel
def t98042 : CertTree := (.conflictDup 2 4 8 10)
theorem t98042_ok : checkTreeNode 11 72 10 [3,1,9,5,0,2,0,7,6,8] [] [] t98042 = true := by
  decide +kernel
def t98041 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98041_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,0,7,6,8] [9] [] t98041 = true := by
  decide +kernel
def t98040 : CertTree := (.conflictDup 6 8 8 10)
theorem t98040_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,9,6,8,7] [] [] t98040 = true := by
  decide +kernel
def t98039 : CertTree := (.conflictDup 3 5 7 9)
theorem t98039_ok : checkTreeNode 11 72 10 [3,1,0,5,9,2,0,6,8,7] [] [] t98039 = true := by
  decide +kernel
def t98038 : CertTree := (.conflictDup 1 4 8 10)
theorem t98038_ok : checkTreeNode 11 72 10 [3,1,9,5,0,2,0,6,8,7] [] [] t98038 = true := by
  decide +kernel
def t98037 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98037_ok : checkTreeNode 11 72 10 [3,1,0,5,0,2,0,6,8,7] [9] [] t98037 = true := by
  decide +kernel
def t60193 : CertTree := (.branch false t98081 [(2,t98082),(3,t98083),(4,t98084),(7,t98085)])
theorem t60193_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,5,0,8,6] [] [] t60193 = true := by
  dsimp only [t60193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98081_ok,t98082_ok,t98083_ok,t98084_ok,t98085_ok]
  decide +kernel
def t60192 : CertTree := (.dual 9999 [(1111,p 0xa94940949c4a4c44f24418820c2),(370,p 0xa94940949c4a4c3cb24418820c2),(371,p 0x2a4a503491c318818c2)] [])
theorem t60192_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,5,8,0,6] [] [] t60192 = true := by
  decide +kernel
def t60191 : CertTree := (.dual 17 [(1,p 0xaaa520e29061482913c718830c2),(1,p 0x55321071083091c318818c2)] [])
theorem t60191_ok : checkTreeNode 11 72 9 [3,1,0,0,8,2,5,0,0,6] [] [] t60191 = true := by
  decide +kernel
def t60190 : CertTree := (.branch false t98076 [(2,t98077),(4,t98078),(7,t98079),(8,t98080)])
theorem t60190_ok : checkTreeNode 11 72 9 [3,1,0,8,0,2,5,0,0,6] [] [] t60190 = true := by
  dsimp only [t60190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98076_ok,t98077_ok,t98078_ok,t98079_ok,t98080_ok]
  decide +kernel
def t60189 : CertTree := (.dual 2 [(1,p 0x1321081a2108),(1,p 0x4c84202108)] [])
theorem t60189_ok : checkTreeNode 11 72 9 [3,1,8,0,0,2,5,0,0,6] [] [] t60189 = true := by
  decide +kernel
def t60188 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t60188_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,5,0,0,6] [8] [] t60188 = true := by
  decide +kernel
def t60187 : CertTree := (.branch false t98071 [(2,t98072),(3,t98073),(6,t98074),(7,t98075)])
theorem t60187_ok : checkTreeNode 11 72 9 [3,1,0,0,5,2,0,0,8,6] [] [] t60187 = true := by
  dsimp only [t60187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98071_ok,t98072_ok,t98073_ok,t98074_ok,t98075_ok]
  decide +kernel
def t60186 : CertTree := (.branch false t98066 [(2,t98067),(3,t98068),(6,t98069),(8,t98070)])
theorem t60186_ok : checkTreeNode 11 72 9 [3,1,0,0,5,2,0,8,0,6] [] [] t60186 = true := by
  dsimp only [t60186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98066_ok,t98067_ok,t98068_ok,t98069_ok,t98070_ok]
  decide +kernel
def t60185 : CertTree := (.dual 20 [(1,p 0xaaa520e29061482913c718830c2),(2,p 0x2a990838b1c318818c2)] [])
theorem t60185_ok : checkTreeNode 11 72 9 [3,1,0,0,5,2,8,0,0,6] [] [] t60185 = true := by
  decide +kernel
def t60184 : CertTree := (.dual 9996 [(694,p 0xaaaa94730939441c834618830c2),(139,p 0xaaa890730839439c834618830c2),(834,p 0x264210)] [])
theorem t60184_ok : checkTreeNode 11 72 9 [3,1,0,8,5,2,0,0,0,6] [] [] t60184 = true := by
  decide +kernel
def t60183 : CertTree := (.dual 10000 [(588,p 0xaaa990730839468c41862082902),(3530,p 0x1544739c2108),(2353,p 0x2239ce)] [])
theorem t60183_ok : checkTreeNode 11 72 9 [3,1,8,0,5,2,0,0,0,6] [] [] t60183 = true := by
  decide +kernel
def t60182 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t60182_ok : checkTreeNode 11 72 9 [3,1,0,0,5,2,0,0,0,6] [8] [] t60182 = true := by
  decide +kernel
def t60181 : CertTree := (.branch false t98062 [(2,t98063),(4,t98064),(6,t98065)])
theorem t60181_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,0,8,7,6] [] [] t60181 = true := by
  dsimp only [t60181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98062_ok,t98063_ok,t98064_ok,t98065_ok]
  decide +kernel
def t60180 : CertTree := (.branch false t98058 [(2,t98059),(4,t98060),(7,t98061)])
theorem t60180_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,8,0,7,6] [] [] t60180 = true := by
  dsimp only [t60180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98058_ok,t98059_ok,t98060_ok,t98061_ok]
  decide +kernel
def t60179 : CertTree := (.conflictDup 3 5 8 10)
theorem t60179_ok : checkTreeNode 11 72 9 [3,1,0,5,8,2,0,0,7,6] [] [] t60179 = true := by
  decide +kernel
def t60178 : CertTree := (.conflictDup 2 4 8 10)
theorem t60178_ok : checkTreeNode 11 72 9 [3,1,8,5,0,2,0,0,7,6] [] [] t60178 = true := by
  decide +kernel
def t60177 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60177_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,0,0,7,6] [8] [] t60177 = true := by
  decide +kernel
def t60176 : CertTree := (.branch false t98054 [(2,t98055),(4,t98056),(6,t98057)])
theorem t60176_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,0,7,8,6] [] [] t60176 = true := by
  dsimp only [t60176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98054_ok,t98055_ok,t98056_ok,t98057_ok]
  decide +kernel
def t60175 : CertTree := (.dual 10002 [(833,p 0x54a4a04a4e252622394824418820c2),(834,p 0x54a4a04a4e25261e314824418820c2)] [])
theorem t60175_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,8,7,0,6] [] [] t60175 = true := by
  decide +kernel
def t60174 : CertTree := (.dual 23 [(1,p 0x54a4a0a94730839441c834618830c2),(1,p 0x54a4a0a92730839441c834618828c2)] [])
theorem t60174_ok : checkTreeNode 11 72 9 [3,1,0,5,8,2,0,7,0,6] [] [] t60174 = true := by
  decide +kernel
def t60173 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60173_ok : checkTreeNode 11 72 9 [3,1,8,5,0,2,0,7,0,6] [] [] t60173 = true := by
  decide +kernel
def t60172 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60172_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,0,7,0,6] [8] [] t60172 = true := by
  decide +kernel
def t60171 : CertTree := (.advance 5 7 t98053)
theorem t60171_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,7,0,8,6] [] [] t60171 = true := by
  dsimp only [t60171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98053_ok]
  decide +kernel
def t60170 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t60170_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,7,8,0,6] [] [] t60170 = true := by
  decide +kernel
def t60169 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210),(2142,p 0x4a52)] [])
theorem t60169_ok : checkTreeNode 11 72 9 [3,1,0,5,8,2,7,0,0,6] [] [] t60169 = true := by
  decide +kernel
def t60168 : CertTree := (.conflictDup 1 3 5 7)
theorem t60168_ok : checkTreeNode 11 72 9 [3,1,8,5,0,2,7,0,0,6] [] [] t60168 = true := by
  decide +kernel
def t60167 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t60167_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,7,0,0,6] [8] [] t60167 = true := by
  decide +kernel
def t60166 : CertTree := (.branch false t98049 [(2,t98050),(4,t98051),(6,t98052)])
theorem t60166_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,0,8,6,7] [] [] t60166 = true := by
  dsimp only [t60166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98049_ok,t98050_ok,t98051_ok,t98052_ok]
  decide +kernel
def t60165 : CertTree := (.branch false t98045 [(2,t98046),(4,t98047),(7,t98048)])
theorem t60165_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,8,0,6,7] [] [] t60165 = true := by
  dsimp only [t60165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98045_ok,t98046_ok,t98047_ok,t98048_ok]
  decide +kernel
def t60164 : CertTree := (.conflictDup 3 5 8 10)
theorem t60164_ok : checkTreeNode 11 72 9 [3,1,0,5,8,2,0,0,6,7] [] [] t60164 = true := by
  decide +kernel
def t60163 : CertTree := (.conflictDup 2 4 8 10)
theorem t60163_ok : checkTreeNode 11 72 9 [3,1,8,5,0,2,0,0,6,7] [] [] t60163 = true := by
  decide +kernel
def t60162 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60162_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,0,0,6,7] [8] [] t60162 = true := by
  decide +kernel
def t60161 : CertTree := (.branch false t98041 [(2,t98042),(4,t98043),(6,t98044)])
theorem t60161_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,0,7,6,8] [] [] t60161 = true := by
  dsimp only [t60161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98041_ok,t98042_ok,t98043_ok,t98044_ok]
  decide +kernel
def t60160 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t60160_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,8,7,6,0] [] [] t60160 = true := by
  decide +kernel
def t60159 : CertTree := (.conflictDup 3 5 7 9)
theorem t60159_ok : checkTreeNode 11 72 9 [3,1,0,5,8,2,0,7,6,0] [] [] t60159 = true := by
  decide +kernel
def t60158 : CertTree := (.conflictDup 2 4 7 9)
theorem t60158_ok : checkTreeNode 11 72 9 [3,1,8,5,0,2,0,7,6,0] [] [] t60158 = true := by
  decide +kernel
def t60157 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60157_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,0,7,6,0] [8] [] t60157 = true := by
  decide +kernel
def t60156 : CertTree := (.branch false t98037 [(2,t98038),(4,t98039),(6,t98040)])
theorem t60156_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,0,6,8,7] [] [] t60156 = true := by
  dsimp only [t60156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98037_ok,t98038_ok,t98039_ok,t98040_ok]
  decide +kernel
def t60155 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t60155_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,8,6,0,7] [] [] t60155 = true := by
  decide +kernel
def t60154 : CertTree := (.dual 23 [(1,p 0x54a4a0a94730839441c834618830c2),(1,p 0x54a4a0a92730839441c834618828c2)] [])
theorem t60154_ok : checkTreeNode 11 72 9 [3,1,0,5,8,2,0,6,0,7] [] [] t60154 = true := by
  decide +kernel
def t60153 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60153_ok : checkTreeNode 11 72 9 [3,1,8,5,0,2,0,6,0,7] [] [] t60153 = true := by
  decide +kernel
def t60152 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60152_ok : checkTreeNode 11 72 9 [3,1,0,5,0,2,0,6,0,7] [8] [] t60152 = true := by
  decide +kernel
def t30663 : CertTree := (.branch false t60188 [(2,t60189),(3,t60190),(4,t60191),(7,t60192),(8,t60193)])
theorem t30663_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,5,0,0,6] [] [] t30663 = true := by
  dsimp only [t30663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60188_ok,t60189_ok,t60190_ok,t60191_ok,t60192_ok,t60193_ok]
  decide +kernel
def t30662 : CertTree := (.branch false t60182 [(2,t60183),(3,t60184),(6,t60185),(7,t60186),(8,t60187)])
theorem t30662_ok : checkTreeNode 11 72 8 [3,1,0,0,5,2,0,0,0,6] [] [] t30662 = true := by
  dsimp only [t30662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60182_ok,t60183_ok,t60184_ok,t60185_ok,t60186_ok,t60187_ok]
  decide +kernel
def t30661 : CertTree := (.branch false t60177 [(2,t60178),(4,t60179),(6,t60180),(7,t60181)])
theorem t30661_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,0,0,7,6] [] [] t30661 = true := by
  dsimp only [t30661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60177_ok,t60178_ok,t60179_ok,t60180_ok,t60181_ok]
  decide +kernel
def t30660 : CertTree := (.branch false t60172 [(2,t60173),(4,t60174),(6,t60175),(8,t60176)])
theorem t30660_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,0,7,0,6] [] [] t30660 = true := by
  dsimp only [t30660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60172_ok,t60173_ok,t60174_ok,t60175_ok,t60176_ok]
  decide +kernel
def t30659 : CertTree := (.branch false t60167 [(2,t60168),(4,t60169),(7,t60170),(8,t60171)])
theorem t30659_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,7,0,0,6] [] [] t30659 = true := by
  dsimp only [t30659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60167_ok,t60168_ok,t60169_ok,t60170_ok,t60171_ok]
  decide +kernel
def t30658 : CertTree := (.dual 9998 [(833,p 0xaaaa92730839441c834618830c2),(834,p 0x9a239ce),(833,p 0x264210),(2500,p 0x4a52)] [])
theorem t30658_ok : checkTreeNode 11 72 8 [3,1,0,5,7,2,0,0,0,6] [] [] t30658 = true := by
  decide +kernel
def t30657 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t30657_ok : checkTreeNode 11 72 8 [3,1,7,5,0,2,0,0,0,6] [] [] t30657 = true := by
  decide +kernel
def t30656 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30656_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,0,0,0,6] [7] [] t30656 = true := by
  decide +kernel
def t30655 : CertTree := (.branch false t60162 [(2,t60163),(4,t60164),(6,t60165),(7,t60166)])
theorem t30655_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,0,0,6,7] [] [] t30655 = true := by
  dsimp only [t30655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60162_ok,t60163_ok,t60164_ok,t60165_ok,t60166_ok]
  decide +kernel
def t30654 : CertTree := (.branch false t60157 [(2,t60158),(4,t60159),(6,t60160),(9,t60161)])
theorem t30654_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,0,7,6,0] [] [] t30654 = true := by
  dsimp only [t30654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60157_ok,t60158_ok,t60159_ok,t60160_ok,t60161_ok]
  decide +kernel
def t30653 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t30653_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,7,0,6,0] [] [] t30653 = true := by
  decide +kernel
def t30652 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30652_ok : checkTreeNode 11 72 8 [3,1,0,5,7,2,0,0,6,0] [] [] t30652 = true := by
  decide +kernel
def t30651 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30651_ok : checkTreeNode 11 72 8 [3,1,7,5,0,2,0,0,6,0] [] [] t30651 = true := by
  decide +kernel
def t30650 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30650_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,0,0,6,0] [7] [] t30650 = true := by
  decide +kernel
def t30649 : CertTree := (.branch false t60152 [(2,t60153),(4,t60154),(6,t60155),(8,t60156)])
theorem t30649_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,0,6,0,7] [] [] t30649 = true := by
  dsimp only [t30649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60152_ok,t60153_ok,t60154_ok,t60155_ok,t60156_ok]
  decide +kernel
def t30648 : CertTree := (.dual 10003 [(417,p 0x15294914a41528e626414834618830c2),(416,p 0x15294914a41324e61e314824418820c2),(417,p 0x15294914a41120e61a314824418820c2)] [])
theorem t30648_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,0,6,7,0] [] [] t30648 = true := by
  decide +kernel
def t30647 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t30647_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,7,6,0,0] [] [] t30647 = true := by
  decide +kernel
def t30646 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t30646_ok : checkTreeNode 11 72 8 [3,1,0,5,7,2,0,6,0,0] [] [] t30646 = true := by
  decide +kernel
def t30645 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t30645_ok : checkTreeNode 11 72 8 [3,1,7,5,0,2,0,6,0,0] [] [] t30645 = true := by
  decide +kernel
def t30644 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t30644_ok : checkTreeNode 11 72 8 [3,1,0,5,0,2,0,6,0,0] [7] [] t30644 = true := by
  decide +kernel
def t12742 : CertTree := (.advance 5 7 t30663)
theorem t12742_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,5,0,0,6] [] [] t12742 = true := by
  dsimp only [t12742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30663_ok]
  decide +kernel
def t12741 : CertTree := (.dual 9999 [(149,p 0x2a529254a41c520c4d13c718830c2),(995,p 0x2a529254941c4a0c3cf24418820c2),(199,p 0x2a52924c841c420c3c91c318818c2),(448,p 0x54a52442103491c318818c2),(4975,p 0x5294)] [])
theorem t12741_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,5,0,6,0] [] [] t12741 = true := by
  decide +kernel
def t12740 : CertTree := (.dual 9997 [(192,p 0x2aa94940a49c524c44f34518828c2),(577,p 0x2aa94940a49c524c44f24418820c2),(769,p 0x1554a4a04a4e44b24418820c2)] [])
theorem t12740_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,5,6,0,0] [] [] t12740 = true := by
  decide +kernel
def t12739 : CertTree := (.dual 10002 [(244,p 0x2aaaa520e29061482913c718838c2),(488,p 0x2aaaa520e250612828f2c418820c2),(975,p 0xaaa890838b1c318818c2),(1708,p 0x2a4a52)] [])
theorem t12739_ok : checkTreeNode 11 72 7 [3,1,0,0,6,2,5,0,0,0] [] [] t12739 = true := by
  decide +kernel
def t12738 : CertTree := (.dual 10003 [(455,p 0x2aaaa520e25061e39482c518820c2),(454,p 0x2aaaa4a0e25061e39482c518820c2),(455,p 0x2aaaa4a0e25061e394824418820c2),(1363,p 0x2a4a52)] [])
theorem t12738_ok : checkTreeNode 11 72 7 [3,1,0,6,0,2,5,0,0,0] [] [] t12738 = true := by
  decide +kernel
def t12737 : CertTree := (.conflictDup 1 3 5 7)
theorem t12737_ok : checkTreeNode 11 72 7 [3,1,6,0,0,2,5,0,0,0] [] [] t12737 = true := by
  decide +kernel
def t12736 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f34518828c2),(2,p 0x55554a41c420c3cd2c418820c2),(2,p 0xaaa521034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t12736_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,5,0,0,0] [6] [] t12736 = true := by
  decide +kernel
def t12735 : CertTree := (.advance 4 6 t30662)
theorem t12735_ok : checkTreeNode 11 72 7 [3,1,0,0,5,2,0,0,0,6] [] [] t12735 = true := by
  dsimp only [t12735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30662_ok]
  decide +kernel
def t12734 : CertTree := (.dual 10002 [(702,p 0x2a529255528e612728f34618830c2),(175,p 0x2a529255120e60e728d1c318818c2),(351,p 0x1529492678e73091c318818c2),(702,p 0xa5284210),(4561,p 0x5294)] [])
theorem t12734_ok : checkTreeNode 11 72 7 [3,1,0,0,5,2,0,0,6,0] [] [] t12734 = true := by
  decide +kernel
def t12733 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614729134618830c2),(715,p 0x1525290e18c4),(5000,p 0x5294)] [])
theorem t12733_ok : checkTreeNode 11 72 7 [3,1,0,0,5,2,0,6,0,0] [] [] t12733 = true := by
  decide +kernel
def t12732 : CertTree := (.dual 10002 [(244,p 0x2aaaa520e29061482913c718838c2),(488,p 0x2aaaa520e250612828f2c418820c2),(975,p 0xaaa890838b1c318818c2),(1708,p 0x2a4a52)] [])
theorem t12732_ok : checkTreeNode 11 72 7 [3,1,0,0,5,2,6,0,0,0] [] [] t12732 = true := by
  decide +kernel
def t12731 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12731_ok : checkTreeNode 11 72 7 [3,1,0,6,5,2,0,0,0,0] [] [] t12731 = true := by
  decide +kernel
def t12730 : CertTree := (.conflictDup 1 3 4 6)
theorem t12730_ok : checkTreeNode 11 72 7 [3,1,6,0,5,2,0,0,0,0] [] [] t12730 = true := by
  decide +kernel
def t12729 : CertTree := (.dual 30 [(1,p 0x55555528e610728f34518828c2),(2,p 0x55555520e60e728d2c418820c2),(2,p 0x2aaaa78e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t12729_ok : checkTreeNode 11 72 7 [3,1,0,0,5,2,0,0,0,0] [6] [] t12729 = true := by
  decide +kernel
def t12728 : CertTree := (.branch false t30656 [(2,t30657),(4,t30658),(6,t30659),(7,t30660),(8,t30661)])
theorem t12728_ok : checkTreeNode 11 72 7 [3,1,0,5,0,2,0,0,0,6] [] [] t12728 = true := by
  dsimp only [t12728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30656_ok,t30657_ok,t30658_ok,t30659_ok,t30660_ok,t30661_ok]
  decide +kernel
def t12727 : CertTree := (.branch false t30650 [(2,t30651),(4,t30652),(6,t30653),(7,t30654),(9,t30655)])
theorem t12727_ok : checkTreeNode 11 72 7 [3,1,0,5,0,2,0,0,6,0] [] [] t12727 = true := by
  dsimp only [t12727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30650_ok,t30651_ok,t30652_ok,t30653_ok,t30654_ok,t30655_ok]
  decide +kernel
def t12726 : CertTree := (.branch false t30644 [(2,t30645),(4,t30646),(6,t30647),(8,t30648),(9,t30649)])
theorem t12726_ok : checkTreeNode 11 72 7 [3,1,0,5,0,2,0,6,0,0] [] [] t12726 = true := by
  dsimp only [t12726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30644_ok,t30645_ok,t30646_ok,t30647_ok,t30648_ok,t30649_ok]
  decide +kernel
def t12725 : CertTree := (.dual 10003 [(455,p 0x2aaaa520e25061e39482c518820c2),(454,p 0x2aaaa4a0e25061e39482c518820c2),(455,p 0x2aaaa4a0e25061e394824418820c2),(1363,p 0x2a4a52)] [])
theorem t12725_ok : checkTreeNode 11 72 7 [3,1,0,5,0,2,6,0,0,0] [] [] t12725 = true := by
  decide +kernel
def t12724 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12724_ok : checkTreeNode 11 72 7 [3,1,0,5,6,2,0,0,0,0] [] [] t12724 = true := by
  decide +kernel
def t12723 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12723_ok : checkTreeNode 11 72 7 [3,1,6,5,0,2,0,0,0,0] [] [] t12723 = true := by
  decide +kernel
def t12722 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12722_ok : checkTreeNode 11 72 7 [3,1,0,5,0,2,0,0,0,0] [6] [] t12722 = true := by
  decide +kernel
def t4034 : CertTree := (.branch false t12736 [(2,t12737),(3,t12738),(4,t12739),(7,t12740),(8,t12741),(9,t12742)])
theorem t4034_ok : checkTreeNode 11 72 6 [3,1,0,0,0,2,5,0,0,0] [] [] t4034 = true := by
  dsimp only [t4034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12736_ok,t12737_ok,t12738_ok,t12739_ok,t12740_ok,t12741_ok,t12742_ok]
  decide +kernel
def t4033 : CertTree := (.branch false t12729 [(2,t12730),(3,t12731),(6,t12732),(7,t12733),(8,t12734),(9,t12735)])
theorem t4033_ok : checkTreeNode 11 72 6 [3,1,0,0,5,2,0,0,0,0] [] [] t4033 = true := by
  dsimp only [t4033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12729_ok,t12730_ok,t12731_ok,t12732_ok,t12733_ok,t12734_ok,t12735_ok]
  decide +kernel
def t4032 : CertTree := (.branch false t12722 [(2,t12723),(4,t12724),(6,t12725),(7,t12726),(8,t12727),(9,t12728)])
theorem t4032_ok : checkTreeNode 11 72 6 [3,1,0,5,0,2,0,0,0,0] [] [] t4032 = true := by
  dsimp only [t4032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12722_ok,t12723_ok,t12724_ok,t12725_ok,t12726_ok,t12727_ok,t12728_ok]
  decide +kernel
end Pure11L72
