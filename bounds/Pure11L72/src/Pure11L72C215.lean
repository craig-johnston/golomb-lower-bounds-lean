import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230510 : CertTree := (.conflictDup 1 3 6 10)
theorem t230510_ok : checkTreeNode 11 72 19 [6,1,18,3,11,12,4,5,8,2] [] [] t230510 = true := by
  decide +kernel
def t230509 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230509_ok : checkTreeNode 11 72 19 [6,1,0,3,11,12,4,5,8,2] [18] [] t230509 = true := by
  decide +kernel
def t230197 : CertTree := (.branch false t230509 [(2,t230510)])
theorem t230197_ok : checkTreeNode 11 72 18 [6,1,0,3,11,12,4,5,8,2] [] [] t230197 = true := by
  dsimp only [t230197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230509_ok,t230510_ok]
  decide +kernel
def t229532 : CertTree := (.advance 6 9 t230197)
theorem t229532_ok : checkTreeNode 11 72 17 [6,1,0,3,11,12,4,5,8,2] [] [] t229532 = true := by
  dsimp only [t229532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230197_ok]
  decide +kernel
def t227820 : CertTree := (.advance 5 7 t229532)
theorem t227820_ok : checkTreeNode 11 72 16 [6,1,0,3,11,12,4,5,8,2] [] [] t227820 = true := by
  dsimp only [t227820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229532_ok]
  decide +kernel
def t224548 : CertTree := (.advance 7 10 t227820)
theorem t224548_ok : checkTreeNode 11 72 15 [6,1,0,3,11,12,4,5,8,2] [] [] t224548 = true := by
  dsimp only [t224548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227820_ok]
  decide +kernel
def t217084 : CertTree := (.conflictDup 0 3 7 10)
theorem t217084_ok : checkTreeNode 11 72 14 [8,1,11,3,0,6,4,13,5,2] [] [] t217084 = true := by
  decide +kernel
def t217083 : CertTree := (.conflictDup 0 4 4 7)
theorem t217083_ok : checkTreeNode 11 72 14 [8,1,11,3,13,6,4,0,5,2] [] [] t217083 = true := by
  decide +kernel
def t217082 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217082_ok : checkTreeNode 11 72 14 [8,1,11,3,0,6,4,0,5,2] [13] [] t217082 = true := by
  decide +kernel
def t217081 : CertTree := (.advance 3 5 t224548)
theorem t217081_ok : checkTreeNode 11 72 14 [6,1,0,3,11,12,4,5,8,2] [] [] t217081 = true := by
  dsimp only [t217081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224548_ok]
  decide +kernel
def t217080 : CertTree := (.conflictDup 5 7 7 10)
theorem t217080_ok : checkTreeNode 11 72 14 [6,1,0,3,8,13,4,5,10,2] [] [] t217080 = true := by
  decide +kernel
def t217079 : CertTree := (.conflictDup 1 4 7 10)
theorem t217079_ok : checkTreeNode 11 72 14 [6,1,13,3,8,0,4,5,10,2] [] [] t217079 = true := by
  decide +kernel
def t217078 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217078_ok : checkTreeNode 11 72 14 [6,1,0,3,8,0,4,5,10,2] [13] [] t217078 = true := by
  decide +kernel
def t217077 : CertTree := (.conflictDup 0 4 7 9)
theorem t217077_ok : checkTreeNode 11 72 14 [6,1,11,3,0,5,4,13,8,2] [] [] t217077 = true := by
  decide +kernel
def t217076 : CertTree := (.conflictDup 0 3 4 6)
theorem t217076_ok : checkTreeNode 11 72 14 [6,1,11,3,13,5,4,0,8,2] [] [] t217076 = true := by
  decide +kernel
def t217075 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217075_ok : checkTreeNode 11 72 14 [6,1,11,3,0,5,4,0,8,2] [13] [] t217075 = true := by
  decide +kernel
def t217074 : CertTree := (.conflictDup 0 4 7 10)
theorem t217074_ok : checkTreeNode 11 72 14 [6,1,13,3,5,10,4,12,9,2] [] [] t217074 = true := by
  decide +kernel
def t217073 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217073_ok : checkTreeNode 11 72 14 [6,1,0,3,5,10,4,12,9,2] [13] [] t217073 = true := by
  decide +kernel
def t217072 : CertTree := (.conflictDup 5 7 7 10)
theorem t217072_ok : checkTreeNode 11 72 14 [5,1,0,3,9,13,4,7,8,2] [] [] t217072 = true := by
  decide +kernel
def t217071 : CertTree := (.conflictDup 1 4 7 10)
theorem t217071_ok : checkTreeNode 11 72 14 [5,1,13,3,9,0,4,7,8,2] [] [] t217071 = true := by
  decide +kernel
def t217070 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217070_ok : checkTreeNode 11 72 14 [5,1,0,3,9,0,4,7,8,2] [13] [] t217070 = true := by
  decide +kernel
def t217069 : CertTree := (.conflictDup 3 7 7 10)
theorem t217069_ok : checkTreeNode 11 72 14 [5,1,0,3,9,7,4,13,8,2] [] [] t217069 = true := by
  decide +kernel
def t217068 : CertTree := (.conflictDup 2 4 4 6)
theorem t217068_ok : checkTreeNode 11 72 14 [5,1,13,3,9,7,4,0,8,2] [] [] t217068 = true := by
  decide +kernel
def t217067 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t217067_ok : checkTreeNode 11 72 14 [5,1,0,3,9,7,4,0,8,2] [13] [] t217067 = true := by
  decide +kernel
def t217066 : CertTree := (.conflictDup 5 7 7 9)
theorem t217066_ok : checkTreeNode 11 72 14 [5,1,0,3,7,13,4,8,9,2] [] [] t217066 = true := by
  decide +kernel
def t217065 : CertTree := (.conflictDup 0 3 7 10)
theorem t217065_ok : checkTreeNode 11 72 14 [5,1,13,3,7,0,4,8,9,2] [] [] t217065 = true := by
  decide +kernel
def t217064 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217064_ok : checkTreeNode 11 72 14 [5,1,0,3,7,0,4,8,9,2] [13] [] t217064 = true := by
  decide +kernel
def t217063 : CertTree := (.conflictDup 3 7 7 9)
theorem t217063_ok : checkTreeNode 11 72 14 [5,1,0,3,7,8,4,13,9,2] [] [] t217063 = true := by
  decide +kernel
def t217062 : CertTree := (.conflictDup 0 3 4 7)
theorem t217062_ok : checkTreeNode 11 72 14 [5,1,13,3,7,8,4,0,9,2] [] [] t217062 = true := by
  decide +kernel
def t217061 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217061_ok : checkTreeNode 11 72 14 [5,1,0,3,7,8,4,0,9,2] [13] [] t217061 = true := by
  decide +kernel
def t202023 : CertTree := (.conflictDup 4 6 7 9)
theorem t202023_ok : checkTreeNode 11 72 13 [8,1,0,3,11,6,4,12,5,2] [] [] t202023 = true := by
  decide +kernel
def t202022 : CertTree := (.conflictDup 0 3 4 7)
theorem t202022_ok : checkTreeNode 11 72 13 [8,1,12,3,11,6,4,0,5,2] [] [] t202022 = true := by
  decide +kernel
def t202021 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202021_ok : checkTreeNode 11 72 13 [8,1,0,3,11,6,4,0,5,2] [12] [] t202021 = true := by
  decide +kernel
def t202020 : CertTree := (.branch false t217082 [(4,t217083),(7,t217084)])
theorem t202020_ok : checkTreeNode 11 72 13 [8,1,11,3,0,6,4,0,5,2] [] [] t202020 = true := by
  dsimp only [t202020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217082_ok,t217083_ok,t217084_ok]
  decide +kernel
def t202019 : CertTree := (.advance 7 9 t217081)
theorem t202019_ok : checkTreeNode 11 72 13 [6,1,0,3,11,12,4,5,8,2] [] [] t202019 = true := by
  dsimp only [t202019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217081_ok]
  decide +kernel
def t202018 : CertTree := (.conflictDup 2 4 7 10)
theorem t202018_ok : checkTreeNode 11 72 13 [6,1,12,3,11,0,4,5,8,2] [] [] t202018 = true := by
  decide +kernel
def t202017 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202017_ok : checkTreeNode 11 72 13 [6,1,0,3,11,0,4,5,8,2] [12] [] t202017 = true := by
  decide +kernel
def t202016 : CertTree := (.branch false t217078 [(2,t217079),(5,t217080)])
theorem t202016_ok : checkTreeNode 11 72 13 [6,1,0,3,8,0,4,5,10,2] [] [] t202016 = true := by
  dsimp only [t202016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217078_ok,t217079_ok,t217080_ok]
  decide +kernel
def t202015 : CertTree := (.conflictDup 4 7 7 9)
theorem t202015_ok : checkTreeNode 11 72 13 [6,1,0,3,11,5,4,12,8,2] [] [] t202015 = true := by
  decide +kernel
def t202014 : CertTree := (.conflictDup 1 4 4 6)
theorem t202014_ok : checkTreeNode 11 72 13 [6,1,12,3,11,5,4,0,8,2] [] [] t202014 = true := by
  decide +kernel
def t202013 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202013_ok : checkTreeNode 11 72 13 [6,1,0,3,11,5,4,0,8,2] [12] [] t202013 = true := by
  decide +kernel
def t202012 : CertTree := (.branch false t217075 [(4,t217076),(7,t217077)])
theorem t202012_ok : checkTreeNode 11 72 13 [6,1,11,3,0,5,4,0,8,2] [] [] t202012 = true := by
  dsimp only [t202012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217075_ok,t217076_ok,t217077_ok]
  decide +kernel
def t202011 : CertTree := (.conflictDup 4 7 7 10)
theorem t202011_ok : checkTreeNode 11 72 13 [6,1,0,3,5,12,4,10,9,2] [] [] t202011 = true := by
  decide +kernel
def t202010 : CertTree := (.conflictDup 1 5 7 10)
theorem t202010_ok : checkTreeNode 11 72 13 [6,1,12,3,5,0,4,10,9,2] [] [] t202010 = true := by
  decide +kernel
def t202009 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202009_ok : checkTreeNode 11 72 13 [6,1,0,3,5,0,4,10,9,2] [12] [] t202009 = true := by
  decide +kernel
def t202008 : CertTree := (.branch false t217073 [(2,t217074)])
theorem t202008_ok : checkTreeNode 11 72 13 [6,1,0,3,5,10,4,12,9,2] [] [] t202008 = true := by
  dsimp only [t202008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217073_ok,t217074_ok]
  decide +kernel
def t202007 : CertTree := (.conflictDup 0 3 4 7)
theorem t202007_ok : checkTreeNode 11 72 13 [6,1,12,3,5,10,4,0,9,2] [] [] t202007 = true := by
  decide +kernel
def t202006 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202006_ok : checkTreeNode 11 72 13 [6,1,0,3,5,10,4,0,9,2] [12] [] t202006 = true := by
  decide +kernel
def t202005 : CertTree := (.conflictDup 3 6 6 10)
theorem t202005_ok : checkTreeNode 11 72 13 [5,1,0,3,8,12,4,10,7,2] [] [] t202005 = true := by
  decide +kernel
def t202004 : CertTree := (.conflictDup 2 5 6 10)
theorem t202004_ok : checkTreeNode 11 72 13 [5,1,12,3,8,0,4,10,7,2] [] [] t202004 = true := by
  decide +kernel
def t202003 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202003_ok : checkTreeNode 11 72 13 [5,1,0,3,8,0,4,10,7,2] [12] [] t202003 = true := by
  decide +kernel
def t202002 : CertTree := (.conflictDup 3 6 7 10)
theorem t202002_ok : checkTreeNode 11 72 13 [5,1,0,3,8,10,4,12,7,2] [] [] t202002 = true := by
  decide +kernel
def t202001 : CertTree := (.conflictDup 0 3 4 6)
theorem t202001_ok : checkTreeNode 11 72 13 [5,1,12,3,8,10,4,0,7,2] [] [] t202001 = true := by
  decide +kernel
def t202000 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t202000_ok : checkTreeNode 11 72 13 [5,1,0,3,8,10,4,0,7,2] [12] [] t202000 = true := by
  decide +kernel
def t201999 : CertTree := (.conflictDup 3 5 7 9)
theorem t201999_ok : checkTreeNode 11 72 13 [5,1,0,3,12,9,4,7,8,2] [] [] t201999 = true := by
  decide +kernel
def t201998 : CertTree := (.conflictDup 2 4 7 9)
theorem t201998_ok : checkTreeNode 11 72 13 [5,1,12,3,0,9,4,7,8,2] [] [] t201998 = true := by
  decide +kernel
def t201997 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201997_ok : checkTreeNode 11 72 13 [5,1,0,3,0,9,4,7,8,2] [12] [] t201997 = true := by
  decide +kernel
def t201996 : CertTree := (.branch false t217070 [(2,t217071),(5,t217072)])
theorem t201996_ok : checkTreeNode 11 72 13 [5,1,0,3,9,0,4,7,8,2] [] [] t201996 = true := by
  dsimp only [t201996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217070_ok,t217071_ok,t217072_ok]
  decide +kernel
def t201995 : CertTree := (.conflictDup 4 6 7 10)
theorem t201995_ok : checkTreeNode 11 72 13 [5,1,0,3,12,7,4,9,8,2] [] [] t201995 = true := by
  decide +kernel
def t201994 : CertTree := (.conflictDup 0 4 6 9)
theorem t201994_ok : checkTreeNode 11 72 13 [5,1,12,3,0,7,4,9,8,2] [] [] t201994 = true := by
  decide +kernel
def t201993 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201993_ok : checkTreeNode 11 72 13 [5,1,0,3,0,7,4,9,8,2] [12] [] t201993 = true := by
  decide +kernel
def t201992 : CertTree := (.branch false t217067 [(2,t217068),(7,t217069)])
theorem t201992_ok : checkTreeNode 11 72 13 [5,1,0,3,9,7,4,0,8,2] [] [] t201992 = true := by
  dsimp only [t201992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217067_ok,t217068_ok,t217069_ok]
  decide +kernel
def t201991 : CertTree := (.branch false t217064 [(2,t217065),(5,t217066)])
theorem t201991_ok : checkTreeNode 11 72 13 [5,1,0,3,7,0,4,8,9,2] [] [] t201991 = true := by
  dsimp only [t201991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217064_ok,t217065_ok,t217066_ok]
  decide +kernel
def t201990 : CertTree := (.branch false t217061 [(2,t217062),(7,t217063)])
theorem t201990_ok : checkTreeNode 11 72 13 [5,1,0,3,7,8,4,0,9,2] [] [] t201990 = true := by
  dsimp only [t201990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217061_ok,t217062_ok,t217063_ok]
  decide +kernel
def t175582 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t175582_ok : checkTreeNode 11 72 12 [8,1,0,3,0,6,4,11,5,2] [] [] t175582 = true := by
  decide +kernel
def t175581 : CertTree := (.branch false t202021 [(2,t202022),(7,t202023)])
theorem t175581_ok : checkTreeNode 11 72 12 [8,1,0,3,11,6,4,0,5,2] [] [] t175581 = true := by
  dsimp only [t175581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202021_ok,t202022_ok,t202023_ok]
  decide +kernel
def t175580 : CertTree := (.advance 1 3 t202020)
theorem t175580_ok : checkTreeNode 11 72 12 [8,1,11,3,0,6,4,0,5,2] [] [] t175580 = true := by
  dsimp only [t175580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202020_ok]
  decide +kernel
def t175579 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t175579_ok : checkTreeNode 11 72 12 [8,1,0,3,0,6,4,0,5,2] [11] [] t175579 = true := by
  decide +kernel
def t175578 : CertTree := (.conflictDup 5 7 7 10)
theorem t175578_ok : checkTreeNode 11 72 12 [6,1,0,3,0,11,4,5,8,2] [] [] t175578 = true := by
  decide +kernel
def t175577 : CertTree := (.branch false t202017 [(2,t202018),(5,t202019)])
theorem t175577_ok : checkTreeNode 11 72 12 [6,1,0,3,11,0,4,5,8,2] [] [] t175577 = true := by
  dsimp only [t175577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202017_ok,t202018_ok,t202019_ok]
  decide +kernel
def t175576 : CertTree := (.conflictDup 1 4 7 10)
theorem t175576_ok : checkTreeNode 11 72 12 [6,1,11,3,0,0,4,5,8,2] [] [] t175576 = true := by
  decide +kernel
def t175575 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t175575_ok : checkTreeNode 11 72 12 [6,1,0,3,0,0,4,5,8,2] [11] [] t175575 = true := by
  decide +kernel
def t175574 : CertTree := (.advance 8 10 t202016)
theorem t175574_ok : checkTreeNode 11 72 12 [6,1,0,3,8,0,4,5,10,2] [] [] t175574 = true := by
  dsimp only [t175574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202016_ok]
  decide +kernel
def t175573 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t175573_ok : checkTreeNode 11 72 12 [6,1,0,3,0,5,4,11,8,2] [] [] t175573 = true := by
  decide +kernel
def t175572 : CertTree := (.branch false t202013 [(2,t202014),(7,t202015)])
theorem t175572_ok : checkTreeNode 11 72 12 [6,1,0,3,11,5,4,0,8,2] [] [] t175572 = true := by
  dsimp only [t175572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202013_ok,t202014_ok,t202015_ok]
  decide +kernel
def t175571 : CertTree := (.advance 1 3 t202012)
theorem t175571_ok : checkTreeNode 11 72 12 [6,1,11,3,0,5,4,0,8,2] [] [] t175571 = true := by
  dsimp only [t175571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202012_ok]
  decide +kernel
def t175570 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t175570_ok : checkTreeNode 11 72 12 [6,1,0,3,0,5,4,0,8,2] [11] [] t175570 = true := by
  decide +kernel
def t175569 : CertTree := (.branch false t202009 [(2,t202010),(5,t202011)])
theorem t175569_ok : checkTreeNode 11 72 12 [6,1,0,3,5,0,4,10,9,2] [] [] t175569 = true := by
  dsimp only [t175569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202009_ok,t202010_ok,t202011_ok]
  decide +kernel
def t175568 : CertTree := (.branch false t202006 [(2,t202007),(7,t202008)])
theorem t175568_ok : checkTreeNode 11 72 12 [6,1,0,3,5,10,4,0,9,2] [] [] t175568 = true := by
  dsimp only [t175568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202006_ok,t202007_ok,t202008_ok]
  decide +kernel
def t175567 : CertTree := (.conflictDup 4 6 6 10)
theorem t175567_ok : checkTreeNode 11 72 12 [5,1,0,3,11,10,4,8,7,2] [] [] t175567 = true := by
  decide +kernel
def t175566 : CertTree := (.conflictDup 0 3 7 10)
theorem t175566_ok : checkTreeNode 11 72 12 [5,1,11,3,0,10,4,8,7,2] [] [] t175566 = true := by
  decide +kernel
def t175565 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175565_ok : checkTreeNode 11 72 12 [5,1,0,3,0,10,4,8,7,2] [11] [] t175565 = true := by
  decide +kernel
def t175564 : CertTree := (.conflictDup 5 7 7 9)
theorem t175564_ok : checkTreeNode 11 72 12 [5,1,0,3,10,11,4,8,7,2] [] [] t175564 = true := by
  decide +kernel
def t175563 : CertTree := (.conflictDup 0 3 7 10)
theorem t175563_ok : checkTreeNode 11 72 12 [5,1,11,3,10,0,4,8,7,2] [] [] t175563 = true := by
  decide +kernel
def t175562 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175562_ok : checkTreeNode 11 72 12 [5,1,0,3,10,0,4,8,7,2] [11] [] t175562 = true := by
  decide +kernel
def t175561 : CertTree := (.conflictDup 4 6 7 10)
theorem t175561_ok : checkTreeNode 11 72 12 [5,1,0,3,11,8,4,10,7,2] [] [] t175561 = true := by
  decide +kernel
def t175560 : CertTree := (.conflictDup 0 3 7 9)
theorem t175560_ok : checkTreeNode 11 72 12 [5,1,11,3,0,8,4,10,7,2] [] [] t175560 = true := by
  decide +kernel
def t175559 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175559_ok : checkTreeNode 11 72 12 [5,1,0,3,0,8,4,10,7,2] [11] [] t175559 = true := by
  decide +kernel
def t175558 : CertTree := (.conflictDup 4 6 7 9)
theorem t175558_ok : checkTreeNode 11 72 12 [5,1,0,3,10,8,4,11,7,2] [] [] t175558 = true := by
  decide +kernel
def t175557 : CertTree := (.conflictDup 1 3 5 7)
theorem t175557_ok : checkTreeNode 11 72 12 [5,1,11,3,10,8,4,0,7,2] [] [] t175557 = true := by
  decide +kernel
def t175556 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t175556_ok : checkTreeNode 11 72 12 [5,1,0,3,10,8,4,0,7,2] [11] [] t175556 = true := by
  decide +kernel
def t175555 : CertTree := (.branch false t202003 [(2,t202004),(5,t202005)])
theorem t175555_ok : checkTreeNode 11 72 12 [5,1,0,3,8,0,4,10,7,2] [] [] t175555 = true := by
  dsimp only [t175555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202003_ok,t202004_ok,t202005_ok]
  decide +kernel
def t175554 : CertTree := (.branch false t202000 [(2,t202001),(7,t202002)])
theorem t175554_ok : checkTreeNode 11 72 12 [5,1,0,3,8,10,4,0,7,2] [] [] t175554 = true := by
  dsimp only [t175554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202000_ok,t202001_ok,t202002_ok]
  decide +kernel
def t175553 : CertTree := (.branch false t201997 [(2,t201998),(4,t201999)])
theorem t175553_ok : checkTreeNode 11 72 12 [5,1,0,3,0,9,4,7,8,2] [] [] t175553 = true := by
  dsimp only [t175553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201997_ok,t201998_ok,t201999_ok]
  decide +kernel
def t175552 : CertTree := (.advance 3 5 t201996)
theorem t175552_ok : checkTreeNode 11 72 12 [5,1,0,3,9,0,4,7,8,2] [] [] t175552 = true := by
  dsimp only [t175552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201996_ok]
  decide +kernel
def t175551 : CertTree := (.branch false t201993 [(2,t201994),(4,t201995)])
theorem t175551_ok : checkTreeNode 11 72 12 [5,1,0,3,0,7,4,9,8,2] [] [] t175551 = true := by
  dsimp only [t175551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201993_ok,t201994_ok,t201995_ok]
  decide +kernel
def t175550 : CertTree := (.advance 3 5 t201992)
theorem t175550_ok : checkTreeNode 11 72 12 [5,1,0,3,9,7,4,0,8,2] [] [] t175550 = true := by
  dsimp only [t175550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201992_ok]
  decide +kernel
def t175549 : CertTree := (.advance 6 8 t201991)
theorem t175549_ok : checkTreeNode 11 72 12 [5,1,0,3,7,0,4,8,9,2] [] [] t175549 = true := by
  dsimp only [t175549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201991_ok]
  decide +kernel
def t175548 : CertTree := (.advance 5 7 t201990)
theorem t175548_ok : checkTreeNode 11 72 12 [5,1,0,3,7,8,4,0,9,2] [] [] t175548 = true := by
  dsimp only [t175548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201990_ok]
  decide +kernel
def t141018 : CertTree := (.branch false t175579 [(2,t175580),(4,t175581),(7,t175582)])
theorem t141018_ok : checkTreeNode 11 72 11 [8,1,0,3,0,6,4,0,5,2] [] [] t141018 = true := by
  dsimp only [t141018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175579_ok,t175580_ok,t175581_ok,t175582_ok]
  decide +kernel
def t141017 : CertTree := (.branch false t175575 [(2,t175576),(4,t175577),(5,t175578)])
theorem t141017_ok : checkTreeNode 11 72 11 [6,1,0,3,0,0,4,5,8,2] [] [] t141017 = true := by
  dsimp only [t141017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175575_ok,t175576_ok,t175577_ok,t175578_ok]
  decide +kernel
def t141016 : CertTree := (.advance 3 5 t175574)
theorem t141016_ok : checkTreeNode 11 72 11 [6,1,0,3,8,0,4,5,10,2] [] [] t141016 = true := by
  dsimp only [t141016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175574_ok]
  decide +kernel
def t141015 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t141015_ok : checkTreeNode 11 72 11 [6,1,0,3,8,10,4,5,0,2] [] [] t141015 = true := by
  decide +kernel
def t141014 : CertTree := (.conflictDup 1 3 3 5)
theorem t141014_ok : checkTreeNode 11 72 11 [6,1,10,3,8,0,4,5,0,2] [] [] t141014 = true := by
  decide +kernel
def t141013 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141013_ok : checkTreeNode 11 72 11 [6,1,0,3,8,0,4,5,0,2] [10] [] t141013 = true := by
  decide +kernel
def t141012 : CertTree := (.branch false t175570 [(2,t175571),(4,t175572),(7,t175573)])
theorem t141012_ok : checkTreeNode 11 72 11 [6,1,0,3,0,5,4,0,8,2] [] [] t141012 = true := by
  dsimp only [t141012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175570_ok,t175571_ok,t175572_ok,t175573_ok]
  decide +kernel
def t141011 : CertTree := (.advance 8 10 t175569)
theorem t141011_ok : checkTreeNode 11 72 11 [6,1,0,3,5,0,4,10,9,2] [] [] t141011 = true := by
  dsimp only [t141011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175569_ok]
  decide +kernel
def t141010 : CertTree := (.advance 8 10 t175568)
theorem t141010_ok : checkTreeNode 11 72 11 [6,1,0,3,5,10,4,0,9,2] [] [] t141010 = true := by
  dsimp only [t141010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175568_ok]
  decide +kernel
def t141009 : CertTree := (.conflictDup 1 3 8 10)
theorem t141009_ok : checkTreeNode 11 72 11 [6,1,10,3,5,0,4,0,9,2] [] [] t141009 = true := by
  decide +kernel
def t141008 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t141008_ok : checkTreeNode 11 72 11 [6,1,0,3,5,0,4,0,9,2] [10] [] t141008 = true := by
  decide +kernel
def t141007 : CertTree := (.branch false t175565 [(2,t175566),(4,t175567)])
theorem t141007_ok : checkTreeNode 11 72 11 [5,1,0,3,0,10,4,8,7,2] [] [] t141007 = true := by
  dsimp only [t141007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175565_ok,t175566_ok,t175567_ok]
  decide +kernel
def t141006 : CertTree := (.branch false t175562 [(2,t175563),(5,t175564)])
theorem t141006_ok : checkTreeNode 11 72 11 [5,1,0,3,10,0,4,8,7,2] [] [] t141006 = true := by
  dsimp only [t141006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175562_ok,t175563_ok,t175564_ok]
  decide +kernel
def t141005 : CertTree := (.conflictDup 0 4 6 9)
theorem t141005_ok : checkTreeNode 11 72 11 [5,1,10,3,0,0,4,8,7,2] [] [] t141005 = true := by
  decide +kernel
def t141004 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141004_ok : checkTreeNode 11 72 11 [5,1,0,3,0,0,4,8,7,2] [10] [] t141004 = true := by
  decide +kernel
def t141003 : CertTree := (.branch false t175559 [(2,t175560),(4,t175561)])
theorem t141003_ok : checkTreeNode 11 72 11 [5,1,0,3,0,8,4,10,7,2] [] [] t141003 = true := by
  dsimp only [t141003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175559_ok,t175560_ok,t175561_ok]
  decide +kernel
def t141002 : CertTree := (.branch false t175556 [(2,t175557),(7,t175558)])
theorem t141002_ok : checkTreeNode 11 72 11 [5,1,0,3,10,8,4,0,7,2] [] [] t141002 = true := by
  dsimp only [t141002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175556_ok,t175557_ok,t175558_ok]
  decide +kernel
def t141001 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t141001_ok : checkTreeNode 11 72 11 [5,1,10,3,0,8,4,0,7,2] [] [] t141001 = true := by
  decide +kernel
def t141000 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t141000_ok : checkTreeNode 11 72 11 [5,1,0,3,0,8,4,0,7,2] [10] [] t141000 = true := by
  decide +kernel
def t140999 : CertTree := (.advance 3 5 t175555)
theorem t140999_ok : checkTreeNode 11 72 11 [5,1,0,3,8,0,4,10,7,2] [] [] t140999 = true := by
  dsimp only [t140999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175555_ok]
  decide +kernel
def t140998 : CertTree := (.advance 3 5 t175554)
theorem t140998_ok : checkTreeNode 11 72 11 [5,1,0,3,8,10,4,0,7,2] [] [] t140998 = true := by
  dsimp only [t140998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175554_ok]
  decide +kernel
def t140997 : CertTree := (.conflictDup 1 3 3 5)
theorem t140997_ok : checkTreeNode 11 72 11 [5,1,10,3,8,0,4,0,7,2] [] [] t140997 = true := by
  decide +kernel
def t140996 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t140996_ok : checkTreeNode 11 72 11 [5,1,0,3,8,0,4,0,7,2] [10] [] t140996 = true := by
  decide +kernel
def t140995 : CertTree := (.advance 6 8 t175553)
theorem t140995_ok : checkTreeNode 11 72 11 [5,1,0,3,0,9,4,7,8,2] [] [] t140995 = true := by
  dsimp only [t140995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175553_ok]
  decide +kernel
def t140994 : CertTree := (.advance 6 8 t175552)
theorem t140994_ok : checkTreeNode 11 72 11 [5,1,0,3,9,0,4,7,8,2] [] [] t140994 = true := by
  dsimp only [t140994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175552_ok]
  decide +kernel
def t140993 : CertTree := (.advance 5 7 t175551)
theorem t140993_ok : checkTreeNode 11 72 11 [5,1,0,3,0,7,4,9,8,2] [] [] t140993 = true := by
  dsimp only [t140993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175551_ok]
  decide +kernel
def t140992 : CertTree := (.advance 5 7 t175550)
theorem t140992_ok : checkTreeNode 11 72 11 [5,1,0,3,9,7,4,0,8,2] [] [] t140992 = true := by
  dsimp only [t140992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175550_ok]
  decide +kernel
def t140991 : CertTree := (.advance 8 10 t175549)
theorem t140991_ok : checkTreeNode 11 72 11 [5,1,0,3,7,0,4,8,9,2] [] [] t140991 = true := by
  dsimp only [t140991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175549_ok]
  decide +kernel
def t140990 : CertTree := (.advance 8 10 t175548)
theorem t140990_ok : checkTreeNode 11 72 11 [5,1,0,3,7,8,4,0,9,2] [] [] t140990 = true := by
  dsimp only [t140990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175548_ok]
  decide +kernel
def t101677 : CertTree := (.advance 5 7 t141018)
theorem t101677_ok : checkTreeNode 11 72 10 [8,1,0,3,0,6,4,0,5,2] [] [] t101677 = true := by
  dsimp only [t101677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141018_ok]
  decide +kernel
def t101676 : CertTree := (.advance 8 10 t141017)
theorem t101676_ok : checkTreeNode 11 72 10 [6,1,0,3,0,0,4,5,8,2] [] [] t101676 = true := by
  dsimp only [t101676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141017_ok]
  decide +kernel
def t101675 : CertTree := (.branch false t141013 [(2,t141014),(5,t141015),(8,t141016)])
theorem t101675_ok : checkTreeNode 11 72 10 [6,1,0,3,8,0,4,5,0,2] [] [] t101675 = true := by
  dsimp only [t101675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141013_ok,t141014_ok,t141015_ok,t141016_ok]
  decide +kernel
def t101674 : CertTree := (.advance 8 10 t141012)
theorem t101674_ok : checkTreeNode 11 72 10 [6,1,0,3,0,5,4,0,8,2] [] [] t101674 = true := by
  dsimp only [t101674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141012_ok]
  decide +kernel
def t101673 : CertTree := (.branch false t141008 [(2,t141009),(5,t141010),(7,t141011)])
theorem t101673_ok : checkTreeNode 11 72 10 [6,1,0,3,5,0,4,0,9,2] [] [] t101673 = true := by
  dsimp only [t101673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141008_ok,t141009_ok,t141010_ok,t141011_ok]
  decide +kernel
def t101672 : CertTree := (.dual 17 [(1,p 0x54a4a0524e44831441882c518828c2),(1,p 0x54a4a0524e44831439882c518820c2)] [])
theorem t101672_ok : checkTreeNode 11 72 10 [6,1,0,3,5,0,4,9,0,2] [] [] t101672 = true := by
  decide +kernel
def t101671 : CertTree := (.dual 11 [(1,p 0x5552907148308414420834618828c2)] [])
theorem t101671_ok : checkTreeNode 11 72 10 [6,1,0,3,5,9,4,0,0,2] [] [] t101671 = true := by
  decide +kernel
def t101670 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t101670_ok : checkTreeNode 11 72 10 [6,1,9,3,5,0,4,0,0,2] [] [] t101670 = true := by
  decide +kernel
def t101669 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101669_ok : checkTreeNode 11 72 10 [6,1,0,3,5,0,4,0,0,2] [9] [] t101669 = true := by
  decide +kernel
def t101668 : CertTree := (.branch false t141004 [(2,t141005),(4,t141006),(5,t141007)])
theorem t101668_ok : checkTreeNode 11 72 10 [5,1,0,3,0,0,4,8,7,2] [] [] t101668 = true := by
  dsimp only [t101668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141004_ok,t141005_ok,t141006_ok,t141007_ok]
  decide +kernel
def t101667 : CertTree := (.branch false t141000 [(2,t141001),(4,t141002),(7,t141003)])
theorem t101667_ok : checkTreeNode 11 72 10 [5,1,0,3,0,8,4,0,7,2] [] [] t101667 = true := by
  dsimp only [t101667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141000_ok,t141001_ok,t141002_ok,t141003_ok]
  decide +kernel
def t101666 : CertTree := (.branch false t140996 [(2,t140997),(5,t140998),(7,t140999)])
theorem t101666_ok : checkTreeNode 11 72 10 [5,1,0,3,8,0,4,0,7,2] [] [] t101666 = true := by
  dsimp only [t101666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140996_ok,t140997_ok,t140998_ok,t140999_ok]
  decide +kernel
def t101665 : CertTree := (.advance 8 10 t140995)
theorem t101665_ok : checkTreeNode 11 72 10 [5,1,0,3,0,9,4,7,8,2] [] [] t101665 = true := by
  dsimp only [t101665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140995_ok]
  decide +kernel
def t101664 : CertTree := (.advance 8 10 t140994)
theorem t101664_ok : checkTreeNode 11 72 10 [5,1,0,3,9,0,4,7,8,2] [] [] t101664 = true := by
  dsimp only [t101664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140994_ok]
  decide +kernel
def t101663 : CertTree := (.conflictDup 1 3 8 10)
theorem t101663_ok : checkTreeNode 11 72 10 [5,1,9,3,0,0,4,7,8,2] [] [] t101663 = true := by
  decide +kernel
def t101662 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t101662_ok : checkTreeNode 11 72 10 [5,1,0,3,0,0,4,7,8,2] [9] [] t101662 = true := by
  decide +kernel
def t101661 : CertTree := (.conflictDup 6 8 8 10)
theorem t101661_ok : checkTreeNode 11 72 10 [5,1,0,3,0,8,4,7,9,2] [] [] t101661 = true := by
  decide +kernel
def t101660 : CertTree := (.conflictDup 3 5 5 7)
theorem t101660_ok : checkTreeNode 11 72 10 [5,1,0,3,9,8,4,7,0,2] [] [] t101660 = true := by
  decide +kernel
def t101659 : CertTree := (.conflictDup 2 4 5 7)
theorem t101659_ok : checkTreeNode 11 72 10 [5,1,9,3,0,8,4,7,0,2] [] [] t101659 = true := by
  decide +kernel
def t101658 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101658_ok : checkTreeNode 11 72 10 [5,1,0,3,0,8,4,7,0,2] [9] [] t101658 = true := by
  decide +kernel
def t101657 : CertTree := (.advance 8 10 t140993)
theorem t101657_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,4,9,8,2] [] [] t101657 = true := by
  dsimp only [t101657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140993_ok]
  decide +kernel
def t101656 : CertTree := (.advance 8 10 t140992)
theorem t101656_ok : checkTreeNode 11 72 10 [5,1,0,3,9,7,4,0,8,2] [] [] t101656 = true := by
  dsimp only [t101656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140992_ok]
  decide +kernel
def t101655 : CertTree := (.conflictDup 1 3 8 10)
theorem t101655_ok : checkTreeNode 11 72 10 [5,1,9,3,0,7,4,0,8,2] [] [] t101655 = true := by
  decide +kernel
def t101654 : CertTree := (.dual 10002 [(196,p 0x2a520e29062641483c718838c2),(588,p 0x2a520e25061e394824418820c2),(589,p 0x264a0e21061e314824418820c2)] [])
theorem t101654_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,4,0,8,2] [9] [] t101654 = true := by
  decide +kernel
def t101653 : CertTree := (.conflictDup 5 7 8 10)
theorem t101653_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,4,8,9,2] [] [] t101653 = true := by
  decide +kernel
def t101652 : CertTree := (.conflictDup 3 5 6 8)
theorem t101652_ok : checkTreeNode 11 72 10 [5,1,0,3,9,7,4,8,0,2] [] [] t101652 = true := by
  decide +kernel
def t101651 : CertTree := (.conflictDup 2 4 6 8)
theorem t101651_ok : checkTreeNode 11 72 10 [5,1,9,3,0,7,4,8,0,2] [] [] t101651 = true := by
  decide +kernel
def t101650 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101650_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,4,8,0,2] [9] [] t101650 = true := by
  decide +kernel
def t101649 : CertTree := (.advance 3 5 t140991)
theorem t101649_ok : checkTreeNode 11 72 10 [5,1,0,3,7,0,4,8,9,2] [] [] t101649 = true := by
  dsimp only [t101649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140991_ok]
  decide +kernel
def t101648 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t101648_ok : checkTreeNode 11 72 10 [5,1,0,3,7,9,4,8,0,2] [] [] t101648 = true := by
  decide +kernel
def t101647 : CertTree := (.conflictDup 2 4 6 8)
theorem t101647_ok : checkTreeNode 11 72 10 [5,1,9,3,7,0,4,8,0,2] [] [] t101647 = true := by
  decide +kernel
def t101646 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101646_ok : checkTreeNode 11 72 10 [5,1,0,3,7,0,4,8,0,2] [9] [] t101646 = true := by
  decide +kernel
def t101645 : CertTree := (.advance 3 5 t140990)
theorem t101645_ok : checkTreeNode 11 72 10 [5,1,0,3,7,8,4,0,9,2] [] [] t101645 = true := by
  dsimp only [t101645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140990_ok]
  decide +kernel
def t101644 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t101644_ok : checkTreeNode 11 72 10 [5,1,0,3,7,8,4,9,0,2] [] [] t101644 = true := by
  decide +kernel
def t101643 : CertTree := (.conflictDup 2 4 5 7)
theorem t101643_ok : checkTreeNode 11 72 10 [5,1,9,3,7,8,4,0,0,2] [] [] t101643 = true := by
  decide +kernel
def t101642 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t101642_ok : checkTreeNode 11 72 10 [5,1,0,3,7,8,4,0,0,2] [9] [] t101642 = true := by
  decide +kernel
def t62744 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62744_ok : checkTreeNode 11 72 9 [0,1,0,3,0,6,4,8,5,2] [] [] t62744 = true := by
  decide +kernel
def t62743 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t62743_ok : checkTreeNode 11 72 9 [0,1,0,3,8,6,4,0,5,2] [] [] t62743 = true := by
  decide +kernel
def t62742 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a30a510b),(2,p 0x15290710830f18a40a5189),(2,p 0xa42068a5207),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62742_ok : checkTreeNode 11 72 9 [0,1,8,3,0,6,4,0,5,2] [] [] t62742 = true := by
  decide +kernel
def t62741 : CertTree := (.advance 0 2 t101677)
theorem t62741_ok : checkTreeNode 11 72 9 [8,1,0,3,0,6,4,0,5,2] [] [] t62741 = true := by
  dsimp only [t62741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101677_ok]
  decide +kernel
def t62740 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62740_ok : checkTreeNode 11 72 9 [0,1,0,3,0,6,4,0,5,2] [8] [] t62740 = true := by
  decide +kernel
def t62739 : CertTree := (.advance 6 8 t101676)
theorem t62739_ok : checkTreeNode 11 72 9 [6,1,0,3,0,0,4,5,8,2] [] [] t62739 = true := by
  dsimp only [t62739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101676_ok]
  decide +kernel
def t62738 : CertTree := (.dual 6 [(1,p 0x2a525029271e394824418820c2)] [])
theorem t62738_ok : checkTreeNode 11 72 9 [6,1,0,3,0,8,4,5,0,2] [] [] t62738 = true := by
  decide +kernel
def t62737 : CertTree := (.advance 6 8 t101675)
theorem t62737_ok : checkTreeNode 11 72 9 [6,1,0,3,8,0,4,5,0,2] [] [] t62737 = true := by
  dsimp only [t62737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101675_ok]
  decide +kernel
def t62736 : CertTree := (.conflictDup 1 3 6 8)
theorem t62736_ok : checkTreeNode 11 72 9 [6,1,8,3,0,0,4,5,0,2] [] [] t62736 = true := by
  decide +kernel
def t62735 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62735_ok : checkTreeNode 11 72 9 [6,1,0,3,0,0,4,5,0,2] [8] [] t62735 = true := by
  decide +kernel
def t62734 : CertTree := (.advance 5 7 t101674)
theorem t62734_ok : checkTreeNode 11 72 9 [6,1,0,3,0,5,4,0,8,2] [] [] t62734 = true := by
  dsimp only [t62734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101674_ok]
  decide +kernel
def t62733 : CertTree := (.dual 6 [(1,p 0x2a525029271e394824418820c2)] [])
theorem t62733_ok : checkTreeNode 11 72 9 [6,1,0,3,0,5,4,8,0,2] [] [] t62733 = true := by
  decide +kernel
def t62732 : CertTree := (.dual 9997 [(476,p 0x555290714830941442083c718828c2),(476,p 0x2aa948389418420a2c518820c2),(2381,p 0x4a52)] [])
theorem t62732_ok : checkTreeNode 11 72 9 [6,1,0,3,8,5,4,0,0,2] [] [] t62732 = true := by
  decide +kernel
def t62731 : CertTree := (.conflictDup 1 3 5 7)
theorem t62731_ok : checkTreeNode 11 72 9 [6,1,8,3,0,5,4,0,0,2] [] [] t62731 = true := by
  decide +kernel
def t62730 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t62730_ok : checkTreeNode 11 72 9 [6,1,0,3,0,5,4,0,0,2] [8] [] t62730 = true := by
  decide +kernel
def t62729 : CertTree := (.branch false t101669 [(2,t101670),(5,t101671),(7,t101672),(8,t101673)])
theorem t62729_ok : checkTreeNode 11 72 9 [6,1,0,3,5,0,4,0,0,2] [] [] t62729 = true := by
  dsimp only [t62729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101669_ok,t101670_ok,t101671_ok,t101672_ok,t101673_ok]
  decide +kernel
def t62728 : CertTree := (.advance 8 10 t101668)
theorem t62728_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,4,8,7,2] [] [] t62728 = true := by
  dsimp only [t62728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101668_ok]
  decide +kernel
def t62727 : CertTree := (.advance 8 10 t101667)
theorem t62727_ok : checkTreeNode 11 72 9 [5,1,0,3,0,8,4,0,7,2] [] [] t62727 = true := by
  dsimp only [t62727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101667_ok]
  decide +kernel
def t62726 : CertTree := (.advance 8 10 t101666)
theorem t62726_ok : checkTreeNode 11 72 9 [5,1,0,3,8,0,4,0,7,2] [] [] t62726 = true := by
  dsimp only [t62726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101666_ok]
  decide +kernel
def t62725 : CertTree := (.conflictDup 1 3 8 10)
theorem t62725_ok : checkTreeNode 11 72 9 [5,1,8,3,0,0,4,0,7,2] [] [] t62725 = true := by
  decide +kernel
def t62724 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t62724_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,4,0,7,2] [8] [] t62724 = true := by
  decide +kernel
def t62723 : CertTree := (.branch false t101662 [(2,t101663),(4,t101664),(5,t101665)])
theorem t62723_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,4,7,8,2] [] [] t62723 = true := by
  dsimp only [t62723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101662_ok,t101663_ok,t101664_ok,t101665_ok]
  decide +kernel
def t62722 : CertTree := (.branch false t101658 [(2,t101659),(4,t101660),(8,t101661)])
theorem t62722_ok : checkTreeNode 11 72 9 [5,1,0,3,0,8,4,7,0,2] [] [] t62722 = true := by
  dsimp only [t62722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101658_ok,t101659_ok,t101660_ok,t101661_ok]
  decide +kernel
def t62721 : CertTree := (.conflictDup 3 5 6 8)
theorem t62721_ok : checkTreeNode 11 72 9 [5,1,0,3,8,0,4,7,0,2] [] [] t62721 = true := by
  decide +kernel
def t62720 : CertTree := (.conflictDup 2 4 6 8)
theorem t62720_ok : checkTreeNode 11 72 9 [5,1,8,3,0,0,4,7,0,2] [] [] t62720 = true := by
  decide +kernel
def t62719 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62719_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,4,7,0,2] [8] [] t62719 = true := by
  decide +kernel
def t62718 : CertTree := (.branch false t101654 [(2,t101655),(4,t101656),(7,t101657)])
theorem t62718_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,4,0,8,2] [] [] t62718 = true := by
  dsimp only [t62718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101654_ok,t101655_ok,t101656_ok,t101657_ok]
  decide +kernel
def t62717 : CertTree := (.branch false t101650 [(2,t101651),(4,t101652),(8,t101653)])
theorem t62717_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,4,8,0,2] [] [] t62717 = true := by
  dsimp only [t62717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101650_ok,t101651_ok,t101652_ok,t101653_ok]
  decide +kernel
def t62716 : CertTree := (.conflictDup 3 5 5 7)
theorem t62716_ok : checkTreeNode 11 72 9 [5,1,0,3,8,7,4,0,0,2] [] [] t62716 = true := by
  decide +kernel
def t62715 : CertTree := (.conflictDup 2 4 5 7)
theorem t62715_ok : checkTreeNode 11 72 9 [5,1,8,3,0,7,4,0,0,2] [] [] t62715 = true := by
  decide +kernel
def t62714 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t62714_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,4,0,0,2] [8] [] t62714 = true := by
  decide +kernel
def t62713 : CertTree := (.conflictDup 3 5 8 10)
theorem t62713_ok : checkTreeNode 11 72 9 [5,1,0,3,7,0,4,0,8,2] [] [] t62713 = true := by
  decide +kernel
def t62712 : CertTree := (.branch false t101646 [(2,t101647),(5,t101648),(8,t101649)])
theorem t62712_ok : checkTreeNode 11 72 9 [5,1,0,3,7,0,4,8,0,2] [] [] t62712 = true := by
  dsimp only [t62712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101646_ok,t101647_ok,t101648_ok,t101649_ok]
  decide +kernel
def t62711 : CertTree := (.branch false t101642 [(2,t101643),(7,t101644),(8,t101645)])
theorem t62711_ok : checkTreeNode 11 72 9 [5,1,0,3,7,8,4,0,0,2] [] [] t62711 = true := by
  dsimp only [t62711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101642_ok,t101643_ok,t101644_ok,t101645_ok]
  decide +kernel
def t62710 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t62710_ok : checkTreeNode 11 72 9 [5,1,8,3,7,0,4,0,0,2] [] [] t62710 = true := by
  decide +kernel
def t62709 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t62709_ok : checkTreeNode 11 72 9 [5,1,0,3,7,0,4,0,0,2] [8] [] t62709 = true := by
  decide +kernel
def t32023 : CertTree := (.branch false t62740 [(0,t62741),(2,t62742),(4,t62743),(7,t62744)])
theorem t32023_ok : checkTreeNode 11 72 8 [0,1,0,3,0,6,4,0,5,2] [] [] t32023 = true := by
  dsimp only [t32023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62740_ok,t62741_ok,t62742_ok,t62743_ok,t62744_ok]
  decide +kernel
def t32022 : CertTree := (.branch false t62735 [(2,t62736),(4,t62737),(5,t62738),(8,t62739)])
theorem t32022_ok : checkTreeNode 11 72 8 [6,1,0,3,0,0,4,5,0,2] [] [] t32022 = true := by
  dsimp only [t32022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62735_ok,t62736_ok,t62737_ok,t62738_ok,t62739_ok]
  decide +kernel
def t32021 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t32021_ok : checkTreeNode 11 72 8 [0,1,0,3,0,5,4,7,6,2] [] [] t32021 = true := by
  decide +kernel
def t32020 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t32020_ok : checkTreeNode 11 72 8 [0,1,0,3,7,5,4,0,6,2] [] [] t32020 = true := by
  decide +kernel
def t32019 : CertTree := (.conflictDup 1 3 8 10)
theorem t32019_ok : checkTreeNode 11 72 8 [0,1,7,3,0,5,4,0,6,2] [] [] t32019 = true := by
  decide +kernel
def t32018 : CertTree := (.conflictDup 0 2 8 10)
theorem t32018_ok : checkTreeNode 11 72 8 [7,1,0,3,0,5,4,0,6,2] [] [] t32018 = true := by
  decide +kernel
def t32017 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t32017_ok : checkTreeNode 11 72 8 [0,1,0,3,0,5,4,0,6,2] [7] [] t32017 = true := by
  decide +kernel
def t32016 : CertTree := (.branch false t62730 [(2,t62731),(4,t62732),(7,t62733),(8,t62734)])
theorem t32016_ok : checkTreeNode 11 72 8 [6,1,0,3,0,5,4,0,0,2] [] [] t32016 = true := by
  dsimp only [t32016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62730_ok,t62731_ok,t62732_ok,t62733_ok,t62734_ok]
  decide +kernel
def t32015 : CertTree := (.advance 3 5 t62729)
theorem t32015_ok : checkTreeNode 11 72 8 [6,1,0,3,5,0,4,0,0,2] [] [] t32015 = true := by
  dsimp only [t32015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62729_ok]
  decide +kernel
def t32014 : CertTree := (.branch false t62724 [(2,t62725),(4,t62726),(5,t62727),(7,t62728)])
theorem t32014_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,4,0,7,2] [] [] t32014 = true := by
  dsimp only [t32014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62724_ok,t62725_ok,t62726_ok,t62727_ok,t62728_ok]
  decide +kernel
def t32013 : CertTree := (.branch false t62719 [(2,t62720),(4,t62721),(5,t62722),(8,t62723)])
theorem t32013_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,4,7,0,2] [] [] t32013 = true := by
  dsimp only [t32013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62719_ok,t62720_ok,t62721_ok,t62722_ok,t62723_ok]
  decide +kernel
def t32012 : CertTree := (.branch false t62714 [(2,t62715),(4,t62716),(7,t62717),(8,t62718)])
theorem t32012_ok : checkTreeNode 11 72 8 [5,1,0,3,0,7,4,0,0,2] [] [] t32012 = true := by
  dsimp only [t32012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62714_ok,t62715_ok,t62716_ok,t62717_ok,t62718_ok]
  decide +kernel
def t32011 : CertTree := (.branch false t62709 [(2,t62710),(5,t62711),(7,t62712),(8,t62713)])
theorem t32011_ok : checkTreeNode 11 72 8 [5,1,0,3,7,0,4,0,0,2] [] [] t32011 = true := by
  dsimp only [t32011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62709_ok,t62710_ok,t62711_ok,t62712_ok,t62713_ok]
  decide +kernel
def t32010 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t32010_ok : checkTreeNode 11 72 8 [5,1,7,3,0,0,4,0,0,2] [] [] t32010 = true := by
  decide +kernel
def t32009 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t32009_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,4,0,0,2] [7] [] t32009 = true := by
  decide +kernel
def t13450 : CertTree := (.dual 5 [(1,p 0xf3462904883107),(1,p 0x68a5285)] [])
theorem t13450_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,4,6,5,2] [] [] t13450 = true := by
  decide +kernel
def t13449 : CertTree := (.advance 8 10 t32023)
theorem t13449_ok : checkTreeNode 11 72 7 [0,1,0,3,0,6,4,0,5,2] [] [] t13449 = true := by
  dsimp only [t13449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32023_ok]
  decide +kernel
def t13448 : CertTree := (.dual 16 [(1,p 0x54a41c990628731058a3109),(1,p 0x54a41c88e628731058a3109),(4,p 0x5)] [])
theorem t13448_ok : checkTreeNode 11 72 7 [0,1,0,3,6,0,4,0,5,2] [] [] t13448 = true := by
  decide +kernel
def t13447 : CertTree := (.conflictDup 1 3 8 10)
theorem t13447_ok : checkTreeNode 11 72 7 [0,1,6,3,0,0,4,0,5,2] [] [] t13447 = true := by
  decide +kernel
def t13446 : CertTree := (.conflictDup 0 2 8 10)
theorem t13446_ok : checkTreeNode 11 72 7 [6,1,0,3,0,0,4,0,5,2] [] [] t13446 = true := by
  decide +kernel
def t13445 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t13445_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,4,0,5,2] [6] [] t13445 = true := by
  decide +kernel
def t13444 : CertTree := (.dual 5 [(1,p 0xf3462904883107),(1,p 0x68a5285)] [])
theorem t13444_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,4,5,6,2] [] [] t13444 = true := by
  decide +kernel
def t13443 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13443_ok : checkTreeNode 11 72 7 [0,1,0,3,0,6,4,5,0,2] [] [] t13443 = true := by
  decide +kernel
def t13442 : CertTree := (.conflictDup 3 5 6 8)
theorem t13442_ok : checkTreeNode 11 72 7 [0,1,0,3,6,0,4,5,0,2] [] [] t13442 = true := by
  decide +kernel
def t13441 : CertTree := (.conflictDup 2 4 6 8)
theorem t13441_ok : checkTreeNode 11 72 7 [0,1,6,3,0,0,4,5,0,2] [] [] t13441 = true := by
  decide +kernel
def t13440 : CertTree := (.advance 0 2 t32022)
theorem t13440_ok : checkTreeNode 11 72 7 [6,1,0,3,0,0,4,5,0,2] [] [] t13440 = true := by
  dsimp only [t13440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32022_ok]
  decide +kernel
def t13439 : CertTree := (.dual 30 [(1,p 0x15292814939544729068a310b),(2,p 0x1529281493913c62905883109),(2,p 0xa94940f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t13439_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,4,5,0,2] [6] [] t13439 = true := by
  decide +kernel
def t13438 : CertTree := (.branch false t32017 [(0,t32018),(2,t32019),(4,t32020),(7,t32021)])
theorem t13438_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,4,0,6,2] [] [] t13438 = true := by
  dsimp only [t13438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32017_ok,t32018_ok,t32019_ok,t32020_ok,t32021_ok]
  decide +kernel
def t13437 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13437_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,4,6,0,2] [] [] t13437 = true := by
  decide +kernel
def t13436 : CertTree := (.conflictDup 3 5 5 7)
theorem t13436_ok : checkTreeNode 11 72 7 [0,1,0,3,6,5,4,0,0,2] [] [] t13436 = true := by
  decide +kernel
def t13435 : CertTree := (.conflictDup 2 4 5 7)
theorem t13435_ok : checkTreeNode 11 72 7 [0,1,6,3,0,5,4,0,0,2] [] [] t13435 = true := by
  decide +kernel
def t13434 : CertTree := (.advance 0 2 t32016)
theorem t13434_ok : checkTreeNode 11 72 7 [6,1,0,3,0,5,4,0,0,2] [] [] t13434 = true := by
  dsimp only [t13434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32016_ok]
  decide +kernel
def t13433 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t13433_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,4,0,0,2] [6] [] t13433 = true := by
  decide +kernel
def t13432 : CertTree := (.conflictDup 3 5 8 10)
theorem t13432_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,4,0,6,2] [] [] t13432 = true := by
  decide +kernel
def t13431 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t13431_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,4,6,0,2] [] [] t13431 = true := by
  decide +kernel
def t13430 : CertTree := (.dual 10002 [(565,p 0x555290714830a41478e310b),(218,p 0x55529071483084144883107),(521,p 0x1544841c3863107),(783,p 0x149485)] [])
theorem t13430_ok : checkTreeNode 11 72 7 [0,1,0,3,5,6,4,0,0,2] [] [] t13430 = true := by
  decide +kernel
def t13429 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t13429_ok : checkTreeNode 11 72 7 [0,1,6,3,5,0,4,0,0,2] [] [] t13429 = true := by
  decide +kernel
def t13428 : CertTree := (.advance 0 2 t32015)
theorem t13428_ok : checkTreeNode 11 72 7 [6,1,0,3,5,0,4,0,0,2] [] [] t13428 = true := by
  dsimp only [t13428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32015_ok]
  decide +kernel
def t13427 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731068a310b),(2,p 0x1554a41c88e62863105883109),(2,p 0x2a52103c63143863107),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t13427_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,4,0,0,2] [6] [] t13427 = true := by
  decide +kernel
def t13426 : CertTree := (.branch false t32009 [(2,t32010),(4,t32011),(5,t32012),(7,t32013),(8,t32014)])
theorem t13426_ok : checkTreeNode 11 72 7 [5,1,0,3,0,0,4,0,0,2] [] [] t13426 = true := by
  dsimp only [t13426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32009_ok,t32010_ok,t32011_ok,t32012_ok,t32013_ok,t32014_ok]
  decide +kernel
def t4353 : CertTree := (.branch false t13445 [(0,t13446),(2,t13447),(4,t13448),(5,t13449),(7,t13450)])
theorem t4353_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,4,0,5,2] [] [] t4353 = true := by
  dsimp only [t4353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13445_ok,t13446_ok,t13447_ok,t13448_ok,t13449_ok,t13450_ok]
  decide +kernel
def t4352 : CertTree := (.branch false t13439 [(0,t13440),(2,t13441),(4,t13442),(5,t13443),(8,t13444)])
theorem t4352_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,4,5,0,2] [] [] t4352 = true := by
  dsimp only [t4352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13439_ok,t13440_ok,t13441_ok,t13442_ok,t13443_ok,t13444_ok]
  decide +kernel
def t4351 : CertTree := (.branch false t13433 [(0,t13434),(2,t13435),(4,t13436),(7,t13437),(8,t13438)])
theorem t4351_ok : checkTreeNode 11 72 6 [0,1,0,3,0,5,4,0,0,2] [] [] t4351 = true := by
  dsimp only [t4351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13433_ok,t13434_ok,t13435_ok,t13436_ok,t13437_ok,t13438_ok]
  decide +kernel
def t4350 : CertTree := (.branch false t13427 [(0,t13428),(2,t13429),(5,t13430),(7,t13431),(8,t13432)])
theorem t4350_ok : checkTreeNode 11 72 6 [0,1,0,3,5,0,4,0,0,2] [] [] t4350 = true := by
  dsimp only [t4350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13427_ok,t13428_ok,t13429_ok,t13430_ok,t13431_ok,t13432_ok]
  decide +kernel
def t4349 : CertTree := (.dual 10000 [(294,p 0x1554a41c8a2314818a30c510b),(588,p 0x1554941c89e294814a30a5109),(589,p 0x1554841c78c5287),(294,p 0x1544841c78c5287),(294,p 0x54842078c5287),(882,p 0x54842068a5287)] [])
theorem t4349_ok : checkTreeNode 11 72 6 [0,1,5,3,0,0,4,0,0,2] [] [] t4349 = true := by
  decide +kernel
def t4348 : CertTree := (.advance 0 2 t13426)
theorem t4348_ok : checkTreeNode 11 72 6 [5,1,0,3,0,0,4,0,0,2] [] [] t4348 = true := by
  dsimp only [t4348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13426_ok]
  decide +kernel
def t4347 : CertTree := (.dual 30 [(1,p 0x2aa94839544729068a310b),(2,p 0x2aa9483913c62905883109),(2,p 0xa94840f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t4347_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,4,0,0,2] [5] [] t4347 = true := by
  decide +kernel
def t1093 : CertTree := (.branch false t4347 [(0,t4348),(2,t4349),(4,t4350),(5,t4351),(7,t4352),(8,t4353)])
theorem t1093_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,4,0,0,2] [] [] t1093 = true := by
  dsimp only [t1093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4347_ok,t4348_ok,t4349_ok,t4350_ok,t4351_ok,t4352_ok,t4353_ok]
  decide +kernel
end Pure11L72
