import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230345 : CertTree := (.conflictDup 2 6 6 9)
theorem t230345_ok : checkTreeNode 11 72 19 [1,13,2,8,11,6,18,5,4,3] [] [] t230345 = true := by
  decide +kernel
def t230344 : CertTree := (.dual 1 [] [])
theorem t230344_ok : checkTreeNode 11 72 19 [1,13,2,8,11,6,0,5,4,3] [18] [] t230344 = true := by
  decide +kernel
def t229875 : CertTree := (.branch false t230344 [(6,t230345)])
theorem t229875_ok : checkTreeNode 11 72 18 [1,13,2,8,11,6,0,5,4,3] [] [] t229875 = true := by
  dsimp only [t229875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230344_ok,t230345_ok]
  decide +kernel
def t228561 : CertTree := (.advance 4 6 t229875)
theorem t228561_ok : checkTreeNode 11 72 17 [1,13,2,8,11,6,0,5,4,3] [] [] t228561 = true := by
  dsimp only [t228561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229875_ok]
  decide +kernel
def t225973 : CertTree := (.advance 0 3 t228561)
theorem t225973_ok : checkTreeNode 11 72 16 [1,13,2,8,11,6,0,5,4,3] [] [] t225973 = true := by
  dsimp only [t225973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228561_ok]
  decide +kernel
def t220564 : CertTree := (.advance 1 3 t225973)
theorem t220564_ok : checkTreeNode 11 72 15 [1,13,2,8,11,6,0,5,4,3] [] [] t220564 = true := by
  dsimp only [t220564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225973_ok]
  decide +kernel
def t220563 : CertTree := (.conflictDup 1 4 6 9)
theorem t220563_ok : checkTreeNode 11 72 15 [1,14,2,6,11,10,13,5,4,3] [] [] t220563 = true := by
  decide +kernel
def t220562 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t220562_ok : checkTreeNode 11 72 15 [1,0,2,6,11,10,13,5,4,3] [14] [] t220562 = true := by
  decide +kernel
def t208260 : CertTree := (.conflictDup 2 5 6 10)
theorem t208260_ok : checkTreeNode 11 72 14 [1,0,2,8,13,6,11,5,4,3] [] [] t208260 = true := by
  decide +kernel
def t208259 : CertTree := (.conflictDup 1 4 6 10)
theorem t208259_ok : checkTreeNode 11 72 14 [1,13,2,8,0,6,11,5,4,3] [] [] t208259 = true := by
  decide +kernel
def t208258 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t208258_ok : checkTreeNode 11 72 14 [1,0,2,8,0,6,11,5,4,3] [13] [] t208258 = true := by
  decide +kernel
def t208257 : CertTree := (.conflictDup 3 6 6 10)
theorem t208257_ok : checkTreeNode 11 72 14 [1,0,2,8,11,6,13,5,4,3] [] [] t208257 = true := by
  decide +kernel
def t208256 : CertTree := (.advance 0 2 t220564)
theorem t208256_ok : checkTreeNode 11 72 14 [1,13,2,8,11,6,0,5,4,3] [] [] t208256 = true := by
  dsimp only [t208256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220564_ok]
  decide +kernel
def t208255 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208255_ok : checkTreeNode 11 72 14 [1,0,2,8,11,6,0,5,4,3] [13] [] t208255 = true := by
  decide +kernel
def t208254 : CertTree := (.conflictDup 3 6 6 10)
theorem t208254_ok : checkTreeNode 11 72 14 [1,0,2,8,6,11,13,5,4,3] [] [] t208254 = true := by
  decide +kernel
def t208253 : CertTree := (.conflictDup 0 2 3 5)
theorem t208253_ok : checkTreeNode 11 72 14 [1,13,2,8,6,11,0,5,4,3] [] [] t208253 = true := by
  decide +kernel
def t208252 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208252_ok : checkTreeNode 11 72 14 [1,0,2,8,6,11,0,5,4,3] [13] [] t208252 = true := by
  decide +kernel
def t208251 : CertTree := (.conflictDup 4 6 6 10)
theorem t208251_ok : checkTreeNode 11 72 14 [1,0,2,6,13,10,11,5,4,3] [] [] t208251 = true := by
  decide +kernel
def t208250 : CertTree := (.conflictDup 0 3 6 8)
theorem t208250_ok : checkTreeNode 11 72 14 [1,13,2,6,0,10,11,5,4,3] [] [] t208250 = true := by
  decide +kernel
def t208249 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t208249_ok : checkTreeNode 11 72 14 [1,0,2,6,0,10,11,5,4,3] [13] [] t208249 = true := by
  decide +kernel
def t208248 : CertTree := (.branch false t220562 [(1,t220563)])
theorem t208248_ok : checkTreeNode 11 72 14 [1,0,2,6,11,10,13,5,4,3] [] [] t208248 = true := by
  dsimp only [t208248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220562_ok,t220563_ok]
  decide +kernel
def t208247 : CertTree := (.conflictDup 1 4 4 6)
theorem t208247_ok : checkTreeNode 11 72 14 [1,13,2,6,11,10,0,5,4,3] [] [] t208247 = true := by
  decide +kernel
def t208246 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208246_ok : checkTreeNode 11 72 14 [1,0,2,6,11,10,0,5,4,3] [13] [] t208246 = true := by
  decide +kernel
def t208245 : CertTree := (.conflictDup 2 5 6 8)
theorem t208245_ok : checkTreeNode 11 72 14 [1,0,2,6,10,11,13,5,4,3] [] [] t208245 = true := by
  decide +kernel
def t208244 : CertTree := (.conflictDup 1 4 4 6)
theorem t208244_ok : checkTreeNode 11 72 14 [1,13,2,6,10,11,0,5,4,3] [] [] t208244 = true := by
  decide +kernel
def t208243 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208243_ok : checkTreeNode 11 72 14 [1,0,2,6,10,11,0,5,4,3] [13] [] t208243 = true := by
  decide +kernel
def t184998 : CertTree := (.conflictDup 2 4 8 10)
theorem t184998_ok : checkTreeNode 11 72 13 [1,3,12,2,5,11,10,9,8,6] [] [] t184998 = true := by
  decide +kernel
def t184997 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t184997_ok : checkTreeNode 11 72 13 [1,3,0,2,5,11,10,9,8,6] [12] [] t184997 = true := by
  decide +kernel
def t184996 : CertTree := (.branch false t208258 [(1,t208259),(4,t208260)])
theorem t184996_ok : checkTreeNode 11 72 13 [1,0,2,8,0,6,11,5,4,3] [] [] t184996 = true := by
  dsimp only [t184996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208258_ok,t208259_ok,t208260_ok]
  decide +kernel
def t184995 : CertTree := (.branch false t208255 [(1,t208256),(6,t208257)])
theorem t184995_ok : checkTreeNode 11 72 13 [1,0,2,8,11,6,0,5,4,3] [] [] t184995 = true := by
  dsimp only [t184995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208255_ok,t208256_ok,t208257_ok]
  decide +kernel
def t184994 : CertTree := (.branch false t208252 [(1,t208253),(6,t208254)])
theorem t184994_ok : checkTreeNode 11 72 13 [1,0,2,8,6,11,0,5,4,3] [] [] t184994 = true := by
  dsimp only [t184994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208252_ok,t208253_ok,t208254_ok]
  decide +kernel
def t184993 : CertTree := (.branch false t208249 [(1,t208250),(4,t208251)])
theorem t184993_ok : checkTreeNode 11 72 13 [1,0,2,6,0,10,11,5,4,3] [] [] t184993 = true := by
  dsimp only [t184993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208249_ok,t208250_ok,t208251_ok]
  decide +kernel
def t184992 : CertTree := (.branch false t208246 [(1,t208247),(6,t208248)])
theorem t184992_ok : checkTreeNode 11 72 13 [1,0,2,6,11,10,0,5,4,3] [] [] t184992 = true := by
  dsimp only [t184992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208246_ok,t208247_ok,t208248_ok]
  decide +kernel
def t184991 : CertTree := (.branch false t208243 [(1,t208244),(6,t208245)])
theorem t184991_ok : checkTreeNode 11 72 13 [1,0,2,6,10,11,0,5,4,3] [] [] t184991 = true := by
  dsimp only [t184991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208243_ok,t208244_ok,t208245_ok]
  decide +kernel
def t153043 : CertTree := (.branch false t184997 [(2,t184998)])
theorem t153043_ok : checkTreeNode 11 72 12 [1,3,0,2,5,11,10,9,8,6] [] [] t153043 = true := by
  dsimp only [t153043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184997_ok,t184998_ok]
  decide +kernel
def t153042 : CertTree := (.conflictDup 1 3 8 10)
theorem t153042_ok : checkTreeNode 11 72 12 [1,3,11,2,5,0,10,9,8,6] [] [] t153042 = true := by
  decide +kernel
def t153041 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153041_ok : checkTreeNode 11 72 12 [1,3,0,2,5,0,10,9,8,6] [11] [] t153041 = true := by
  decide +kernel
def t153040 : CertTree := (.conflictDup 3 6 7 9)
theorem t153040_ok : checkTreeNode 11 72 12 [1,3,0,2,5,11,9,10,8,6] [] [] t153040 = true := by
  decide +kernel
def t153039 : CertTree := (.conflictDup 1 3 8 10)
theorem t153039_ok : checkTreeNode 11 72 12 [1,3,11,2,5,0,9,10,8,6] [] [] t153039 = true := by
  decide +kernel
def t153038 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153038_ok : checkTreeNode 11 72 12 [1,3,0,2,5,0,9,10,8,6] [11] [] t153038 = true := by
  decide +kernel
def t153037 : CertTree := (.conflictDup 3 6 6 8)
theorem t153037_ok : checkTreeNode 11 72 12 [1,3,0,2,5,11,10,8,9,6] [] [] t153037 = true := by
  decide +kernel
def t153036 : CertTree := (.conflictDup 0 3 8 10)
theorem t153036_ok : checkTreeNode 11 72 12 [1,3,11,2,5,0,10,8,9,6] [] [] t153036 = true := by
  decide +kernel
def t153035 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153035_ok : checkTreeNode 11 72 12 [1,3,0,2,5,0,10,8,9,6] [11] [] t153035 = true := by
  decide +kernel
def t153034 : CertTree := (.advance 7 10 t184996)
theorem t153034_ok : checkTreeNode 11 72 12 [1,0,2,8,0,6,11,5,4,3] [] [] t153034 = true := by
  dsimp only [t153034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184996_ok]
  decide +kernel
def t153033 : CertTree := (.advance 7 10 t184995)
theorem t153033_ok : checkTreeNode 11 72 12 [1,0,2,8,11,6,0,5,4,3] [] [] t153033 = true := by
  dsimp only [t153033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184995_ok]
  decide +kernel
def t153032 : CertTree := (.conflictDup 0 2 7 10)
theorem t153032_ok : checkTreeNode 11 72 12 [1,11,2,8,0,6,0,5,4,3] [] [] t153032 = true := by
  decide +kernel
def t153031 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t153031_ok : checkTreeNode 11 72 12 [1,0,2,8,0,6,0,5,4,3] [11] [] t153031 = true := by
  decide +kernel
def t153030 : CertTree := (.conflictDup 2 5 6 9)
theorem t153030_ok : checkTreeNode 11 72 12 [1,0,2,11,6,8,10,5,4,3] [] [] t153030 = true := by
  decide +kernel
def t153029 : CertTree := (.conflictDup 0 2 7 10)
theorem t153029_ok : checkTreeNode 11 72 12 [1,11,2,0,6,8,10,5,4,3] [] [] t153029 = true := by
  decide +kernel
def t153028 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t153028_ok : checkTreeNode 11 72 12 [1,0,2,0,6,8,10,5,4,3] [11] [] t153028 = true := by
  decide +kernel
def t153027 : CertTree := (.conflictDup 2 5 6 8)
theorem t153027_ok : checkTreeNode 11 72 12 [1,0,2,8,6,0,11,5,4,3] [] [] t153027 = true := by
  decide +kernel
def t153026 : CertTree := (.advance 7 10 t184994)
theorem t153026_ok : checkTreeNode 11 72 12 [1,0,2,8,6,11,0,5,4,3] [] [] t153026 = true := by
  dsimp only [t153026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184994_ok]
  decide +kernel
def t153025 : CertTree := (.conflictDup 0 2 7 10)
theorem t153025_ok : checkTreeNode 11 72 12 [1,11,2,8,6,0,0,5,4,3] [] [] t153025 = true := by
  decide +kernel
def t153024 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t153024_ok : checkTreeNode 11 72 12 [1,0,2,8,6,0,0,5,4,3] [11] [] t153024 = true := by
  decide +kernel
def t153023 : CertTree := (.advance 7 10 t184993)
theorem t153023_ok : checkTreeNode 11 72 12 [1,0,2,6,0,10,11,5,4,3] [] [] t153023 = true := by
  dsimp only [t153023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184993_ok]
  decide +kernel
def t153022 : CertTree := (.advance 7 10 t184992)
theorem t153022_ok : checkTreeNode 11 72 12 [1,0,2,6,11,10,0,5,4,3] [] [] t153022 = true := by
  dsimp only [t153022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184992_ok]
  decide +kernel
def t153021 : CertTree := (.conflictDup 0 2 7 10)
theorem t153021_ok : checkTreeNode 11 72 12 [1,11,2,6,0,10,0,5,4,3] [] [] t153021 = true := by
  decide +kernel
def t153020 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t153020_ok : checkTreeNode 11 72 12 [1,0,2,6,0,10,0,5,4,3] [11] [] t153020 = true := by
  decide +kernel
def t153019 : CertTree := (.conflictDup 3 5 6 8)
theorem t153019_ok : checkTreeNode 11 72 12 [1,0,2,6,10,0,11,5,4,3] [] [] t153019 = true := by
  decide +kernel
def t153018 : CertTree := (.advance 7 10 t184991)
theorem t153018_ok : checkTreeNode 11 72 12 [1,0,2,6,10,11,0,5,4,3] [] [] t153018 = true := by
  dsimp only [t153018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184991_ok]
  decide +kernel
def t153017 : CertTree := (.conflictDup 0 2 7 10)
theorem t153017_ok : checkTreeNode 11 72 12 [1,11,2,6,10,0,0,5,4,3] [] [] t153017 = true := by
  decide +kernel
def t153016 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t153016_ok : checkTreeNode 11 72 12 [1,0,2,6,10,0,0,5,4,3] [11] [] t153016 = true := by
  decide +kernel
def t115002 : CertTree := (.branch false t153041 [(2,t153042),(5,t153043)])
theorem t115002_ok : checkTreeNode 11 72 11 [1,3,0,2,5,0,10,9,8,6] [] [] t115002 = true := by
  dsimp only [t115002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153041_ok,t153042_ok,t153043_ok]
  decide +kernel
def t115001 : CertTree := (.conflictDup 3 6 7 9)
theorem t115001_ok : checkTreeNode 11 72 11 [1,3,0,2,5,10,0,9,8,6] [] [] t115001 = true := by
  decide +kernel
def t115000 : CertTree := (.conflictDup 0 3 8 10)
theorem t115000_ok : checkTreeNode 11 72 11 [1,3,10,2,5,0,0,9,8,6] [] [] t115000 = true := by
  decide +kernel
def t114999 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t114999_ok : checkTreeNode 11 72 11 [1,3,0,2,5,0,0,9,8,6] [10] [] t114999 = true := by
  decide +kernel
def t114998 : CertTree := (.branch false t153038 [(2,t153039),(5,t153040)])
theorem t114998_ok : checkTreeNode 11 72 11 [1,3,0,2,5,0,9,10,8,6] [] [] t114998 = true := by
  dsimp only [t114998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153038_ok,t153039_ok,t153040_ok]
  decide +kernel
def t114997 : CertTree := (.dual 9 [(1,p 0x54941c420c2c518828c2)] [])
theorem t114997_ok : checkTreeNode 11 72 11 [1,3,0,2,5,10,9,0,8,6] [] [] t114997 = true := by
  decide +kernel
def t114996 : CertTree := (.conflictDup 0 3 8 10)
theorem t114996_ok : checkTreeNode 11 72 11 [1,3,10,2,5,0,9,0,8,6] [] [] t114996 = true := by
  decide +kernel
def t114995 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t114995_ok : checkTreeNode 11 72 11 [1,3,0,2,5,0,9,0,8,6] [10] [] t114995 = true := by
  decide +kernel
def t114994 : CertTree := (.branch false t153035 [(2,t153036),(5,t153037)])
theorem t114994_ok : checkTreeNode 11 72 11 [1,3,0,2,5,0,10,8,9,6] [] [] t114994 = true := by
  dsimp only [t114994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153035_ok,t153036_ok,t153037_ok]
  decide +kernel
def t114993 : CertTree := (.conflictDup 4 6 8 10)
theorem t114993_ok : checkTreeNode 11 72 11 [1,3,0,2,5,10,0,8,9,6] [] [] t114993 = true := by
  decide +kernel
def t114992 : CertTree := (.conflictDup 1 4 8 10)
theorem t114992_ok : checkTreeNode 11 72 11 [1,3,10,2,5,0,0,8,9,6] [] [] t114992 = true := by
  decide +kernel
def t114991 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t114991_ok : checkTreeNode 11 72 11 [1,3,0,2,5,0,0,8,9,6] [10] [] t114991 = true := by
  decide +kernel
def t114990 : CertTree := (.dual 8 [(1,p 0xd14830e1882),(1,p 0xb10830e1882)] [])
theorem t114990_ok : checkTreeNode 11 72 11 [1,0,2,0,8,6,10,5,4,3] [] [] t114990 = true := by
  decide +kernel
def t114989 : CertTree := (.conflictDup 2 4 7 10)
theorem t114989_ok : checkTreeNode 11 72 11 [1,0,2,10,8,6,0,5,4,3] [] [] t114989 = true := by
  decide +kernel
def t114988 : CertTree := (.conflictDup 1 3 7 10)
theorem t114988_ok : checkTreeNode 11 72 11 [1,10,2,0,8,6,0,5,4,3] [] [] t114988 = true := by
  decide +kernel
def t114987 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t114987_ok : checkTreeNode 11 72 11 [1,0,2,0,8,6,0,5,4,3] [10] [] t114987 = true := by
  decide +kernel
def t114986 : CertTree := (.branch false t153031 [(1,t153032),(4,t153033),(6,t153034)])
theorem t114986_ok : checkTreeNode 11 72 11 [1,0,2,8,0,6,0,5,4,3] [] [] t114986 = true := by
  dsimp only [t114986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153031_ok,t153032_ok,t153033_ok,t153034_ok]
  decide +kernel
def t114985 : CertTree := (.branch false t153028 [(1,t153029),(3,t153030)])
theorem t114985_ok : checkTreeNode 11 72 11 [1,0,2,0,6,8,10,5,4,3] [] [] t114985 = true := by
  dsimp only [t114985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153028_ok,t153029_ok,t153030_ok]
  decide +kernel
def t114984 : CertTree := (.conflictDup 2 4 7 10)
theorem t114984_ok : checkTreeNode 11 72 11 [1,0,2,10,6,8,0,5,4,3] [] [] t114984 = true := by
  decide +kernel
def t114983 : CertTree := (.conflictDup 1 3 7 10)
theorem t114983_ok : checkTreeNode 11 72 11 [1,10,2,0,6,8,0,5,4,3] [] [] t114983 = true := by
  decide +kernel
def t114982 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t114982_ok : checkTreeNode 11 72 11 [1,0,2,0,6,8,0,5,4,3] [10] [] t114982 = true := by
  decide +kernel
def t114981 : CertTree := (.branch false t153024 [(1,t153025),(5,t153026),(6,t153027)])
theorem t114981_ok : checkTreeNode 11 72 11 [1,0,2,8,6,0,0,5,4,3] [] [] t114981 = true := by
  dsimp only [t114981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153024_ok,t153025_ok,t153026_ok,t153027_ok]
  decide +kernel
def t114980 : CertTree := (.dual 10002 [(1667,p 0x89a294814a3122082),(3333,p 0x1a294a)] [])
theorem t114980_ok : checkTreeNode 11 72 11 [1,0,2,6,0,0,10,5,4,3] [] [] t114980 = true := by
  decide +kernel
def t114979 : CertTree := (.branch false t153020 [(1,t153021),(4,t153022),(6,t153023)])
theorem t114979_ok : checkTreeNode 11 72 11 [1,0,2,6,0,10,0,5,4,3] [] [] t114979 = true := by
  dsimp only [t114979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153020_ok,t153021_ok,t153022_ok,t153023_ok]
  decide +kernel
def t114978 : CertTree := (.branch false t153016 [(1,t153017),(5,t153018),(6,t153019)])
theorem t114978_ok : checkTreeNode 11 72 11 [1,0,2,6,10,0,0,5,4,3] [] [] t114978 = true := by
  dsimp only [t114978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153016_ok,t153017_ok,t153018_ok,t153019_ok]
  decide +kernel
def t114977 : CertTree := (.conflictDup 1 3 7 10)
theorem t114977_ok : checkTreeNode 11 72 11 [1,10,2,6,0,0,0,5,4,3] [] [] t114977 = true := by
  decide +kernel
def t114976 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t114976_ok : checkTreeNode 11 72 11 [1,0,2,6,0,0,0,5,4,3] [10] [] t114976 = true := by
  decide +kernel
def t76315 : CertTree := (.branch false t114999 [(2,t115000),(5,t115001),(6,t115002)])
theorem t76315_ok : checkTreeNode 11 72 10 [1,3,0,2,5,0,0,9,8,6] [] [] t76315 = true := by
  dsimp only [t76315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114999_ok,t115000_ok,t115001_ok,t115002_ok]
  decide +kernel
def t76314 : CertTree := (.branch false t114995 [(2,t114996),(5,t114997),(7,t114998)])
theorem t76314_ok : checkTreeNode 11 72 10 [1,3,0,2,5,0,9,0,8,6] [] [] t76314 = true := by
  dsimp only [t76314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114995_ok,t114996_ok,t114997_ok,t114998_ok]
  decide +kernel
def t76313 : CertTree := (.conflictDup 4 6 8 10)
theorem t76313_ok : checkTreeNode 11 72 10 [1,3,0,2,5,9,0,0,8,6] [] [] t76313 = true := by
  decide +kernel
def t76312 : CertTree := (.conflictDup 1 4 8 10)
theorem t76312_ok : checkTreeNode 11 72 10 [1,3,9,2,5,0,0,0,8,6] [] [] t76312 = true := by
  decide +kernel
def t76311 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t76311_ok : checkTreeNode 11 72 10 [1,3,0,2,5,0,0,0,8,6] [9] [] t76311 = true := by
  decide +kernel
def t76310 : CertTree := (.branch false t114991 [(2,t114992),(5,t114993),(6,t114994)])
theorem t76310_ok : checkTreeNode 11 72 10 [1,3,0,2,5,0,0,8,9,6] [] [] t76310 = true := by
  dsimp only [t76310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114991_ok,t114992_ok,t114993_ok,t114994_ok]
  decide +kernel
def t76309 : CertTree := (.dual 9 [(1,p 0x54a4a04a4e44731439882c518828c2),(2,p 0x94a4318c)] [])
theorem t76309_ok : checkTreeNode 11 72 10 [1,3,0,2,5,0,9,8,0,6] [] [] t76309 = true := by
  decide +kernel
def t76308 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t76308_ok : checkTreeNode 11 72 10 [1,3,0,2,5,9,0,8,0,6] [] [] t76308 = true := by
  decide +kernel
def t76307 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t76307_ok : checkTreeNode 11 72 10 [1,3,9,2,5,0,0,8,0,6] [] [] t76307 = true := by
  decide +kernel
def t76306 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t76306_ok : checkTreeNode 11 72 10 [1,3,0,2,5,0,0,8,0,6] [9] [] t76306 = true := by
  decide +kernel
def t76305 : CertTree := (.branch false t114987 [(1,t114988),(3,t114989),(6,t114990)])
theorem t76305_ok : checkTreeNode 11 72 10 [1,0,2,0,8,6,0,5,4,3] [] [] t76305 = true := by
  dsimp only [t76305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114987_ok,t114988_ok,t114989_ok,t114990_ok]
  decide +kernel
def t76304 : CertTree := (.advance 2 4 t114986)
theorem t76304_ok : checkTreeNode 11 72 10 [1,0,2,8,0,6,0,5,4,3] [] [] t76304 = true := by
  dsimp only [t76304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114986_ok]
  decide +kernel
def t76303 : CertTree := (.branch false t114982 [(1,t114983),(3,t114984),(6,t114985)])
theorem t76303_ok : checkTreeNode 11 72 10 [1,0,2,0,6,8,0,5,4,3] [] [] t76303 = true := by
  dsimp only [t76303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114982_ok,t114983_ok,t114984_ok,t114985_ok]
  decide +kernel
def t76302 : CertTree := (.advance 2 4 t114981)
theorem t76302_ok : checkTreeNode 11 72 10 [1,0,2,8,6,0,0,5,4,3] [] [] t76302 = true := by
  dsimp only [t76302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114981_ok]
  decide +kernel
def t76301 : CertTree := (.branch false t114976 [(1,t114977),(4,t114978),(5,t114979),(6,t114980)])
theorem t76301_ok : checkTreeNode 11 72 10 [1,0,2,6,0,0,0,5,4,3] [] [] t76301 = true := by
  dsimp only [t76301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114976_ok,t114977_ok,t114978_ok,t114979_ok,t114980_ok]
  decide +kernel
def t43354 : CertTree := (.branch false t76311 [(2,t76312),(5,t76313),(6,t76314),(7,t76315)])
theorem t43354_ok : checkTreeNode 11 72 9 [1,3,0,2,5,0,0,0,8,6] [] [] t43354 = true := by
  dsimp only [t43354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76311_ok,t76312_ok,t76313_ok,t76314_ok,t76315_ok]
  decide +kernel
def t43353 : CertTree := (.branch false t76306 [(2,t76307),(5,t76308),(6,t76309),(8,t76310)])
theorem t43353_ok : checkTreeNode 11 72 9 [1,3,0,2,5,0,0,8,0,6] [] [] t43353 = true := by
  dsimp only [t43353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76306_ok,t76307_ok,t76308_ok,t76309_ok,t76310_ok]
  decide +kernel
def t43352 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t43352_ok : checkTreeNode 11 72 9 [1,3,0,2,5,0,8,0,0,6] [] [] t43352 = true := by
  decide +kernel
def t43351 : CertTree := (.dual 9997 [(833,p 0xaaaa92730839441c834618830c2),(1667,p 0x264210)] [])
theorem t43351_ok : checkTreeNode 11 72 9 [1,3,0,2,5,8,0,0,0,6] [] [] t43351 = true := by
  decide +kernel
def t43350 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t43350_ok : checkTreeNode 11 72 9 [1,3,8,2,5,0,0,0,0,6] [] [] t43350 = true := by
  decide +kernel
def t43349 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t43349_ok : checkTreeNode 11 72 9 [1,3,0,2,5,0,0,0,0,6] [8] [] t43349 = true := by
  decide +kernel
def t43348 : CertTree := (.dual 10 [(1,p 0x3cd1883122082),(1,p 0x3c910830e1882)] [])
theorem t43348_ok : checkTreeNode 11 72 9 [1,0,2,0,0,6,8,5,4,3] [] [] t43348 = true := by
  decide +kernel
def t43347 : CertTree := (.advance 7 9 t76305)
theorem t43347_ok : checkTreeNode 11 72 9 [1,0,2,0,8,6,0,5,4,3] [] [] t43347 = true := by
  dsimp only [t43347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76305_ok]
  decide +kernel
def t43346 : CertTree := (.advance 7 9 t76304)
theorem t43346_ok : checkTreeNode 11 72 9 [1,0,2,8,0,6,0,5,4,3] [] [] t43346 = true := by
  dsimp only [t43346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76304_ok]
  decide +kernel
def t43345 : CertTree := (.conflictDup 0 2 7 9)
theorem t43345_ok : checkTreeNode 11 72 9 [1,8,2,0,0,6,0,5,4,3] [] [] t43345 = true := by
  decide +kernel
def t43344 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t43344_ok : checkTreeNode 11 72 9 [1,0,2,0,0,6,0,5,4,3] [8] [] t43344 = true := by
  decide +kernel
def t43343 : CertTree := (.dual 10000 [(833,p 0x98e628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t43343_ok : checkTreeNode 11 72 9 [1,0,2,0,6,0,8,5,4,3] [] [] t43343 = true := by
  decide +kernel
def t43342 : CertTree := (.advance 7 9 t76303)
theorem t43342_ok : checkTreeNode 11 72 9 [1,0,2,0,6,8,0,5,4,3] [] [] t43342 = true := by
  dsimp only [t43342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76303_ok]
  decide +kernel
def t43341 : CertTree := (.advance 7 9 t76302)
theorem t43341_ok : checkTreeNode 11 72 9 [1,0,2,8,6,0,0,5,4,3] [] [] t43341 = true := by
  dsimp only [t43341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76302_ok]
  decide +kernel
def t43340 : CertTree := (.conflictDup 0 2 7 9)
theorem t43340_ok : checkTreeNode 11 72 9 [1,8,2,0,6,0,0,5,4,3] [] [] t43340 = true := by
  decide +kernel
def t43339 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t43339_ok : checkTreeNode 11 72 9 [1,0,2,0,6,0,0,5,4,3] [8] [] t43339 = true := by
  decide +kernel
def t43338 : CertTree := (.advance 7 9 t76301)
theorem t43338_ok : checkTreeNode 11 72 9 [1,0,2,6,0,0,0,5,4,3] [] [] t43338 = true := by
  dsimp only [t43338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76301_ok]
  decide +kernel
def t21153 : CertTree := (.branch false t43349 [(2,t43350),(5,t43351),(6,t43352),(7,t43353),(8,t43354)])
theorem t21153_ok : checkTreeNode 11 72 8 [1,3,0,2,5,0,0,0,0,6] [] [] t21153 = true := by
  dsimp only [t21153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43349_ok,t43350_ok,t43351_ok,t43352_ok,t43353_ok,t43354_ok]
  decide +kernel
def t21152 : CertTree := (.branch false t43344 [(1,t43345),(3,t43346),(4,t43347),(6,t43348)])
theorem t21152_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,0,5,4,3] [] [] t21152 = true := by
  dsimp only [t21152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43344_ok,t43345_ok,t43346_ok,t43347_ok,t43348_ok]
  decide +kernel
def t21151 : CertTree := (.branch false t43339 [(1,t43340),(3,t43341),(5,t43342),(6,t43343)])
theorem t21151_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,0,5,4,3] [] [] t21151 = true := by
  dsimp only [t21151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43339_ok,t43340_ok,t43341_ok,t43342_ok,t43343_ok]
  decide +kernel
def t21150 : CertTree := (.advance 2 4 t43338)
theorem t21150_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,0,5,4,3] [] [] t21150 = true := by
  dsimp only [t21150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43338_ok]
  decide +kernel
def t7842 : CertTree := (.advance 3 5 t21153)
theorem t7842_ok : checkTreeNode 11 72 7 [1,3,0,2,5,0,0,0,0,6] [] [] t7842 = true := by
  dsimp only [t7842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21153_ok]
  decide +kernel
def t7841 : CertTree := (.dual 10000 [(1111,p 0x2a529255544731439882c518828c2),(1111,p 0xa52889e318c),(1111,p 0x14a508420318c),(3334,p 0x5294)] [])
theorem t7841_ok : checkTreeNode 11 72 7 [1,3,0,2,5,0,0,0,6,0] [] [] t7841 = true := by
  decide +kernel
def t7840 : CertTree := (.dual 9998 [(816,p 0x2aa9494154c8314418834518828c2),(102,p 0x2aa94941544731439882c518828c2),(102,p 0x2aa94941134631431882c518828c2),(3266,p 0x2a4a52)] [])
theorem t7840_ok : checkTreeNode 11 72 7 [1,3,0,2,5,0,0,6,0,0] [] [] t7840 = true := by
  decide +kernel
def t7839 : CertTree := (.dual 10004 [(455,p 0x2aaaa520e548314398834518828c2),(606,p 0x2aaaa520e44731439882c518828c2),(757,p 0x15548420318c),(455,p 0xaa64210),(757,p 0x2a4a52),(2576,p 0x5294)] [])
theorem t7839_ok : checkTreeNode 11 72 7 [1,3,0,2,5,0,6,0,0,0] [] [] t7839 = true := by
  decide +kernel
def t7838 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t7838_ok : checkTreeNode 11 72 7 [1,3,0,2,5,6,0,0,0,0] [] [] t7838 = true := by
  decide +kernel
def t7837 : CertTree := (.dual 30 [(1,p 0xaaaaaaa9062873103186),(2,p 0x5555554473143188),(2,p 0x2aaaa79e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t7837_ok : checkTreeNode 11 72 7 [1,3,6,2,5,0,0,0,0,0] [] [] t7837 = true := by
  decide +kernel
def t7836 : CertTree := (.dual 30 [(1,p 0x555555548314398834518828c2),(2,p 0x55555544731431882c418820c2),(2,p 0x2aaaa79e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t7836_ok : checkTreeNode 11 72 7 [1,3,0,2,5,0,0,0,0,0] [6] [] t7836 = true := by
  decide +kernel
def t7835 : CertTree := (.dual 10001 [(1667,p 0x113cb14830e1882),(833,p 0xf2cb10830e1882)] [])
theorem t7835_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,6,5,4,3] [] [] t7835 = true := by
  decide +kernel
def t7834 : CertTree := (.advance 8 10 t21152)
theorem t7834_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,0,5,4,3] [] [] t7834 = true := by
  dsimp only [t7834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21152_ok]
  decide +kernel
def t7833 : CertTree := (.advance 8 10 t21151)
theorem t7833_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,0,5,4,3] [] [] t7833 = true := by
  dsimp only [t7833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21151_ok]
  decide +kernel
def t7832 : CertTree := (.advance 8 10 t21150)
theorem t7832_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,0,5,4,3] [] [] t7832 = true := by
  dsimp only [t7832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21150_ok]
  decide +kernel
def t7831 : CertTree := (.conflictDup 0 2 8 10)
theorem t7831_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,0,5,4,3] [] [] t7831 = true := by
  decide +kernel
def t7830 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t7830_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,0,5,4,3] [6] [] t7830 = true := by
  decide +kernel
def t2258 : CertTree := (.branch false t7836 [(2,t7837),(5,t7838),(6,t7839),(7,t7840),(8,t7841),(9,t7842)])
theorem t2258_ok : checkTreeNode 11 72 6 [1,3,0,2,5,0,0,0,0,0] [] [] t2258 = true := by
  dsimp only [t2258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7836_ok,t7837_ok,t7838_ok,t7839_ok,t7840_ok,t7841_ok,t7842_ok]
  decide +kernel
def t2257 : CertTree := (.dual 30 [(1,p 0x5555555511ca40c51852882942),(2,p 0x155555513c62902946),(2,p 0xaaaa9e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t2257_ok : checkTreeNode 11 72 6 [1,3,5,2,0,0,0,0,0,0] [] [] t2257 = true := by
  decide +kernel
def t2256 : CertTree := (.dual 30 [(1,p 0xaaaaaaaa2394834518828c2),(2,p 0xaaaaaa89e31482c418820c2),(2,p 0xaaaa9e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t2256_ok : checkTreeNode 11 72 6 [1,3,0,2,0,0,0,0,0,0] [5] [] t2256 = true := by
  decide +kernel
def t2255 : CertTree := (.branch false t7830 [(1,t7831),(3,t7832),(4,t7833),(5,t7834),(6,t7835)])
theorem t2255_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,5,4,3] [] [] t2255 = true := by
  dsimp only [t2255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7830_ok,t7831_ok,t7832_ok,t7833_ok,t7834_ok,t7835_ok]
  decide +kernel
end Pure11L72
