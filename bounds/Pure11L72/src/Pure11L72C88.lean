import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226101 : CertTree := (.conflictDup 3 6 7 10)
theorem t226101_ok : checkTreeNode 11 72 16 [1,6,12,14,2,8,3,15,5,4] [] [] t226101 = true := by
  decide +kernel
def t226100 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t226100_ok : checkTreeNode 11 72 16 [1,6,12,14,2,8,3,0,5,4] [15] [] t226100 = true := by
  decide +kernel
def t226099 : CertTree := (.conflictDup 3 7 7 10)
theorem t226099_ok : checkTreeNode 11 72 16 [1,6,12,8,2,11,3,15,5,4] [] [] t226099 = true := by
  decide +kernel
def t226098 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226098_ok : checkTreeNode 11 72 16 [1,6,12,8,2,11,3,0,5,4] [15] [] t226098 = true := by
  decide +kernel
def t220907 : CertTree := (.conflictDup 5 7 7 10)
theorem t220907_ok : checkTreeNode 11 72 15 [1,6,0,10,2,14,3,8,5,4] [] [] t220907 = true := by
  decide +kernel
def t220906 : CertTree := (.conflictDup 1 3 6 10)
theorem t220906_ok : checkTreeNode 11 72 15 [1,6,14,10,2,0,3,8,5,4] [] [] t220906 = true := by
  decide +kernel
def t220905 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t220905_ok : checkTreeNode 11 72 15 [1,6,0,10,2,0,3,8,5,4] [14] [] t220905 = true := by
  decide +kernel
def t220904 : CertTree := (.conflictDup 3 6 6 10)
theorem t220904_ok : checkTreeNode 11 72 15 [1,6,0,14,2,8,3,12,5,4] [] [] t220904 = true := by
  decide +kernel
def t220903 : CertTree := (.conflictDup 0 3 7 10)
theorem t220903_ok : checkTreeNode 11 72 15 [1,6,14,0,2,8,3,12,5,4] [] [] t220903 = true := by
  decide +kernel
def t220902 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t220902_ok : checkTreeNode 11 72 15 [1,6,0,0,2,8,3,12,5,4] [14] [] t220902 = true := by
  decide +kernel
def t220901 : CertTree := (.conflictDup 0 3 7 9)
theorem t220901_ok : checkTreeNode 11 72 15 [1,6,12,0,2,8,3,14,5,4] [] [] t220901 = true := by
  decide +kernel
def t220900 : CertTree := (.branch false t226100 [(7,t226101)])
theorem t220900_ok : checkTreeNode 11 72 15 [1,6,12,14,2,8,3,0,5,4] [] [] t220900 = true := by
  dsimp only [t220900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226100_ok,t226101_ok]
  decide +kernel
def t220899 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t220899_ok : checkTreeNode 11 72 15 [1,6,12,0,2,8,3,0,5,4] [14] [] t220899 = true := by
  decide +kernel
def t220898 : CertTree := (.branch false t226098 [(7,t226099)])
theorem t220898_ok : checkTreeNode 11 72 15 [1,6,12,8,2,11,3,0,5,4] [] [] t220898 = true := by
  dsimp only [t220898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226098_ok,t226099_ok]
  decide +kernel
def t209008 : CertTree := (.branch false t220905 [(2,t220906),(5,t220907)])
theorem t209008_ok : checkTreeNode 11 72 14 [1,6,0,10,2,0,3,8,5,4] [] [] t209008 = true := by
  dsimp only [t209008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220905_ok,t220906_ok,t220907_ok]
  decide +kernel
def t209007 : CertTree := (.branch false t220902 [(2,t220903),(3,t220904)])
theorem t209007_ok : checkTreeNode 11 72 14 [1,6,0,0,2,8,3,12,5,4] [] [] t209007 = true := by
  dsimp only [t209007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220902_ok,t220903_ok,t220904_ok]
  decide +kernel
def t209006 : CertTree := (.branch false t220899 [(3,t220900),(7,t220901)])
theorem t209006_ok : checkTreeNode 11 72 14 [1,6,12,0,2,8,3,0,5,4] [] [] t209006 = true := by
  dsimp only [t209006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220899_ok,t220900_ok,t220901_ok]
  decide +kernel
def t209005 : CertTree := (.advance 5 7 t220898)
theorem t209005_ok : checkTreeNode 11 72 14 [1,6,12,8,2,11,3,0,5,4] [] [] t209005 = true := by
  dsimp only [t209005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220898_ok]
  decide +kernel
def t209004 : CertTree := (.conflictDup 4 7 7 10)
theorem t209004_ok : checkTreeNode 11 72 14 [1,10,0,5,2,13,3,6,8,4] [] [] t209004 = true := by
  decide +kernel
def t209003 : CertTree := (.conflictDup 2 4 7 10)
theorem t209003_ok : checkTreeNode 11 72 14 [1,10,13,5,2,0,3,6,8,4] [] [] t209003 = true := by
  decide +kernel
def t209002 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209002_ok : checkTreeNode 11 72 14 [1,10,0,5,2,0,3,6,8,4] [13] [] t209002 = true := by
  decide +kernel
def t209001 : CertTree := (.conflictDup 5 7 7 9)
theorem t209001_ok : checkTreeNode 11 72 14 [1,5,0,8,2,13,3,9,7,4] [] [] t209001 = true := by
  decide +kernel
def t209000 : CertTree := (.conflictDup 2 5 6 10)
theorem t209000_ok : checkTreeNode 11 72 14 [1,5,13,8,2,0,3,9,7,4] [] [] t209000 = true := by
  decide +kernel
def t208999 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t208999_ok : checkTreeNode 11 72 14 [1,5,0,8,2,0,3,9,7,4] [13] [] t208999 = true := by
  decide +kernel
def t208998 : CertTree := (.conflictDup 4 6 7 9)
theorem t208998_ok : checkTreeNode 11 72 14 [1,5,0,9,2,13,3,7,8,4] [] [] t208998 = true := by
  decide +kernel
def t208997 : CertTree := (.conflictDup 0 3 7 10)
theorem t208997_ok : checkTreeNode 11 72 14 [1,5,13,9,2,0,3,7,8,4] [] [] t208997 = true := by
  decide +kernel
def t208996 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t208996_ok : checkTreeNode 11 72 14 [1,5,0,9,2,0,3,7,8,4] [13] [] t208996 = true := by
  decide +kernel
def t186339 : CertTree := (.advance 7 9 t209008)
theorem t186339_ok : checkTreeNode 11 72 13 [1,6,0,10,2,0,3,8,5,4] [] [] t186339 = true := by
  dsimp only [t186339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209008_ok]
  decide +kernel
def t186338 : CertTree := (.advance 4 7 t209007)
theorem t186338_ok : checkTreeNode 11 72 13 [1,6,0,0,2,8,3,12,5,4] [] [] t186338 = true := by
  dsimp only [t186338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209007_ok]
  decide +kernel
def t186337 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186337_ok : checkTreeNode 11 72 13 [1,6,0,12,2,8,3,0,5,4] [] [] t186337 = true := by
  decide +kernel
def t186336 : CertTree := (.advance 4 7 t209006)
theorem t186336_ok : checkTreeNode 11 72 13 [1,6,12,0,2,8,3,0,5,4] [] [] t186336 = true := by
  dsimp only [t186336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209006_ok]
  decide +kernel
def t186335 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t186335_ok : checkTreeNode 11 72 13 [1,6,0,0,2,8,3,0,5,4] [12] [] t186335 = true := by
  decide +kernel
def t186334 : CertTree := (.conflictDup 4 6 6 8)
theorem t186334_ok : checkTreeNode 11 72 13 [1,6,0,8,2,12,3,11,5,4] [] [] t186334 = true := by
  decide +kernel
def t186333 : CertTree := (.conflictDup 2 4 7 10)
theorem t186333_ok : checkTreeNode 11 72 13 [1,6,12,8,2,0,3,11,5,4] [] [] t186333 = true := by
  decide +kernel
def t186332 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186332_ok : checkTreeNode 11 72 13 [1,6,0,8,2,0,3,11,5,4] [12] [] t186332 = true := by
  decide +kernel
def t186331 : CertTree := (.conflictDup 3 6 7 10)
theorem t186331_ok : checkTreeNode 11 72 13 [1,6,0,8,2,11,3,12,5,4] [] [] t186331 = true := by
  decide +kernel
def t186330 : CertTree := (.advance 4 6 t209005)
theorem t186330_ok : checkTreeNode 11 72 13 [1,6,12,8,2,11,3,0,5,4] [] [] t186330 = true := by
  dsimp only [t186330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209005_ok]
  decide +kernel
def t186329 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t186329_ok : checkTreeNode 11 72 13 [1,6,0,8,2,11,3,0,5,4] [12] [] t186329 = true := by
  decide +kernel
def t186328 : CertTree := (.conflictDup 2 5 7 10)
theorem t186328_ok : checkTreeNode 11 72 13 [1,6,11,8,2,0,3,12,5,4] [] [] t186328 = true := by
  decide +kernel
def t186327 : CertTree := (.conflictDup 1 3 4 7)
theorem t186327_ok : checkTreeNode 11 72 13 [1,6,11,8,2,12,3,0,5,4] [] [] t186327 = true := by
  decide +kernel
def t186326 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186326_ok : checkTreeNode 11 72 13 [1,6,11,8,2,0,3,0,5,4] [12] [] t186326 = true := by
  decide +kernel
def t186325 : CertTree := (.conflictDup 4 6 8 10)
theorem t186325_ok : checkTreeNode 11 72 13 [1,6,0,9,2,12,3,5,10,4] [] [] t186325 = true := by
  decide +kernel
def t186324 : CertTree := (.conflictDup 0 3 7 10)
theorem t186324_ok : checkTreeNode 11 72 13 [1,6,12,9,2,0,3,5,10,4] [] [] t186324 = true := by
  decide +kernel
def t186323 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186323_ok : checkTreeNode 11 72 13 [1,6,0,9,2,0,3,5,10,4] [12] [] t186323 = true := by
  decide +kernel
def t186322 : CertTree := (.conflictDup 4 7 7 9)
theorem t186322_ok : checkTreeNode 11 72 13 [1,8,0,5,2,12,3,11,6,4] [] [] t186322 = true := by
  decide +kernel
def t186321 : CertTree := (.conflictDup 0 3 7 10)
theorem t186321_ok : checkTreeNode 11 72 13 [1,8,12,5,2,0,3,11,6,4] [] [] t186321 = true := by
  decide +kernel
def t186320 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186320_ok : checkTreeNode 11 72 13 [1,8,0,5,2,0,3,11,6,4] [12] [] t186320 = true := by
  decide +kernel
def t186319 : CertTree := (.conflictDup 3 6 7 9)
theorem t186319_ok : checkTreeNode 11 72 13 [1,8,0,5,2,11,3,12,6,4] [] [] t186319 = true := by
  decide +kernel
def t186318 : CertTree := (.conflictDup 0 3 3 7)
theorem t186318_ok : checkTreeNode 11 72 13 [1,8,12,5,2,11,3,0,6,4] [] [] t186318 = true := by
  decide +kernel
def t186317 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t186317_ok : checkTreeNode 11 72 13 [1,8,0,5,2,11,3,0,6,4] [12] [] t186317 = true := by
  decide +kernel
def t186316 : CertTree := (.branch false t209002 [(2,t209003),(5,t209004)])
theorem t186316_ok : checkTreeNode 11 72 13 [1,10,0,5,2,0,3,6,8,4] [] [] t186316 = true := by
  dsimp only [t186316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209002_ok,t209003_ok,t209004_ok]
  decide +kernel
def t186315 : CertTree := (.branch false t208999 [(2,t209000),(5,t209001)])
theorem t186315_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,3,9,7,4] [] [] t186315 = true := by
  dsimp only [t186315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208999_ok,t209000_ok,t209001_ok]
  decide +kernel
def t186314 : CertTree := (.branch false t208996 [(2,t208997),(5,t208998)])
theorem t186314_ok : checkTreeNode 11 72 13 [1,5,0,9,2,0,3,7,8,4] [] [] t186314 = true := by
  dsimp only [t186314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208996_ok,t208997_ok,t208998_ok]
  decide +kernel
def t186313 : CertTree := (.conflictDup 4 6 8 10)
theorem t186313_ok : checkTreeNode 11 72 13 [1,5,0,7,2,12,3,8,10,4] [] [] t186313 = true := by
  decide +kernel
def t186312 : CertTree := (.conflictDup 0 3 7 9)
theorem t186312_ok : checkTreeNode 11 72 13 [1,5,12,7,2,0,3,8,10,4] [] [] t186312 = true := by
  decide +kernel
def t186311 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186311_ok : checkTreeNode 11 72 13 [1,5,0,7,2,0,3,8,10,4] [12] [] t186311 = true := by
  decide +kernel
def t155031 : CertTree := (.conflictDup 4 7 7 10)
theorem t155031_ok : checkTreeNode 11 72 12 [1,0,0,6,2,11,3,7,5,4] [] [] t155031 = true := by
  decide +kernel
def t155030 : CertTree := (.conflictDup 2 5 6 10)
theorem t155030_ok : checkTreeNode 11 72 12 [1,0,11,6,2,0,3,7,5,4] [] [] t155030 = true := by
  decide +kernel
def t155029 : CertTree := (.conflictDup 0 2 7 9)
theorem t155029_ok : checkTreeNode 11 72 12 [1,11,0,6,2,0,3,7,5,4] [] [] t155029 = true := by
  decide +kernel
def t155028 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t155028_ok : checkTreeNode 11 72 12 [1,0,0,6,2,0,3,7,5,4] [11] [] t155028 = true := by
  decide +kernel
def t155027 : CertTree := (.conflictDup 2 4 7 9)
theorem t155027_ok : checkTreeNode 11 72 12 [1,7,6,10,2,0,3,11,5,4] [] [] t155027 = true := by
  decide +kernel
def t155026 : CertTree := (.conflictDup 0 3 5 7)
theorem t155026_ok : checkTreeNode 11 72 12 [1,7,6,10,2,11,3,0,5,4] [] [] t155026 = true := by
  decide +kernel
def t155025 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t155025_ok : checkTreeNode 11 72 12 [1,7,6,10,2,0,3,0,5,4] [11] [] t155025 = true := by
  decide +kernel
def t155024 : CertTree := (.advance 3 5 t186339)
theorem t155024_ok : checkTreeNode 11 72 12 [1,6,0,10,2,0,3,8,5,4] [] [] t155024 = true := by
  dsimp only [t155024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186339_ok]
  decide +kernel
def t155023 : CertTree := (.branch false t186335 [(2,t186336),(3,t186337),(7,t186338)])
theorem t155023_ok : checkTreeNode 11 72 12 [1,6,0,0,2,8,3,0,5,4] [] [] t155023 = true := by
  dsimp only [t155023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186335_ok,t186336_ok,t186337_ok,t186338_ok]
  decide +kernel
def t155022 : CertTree := (.branch false t186332 [(2,t186333),(5,t186334)])
theorem t155022_ok : checkTreeNode 11 72 12 [1,6,0,8,2,0,3,11,5,4] [] [] t155022 = true := by
  dsimp only [t155022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186332_ok,t186333_ok,t186334_ok]
  decide +kernel
def t155021 : CertTree := (.branch false t186329 [(2,t186330),(7,t186331)])
theorem t155021_ok : checkTreeNode 11 72 12 [1,6,0,8,2,11,3,0,5,4] [] [] t155021 = true := by
  dsimp only [t155021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186329_ok,t186330_ok,t186331_ok]
  decide +kernel
def t155020 : CertTree := (.branch false t186326 [(5,t186327),(7,t186328)])
theorem t155020_ok : checkTreeNode 11 72 12 [1,6,11,8,2,0,3,0,5,4] [] [] t155020 = true := by
  dsimp only [t155020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186326_ok,t186327_ok,t186328_ok]
  decide +kernel
def t155019 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t155019_ok : checkTreeNode 11 72 12 [1,6,0,8,2,0,3,0,5,4] [11] [] t155019 = true := by
  decide +kernel
def t155018 : CertTree := (.conflictDup 2 5 7 10)
theorem t155018_ok : checkTreeNode 11 72 12 [1,6,8,10,2,0,3,11,5,4] [] [] t155018 = true := by
  decide +kernel
def t155017 : CertTree := (.conflictDup 1 3 5 7)
theorem t155017_ok : checkTreeNode 11 72 12 [1,6,8,10,2,11,3,0,5,4] [] [] t155017 = true := by
  decide +kernel
def t155016 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t155016_ok : checkTreeNode 11 72 12 [1,6,8,10,2,0,3,0,5,4] [11] [] t155016 = true := by
  decide +kernel
def t155015 : CertTree := (.conflictDup 4 6 8 10)
theorem t155015_ok : checkTreeNode 11 72 12 [1,6,0,10,2,11,3,5,9,4] [] [] t155015 = true := by
  decide +kernel
def t155014 : CertTree := (.conflictDup 0 3 7 10)
theorem t155014_ok : checkTreeNode 11 72 12 [1,6,11,10,2,0,3,5,9,4] [] [] t155014 = true := by
  decide +kernel
def t155013 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t155013_ok : checkTreeNode 11 72 12 [1,6,0,10,2,0,3,5,9,4] [11] [] t155013 = true := by
  decide +kernel
def t155012 : CertTree := (.branch false t186323 [(2,t186324),(5,t186325)])
theorem t155012_ok : checkTreeNode 11 72 12 [1,6,0,9,2,0,3,5,10,4] [] [] t155012 = true := by
  dsimp only [t155012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186323_ok,t186324_ok,t186325_ok]
  decide +kernel
def t155011 : CertTree := (.conflictDup 1 3 8 10)
theorem t155011_ok : checkTreeNode 11 72 12 [1,6,9,10,2,0,3,5,11,4] [] [] t155011 = true := by
  decide +kernel
def t155010 : CertTree := (.conflictDup 2 4 5 8)
theorem t155010_ok : checkTreeNode 11 72 12 [1,6,9,10,2,11,3,5,0,4] [] [] t155010 = true := by
  decide +kernel
def t155009 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t155009_ok : checkTreeNode 11 72 12 [1,6,9,10,2,0,3,5,0,4] [11] [] t155009 = true := by
  decide +kernel
def t155008 : CertTree := (.branch false t186320 [(2,t186321),(5,t186322)])
theorem t155008_ok : checkTreeNode 11 72 12 [1,8,0,5,2,0,3,11,6,4] [] [] t155008 = true := by
  dsimp only [t155008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186320_ok,t186321_ok,t186322_ok]
  decide +kernel
def t155007 : CertTree := (.branch false t186317 [(2,t186318),(7,t186319)])
theorem t155007_ok : checkTreeNode 11 72 12 [1,8,0,5,2,11,3,0,6,4] [] [] t155007 = true := by
  dsimp only [t155007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186317_ok,t186318_ok,t186319_ok]
  decide +kernel
def t155006 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t155006_ok : checkTreeNode 11 72 12 [1,8,11,5,2,0,3,0,6,4] [] [] t155006 = true := by
  decide +kernel
def t155005 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t155005_ok : checkTreeNode 11 72 12 [1,8,0,5,2,0,3,0,6,4] [11] [] t155005 = true := by
  decide +kernel
def t155004 : CertTree := (.advance 8 10 t186316)
theorem t155004_ok : checkTreeNode 11 72 12 [1,10,0,5,2,0,3,6,8,4] [] [] t155004 = true := by
  dsimp only [t155004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186316_ok]
  decide +kernel
def t155003 : CertTree := (.conflictDup 5 7 8 10)
theorem t155003_ok : checkTreeNode 11 72 12 [1,7,5,0,2,11,3,6,10,4] [] [] t155003 = true := by
  decide +kernel
def t155002 : CertTree := (.conflictDup 2 4 7 9)
theorem t155002_ok : checkTreeNode 11 72 12 [1,7,5,11,2,0,3,6,10,4] [] [] t155002 = true := by
  decide +kernel
def t155001 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t155001_ok : checkTreeNode 11 72 12 [1,7,5,0,2,0,3,6,10,4] [11] [] t155001 = true := by
  decide +kernel
def t155000 : CertTree := (.advance 6 8 t186315)
theorem t155000_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,3,9,7,4] [] [] t155000 = true := by
  dsimp only [t155000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186315_ok]
  decide +kernel
def t154999 : CertTree := (.advance 8 10 t186314)
theorem t154999_ok : checkTreeNode 11 72 12 [1,5,0,9,2,0,3,7,8,4] [] [] t154999 = true := by
  dsimp only [t154999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186314_ok]
  decide +kernel
def t154998 : CertTree := (.conflictDup 4 6 6 8)
theorem t154998_ok : checkTreeNode 11 72 12 [1,5,0,7,2,11,3,10,8,4] [] [] t154998 = true := by
  decide +kernel
def t154997 : CertTree := (.conflictDup 2 4 7 9)
theorem t154997_ok : checkTreeNode 11 72 12 [1,5,11,7,2,0,3,10,8,4] [] [] t154997 = true := by
  decide +kernel
def t154996 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154996_ok : checkTreeNode 11 72 12 [1,5,0,7,2,0,3,10,8,4] [11] [] t154996 = true := by
  decide +kernel
def t154995 : CertTree := (.branch false t186311 [(2,t186312),(5,t186313)])
theorem t154995_ok : checkTreeNode 11 72 12 [1,5,0,7,2,0,3,8,10,4] [] [] t154995 = true := by
  dsimp only [t154995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186311_ok,t186312_ok,t186313_ok]
  decide +kernel
def t117446 : CertTree := (.branch false t155028 [(1,t155029),(2,t155030),(5,t155031)])
theorem t117446_ok : checkTreeNode 11 72 11 [1,0,0,6,2,0,3,7,5,4] [] [] t117446 = true := by
  dsimp only [t117446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155028_ok,t155029_ok,t155030_ok,t155031_ok]
  decide +kernel
def t117445 : CertTree := (.conflictDup 2 5 7 9)
theorem t117445_ok : checkTreeNode 11 72 11 [1,0,7,6,2,0,3,10,5,4] [] [] t117445 = true := by
  decide +kernel
def t117444 : CertTree := (.conflictDup 2 4 5 7)
theorem t117444_ok : checkTreeNode 11 72 11 [1,0,7,6,2,10,3,0,5,4] [] [] t117444 = true := by
  decide +kernel
def t117443 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t117443_ok : checkTreeNode 11 72 11 [1,10,7,6,2,0,3,0,5,4] [] [] t117443 = true := by
  decide +kernel
def t117442 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t117442_ok : checkTreeNode 11 72 11 [1,0,7,6,2,0,3,0,5,4] [10] [] t117442 = true := by
  decide +kernel
def t117441 : CertTree := (.conflictDup 1 3 6 8)
theorem t117441_ok : checkTreeNode 11 72 11 [1,7,6,0,2,0,3,10,5,4] [] [] t117441 = true := by
  decide +kernel
def t117440 : CertTree := (.conflictDup 1 3 5 7)
theorem t117440_ok : checkTreeNode 11 72 11 [1,7,6,0,2,10,3,0,5,4] [] [] t117440 = true := by
  decide +kernel
def t117439 : CertTree := (.branch false t155025 [(5,t155026),(7,t155027)])
theorem t117439_ok : checkTreeNode 11 72 11 [1,7,6,10,2,0,3,0,5,4] [] [] t117439 = true := by
  dsimp only [t117439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155025_ok,t155026_ok,t155027_ok]
  decide +kernel
def t117438 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t117438_ok : checkTreeNode 11 72 11 [1,7,6,0,2,0,3,0,5,4] [10] [] t117438 = true := by
  decide +kernel
def t117437 : CertTree := (.conflictDup 5 7 7 9)
theorem t117437_ok : checkTreeNode 11 72 11 [1,6,0,0,2,10,3,8,5,4] [] [] t117437 = true := by
  decide +kernel
def t117436 : CertTree := (.advance 6 8 t155024)
theorem t117436_ok : checkTreeNode 11 72 11 [1,6,0,10,2,0,3,8,5,4] [] [] t117436 = true := by
  dsimp only [t117436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155024_ok]
  decide +kernel
def t117435 : CertTree := (.conflictDup 0 3 7 10)
theorem t117435_ok : checkTreeNode 11 72 11 [1,6,10,0,2,0,3,8,5,4] [] [] t117435 = true := by
  decide +kernel
def t117434 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117434_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,3,8,5,4] [10] [] t117434 = true := by
  decide +kernel
def t117433 : CertTree := (.advance 5 7 t155023)
theorem t117433_ok : checkTreeNode 11 72 11 [1,6,0,0,2,8,3,0,5,4] [] [] t117433 = true := by
  dsimp only [t117433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155023_ok]
  decide +kernel
def t117432 : CertTree := (.branch false t155019 [(2,t155020),(5,t155021),(7,t155022)])
theorem t117432_ok : checkTreeNode 11 72 11 [1,6,0,8,2,0,3,0,5,4] [] [] t117432 = true := by
  dsimp only [t117432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155019_ok,t155020_ok,t155021_ok,t155022_ok]
  decide +kernel
def t117431 : CertTree := (.conflictDup 0 3 7 9)
theorem t117431_ok : checkTreeNode 11 72 11 [1,6,8,0,2,0,3,10,5,4] [] [] t117431 = true := by
  decide +kernel
def t117430 : CertTree := (.conflictDup 0 3 4 7)
theorem t117430_ok : checkTreeNode 11 72 11 [1,6,8,0,2,10,3,0,5,4] [] [] t117430 = true := by
  decide +kernel
def t117429 : CertTree := (.branch false t155016 [(5,t155017),(7,t155018)])
theorem t117429_ok : checkTreeNode 11 72 11 [1,6,8,10,2,0,3,0,5,4] [] [] t117429 = true := by
  dsimp only [t117429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155016_ok,t155017_ok,t155018_ok]
  decide +kernel
def t117428 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t117428_ok : checkTreeNode 11 72 11 [1,6,8,0,2,0,3,0,5,4] [10] [] t117428 = true := by
  decide +kernel
def t117427 : CertTree := (.conflictDup 5 7 8 10)
theorem t117427_ok : checkTreeNode 11 72 11 [1,6,0,0,2,10,3,5,9,4] [] [] t117427 = true := by
  decide +kernel
def t117426 : CertTree := (.branch false t155013 [(2,t155014),(5,t155015)])
theorem t117426_ok : checkTreeNode 11 72 11 [1,6,0,10,2,0,3,5,9,4] [] [] t117426 = true := by
  dsimp only [t117426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155013_ok,t155014_ok,t155015_ok]
  decide +kernel
def t117425 : CertTree := (.conflictDup 0 3 6 9)
theorem t117425_ok : checkTreeNode 11 72 11 [1,6,10,0,2,0,3,5,9,4] [] [] t117425 = true := by
  decide +kernel
def t117424 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117424_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,3,5,9,4] [10] [] t117424 = true := by
  decide +kernel
def t117423 : CertTree := (.advance 3 5 t155012)
theorem t117423_ok : checkTreeNode 11 72 11 [1,6,0,9,2,0,3,5,10,4] [] [] t117423 = true := by
  dsimp only [t117423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155012_ok]
  decide +kernel
def t117422 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t117422_ok : checkTreeNode 11 72 11 [1,6,0,9,2,10,3,5,0,4] [] [] t117422 = true := by
  decide +kernel
def t117421 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t117421_ok : checkTreeNode 11 72 11 [1,6,10,9,2,0,3,5,0,4] [] [] t117421 = true := by
  decide +kernel
def t117420 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t117420_ok : checkTreeNode 11 72 11 [1,6,0,9,2,0,3,5,0,4] [10] [] t117420 = true := by
  decide +kernel
def t117419 : CertTree := (.conflictDup 1 3 7 9)
theorem t117419_ok : checkTreeNode 11 72 11 [1,6,9,0,2,0,3,5,10,4] [] [] t117419 = true := by
  decide +kernel
def t117418 : CertTree := (.conflictDup 1 3 4 7)
theorem t117418_ok : checkTreeNode 11 72 11 [1,6,9,0,2,10,3,5,0,4] [] [] t117418 = true := by
  decide +kernel
def t117417 : CertTree := (.branch false t155009 [(5,t155010),(8,t155011)])
theorem t117417_ok : checkTreeNode 11 72 11 [1,6,9,10,2,0,3,5,0,4] [] [] t117417 = true := by
  dsimp only [t117417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155009_ok,t155010_ok,t155011_ok]
  decide +kernel
def t117416 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t117416_ok : checkTreeNode 11 72 11 [1,6,9,0,2,0,3,5,0,4] [10] [] t117416 = true := by
  decide +kernel
def t117415 : CertTree := (.branch false t155005 [(2,t155006),(5,t155007),(7,t155008)])
theorem t117415_ok : checkTreeNode 11 72 11 [1,8,0,5,2,0,3,0,6,4] [] [] t117415 = true := by
  dsimp only [t117415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155005_ok,t155006_ok,t155007_ok,t155008_ok]
  decide +kernel
def t117414 : CertTree := (.conflictDup 4 6 8 10)
theorem t117414_ok : checkTreeNode 11 72 11 [1,0,0,5,2,10,3,6,8,4] [] [] t117414 = true := by
  decide +kernel
def t117413 : CertTree := (.conflictDup 2 5 6 9)
theorem t117413_ok : checkTreeNode 11 72 11 [1,0,10,5,2,0,3,6,8,4] [] [] t117413 = true := by
  decide +kernel
def t117412 : CertTree := (.advance 0 2 t155004)
theorem t117412_ok : checkTreeNode 11 72 11 [1,10,0,5,2,0,3,6,8,4] [] [] t117412 = true := by
  dsimp only [t117412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155004_ok]
  decide +kernel
def t117411 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t117411_ok : checkTreeNode 11 72 11 [1,0,0,5,2,0,3,6,8,4] [10] [] t117411 = true := by
  decide +kernel
def t117410 : CertTree := (.branch false t155001 [(3,t155002),(5,t155003)])
theorem t117410_ok : checkTreeNode 11 72 11 [1,7,5,0,2,0,3,6,10,4] [] [] t117410 = true := by
  dsimp only [t117410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155001_ok,t155002_ok,t155003_ok]
  decide +kernel
def t117409 : CertTree := (.conflictDup 0 3 5 7)
theorem t117409_ok : checkTreeNode 11 72 11 [1,7,5,0,2,10,3,6,0,4] [] [] t117409 = true := by
  decide +kernel
def t117408 : CertTree := (.conflictDup 1 3 3 5)
theorem t117408_ok : checkTreeNode 11 72 11 [1,7,5,10,2,0,3,6,0,4] [] [] t117408 = true := by
  decide +kernel
def t117407 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t117407_ok : checkTreeNode 11 72 11 [1,7,5,0,2,0,3,6,0,4] [10] [] t117407 = true := by
  decide +kernel
def t117406 : CertTree := (.advance 8 10 t155000)
theorem t117406_ok : checkTreeNode 11 72 11 [1,5,0,8,2,0,3,9,7,4] [] [] t117406 = true := by
  dsimp only [t117406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155000_ok]
  decide +kernel
def t117405 : CertTree := (.conflictDup 4 6 6 8)
theorem t117405_ok : checkTreeNode 11 72 11 [1,5,8,0,2,10,3,9,7,4] [] [] t117405 = true := by
  decide +kernel
def t117404 : CertTree := (.conflictDup 2 5 7 10)
theorem t117404_ok : checkTreeNode 11 72 11 [1,5,8,10,2,0,3,9,7,4] [] [] t117404 = true := by
  decide +kernel
def t117403 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t117403_ok : checkTreeNode 11 72 11 [1,5,8,0,2,0,3,9,7,4] [10] [] t117403 = true := by
  decide +kernel
def t117402 : CertTree := (.advance 3 5 t154999)
theorem t117402_ok : checkTreeNode 11 72 11 [1,5,0,9,2,0,3,7,8,4] [] [] t117402 = true := by
  dsimp only [t117402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154999_ok]
  decide +kernel
def t117401 : CertTree := (.branch false t154996 [(2,t154997),(5,t154998)])
theorem t117401_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,3,10,8,4] [] [] t117401 = true := by
  dsimp only [t117401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154996_ok,t154997_ok,t154998_ok]
  decide +kernel
def t117400 : CertTree := (.conflictDup 4 6 8 10)
theorem t117400_ok : checkTreeNode 11 72 11 [1,5,0,7,2,10,3,0,8,4] [] [] t117400 = true := by
  decide +kernel
def t117399 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t117399_ok : checkTreeNode 11 72 11 [1,5,10,7,2,0,3,0,8,4] [] [] t117399 = true := by
  decide +kernel
def t117398 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117398_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,3,0,8,4] [10] [] t117398 = true := by
  decide +kernel
def t117397 : CertTree := (.advance 6 8 t154995)
theorem t117397_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,3,8,10,4] [] [] t117397 = true := by
  dsimp only [t117397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154995_ok]
  decide +kernel
def t117396 : CertTree := (.dual 10 [(1,p 0x15292814938a4984a4a34518828c2)] [])
theorem t117396_ok : checkTreeNode 11 72 11 [1,5,0,7,2,10,3,8,0,4] [] [] t117396 = true := by
  decide +kernel
def t117395 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t117395_ok : checkTreeNode 11 72 11 [1,5,10,7,2,0,3,8,0,4] [] [] t117395 = true := by
  decide +kernel
def t117394 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t117394_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,3,8,0,4] [10] [] t117394 = true := by
  decide +kernel
def t78981 : CertTree := (.advance 6 8 t117446)
theorem t78981_ok : checkTreeNode 11 72 10 [1,0,0,6,2,0,3,7,5,4] [] [] t78981 = true := by
  dsimp only [t78981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117446_ok]
  decide +kernel
def t78980 : CertTree := (.branch false t117442 [(1,t117443),(5,t117444),(7,t117445)])
theorem t78980_ok : checkTreeNode 11 72 10 [1,0,7,6,2,0,3,0,5,4] [] [] t78980 = true := by
  dsimp only [t78980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117442_ok,t117443_ok,t117444_ok,t117445_ok]
  decide +kernel
def t78979 : CertTree := (.branch false t117438 [(3,t117439),(5,t117440),(7,t117441)])
theorem t78979_ok : checkTreeNode 11 72 10 [1,7,6,0,2,0,3,0,5,4] [] [] t78979 = true := by
  dsimp only [t78979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117438_ok,t117439_ok,t117440_ok,t117441_ok]
  decide +kernel
def t78978 : CertTree := (.branch false t117434 [(2,t117435),(3,t117436),(5,t117437)])
theorem t78978_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,3,8,5,4] [] [] t78978 = true := by
  dsimp only [t78978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117434_ok,t117435_ok,t117436_ok,t117437_ok]
  decide +kernel
def t78977 : CertTree := (.advance 4 6 t117433)
theorem t78977_ok : checkTreeNode 11 72 10 [1,6,0,0,2,8,3,0,5,4] [] [] t78977 = true := by
  dsimp only [t78977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117433_ok]
  decide +kernel
def t78976 : CertTree := (.advance 3 5 t117432)
theorem t78976_ok : checkTreeNode 11 72 10 [1,6,0,8,2,0,3,0,5,4] [] [] t78976 = true := by
  dsimp only [t78976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117432_ok]
  decide +kernel
def t78975 : CertTree := (.branch false t117428 [(3,t117429),(5,t117430),(7,t117431)])
theorem t78975_ok : checkTreeNode 11 72 10 [1,6,8,0,2,0,3,0,5,4] [] [] t78975 = true := by
  dsimp only [t78975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117428_ok,t117429_ok,t117430_ok,t117431_ok]
  decide +kernel
def t78974 : CertTree := (.branch false t117424 [(2,t117425),(3,t117426),(5,t117427)])
theorem t78974_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,3,5,9,4] [] [] t78974 = true := by
  dsimp only [t78974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117424_ok,t117425_ok,t117426_ok,t117427_ok]
  decide +kernel
def t78973 : CertTree := (.dual 9999 [(476,p 0x54a4a0524e292614929134618830c2),(476,p 0x15292812938d1c318818c2),(953,p 0xa92940b1c318818c2)] [])
theorem t78973_ok : checkTreeNode 11 72 10 [1,6,0,0,2,9,3,5,0,4] [] [] t78973 = true := by
  decide +kernel
def t78972 : CertTree := (.branch false t117420 [(2,t117421),(5,t117422),(8,t117423)])
theorem t78972_ok : checkTreeNode 11 72 10 [1,6,0,9,2,0,3,5,0,4] [] [] t78972 = true := by
  dsimp only [t78972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117420_ok,t117421_ok,t117422_ok,t117423_ok]
  decide +kernel
def t78971 : CertTree := (.branch false t117416 [(3,t117417),(5,t117418),(8,t117419)])
theorem t78971_ok : checkTreeNode 11 72 10 [1,6,9,0,2,0,3,5,0,4] [] [] t78971 = true := by
  dsimp only [t78971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117416_ok,t117417_ok,t117418_ok,t117419_ok]
  decide +kernel
def t78970 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t78970_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,3,5,0,4] [9] [] t78970 = true := by
  decide +kernel
def t78969 : CertTree := (.conflictDup 4 7 7 9)
theorem t78969_ok : checkTreeNode 11 72 10 [1,0,0,5,2,9,3,8,6,4] [] [] t78969 = true := by
  decide +kernel
def t78968 : CertTree := (.conflictDup 2 4 7 9)
theorem t78968_ok : checkTreeNode 11 72 10 [1,0,9,5,2,0,3,8,6,4] [] [] t78968 = true := by
  decide +kernel
def t78967 : CertTree := (.conflictDup 0 2 8 10)
theorem t78967_ok : checkTreeNode 11 72 10 [1,9,0,5,2,0,3,8,6,4] [] [] t78967 = true := by
  decide +kernel
def t78966 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78966_ok : checkTreeNode 11 72 10 [1,0,0,5,2,0,3,8,6,4] [9] [] t78966 = true := by
  decide +kernel
def t78965 : CertTree := (.conflictDup 2 5 7 9)
theorem t78965_ok : checkTreeNode 11 72 10 [1,0,8,5,2,0,3,9,6,4] [] [] t78965 = true := by
  decide +kernel
def t78964 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t78964_ok : checkTreeNode 11 72 10 [1,0,8,5,2,9,3,0,6,4] [] [] t78964 = true := by
  decide +kernel
def t78963 : CertTree := (.conflictDup 0 2 8 10)
theorem t78963_ok : checkTreeNode 11 72 10 [1,9,8,5,2,0,3,0,6,4] [] [] t78963 = true := by
  decide +kernel
def t78962 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t78962_ok : checkTreeNode 11 72 10 [1,0,8,5,2,0,3,0,6,4] [9] [] t78962 = true := by
  decide +kernel
def t78961 : CertTree := (.advance 8 10 t117415)
theorem t78961_ok : checkTreeNode 11 72 10 [1,8,0,5,2,0,3,0,6,4] [] [] t78961 = true := by
  dsimp only [t78961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117415_ok]
  decide +kernel
def t78960 : CertTree := (.branch false t117411 [(1,t117412),(2,t117413),(5,t117414)])
theorem t78960_ok : checkTreeNode 11 72 10 [1,0,0,5,2,0,3,6,8,4] [] [] t78960 = true := by
  dsimp only [t78960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117411_ok,t117412_ok,t117413_ok,t117414_ok]
  decide +kernel
def t78959 : CertTree := (.conflictDup 1 3 6 8)
theorem t78959_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,3,9,6,4] [] [] t78959 = true := by
  decide +kernel
def t78958 : CertTree := (.conflictDup 1 3 5 7)
theorem t78958_ok : checkTreeNode 11 72 10 [1,7,5,0,2,9,3,0,6,4] [] [] t78958 = true := by
  decide +kernel
def t78957 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t78957_ok : checkTreeNode 11 72 10 [1,7,5,9,2,0,3,0,6,4] [] [] t78957 = true := by
  decide +kernel
def t78956 : CertTree := (.dual 40 [(3,p 0x2a520e44831478a41852082902),(2,p 0xa92838f1cc5162106),(2,p 0x26420e3c73142908)] [])
theorem t78956_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,3,0,6,4] [9] [] t78956 = true := by
  decide +kernel
def t78955 : CertTree := (.branch false t117407 [(3,t117408),(5,t117409),(8,t117410)])
theorem t78955_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,3,6,0,4] [] [] t78955 = true := by
  dsimp only [t78955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117407_ok,t117408_ok,t117409_ok,t117410_ok]
  decide +kernel
def t78954 : CertTree := (.advance 3 5 t117406)
theorem t78954_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,3,9,7,4] [] [] t78954 = true := by
  dsimp only [t78954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117406_ok]
  decide +kernel
def t78953 : CertTree := (.conflictDup 4 6 8 10)
theorem t78953_ok : checkTreeNode 11 72 10 [1,5,0,8,2,9,3,0,7,4] [] [] t78953 = true := by
  decide +kernel
def t78952 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t78952_ok : checkTreeNode 11 72 10 [1,5,9,8,2,0,3,0,7,4] [] [] t78952 = true := by
  decide +kernel
def t78951 : CertTree := (.dual 9 [(1,p 0x2a4a0e44831439882c518828c2),(1,p 0x8420318c)] [])
theorem t78951_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,3,0,7,4] [9] [] t78951 = true := by
  decide +kernel
def t78950 : CertTree := (.branch false t117403 [(3,t117404),(5,t117405)])
theorem t78950_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,3,9,7,4] [] [] t78950 = true := by
  dsimp only [t78950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117403_ok,t117404_ok,t117405_ok]
  decide +kernel
def t78949 : CertTree := (.conflictDup 4 6 8 10)
theorem t78949_ok : checkTreeNode 11 72 10 [1,5,8,0,2,9,3,0,7,4] [] [] t78949 = true := by
  decide +kernel
def t78948 : CertTree := (.conflictDup 3 5 8 10)
theorem t78948_ok : checkTreeNode 11 72 10 [1,5,8,9,2,0,3,0,7,4] [] [] t78948 = true := by
  decide +kernel
def t78947 : CertTree := (.dual 40 [(3,p 0x2a520e44831478a41852082902),(2,p 0xa92838f1cc5162106),(2,p 0x26420e3c73142908)] [])
theorem t78947_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,3,0,7,4] [9] [] t78947 = true := by
  decide +kernel
def t78946 : CertTree := (.conflictDup 5 7 8 10)
theorem t78946_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,3,7,8,4] [] [] t78946 = true := by
  decide +kernel
def t78945 : CertTree := (.advance 6 8 t117402)
theorem t78945_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,3,7,8,4] [] [] t78945 = true := by
  dsimp only [t78945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117402_ok]
  decide +kernel
def t78944 : CertTree := (.conflictDup 0 3 7 9)
theorem t78944_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,3,7,8,4] [] [] t78944 = true := by
  decide +kernel
def t78943 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78943_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,3,7,8,4] [9] [] t78943 = true := by
  decide +kernel
def t78942 : CertTree := (.conflictDup 1 3 8 10)
theorem t78942_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,3,7,9,4] [] [] t78942 = true := by
  decide +kernel
def t78941 : CertTree := (.conflictDup 0 3 4 7)
theorem t78941_ok : checkTreeNode 11 72 10 [1,5,8,0,2,9,3,7,0,4] [] [] t78941 = true := by
  decide +kernel
def t78940 : CertTree := (.dual 10002 [(1667,p 0x2a5250292722418a)] [])
theorem t78940_ok : checkTreeNode 11 72 10 [1,5,8,9,2,0,3,7,0,4] [] [] t78940 = true := by
  decide +kernel
def t78939 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t78939_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,3,7,0,4] [9] [] t78939 = true := by
  decide +kernel
def t78938 : CertTree := (.branch false t117398 [(2,t117399),(5,t117400),(7,t117401)])
theorem t78938_ok : checkTreeNode 11 72 10 [1,5,0,7,2,0,3,0,8,4] [] [] t78938 = true := by
  dsimp only [t78938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117398_ok,t117399_ok,t117400_ok,t117401_ok]
  decide +kernel
def t78937 : CertTree := (.branch false t117394 [(2,t117395),(5,t117396),(8,t117397)])
theorem t78937_ok : checkTreeNode 11 72 10 [1,5,0,7,2,0,3,8,0,4] [] [] t78937 = true := by
  dsimp only [t78937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117394_ok,t117395_ok,t117396_ok,t117397_ok]
  decide +kernel
def t78936 : CertTree := (.conflictDup 0 3 8 10)
theorem t78936_ok : checkTreeNode 11 72 10 [1,5,7,0,2,0,3,8,9,4] [] [] t78936 = true := by
  decide +kernel
def t78935 : CertTree := (.conflictDup 4 6 6 8)
theorem t78935_ok : checkTreeNode 11 72 10 [1,5,7,0,2,9,3,8,0,4] [] [] t78935 = true := by
  decide +kernel
def t78934 : CertTree := (.conflictDup 3 5 6 8)
theorem t78934_ok : checkTreeNode 11 72 10 [1,5,7,9,2,0,3,8,0,4] [] [] t78934 = true := by
  decide +kernel
def t78933 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t78933_ok : checkTreeNode 11 72 10 [1,5,7,0,2,0,3,8,0,4] [9] [] t78933 = true := by
  decide +kernel
def t45557 : CertTree := (.advance 8 10 t78981)
theorem t45557_ok : checkTreeNode 11 72 9 [1,0,0,6,2,0,3,7,5,4] [] [] t45557 = true := by
  dsimp only [t45557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78981_ok]
  decide +kernel
def t45556 : CertTree := (.advance 8 10 t78980)
theorem t45556_ok : checkTreeNode 11 72 9 [1,0,7,6,2,0,3,0,5,4] [] [] t45556 = true := by
  dsimp only [t45556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78980_ok]
  decide +kernel
def t45555 : CertTree := (.advance 8 10 t78979)
theorem t45555_ok : checkTreeNode 11 72 9 [1,7,6,0,2,0,3,0,5,4] [] [] t45555 = true := by
  dsimp only [t45555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78979_ok]
  decide +kernel
def t45554 : CertTree := (.advance 8 10 t78978)
theorem t45554_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,3,8,5,4] [] [] t45554 = true := by
  dsimp only [t45554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78978_ok]
  decide +kernel
def t45553 : CertTree := (.advance 8 10 t78977)
theorem t45553_ok : checkTreeNode 11 72 9 [1,6,0,0,2,8,3,0,5,4] [] [] t45553 = true := by
  dsimp only [t45553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78977_ok]
  decide +kernel
def t45552 : CertTree := (.advance 8 10 t78976)
theorem t45552_ok : checkTreeNode 11 72 9 [1,6,0,8,2,0,3,0,5,4] [] [] t45552 = true := by
  dsimp only [t45552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78976_ok]
  decide +kernel
def t45551 : CertTree := (.advance 8 10 t78975)
theorem t45551_ok : checkTreeNode 11 72 9 [1,6,8,0,2,0,3,0,5,4] [] [] t45551 = true := by
  dsimp only [t45551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78975_ok]
  decide +kernel
def t45550 : CertTree := (.dual 10001 [(526,p 0x54a41c990628f2c518828c2),(527,p 0x54a41c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] [])
theorem t45550_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,3,0,5,4] [8] [] t45550 = true := by
  decide +kernel
def t45549 : CertTree := (.branch false t78970 [(2,t78971),(3,t78972),(5,t78973),(8,t78974)])
theorem t45549_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,3,5,0,4] [] [] t45549 = true := by
  dsimp only [t45549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78970_ok,t78971_ok,t78972_ok,t78973_ok,t78974_ok]
  decide +kernel
def t45548 : CertTree := (.branch false t78966 [(1,t78967),(2,t78968),(5,t78969)])
theorem t45548_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,3,8,6,4] [] [] t45548 = true := by
  dsimp only [t45548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78966_ok,t78967_ok,t78968_ok,t78969_ok]
  decide +kernel
def t45547 : CertTree := (.conflictDup 4 6 8 10)
theorem t45547_ok : checkTreeNode 11 72 9 [1,0,0,5,2,8,3,0,6,4] [] [] t45547 = true := by
  decide +kernel
def t45546 : CertTree := (.branch false t78962 [(1,t78963),(5,t78964),(7,t78965)])
theorem t45546_ok : checkTreeNode 11 72 9 [1,0,8,5,2,0,3,0,6,4] [] [] t45546 = true := by
  dsimp only [t45546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78962_ok,t78963_ok,t78964_ok,t78965_ok]
  decide +kernel
def t45545 : CertTree := (.advance 0 2 t78961)
theorem t45545_ok : checkTreeNode 11 72 9 [1,8,0,5,2,0,3,0,6,4] [] [] t45545 = true := by
  dsimp only [t45545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78961_ok]
  decide +kernel
def t45544 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t45544_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,3,0,6,4] [8] [] t45544 = true := by
  decide +kernel
def t45543 : CertTree := (.advance 6 8 t78960)
theorem t45543_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,3,6,8,4] [] [] t45543 = true := by
  dsimp only [t45543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78960_ok]
  decide +kernel
def t45542 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t45542_ok : checkTreeNode 11 72 9 [1,0,0,5,2,8,3,6,0,4] [] [] t45542 = true := by
  decide +kernel
def t45541 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882)] [])
theorem t45541_ok : checkTreeNode 11 72 9 [1,0,8,5,2,0,3,6,0,4] [] [] t45541 = true := by
  decide +kernel
def t45540 : CertTree := (.conflictDup 0 2 6 8)
theorem t45540_ok : checkTreeNode 11 72 9 [1,8,0,5,2,0,3,6,0,4] [] [] t45540 = true := by
  decide +kernel
def t45539 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t45539_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,3,6,0,4] [8] [] t45539 = true := by
  decide +kernel
def t45538 : CertTree := (.conflictDup 2 5 7 9)
theorem t45538_ok : checkTreeNode 11 72 9 [1,0,5,7,2,0,3,8,6,4] [] [] t45538 = true := by
  decide +kernel
def t45537 : CertTree := (.conflictDup 4 6 8 10)
theorem t45537_ok : checkTreeNode 11 72 9 [1,0,5,7,2,8,3,0,6,4] [] [] t45537 = true := by
  decide +kernel
def t45536 : CertTree := (.conflictDup 0 2 3 5)
theorem t45536_ok : checkTreeNode 11 72 9 [1,8,5,7,2,0,3,0,6,4] [] [] t45536 = true := by
  decide +kernel
def t45535 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t45535_ok : checkTreeNode 11 72 9 [1,0,5,7,2,0,3,0,6,4] [8] [] t45535 = true := by
  decide +kernel
def t45534 : CertTree := (.branch false t78956 [(3,t78957),(5,t78958),(7,t78959)])
theorem t45534_ok : checkTreeNode 11 72 9 [1,7,5,0,2,0,3,0,6,4] [] [] t45534 = true := by
  dsimp only [t45534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78956_ok,t78957_ok,t78958_ok,t78959_ok]
  decide +kernel
def t45533 : CertTree := (.advance 6 8 t78955)
theorem t45533_ok : checkTreeNode 11 72 9 [1,7,5,0,2,0,3,6,0,4] [] [] t45533 = true := by
  dsimp only [t45533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78955_ok]
  decide +kernel
def t45532 : CertTree := (.conflictDup 0 3 8 10)
theorem t45532_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,3,0,8,4] [] [] t45532 = true := by
  decide +kernel
def t45531 : CertTree := (.conflictDup 1 3 6 8)
theorem t45531_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,3,8,0,4] [] [] t45531 = true := by
  decide +kernel
def t45530 : CertTree := (.conflictDup 1 3 5 7)
theorem t45530_ok : checkTreeNode 11 72 9 [1,6,5,0,2,8,3,0,0,4] [] [] t45530 = true := by
  decide +kernel
def t45529 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t45529_ok : checkTreeNode 11 72 9 [1,6,5,8,2,0,3,0,0,4] [] [] t45529 = true := by
  decide +kernel
def t45528 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t45528_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,3,0,0,4] [8] [] t45528 = true := by
  decide +kernel
def t45527 : CertTree := (.conflictDup 6 8 8 10)
theorem t45527_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,3,8,7,4] [] [] t45527 = true := by
  decide +kernel
def t45526 : CertTree := (.conflictDup 5 7 8 10)
theorem t45526_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,3,0,7,4] [] [] t45526 = true := by
  decide +kernel
def t45525 : CertTree := (.branch false t78951 [(2,t78952),(5,t78953),(7,t78954)])
theorem t45525_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,3,0,7,4] [] [] t45525 = true := by
  dsimp only [t45525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78951_ok,t78952_ok,t78953_ok,t78954_ok]
  decide +kernel
def t45524 : CertTree := (.branch false t78947 [(3,t78948),(5,t78949),(7,t78950)])
theorem t45524_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,3,0,7,4] [] [] t45524 = true := by
  dsimp only [t45524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78947_ok,t78948_ok,t78949_ok,t78950_ok]
  decide +kernel
def t45523 : CertTree := (.dual 10001 [(526,p 0x54a41c990628f2c518828c2),(527,p 0x54a41c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] [])
theorem t45523_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,3,0,7,4] [8] [] t45523 = true := by
  decide +kernel
def t45522 : CertTree := (.branch false t78943 [(2,t78944),(3,t78945),(5,t78946)])
theorem t45522_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,3,7,8,4] [] [] t45522 = true := by
  dsimp only [t45522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78943_ok,t78944_ok,t78945_ok,t78946_ok]
  decide +kernel
def t45521 : CertTree := (.conflictDup 4 6 6 8)
theorem t45521_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,3,7,0,4] [] [] t45521 = true := by
  decide +kernel
def t45520 : CertTree := (.conflictDup 3 5 6 8)
theorem t45520_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,3,7,0,4] [] [] t45520 = true := by
  decide +kernel
def t45519 : CertTree := (.branch false t78939 [(3,t78940),(5,t78941),(8,t78942)])
theorem t45519_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,3,7,0,4] [] [] t45519 = true := by
  dsimp only [t45519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78939_ok,t78940_ok,t78941_ok,t78942_ok]
  decide +kernel
def t45518 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t45518_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,3,7,0,4] [8] [] t45518 = true := by
  decide +kernel
def t45517 : CertTree := (.conflictDup 4 7 8 10)
theorem t45517_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,3,0,8,4] [] [] t45517 = true := by
  decide +kernel
def t45516 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t45516_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,3,8,0,4] [] [] t45516 = true := by
  decide +kernel
def t45515 : CertTree := (.conflictDup 3 5 5 7)
theorem t45515_ok : checkTreeNode 11 72 9 [1,5,0,8,2,7,3,0,0,4] [] [] t45515 = true := by
  decide +kernel
def t45514 : CertTree := (.dual 10005 [(385,p 0x555290710830841478e41862083102),(769,p 0x1544841c2908),(2308,p 0x1544841c2108),(769,p 0x5484202108)] [])
theorem t45514_ok : checkTreeNode 11 72 9 [1,5,8,0,2,7,3,0,0,4] [] [] t45514 = true := by
  decide +kernel
def t45513 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t45513_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,3,0,0,4] [8] [] t45513 = true := by
  decide +kernel
def t45512 : CertTree := (.advance 3 5 t78938)
theorem t45512_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,3,0,8,4] [] [] t45512 = true := by
  dsimp only [t45512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78938_ok]
  decide +kernel
def t45511 : CertTree := (.advance 3 5 t78937)
theorem t45511_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,3,8,0,4] [] [] t45511 = true := by
  dsimp only [t45511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78937_ok]
  decide +kernel
def t45510 : CertTree := (.dual 10001 [(513,p 0x555290714830941442083c618830c2),(128,p 0x2aa928388418420a34618830c2),(1795,p 0x54842018c6),(1154,p 0x264210)] [])
theorem t45510_ok : checkTreeNode 11 72 9 [1,5,0,7,2,8,3,0,0,4] [] [] t45510 = true := by
  decide +kernel
def t45509 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t45509_ok : checkTreeNode 11 72 9 [1,5,8,7,2,0,3,0,0,4] [] [] t45509 = true := by
  decide +kernel
def t45508 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t45508_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,3,0,0,4] [8] [] t45508 = true := by
  decide +kernel
def t45507 : CertTree := (.conflictDup 1 3 8 10)
theorem t45507_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,3,0,8,4] [] [] t45507 = true := by
  decide +kernel
def t45506 : CertTree := (.branch false t78933 [(3,t78934),(5,t78935),(8,t78936)])
theorem t45506_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,3,8,0,4] [] [] t45506 = true := by
  dsimp only [t45506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78933_ok,t78934_ok,t78935_ok,t78936_ok]
  decide +kernel
def t45505 : CertTree := (.conflictDup 0 3 4 7)
theorem t45505_ok : checkTreeNode 11 72 9 [1,5,7,0,2,8,3,0,0,4] [] [] t45505 = true := by
  decide +kernel
def t45504 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t45504_ok : checkTreeNode 11 72 9 [1,5,7,8,2,0,3,0,0,4] [] [] t45504 = true := by
  decide +kernel
def t45503 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t45503_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,3,0,0,4] [8] [] t45503 = true := by
  decide +kernel
def t22493 : CertTree := (.advance 3 5 t45557)
theorem t22493_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,3,7,5,4] [] [] t22493 = true := by
  dsimp only [t22493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45557_ok]
  decide +kernel
def t22492 : CertTree := (.conflictDup 4 6 8 10)
theorem t22492_ok : checkTreeNode 11 72 8 [1,0,0,6,2,7,3,0,5,4] [] [] t22492 = true := by
  decide +kernel
def t22491 : CertTree := (.advance 3 5 t45556)
theorem t22491_ok : checkTreeNode 11 72 8 [1,0,7,6,2,0,3,0,5,4] [] [] t22491 = true := by
  dsimp only [t22491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45556_ok]
  decide +kernel
def t22490 : CertTree := (.conflictDup 0 2 3 5)
theorem t22490_ok : checkTreeNode 11 72 8 [1,7,0,6,2,0,3,0,5,4] [] [] t22490 = true := by
  decide +kernel
def t22489 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t22489_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,3,0,5,4] [7] [] t22489 = true := by
  decide +kernel
def t22488 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22488_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,3,7,5,4] [] [] t22488 = true := by
  decide +kernel
def t22487 : CertTree := (.conflictDup 4 6 8 10)
theorem t22487_ok : checkTreeNode 11 72 8 [1,0,6,0,2,7,3,0,5,4] [] [] t22487 = true := by
  decide +kernel
def t22486 : CertTree := (.conflictDup 3 5 8 10)
theorem t22486_ok : checkTreeNode 11 72 8 [1,0,6,7,2,0,3,0,5,4] [] [] t22486 = true := by
  decide +kernel
def t22485 : CertTree := (.advance 0 2 t45555)
theorem t22485_ok : checkTreeNode 11 72 8 [1,7,6,0,2,0,3,0,5,4] [] [] t22485 = true := by
  dsimp only [t22485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45555_ok]
  decide +kernel
def t22484 : CertTree := (.dual 9998 [(217,p 0x54a41c990628f1883162882),(1087,p 0x54a41c88e628d1483122082),(435,p 0x10840f18c50e1882)] [])
theorem t22484_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,3,0,5,4] [7] [] t22484 = true := by
  decide +kernel
def t22483 : CertTree := (.branch false t45550 [(2,t45551),(3,t45552),(5,t45553),(7,t45554)])
theorem t22483_ok : checkTreeNode 11 72 8 [1,6,0,0,2,0,3,0,5,4] [] [] t22483 = true := by
  dsimp only [t22483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45550_ok,t45551_ok,t45552_ok,t45553_ok,t45554_ok]
  decide +kernel
def t22482 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22482_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,3,5,7,4] [] [] t22482 = true := by
  decide +kernel
def t22481 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t22481_ok : checkTreeNode 11 72 8 [1,0,6,0,2,7,3,5,0,4] [] [] t22481 = true := by
  decide +kernel
def t22480 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t22480_ok : checkTreeNode 11 72 8 [1,0,6,7,2,0,3,5,0,4] [] [] t22480 = true := by
  decide +kernel
def t22479 : CertTree := (.conflictDup 0 2 6 8)
theorem t22479_ok : checkTreeNode 11 72 8 [1,7,6,0,2,0,3,5,0,4] [] [] t22479 = true := by
  decide +kernel
def t22478 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22478_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,3,5,0,4] [7] [] t22478 = true := by
  decide +kernel
def t22477 : CertTree := (.advance 6 8 t45549)
theorem t22477_ok : checkTreeNode 11 72 8 [1,6,0,0,2,0,3,5,0,4] [] [] t22477 = true := by
  dsimp only [t22477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45549_ok]
  decide +kernel
def t22476 : CertTree := (.branch false t45544 [(1,t45545),(2,t45546),(5,t45547),(7,t45548)])
theorem t22476_ok : checkTreeNode 11 72 8 [1,0,0,5,2,0,3,0,6,4] [] [] t22476 = true := by
  dsimp only [t22476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45544_ok,t45545_ok,t45546_ok,t45547_ok,t45548_ok]
  decide +kernel
def t22475 : CertTree := (.branch false t45539 [(1,t45540),(2,t45541),(5,t45542),(8,t45543)])
theorem t22475_ok : checkTreeNode 11 72 8 [1,0,0,5,2,0,3,6,0,4] [] [] t22475 = true := by
  dsimp only [t22475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45539_ok,t45540_ok,t45541_ok,t45542_ok,t45543_ok]
  decide +kernel
def t22474 : CertTree := (.conflictDup 6 8 8 10)
theorem t22474_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,3,7,6,4] [] [] t22474 = true := by
  decide +kernel
def t22473 : CertTree := (.conflictDup 5 7 8 10)
theorem t22473_ok : checkTreeNode 11 72 8 [1,0,5,0,2,7,3,0,6,4] [] [] t22473 = true := by
  decide +kernel
def t22472 : CertTree := (.branch false t45535 [(1,t45536),(5,t45537),(7,t45538)])
theorem t22472_ok : checkTreeNode 11 72 8 [1,0,5,7,2,0,3,0,6,4] [] [] t22472 = true := by
  dsimp only [t22472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45535_ok,t45536_ok,t45537_ok,t45538_ok]
  decide +kernel
def t22471 : CertTree := (.advance 0 2 t45534)
theorem t22471_ok : checkTreeNode 11 72 8 [1,7,5,0,2,0,3,0,6,4] [] [] t22471 = true := by
  dsimp only [t22471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45534_ok]
  decide +kernel
def t22470 : CertTree := (.dual 9998 [(217,p 0x54a41c990628f1883162882),(1087,p 0x54a41c88e628d1483122082),(435,p 0x10840f18c50e1882)] [])
theorem t22470_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,3,0,6,4] [7] [] t22470 = true := by
  decide +kernel
def t22469 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22469_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,3,6,7,4] [] [] t22469 = true := by
  decide +kernel
def t22468 : CertTree := (.conflictDup 4 6 6 8)
theorem t22468_ok : checkTreeNode 11 72 8 [1,0,5,0,2,7,3,6,0,4] [] [] t22468 = true := by
  decide +kernel
def t22467 : CertTree := (.conflictDup 3 5 6 8)
theorem t22467_ok : checkTreeNode 11 72 8 [1,0,5,7,2,0,3,6,0,4] [] [] t22467 = true := by
  decide +kernel
def t22466 : CertTree := (.advance 0 2 t45533)
theorem t22466_ok : checkTreeNode 11 72 8 [1,7,5,0,2,0,3,6,0,4] [] [] t22466 = true := by
  dsimp only [t22466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45533_ok]
  decide +kernel
def t22465 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22465_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,3,6,0,4] [7] [] t22465 = true := by
  decide +kernel
def t22464 : CertTree := (.conflictDup 4 7 8 10)
theorem t22464_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,3,0,7,4] [] [] t22464 = true := by
  decide +kernel
def t22463 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t22463_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,3,7,0,4] [] [] t22463 = true := by
  decide +kernel
def t22462 : CertTree := (.conflictDup 3 5 5 7)
theorem t22462_ok : checkTreeNode 11 72 8 [1,0,5,7,2,6,3,0,0,4] [] [] t22462 = true := by
  decide +kernel
def t22461 : CertTree := (.conflictDup 0 2 4 6)
theorem t22461_ok : checkTreeNode 11 72 8 [1,7,5,0,2,6,3,0,0,4] [] [] t22461 = true := by
  decide +kernel
def t22460 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t22460_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,3,0,0,4] [7] [] t22460 = true := by
  decide +kernel
def t22459 : CertTree := (.branch false t45528 [(3,t45529),(5,t45530),(7,t45531),(8,t45532)])
theorem t22459_ok : checkTreeNode 11 72 8 [1,6,5,0,2,0,3,0,0,4] [] [] t22459 = true := by
  dsimp only [t22459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45528_ok,t45529_ok,t45530_ok,t45531_ok,t45532_ok]
  decide +kernel
def t22458 : CertTree := (.branch false t45523 [(2,t45524),(3,t45525),(5,t45526),(7,t45527)])
theorem t22458_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,3,0,7,4] [] [] t22458 = true := by
  dsimp only [t22458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45523_ok,t45524_ok,t45525_ok,t45526_ok,t45527_ok]
  decide +kernel
def t22457 : CertTree := (.branch false t45518 [(2,t45519),(3,t45520),(5,t45521),(8,t45522)])
theorem t22457_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,3,7,0,4] [] [] t22457 = true := by
  dsimp only [t22457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45518_ok,t45519_ok,t45520_ok,t45521_ok,t45522_ok]
  decide +kernel
def t22456 : CertTree := (.branch false t45513 [(2,t45514),(3,t45515),(7,t45516),(8,t45517)])
theorem t22456_ok : checkTreeNode 11 72 8 [1,5,0,0,2,7,3,0,0,4] [] [] t22456 = true := by
  dsimp only [t22456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45513_ok,t45514_ok,t45515_ok,t45516_ok,t45517_ok]
  decide +kernel
def t22455 : CertTree := (.branch false t45508 [(2,t45509),(5,t45510),(7,t45511),(8,t45512)])
theorem t22455_ok : checkTreeNode 11 72 8 [1,5,0,7,2,0,3,0,0,4] [] [] t22455 = true := by
  dsimp only [t22455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45508_ok,t45509_ok,t45510_ok,t45511_ok,t45512_ok]
  decide +kernel
def t22454 : CertTree := (.branch false t45503 [(3,t45504),(5,t45505),(7,t45506),(8,t45507)])
theorem t22454_ok : checkTreeNode 11 72 8 [1,5,7,0,2,0,3,0,0,4] [] [] t22454 = true := by
  dsimp only [t22454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45503_ok,t45504_ok,t45505_ok,t45506_ok,t45507_ok]
  decide +kernel
def t22453 : CertTree := (.dual 10000 [(143,p 0x1554a41c990628f34518828c2),(286,p 0x1554a41c890628f34518828c2),(142,p 0x1554a41c890628f2c418820c2),(429,p 0x1554a41c88e628d2c418820c2),(571,p 0x1554841c78e628b1c318818c2)] [])
theorem t22453_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,3,0,0,4] [7] [] t22453 = true := by
  decide +kernel
def t8601 : CertTree := (.conflictDup 6 8 8 10)
theorem t8601_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,3,6,5,4] [] [] t8601 = true := by
  decide +kernel
def t8600 : CertTree := (.conflictDup 5 7 8 10)
theorem t8600_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,3,0,5,4] [] [] t8600 = true := by
  decide +kernel
def t8599 : CertTree := (.branch false t22489 [(1,t22490),(2,t22491),(5,t22492),(7,t22493)])
theorem t8599_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,3,0,5,4] [] [] t8599 = true := by
  dsimp only [t8599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22489_ok,t22490_ok,t22491_ok,t22492_ok,t22493_ok]
  decide +kernel
def t8598 : CertTree := (.branch false t22484 [(1,t22485),(3,t22486),(5,t22487),(7,t22488)])
theorem t8598_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,3,0,5,4] [] [] t8598 = true := by
  dsimp only [t8598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22484_ok,t22485_ok,t22486_ok,t22487_ok,t22488_ok]
  decide +kernel
def t8597 : CertTree := (.advance 0 2 t22483)
theorem t8597_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,3,0,5,4] [] [] t8597 = true := by
  dsimp only [t8597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22483_ok]
  decide +kernel
def t8596 : CertTree := (.dual 20 [(1,p 0xa94839520c51e6962882),(1,p 0xa9483911cc51a5922082),(1,p 0x14840f18c51638e1882)] [])
theorem t8596_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,3,0,5,4] [6] [] t8596 = true := by
  decide +kernel
def t8595 : CertTree := (.dual 10002 [(1667,p 0x1120c51658e1882),(1666,p 0x1638a1082)] [])
theorem t8595_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,3,5,6,4] [] [] t8595 = true := by
  decide +kernel
def t8594 : CertTree := (.conflictDup 4 6 6 8)
theorem t8594_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,3,5,0,4] [] [] t8594 = true := by
  decide +kernel
def t8593 : CertTree := (.conflictDup 3 5 6 8)
theorem t8593_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,3,5,0,4] [] [] t8593 = true := by
  decide +kernel
def t8592 : CertTree := (.branch false t22478 [(1,t22479),(3,t22480),(5,t22481),(8,t22482)])
theorem t8592_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,3,5,0,4] [] [] t8592 = true := by
  dsimp only [t8592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22478_ok,t22479_ok,t22480_ok,t22481_ok,t22482_ok]
  decide +kernel
def t8591 : CertTree := (.advance 0 2 t22477)
theorem t8591_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,3,5,0,4] [] [] t8591 = true := by
  dsimp only [t8591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22477_ok]
  decide +kernel
def t8590 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t8590_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,3,5,0,4] [6] [] t8590 = true := by
  decide +kernel
def t8589 : CertTree := (.advance 3 5 t22476)
theorem t8589_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,3,0,6,4] [] [] t8589 = true := by
  dsimp only [t8589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22476_ok]
  decide +kernel
def t8588 : CertTree := (.advance 3 5 t22475)
theorem t8588_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,3,6,0,4] [] [] t8588 = true := by
  dsimp only [t8588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22475_ok]
  decide +kernel
def t8587 : CertTree := (.dual 9996 [(581,p 0xaaa520e290614828841079a3082),(407,p 0x555210710830841438e1882),(1221,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t8587_ok : checkTreeNode 11 72 7 [1,0,0,5,2,6,3,0,0,4] [] [] t8587 = true := by
  decide +kernel
def t8586 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8586_ok : checkTreeNode 11 72 7 [1,0,6,5,2,0,3,0,0,4] [] [] t8586 = true := by
  decide +kernel
def t8585 : CertTree := (.conflictDup 0 2 3 5)
theorem t8585_ok : checkTreeNode 11 72 7 [1,6,0,5,2,0,3,0,0,4] [] [] t8585 = true := by
  decide +kernel
def t8584 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t8584_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,3,0,0,4] [6] [] t8584 = true := by
  decide +kernel
def t8583 : CertTree := (.branch false t22470 [(1,t22471),(3,t22472),(5,t22473),(7,t22474)])
theorem t8583_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,3,0,6,4] [] [] t8583 = true := by
  dsimp only [t8583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22470_ok,t22471_ok,t22472_ok,t22473_ok,t22474_ok]
  decide +kernel
def t8582 : CertTree := (.branch false t22465 [(1,t22466),(3,t22467),(5,t22468),(8,t22469)])
theorem t8582_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,3,6,0,4] [] [] t8582 = true := by
  dsimp only [t8582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22465_ok,t22466_ok,t22467_ok,t22468_ok,t22469_ok]
  decide +kernel
def t8581 : CertTree := (.branch false t22460 [(1,t22461),(3,t22462),(7,t22463),(8,t22464)])
theorem t8581_ok : checkTreeNode 11 72 7 [1,0,5,0,2,6,3,0,0,4] [] [] t8581 = true := by
  dsimp only [t8581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22460_ok,t22461_ok,t22462_ok,t22463_ok,t22464_ok]
  decide +kernel
def t8580 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8580_ok : checkTreeNode 11 72 7 [1,0,5,6,2,0,3,0,0,4] [] [] t8580 = true := by
  decide +kernel
def t8579 : CertTree := (.advance 0 2 t22459)
theorem t8579_ok : checkTreeNode 11 72 7 [1,6,5,0,2,0,3,0,0,4] [] [] t8579 = true := by
  dsimp only [t8579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22459_ok]
  decide +kernel
def t8578 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t8578_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,3,0,0,4] [6] [] t8578 = true := by
  decide +kernel
def t8577 : CertTree := (.branch false t22453 [(2,t22454),(3,t22455),(5,t22456),(7,t22457),(8,t22458)])
theorem t8577_ok : checkTreeNode 11 72 7 [1,5,0,0,2,0,3,0,0,4] [] [] t8577 = true := by
  dsimp only [t8577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22453_ok,t22454_ok,t22455_ok,t22456_ok,t22457_ok,t22458_ok]
  decide +kernel
def t2554 : CertTree := (.branch false t8596 [(1,t8597),(2,t8598),(3,t8599),(5,t8600),(7,t8601)])
theorem t2554_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,3,0,5,4] [] [] t2554 = true := by
  dsimp only [t2554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8596_ok,t8597_ok,t8598_ok,t8599_ok,t8600_ok,t8601_ok]
  decide +kernel
def t2553 : CertTree := (.branch false t8590 [(1,t8591),(2,t8592),(3,t8593),(5,t8594),(8,t8595)])
theorem t2553_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,3,5,0,4] [] [] t2553 = true := by
  dsimp only [t2553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8590_ok,t8591_ok,t8592_ok,t8593_ok,t8594_ok,t8595_ok]
  decide +kernel
def t2552 : CertTree := (.dual 80 [(6,p 0x1554a41c520c2905227962882),(1,p 0x55121071238a1082),(1,p 0x29291238a1082),(2,p 0xa4a438a1082),(10,p 0x94a438a1082),(2,p 0x25290a1082)] [])
theorem t2552_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,3,0,0,4] [] [] t2552 = true := by
  decide +kernel
def t2551 : CertTree := (.branch false t8584 [(1,t8585),(2,t8586),(5,t8587),(7,t8588),(8,t8589)])
theorem t2551_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,3,0,0,4] [] [] t2551 = true := by
  dsimp only [t2551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8584_ok,t8585_ok,t8586_ok,t8587_ok,t8588_ok,t8589_ok]
  decide +kernel
def t2550 : CertTree := (.branch false t8578 [(1,t8579),(3,t8580),(5,t8581),(7,t8582),(8,t8583)])
theorem t2550_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,3,0,0,4] [] [] t2550 = true := by
  dsimp only [t2550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8578_ok,t8579_ok,t8580_ok,t8581_ok,t8582_ok,t8583_ok]
  decide +kernel
def t2549 : CertTree := (.advance 0 2 t8577)
theorem t2549_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,3,0,0,4] [] [] t2549 = true := by
  dsimp only [t2549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8577_ok]
  decide +kernel
def t2548 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e6962882),(2,p 0x2aa9483911cc51a5922082),(2,p 0xa94840f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t2548_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,3,0,0,4] [5] [] t2548 = true := by
  decide +kernel
def t537 : CertTree := (.branch false t2548 [(1,t2549),(2,t2550),(3,t2551),(5,t2552),(7,t2553),(8,t2554)])
theorem t537_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,3,0,0,4] [] [] t537 = true := by
  dsimp only [t537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2548_ok,t2549_ok,t2550_ok,t2551_ok,t2552_ok,t2553_ok,t2554_ok]
  decide +kernel
end Pure11L72
