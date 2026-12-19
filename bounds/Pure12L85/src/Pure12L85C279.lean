import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204997 : CertTree := (.conflictDup 5 7 8 10)
theorem t204997_ok : checkTreeNode 12 85 15 [1,5,0,3,10,14,4,8,11,7,2] [] [] t204997 = true := by
  decide +kernel
def t204996 : CertTree := (.conflictDup 0 3 8 11)
theorem t204996_ok : checkTreeNode 12 85 15 [1,5,14,3,10,0,4,8,11,7,2] [] [] t204996 = true := by
  decide +kernel
def t204995 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204995_ok : checkTreeNode 12 85 15 [1,5,0,3,10,0,4,8,11,7,2] [14] [] t204995 = true := by
  decide +kernel
def t204994 : CertTree := (.conflictDup 5 8 8 11)
theorem t204994_ok : checkTreeNode 12 85 15 [1,5,0,3,10,11,4,8,14,7,2] [] [] t204994 = true := by
  decide +kernel
def t204993 : CertTree := (.conflictDup 0 4 5 8)
theorem t204993_ok : checkTreeNode 12 85 15 [1,5,14,3,10,11,4,8,0,7,2] [] [] t204993 = true := by
  decide +kernel
def t204992 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204992_ok : checkTreeNode 12 85 15 [1,5,0,3,10,11,4,8,0,7,2] [14] [] t204992 = true := by
  decide +kernel
def t204991 : CertTree := (.conflictDup 5 8 8 11)
theorem t204991_ok : checkTreeNode 12 85 15 [1,5,0,3,10,8,4,11,14,7,2] [] [] t204991 = true := by
  decide +kernel
def t204990 : CertTree := (.conflictDup 0 4 5 8)
theorem t204990_ok : checkTreeNode 12 85 15 [1,5,14,3,10,8,4,11,0,7,2] [] [] t204990 = true := by
  decide +kernel
def t204989 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204989_ok : checkTreeNode 12 85 15 [1,5,0,3,10,8,4,11,0,7,2] [14] [] t204989 = true := by
  decide +kernel
def t204988 : CertTree := (.conflictDup 3 6 8 10)
theorem t204988_ok : checkTreeNode 12 85 15 [1,5,0,3,12,7,4,9,14,8,2] [] [] t204988 = true := by
  decide +kernel
def t204987 : CertTree := (.conflictDup 0 3 5 8)
theorem t204987_ok : checkTreeNode 12 85 15 [1,5,14,3,12,7,4,9,0,8,2] [] [] t204987 = true := by
  decide +kernel
def t204986 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204986_ok : checkTreeNode 12 85 15 [1,5,0,3,12,7,4,9,0,8,2] [14] [] t204986 = true := by
  decide +kernel
def t194031 : CertTree := (.conflictDup 5 7 8 10)
theorem t194031_ok : checkTreeNode 12 85 14 [1,5,0,3,11,13,4,8,10,7,2] [] [] t194031 = true := by
  decide +kernel
def t194030 : CertTree := (.conflictDup 0 3 8 11)
theorem t194030_ok : checkTreeNode 12 85 14 [1,5,13,3,11,0,4,8,10,7,2] [] [] t194030 = true := by
  decide +kernel
def t194029 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194029_ok : checkTreeNode 12 85 14 [1,5,0,3,11,0,4,8,10,7,2] [13] [] t194029 = true := by
  decide +kernel
def t194028 : CertTree := (.branch false t204995 [(2,t204996),(5,t204997)])
theorem t194028_ok : checkTreeNode 12 85 14 [1,5,0,3,10,0,4,8,11,7,2] [] [] t194028 = true := by
  dsimp only [t194028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204995_ok,t204996_ok,t204997_ok]
  decide +kernel
def t194027 : CertTree := (.branch false t204992 [(2,t204993),(8,t204994)])
theorem t194027_ok : checkTreeNode 12 85 14 [1,5,0,3,10,11,4,8,0,7,2] [] [] t194027 = true := by
  dsimp only [t194027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204992_ok,t204993_ok,t204994_ok]
  decide +kernel
def t194026 : CertTree := (.conflictDup 3 7 7 10)
theorem t194026_ok : checkTreeNode 12 85 14 [1,5,0,3,13,8,4,11,10,7,2] [] [] t194026 = true := by
  decide +kernel
def t194025 : CertTree := (.conflictDup 0 3 8 11)
theorem t194025_ok : checkTreeNode 12 85 14 [1,5,13,3,0,8,4,11,10,7,2] [] [] t194025 = true := by
  decide +kernel
def t194024 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194024_ok : checkTreeNode 12 85 14 [1,5,0,3,0,8,4,11,10,7,2] [13] [] t194024 = true := by
  decide +kernel
def t194023 : CertTree := (.conflictDup 3 7 7 10)
theorem t194023_ok : checkTreeNode 12 85 14 [1,5,0,3,13,8,4,10,11,7,2] [] [] t194023 = true := by
  decide +kernel
def t194022 : CertTree := (.conflictDup 1 3 8 10)
theorem t194022_ok : checkTreeNode 12 85 14 [1,5,13,3,0,8,4,10,11,7,2] [] [] t194022 = true := by
  decide +kernel
def t194021 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194021_ok : checkTreeNode 12 85 14 [1,5,0,3,0,8,4,10,11,7,2] [13] [] t194021 = true := by
  decide +kernel
def t194020 : CertTree := (.branch false t204989 [(2,t204990),(8,t204991)])
theorem t194020_ok : checkTreeNode 12 85 14 [1,5,0,3,10,8,4,11,0,7,2] [] [] t194020 = true := by
  dsimp only [t194020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204989_ok,t204990_ok,t204991_ok]
  decide +kernel
def t194019 : CertTree := (.conflictDup 5 7 8 10)
theorem t194019_ok : checkTreeNode 12 85 14 [1,5,0,3,8,13,4,12,10,7,2] [] [] t194019 = true := by
  decide +kernel
def t194018 : CertTree := (.conflictDup 0 3 8 11)
theorem t194018_ok : checkTreeNode 12 85 14 [1,5,13,3,8,0,4,12,10,7,2] [] [] t194018 = true := by
  decide +kernel
def t194017 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194017_ok : checkTreeNode 12 85 14 [1,5,0,3,8,0,4,12,10,7,2] [13] [] t194017 = true := by
  decide +kernel
def t194016 : CertTree := (.conflictDup 6 8 8 10)
theorem t194016_ok : checkTreeNode 12 85 14 [1,5,0,3,8,12,4,13,10,7,2] [] [] t194016 = true := by
  decide +kernel
def t194015 : CertTree := (.conflictDup 0 3 8 11)
theorem t194015_ok : checkTreeNode 12 85 14 [1,5,13,3,8,12,4,0,10,7,2] [] [] t194015 = true := by
  decide +kernel
def t194014 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194014_ok : checkTreeNode 12 85 14 [1,5,0,3,8,12,4,0,10,7,2] [13] [] t194014 = true := by
  decide +kernel
def t194013 : CertTree := (.conflictDup 4 6 8 11)
theorem t194013_ok : checkTreeNode 12 85 14 [1,5,0,3,8,13,4,10,12,7,2] [] [] t194013 = true := by
  decide +kernel
def t194012 : CertTree := (.conflictDup 1 4 8 11)
theorem t194012_ok : checkTreeNode 12 85 14 [1,5,13,3,8,0,4,10,12,7,2] [] [] t194012 = true := by
  decide +kernel
def t194011 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194011_ok : checkTreeNode 12 85 14 [1,5,0,3,8,0,4,10,12,7,2] [13] [] t194011 = true := by
  decide +kernel
def t194010 : CertTree := (.conflictDup 4 6 8 10)
theorem t194010_ok : checkTreeNode 12 85 14 [1,5,0,3,8,12,4,10,13,7,2] [] [] t194010 = true := by
  decide +kernel
def t194009 : CertTree := (.conflictDup 2 4 5 7)
theorem t194009_ok : checkTreeNode 12 85 14 [1,5,13,3,8,12,4,10,0,7,2] [] [] t194009 = true := by
  decide +kernel
def t194008 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194008_ok : checkTreeNode 12 85 14 [1,5,0,3,8,12,4,10,0,7,2] [13] [] t194008 = true := by
  decide +kernel
def t194007 : CertTree := (.conflictDup 4 7 8 11)
theorem t194007_ok : checkTreeNode 12 85 14 [1,5,0,3,8,10,4,12,13,7,2] [] [] t194007 = true := by
  decide +kernel
def t194006 : CertTree := (.conflictDup 2 4 6 8)
theorem t194006_ok : checkTreeNode 12 85 14 [1,5,13,3,8,10,4,12,0,7,2] [] [] t194006 = true := by
  decide +kernel
def t194005 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194005_ok : checkTreeNode 12 85 14 [1,5,0,3,8,10,4,12,0,7,2] [13] [] t194005 = true := by
  decide +kernel
def t194004 : CertTree := (.conflictDup 3 5 6 8)
theorem t194004_ok : checkTreeNode 12 85 14 [1,5,0,3,13,7,4,12,9,8,2] [] [] t194004 = true := by
  decide +kernel
def t194003 : CertTree := (.conflictDup 0 3 8 11)
theorem t194003_ok : checkTreeNode 12 85 14 [1,5,13,3,0,7,4,12,9,8,2] [] [] t194003 = true := by
  decide +kernel
def t194002 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194002_ok : checkTreeNode 12 85 14 [1,5,0,3,0,7,4,12,9,8,2] [13] [] t194002 = true := by
  decide +kernel
def t194001 : CertTree := (.branch false t204986 [(2,t204987),(8,t204988)])
theorem t194001_ok : checkTreeNode 12 85 14 [1,5,0,3,12,7,4,9,0,8,2] [] [] t194001 = true := by
  dsimp only [t194001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204986_ok,t204987_ok,t204988_ok]
  decide +kernel
def t194000 : CertTree := (.conflictDup 3 7 8 11)
theorem t194000_ok : checkTreeNode 12 85 14 [1,5,0,3,9,7,4,0,13,8,2] [] [] t194000 = true := by
  decide +kernel
def t193999 : CertTree := (.dual 15 [(1,p 0x172d2816938b4984a4a3c718838c2)] [])
theorem t193999_ok : checkTreeNode 12 85 14 [1,5,0,3,9,7,4,13,0,8,2] [] [] t193999 = true := by
  decide +kernel
def t193998 : CertTree := (.conflictDup 2 4 4 6)
theorem t193998_ok : checkTreeNode 12 85 14 [1,5,13,3,9,7,4,0,0,8,2] [] [] t193998 = true := by
  decide +kernel
def t193997 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t193997_ok : checkTreeNode 12 85 14 [1,5,0,3,9,7,4,0,0,8,2] [13] [] t193997 = true := by
  decide +kernel
def t193996 : CertTree := (.conflictDup 5 7 8 10)
theorem t193996_ok : checkTreeNode 12 85 14 [1,5,0,3,7,13,4,12,8,9,2] [] [] t193996 = true := by
  decide +kernel
def t193995 : CertTree := (.conflictDup 0 3 8 11)
theorem t193995_ok : checkTreeNode 12 85 14 [1,5,13,3,7,0,4,12,8,9,2] [] [] t193995 = true := by
  decide +kernel
def t193994 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193994_ok : checkTreeNode 12 85 14 [1,5,0,3,7,0,4,12,8,9,2] [13] [] t193994 = true := by
  decide +kernel
def t172256 : CertTree := (.branch false t194029 [(2,t194030),(5,t194031)])
theorem t172256_ok : checkTreeNode 12 85 13 [1,5,0,3,11,0,4,8,10,7,2] [] [] t172256 = true := by
  dsimp only [t172256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194029_ok,t194030_ok,t194031_ok]
  decide +kernel
def t172255 : CertTree := (.advance 3 5 t194028)
theorem t172255_ok : checkTreeNode 12 85 13 [1,5,0,3,10,0,4,8,11,7,2] [] [] t172255 = true := by
  dsimp only [t172255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194028_ok]
  decide +kernel
def t172254 : CertTree := (.advance 3 5 t194027)
theorem t172254_ok : checkTreeNode 12 85 13 [1,5,0,3,10,11,4,8,0,7,2] [] [] t172254 = true := by
  dsimp only [t172254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194027_ok]
  decide +kernel
def t172253 : CertTree := (.branch false t194024 [(2,t194025),(4,t194026)])
theorem t172253_ok : checkTreeNode 12 85 13 [1,5,0,3,0,8,4,11,10,7,2] [] [] t172253 = true := by
  dsimp only [t172253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194024_ok,t194025_ok,t194026_ok]
  decide +kernel
def t172252 : CertTree := (.branch false t194021 [(2,t194022),(4,t194023)])
theorem t172252_ok : checkTreeNode 12 85 13 [1,5,0,3,0,8,4,10,11,7,2] [] [] t172252 = true := by
  dsimp only [t172252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194021_ok,t194022_ok,t194023_ok]
  decide +kernel
def t172251 : CertTree := (.advance 3 5 t194020)
theorem t172251_ok : checkTreeNode 12 85 13 [1,5,0,3,10,8,4,11,0,7,2] [] [] t172251 = true := by
  dsimp only [t172251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194020_ok]
  decide +kernel
def t172250 : CertTree := (.branch false t194017 [(2,t194018),(5,t194019)])
theorem t172250_ok : checkTreeNode 12 85 13 [1,5,0,3,8,0,4,12,10,7,2] [] [] t172250 = true := by
  dsimp only [t172250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194017_ok,t194018_ok,t194019_ok]
  decide +kernel
def t172249 : CertTree := (.branch false t194014 [(2,t194015),(7,t194016)])
theorem t172249_ok : checkTreeNode 12 85 13 [1,5,0,3,8,12,4,0,10,7,2] [] [] t172249 = true := by
  dsimp only [t172249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194014_ok,t194015_ok,t194016_ok]
  decide +kernel
def t172248 : CertTree := (.conflictDup 1 3 8 10)
theorem t172248_ok : checkTreeNode 12 85 13 [1,5,12,3,8,0,4,0,10,7,2] [] [] t172248 = true := by
  decide +kernel
def t172247 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172247_ok : checkTreeNode 12 85 13 [1,5,0,3,8,0,4,0,10,7,2] [12] [] t172247 = true := by
  decide +kernel
def t172246 : CertTree := (.branch false t194011 [(2,t194012),(5,t194013)])
theorem t172246_ok : checkTreeNode 12 85 13 [1,5,0,3,8,0,4,10,12,7,2] [] [] t172246 = true := by
  dsimp only [t172246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194011_ok,t194012_ok,t194013_ok]
  decide +kernel
def t172245 : CertTree := (.branch false t194008 [(2,t194009),(8,t194010)])
theorem t172245_ok : checkTreeNode 12 85 13 [1,5,0,3,8,12,4,10,0,7,2] [] [] t172245 = true := by
  dsimp only [t172245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194008_ok,t194009_ok,t194010_ok]
  decide +kernel
def t172244 : CertTree := (.dual 7 [(1,p 0x5cb4a04a4e4473143988)] [])
theorem t172244_ok : checkTreeNode 12 85 13 [1,5,12,3,8,0,4,10,0,7,2] [] [] t172244 = true := by
  decide +kernel
def t172243 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172243_ok : checkTreeNode 12 85 13 [1,5,0,3,8,0,4,10,0,7,2] [12] [] t172243 = true := by
  decide +kernel
def t172242 : CertTree := (.conflictDup 3 6 8 11)
theorem t172242_ok : checkTreeNode 12 85 13 [1,5,0,3,8,10,4,0,12,7,2] [] [] t172242 = true := by
  decide +kernel
def t172241 : CertTree := (.branch false t194005 [(2,t194006),(8,t194007)])
theorem t172241_ok : checkTreeNode 12 85 13 [1,5,0,3,8,10,4,12,0,7,2] [] [] t172241 = true := by
  dsimp only [t172241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194005_ok,t194006_ok,t194007_ok]
  decide +kernel
def t172240 : CertTree := (.conflictDup 0 3 4 6)
theorem t172240_ok : checkTreeNode 12 85 13 [1,5,12,3,8,10,4,0,0,7,2] [] [] t172240 = true := by
  decide +kernel
def t172239 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172239_ok : checkTreeNode 12 85 13 [1,5,0,3,8,10,4,0,0,7,2] [12] [] t172239 = true := by
  decide +kernel
def t172238 : CertTree := (.conflictDup 3 7 7 10)
theorem t172238_ok : checkTreeNode 12 85 13 [1,5,0,3,11,9,4,12,7,8,2] [] [] t172238 = true := by
  decide +kernel
def t172237 : CertTree := (.conflictDup 1 3 8 11)
theorem t172237_ok : checkTreeNode 12 85 13 [1,5,12,3,11,9,4,0,7,8,2] [] [] t172237 = true := by
  decide +kernel
def t172236 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t172236_ok : checkTreeNode 12 85 13 [1,5,0,3,11,9,4,0,7,8,2] [12] [] t172236 = true := by
  decide +kernel
def t172235 : CertTree := (.conflictDup 5 8 8 10)
theorem t172235_ok : checkTreeNode 12 85 13 [1,5,0,3,0,9,4,7,12,8,2] [] [] t172235 = true := by
  decide +kernel
def t172234 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t172234_ok : checkTreeNode 12 85 13 [1,5,0,3,12,9,4,7,0,8,2] [] [] t172234 = true := by
  decide +kernel
def t172233 : CertTree := (.conflictDup 1 4 5 8)
theorem t172233_ok : checkTreeNode 12 85 13 [1,5,12,3,0,9,4,7,0,8,2] [] [] t172233 = true := by
  decide +kernel
def t172232 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172232_ok : checkTreeNode 12 85 13 [1,5,0,3,0,9,4,7,0,8,2] [12] [] t172232 = true := by
  decide +kernel
def t172231 : CertTree := (.branch false t194002 [(2,t194003),(4,t194004)])
theorem t172231_ok : checkTreeNode 12 85 13 [1,5,0,3,0,7,4,12,9,8,2] [] [] t172231 = true := by
  dsimp only [t172231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194002_ok,t194003_ok,t194004_ok]
  decide +kernel
def t172230 : CertTree := (.conflictDup 4 6 8 11)
theorem t172230_ok : checkTreeNode 12 85 13 [1,5,0,3,12,7,4,0,9,8,2] [] [] t172230 = true := by
  decide +kernel
def t172229 : CertTree := (.conflictDup 1 3 8 10)
theorem t172229_ok : checkTreeNode 12 85 13 [1,5,12,3,0,7,4,0,9,8,2] [] [] t172229 = true := by
  decide +kernel
def t172228 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172228_ok : checkTreeNode 12 85 13 [1,5,0,3,0,7,4,0,9,8,2] [12] [] t172228 = true := by
  decide +kernel
def t172227 : CertTree := (.conflictDup 5 8 8 10)
theorem t172227_ok : checkTreeNode 12 85 13 [1,5,0,3,0,7,4,9,12,8,2] [] [] t172227 = true := by
  decide +kernel
def t172226 : CertTree := (.advance 6 8 t194001)
theorem t172226_ok : checkTreeNode 12 85 13 [1,5,0,3,12,7,4,9,0,8,2] [] [] t172226 = true := by
  dsimp only [t172226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194001_ok]
  decide +kernel
def t172225 : CertTree := (.conflictDup 1 4 5 8)
theorem t172225_ok : checkTreeNode 12 85 13 [1,5,12,3,0,7,4,9,0,8,2] [] [] t172225 = true := by
  decide +kernel
def t172224 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172224_ok : checkTreeNode 12 85 13 [1,5,0,3,0,7,4,9,0,8,2] [12] [] t172224 = true := by
  decide +kernel
def t172223 : CertTree := (.branch false t193997 [(2,t193998),(7,t193999),(8,t194000)])
theorem t172223_ok : checkTreeNode 12 85 13 [1,5,0,3,9,7,4,0,0,8,2] [] [] t172223 = true := by
  dsimp only [t172223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193997_ok,t193998_ok,t193999_ok,t194000_ok]
  decide +kernel
def t172222 : CertTree := (.branch false t193994 [(2,t193995),(5,t193996)])
theorem t172222_ok : checkTreeNode 12 85 13 [1,5,0,3,7,0,4,12,8,9,2] [] [] t172222 = true := by
  dsimp only [t172222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193994_ok,t193995_ok,t193996_ok]
  decide +kernel
def t172221 : CertTree := (.conflictDup 4 6 8 11)
theorem t172221_ok : checkTreeNode 12 85 13 [1,5,0,3,7,12,4,0,8,9,2] [] [] t172221 = true := by
  decide +kernel
def t172220 : CertTree := (.conflictDup 1 3 8 10)
theorem t172220_ok : checkTreeNode 12 85 13 [1,5,12,3,7,0,4,0,8,9,2] [] [] t172220 = true := by
  decide +kernel
def t172219 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172219_ok : checkTreeNode 12 85 13 [1,5,0,3,7,0,4,0,8,9,2] [12] [] t172219 = true := by
  decide +kernel
def t137692 : CertTree := (.conflictDup 5 7 8 10)
theorem t137692_ok : checkTreeNode 12 85 12 [1,5,0,3,0,11,4,10,8,7,2] [] [] t137692 = true := by
  decide +kernel
def t137691 : CertTree := (.conflictDup 3 5 6 8)
theorem t137691_ok : checkTreeNode 12 85 12 [1,5,0,3,11,0,4,10,8,7,2] [] [] t137691 = true := by
  decide +kernel
def t137690 : CertTree := (.conflictDup 0 3 8 11)
theorem t137690_ok : checkTreeNode 12 85 12 [1,5,11,3,0,0,4,10,8,7,2] [] [] t137690 = true := by
  decide +kernel
def t137689 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137689_ok : checkTreeNode 12 85 12 [1,5,0,3,0,0,4,10,8,7,2] [11] [] t137689 = true := by
  decide +kernel
def t137688 : CertTree := (.conflictDup 6 8 8 10)
theorem t137688_ok : checkTreeNode 12 85 12 [1,5,0,3,0,10,4,11,8,7,2] [] [] t137688 = true := by
  decide +kernel
def t137687 : CertTree := (.conflictDup 3 5 5 7)
theorem t137687_ok : checkTreeNode 12 85 12 [1,5,0,3,11,10,4,0,8,7,2] [] [] t137687 = true := by
  decide +kernel
def t137686 : CertTree := (.conflictDup 0 3 8 11)
theorem t137686_ok : checkTreeNode 12 85 12 [1,5,11,3,0,10,4,0,8,7,2] [] [] t137686 = true := by
  decide +kernel
def t137685 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137685_ok : checkTreeNode 12 85 12 [1,5,0,3,0,10,4,0,8,7,2] [11] [] t137685 = true := by
  decide +kernel
def t137684 : CertTree := (.conflictDup 6 8 8 10)
theorem t137684_ok : checkTreeNode 12 85 12 [1,5,0,3,10,0,4,11,8,7,2] [] [] t137684 = true := by
  decide +kernel
def t137683 : CertTree := (.conflictDup 5 7 8 10)
theorem t137683_ok : checkTreeNode 12 85 12 [1,5,0,3,10,11,4,0,8,7,2] [] [] t137683 = true := by
  decide +kernel
def t137682 : CertTree := (.conflictDup 0 3 8 11)
theorem t137682_ok : checkTreeNode 12 85 12 [1,5,11,3,10,0,4,0,8,7,2] [] [] t137682 = true := by
  decide +kernel
def t137681 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137681_ok : checkTreeNode 12 85 12 [1,5,0,3,10,0,4,0,8,7,2] [11] [] t137681 = true := by
  decide +kernel
def t137680 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137680_ok : checkTreeNode 12 85 12 [1,5,0,3,0,11,4,8,10,7,2] [] [] t137680 = true := by
  decide +kernel
def t137679 : CertTree := (.advance 6 8 t172256)
theorem t137679_ok : checkTreeNode 12 85 12 [1,5,0,3,11,0,4,8,10,7,2] [] [] t137679 = true := by
  dsimp only [t137679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172256_ok]
  decide +kernel
def t137678 : CertTree := (.conflictDup 1 4 8 11)
theorem t137678_ok : checkTreeNode 12 85 12 [1,5,11,3,0,0,4,8,10,7,2] [] [] t137678 = true := by
  decide +kernel
def t137677 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137677_ok : checkTreeNode 12 85 12 [1,5,0,3,0,0,4,8,10,7,2] [11] [] t137677 = true := by
  decide +kernel
def t137676 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t137676_ok : checkTreeNode 12 85 12 [1,5,0,3,0,10,4,8,11,7,2] [] [] t137676 = true := by
  decide +kernel
def t137675 : CertTree := (.conflictDup 3 5 5 7)
theorem t137675_ok : checkTreeNode 12 85 12 [1,5,0,3,11,10,4,8,0,7,2] [] [] t137675 = true := by
  decide +kernel
def t137674 : CertTree := (.conflictDup 2 4 5 7)
theorem t137674_ok : checkTreeNode 12 85 12 [1,5,11,3,0,10,4,8,0,7,2] [] [] t137674 = true := by
  decide +kernel
def t137673 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137673_ok : checkTreeNode 12 85 12 [1,5,0,3,0,10,4,8,0,7,2] [11] [] t137673 = true := by
  decide +kernel
def t137672 : CertTree := (.advance 6 8 t172255)
theorem t137672_ok : checkTreeNode 12 85 12 [1,5,0,3,10,0,4,8,11,7,2] [] [] t137672 = true := by
  dsimp only [t137672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172255_ok]
  decide +kernel
def t137671 : CertTree := (.advance 6 8 t172254)
theorem t137671_ok : checkTreeNode 12 85 12 [1,5,0,3,10,11,4,8,0,7,2] [] [] t137671 = true := by
  dsimp only [t137671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172254_ok]
  decide +kernel
def t137670 : CertTree := (.dual 7 [(1,p 0x5cb4a04a4e4473143988)] [])
theorem t137670_ok : checkTreeNode 12 85 12 [1,5,11,3,10,0,4,8,0,7,2] [] [] t137670 = true := by
  decide +kernel
def t137669 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t137669_ok : checkTreeNode 12 85 12 [1,5,0,3,10,0,4,8,0,7,2] [11] [] t137669 = true := by
  decide +kernel
def t137668 : CertTree := (.advance 5 7 t172253)
theorem t137668_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,4,11,10,7,2] [] [] t137668 = true := by
  dsimp only [t137668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172253_ok]
  decide +kernel
def t137667 : CertTree := (.conflictDup 4 6 8 11)
theorem t137667_ok : checkTreeNode 12 85 12 [1,5,0,3,11,8,4,0,10,7,2] [] [] t137667 = true := by
  decide +kernel
def t137666 : CertTree := (.conflictDup 1 4 8 11)
theorem t137666_ok : checkTreeNode 12 85 12 [1,5,11,3,0,8,4,0,10,7,2] [] [] t137666 = true := by
  decide +kernel
def t137665 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137665_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,4,0,10,7,2] [11] [] t137665 = true := by
  decide +kernel
def t137664 : CertTree := (.advance 5 7 t172252)
theorem t137664_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,4,10,11,7,2] [] [] t137664 = true := by
  dsimp only [t137664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172252_ok]
  decide +kernel
def t137663 : CertTree := (.conflictDup 3 5 6 8)
theorem t137663_ok : checkTreeNode 12 85 12 [1,5,0,3,11,8,4,10,0,7,2] [] [] t137663 = true := by
  decide +kernel
def t137662 : CertTree := (.conflictDup 2 4 6 8)
theorem t137662_ok : checkTreeNode 12 85 12 [1,5,11,3,0,8,4,10,0,7,2] [] [] t137662 = true := by
  decide +kernel
def t137661 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137661_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,4,10,0,7,2] [11] [] t137661 = true := by
  decide +kernel
def t137660 : CertTree := (.conflictDup 4 6 8 10)
theorem t137660_ok : checkTreeNode 12 85 12 [1,5,0,3,10,8,4,0,11,7,2] [] [] t137660 = true := by
  decide +kernel
def t137659 : CertTree := (.advance 5 7 t172251)
theorem t137659_ok : checkTreeNode 12 85 12 [1,5,0,3,10,8,4,11,0,7,2] [] [] t137659 = true := by
  dsimp only [t137659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172251_ok]
  decide +kernel
def t137658 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t137658_ok : checkTreeNode 12 85 12 [1,5,11,3,10,8,4,0,0,7,2] [] [] t137658 = true := by
  decide +kernel
def t137657 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137657_ok : checkTreeNode 12 85 12 [1,5,0,3,10,8,4,0,0,7,2] [11] [] t137657 = true := by
  decide +kernel
def t137656 : CertTree := (.branch false t172247 [(2,t172248),(5,t172249),(7,t172250)])
theorem t137656_ok : checkTreeNode 12 85 12 [1,5,0,3,8,0,4,0,10,7,2] [] [] t137656 = true := by
  dsimp only [t137656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172247_ok,t172248_ok,t172249_ok,t172250_ok]
  decide +kernel
def t137655 : CertTree := (.branch false t172243 [(2,t172244),(5,t172245),(8,t172246)])
theorem t137655_ok : checkTreeNode 12 85 12 [1,5,0,3,8,0,4,10,0,7,2] [] [] t137655 = true := by
  dsimp only [t137655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172243_ok,t172244_ok,t172245_ok,t172246_ok]
  decide +kernel
def t137654 : CertTree := (.branch false t172239 [(2,t172240),(7,t172241),(8,t172242)])
theorem t137654_ok : checkTreeNode 12 85 12 [1,5,0,3,8,10,4,0,0,7,2] [] [] t137654 = true := by
  dsimp only [t137654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172239_ok,t172240_ok,t172241_ok,t172242_ok]
  decide +kernel
def t137653 : CertTree := (.conflictDup 6 8 8 10)
theorem t137653_ok : checkTreeNode 12 85 12 [1,5,0,3,0,9,4,11,7,8,2] [] [] t137653 = true := by
  decide +kernel
def t137652 : CertTree := (.branch false t172236 [(2,t172237),(7,t172238)])
theorem t137652_ok : checkTreeNode 12 85 12 [1,5,0,3,11,9,4,0,7,8,2] [] [] t137652 = true := by
  dsimp only [t137652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172236_ok,t172237_ok,t172238_ok]
  decide +kernel
def t137651 : CertTree := (.conflictDup 0 3 8 11)
theorem t137651_ok : checkTreeNode 12 85 12 [1,5,11,3,0,9,4,0,7,8,2] [] [] t137651 = true := by
  decide +kernel
def t137650 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137650_ok : checkTreeNode 12 85 12 [1,5,0,3,0,9,4,0,7,8,2] [11] [] t137650 = true := by
  decide +kernel
def t137649 : CertTree := (.conflictDup 6 8 8 10)
theorem t137649_ok : checkTreeNode 12 85 12 [1,5,0,3,9,0,4,11,7,8,2] [] [] t137649 = true := by
  decide +kernel
def t137648 : CertTree := (.conflictDup 5 7 8 10)
theorem t137648_ok : checkTreeNode 12 85 12 [1,5,0,3,9,11,4,0,7,8,2] [] [] t137648 = true := by
  decide +kernel
def t137647 : CertTree := (.conflictDup 0 3 8 11)
theorem t137647_ok : checkTreeNode 12 85 12 [1,5,11,3,9,0,4,0,7,8,2] [] [] t137647 = true := by
  decide +kernel
def t137646 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137646_ok : checkTreeNode 12 85 12 [1,5,0,3,9,0,4,0,7,8,2] [11] [] t137646 = true := by
  decide +kernel
def t137645 : CertTree := (.branch false t172232 [(2,t172233),(4,t172234),(8,t172235)])
theorem t137645_ok : checkTreeNode 12 85 12 [1,5,0,3,0,9,4,7,0,8,2] [] [] t137645 = true := by
  dsimp only [t137645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172232_ok,t172233_ok,t172234_ok,t172235_ok]
  decide +kernel
def t137644 : CertTree := (.branch false t172228 [(2,t172229),(4,t172230),(7,t172231)])
theorem t137644_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,4,0,9,8,2] [] [] t137644 = true := by
  dsimp only [t137644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172228_ok,t172229_ok,t172230_ok,t172231_ok]
  decide +kernel
def t137643 : CertTree := (.branch false t172224 [(2,t172225),(4,t172226),(8,t172227)])
theorem t137643_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,4,9,0,8,2] [] [] t137643 = true := by
  dsimp only [t137643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172224_ok,t172225_ok,t172226_ok,t172227_ok]
  decide +kernel
def t137642 : CertTree := (.advance 3 5 t172223)
theorem t137642_ok : checkTreeNode 12 85 12 [1,5,0,3,9,7,4,0,0,8,2] [] [] t137642 = true := by
  dsimp only [t137642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172223_ok]
  decide +kernel
def t137641 : CertTree := (.branch false t172219 [(2,t172220),(5,t172221),(7,t172222)])
theorem t137641_ok : checkTreeNode 12 85 12 [1,5,0,3,7,0,4,0,8,9,2] [] [] t137641 = true := by
  dsimp only [t137641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172219_ok,t172220_ok,t172221_ok,t172222_ok]
  decide +kernel
def t99137 : CertTree := (.branch false t137689 [(2,t137690),(4,t137691),(5,t137692)])
theorem t99137_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,4,10,8,7,2] [] [] t99137 = true := by
  dsimp only [t99137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137689_ok,t137690_ok,t137691_ok,t137692_ok]
  decide +kernel
def t99136 : CertTree := (.branch false t137685 [(2,t137686),(4,t137687),(7,t137688)])
theorem t99136_ok : checkTreeNode 12 85 11 [1,5,0,3,0,10,4,0,8,7,2] [] [] t99136 = true := by
  dsimp only [t99136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137685_ok,t137686_ok,t137687_ok,t137688_ok]
  decide +kernel
def t99135 : CertTree := (.branch false t137681 [(2,t137682),(5,t137683),(7,t137684)])
theorem t99135_ok : checkTreeNode 12 85 11 [1,5,0,3,10,0,4,0,8,7,2] [] [] t99135 = true := by
  dsimp only [t99135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137681_ok,t137682_ok,t137683_ok,t137684_ok]
  decide +kernel
def t99134 : CertTree := (.conflictDup 1 3 8 10)
theorem t99134_ok : checkTreeNode 12 85 11 [1,5,10,3,0,0,4,0,8,7,2] [] [] t99134 = true := by
  decide +kernel
def t99133 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t99133_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,4,0,8,7,2] [10] [] t99133 = true := by
  decide +kernel
def t99132 : CertTree := (.branch false t137677 [(2,t137678),(4,t137679),(5,t137680)])
theorem t99132_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,4,8,10,7,2] [] [] t99132 = true := by
  dsimp only [t99132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137677_ok,t137678_ok,t137679_ok,t137680_ok]
  decide +kernel
def t99131 : CertTree := (.branch false t137673 [(2,t137674),(4,t137675),(8,t137676)])
theorem t99131_ok : checkTreeNode 12 85 11 [1,5,0,3,0,10,4,8,0,7,2] [] [] t99131 = true := by
  dsimp only [t99131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137673_ok,t137674_ok,t137675_ok,t137676_ok]
  decide +kernel
def t99130 : CertTree := (.branch false t137669 [(2,t137670),(5,t137671),(8,t137672)])
theorem t99130_ok : checkTreeNode 12 85 11 [1,5,0,3,10,0,4,8,0,7,2] [] [] t99130 = true := by
  dsimp only [t99130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137669_ok,t137670_ok,t137671_ok,t137672_ok]
  decide +kernel
def t99129 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t99129_ok : checkTreeNode 12 85 11 [1,5,10,3,0,0,4,8,0,7,2] [] [] t99129 = true := by
  decide +kernel
def t99128 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t99128_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,4,8,0,7,2] [10] [] t99128 = true := by
  decide +kernel
def t99127 : CertTree := (.branch false t137665 [(2,t137666),(4,t137667),(7,t137668)])
theorem t99127_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,4,0,10,7,2] [] [] t99127 = true := by
  dsimp only [t99127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137665_ok,t137666_ok,t137667_ok,t137668_ok]
  decide +kernel
def t99126 : CertTree := (.branch false t137661 [(2,t137662),(4,t137663),(8,t137664)])
theorem t99126_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,4,10,0,7,2] [] [] t99126 = true := by
  dsimp only [t99126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137661_ok,t137662_ok,t137663_ok,t137664_ok]
  decide +kernel
def t99125 : CertTree := (.branch false t137657 [(2,t137658),(7,t137659),(8,t137660)])
theorem t99125_ok : checkTreeNode 12 85 11 [1,5,0,3,10,8,4,0,0,7,2] [] [] t99125 = true := by
  dsimp only [t99125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137657_ok,t137658_ok,t137659_ok,t137660_ok]
  decide +kernel
def t99124 : CertTree := (.dual 10001 [(833,p 0xba6420e21061a2948),(834,p 0x5d121071a2948),(833,p 0x5d12107162948),(1667,p 0x4d12107162948)] [])
theorem t99124_ok : checkTreeNode 12 85 11 [1,5,10,3,0,8,4,0,0,7,2] [] [] t99124 = true := by
  decide +kernel
def t99123 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t99123_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,4,0,0,7,2] [10] [] t99123 = true := by
  decide +kernel
def t99122 : CertTree := (.advance 3 5 t137656)
theorem t99122_ok : checkTreeNode 12 85 11 [1,5,0,3,8,0,4,0,10,7,2] [] [] t99122 = true := by
  dsimp only [t99122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137656_ok]
  decide +kernel
def t99121 : CertTree := (.advance 3 5 t137655)
theorem t99121_ok : checkTreeNode 12 85 11 [1,5,0,3,8,0,4,10,0,7,2] [] [] t99121 = true := by
  dsimp only [t99121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137655_ok]
  decide +kernel
def t99120 : CertTree := (.advance 3 5 t137654)
theorem t99120_ok : checkTreeNode 12 85 11 [1,5,0,3,8,10,4,0,0,7,2] [] [] t99120 = true := by
  dsimp only [t99120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137654_ok]
  decide +kernel
def t99119 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t99119_ok : checkTreeNode 12 85 11 [1,5,10,3,8,0,4,0,0,7,2] [] [] t99119 = true := by
  decide +kernel
def t99118 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t99118_ok : checkTreeNode 12 85 11 [1,5,0,3,8,0,4,0,0,7,2] [10] [] t99118 = true := by
  decide +kernel
def t99117 : CertTree := (.branch false t137650 [(2,t137651),(4,t137652),(7,t137653)])
theorem t99117_ok : checkTreeNode 12 85 11 [1,5,0,3,0,9,4,0,7,8,2] [] [] t99117 = true := by
  dsimp only [t99117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137650_ok,t137651_ok,t137652_ok,t137653_ok]
  decide +kernel
def t99116 : CertTree := (.branch false t137646 [(2,t137647),(5,t137648),(7,t137649)])
theorem t99116_ok : checkTreeNode 12 85 11 [1,5,0,3,9,0,4,0,7,8,2] [] [] t99116 = true := by
  dsimp only [t99116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137646_ok,t137647_ok,t137648_ok,t137649_ok]
  decide +kernel
def t99115 : CertTree := (.dual 10002 [(153,p 0x2649483c618830c2),(229,p 0x2241482c418820c2),(1068,p 0x1e314824418820c2)] [])
theorem t99115_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,4,10,7,9,2] [] [] t99115 = true := by
  decide +kernel
def t99114 : CertTree := (.conflictDup 4 6 8 11)
theorem t99114_ok : checkTreeNode 12 85 11 [1,5,0,3,10,8,4,0,7,9,2] [] [] t99114 = true := by
  decide +kernel
def t99113 : CertTree := (.conflictDup 1 4 8 11)
theorem t99113_ok : checkTreeNode 12 85 11 [1,5,10,3,0,8,4,0,7,9,2] [] [] t99113 = true := by
  decide +kernel
def t99112 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t99112_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,4,0,7,9,2] [10] [] t99112 = true := by
  decide +kernel
def t99111 : CertTree := (.conflictDup 4 6 8 10)
theorem t99111_ok : checkTreeNode 12 85 11 [1,5,0,3,8,9,4,0,7,10,2] [] [] t99111 = true := by
  decide +kernel
def t99110 : CertTree := (.conflictDup 4 6 7 9)
theorem t99110_ok : checkTreeNode 12 85 11 [1,5,0,3,8,9,4,10,7,0,2] [] [] t99110 = true := by
  decide +kernel
def t99109 : CertTree := (.conflictDup 2 4 5 7)
theorem t99109_ok : checkTreeNode 12 85 11 [1,5,10,3,8,9,4,0,7,0,2] [] [] t99109 = true := by
  decide +kernel
def t99108 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99108_ok : checkTreeNode 12 85 11 [1,5,0,3,8,9,4,0,7,0,2] [10] [] t99108 = true := by
  decide +kernel
def t99107 : CertTree := (.advance 6 8 t137645)
theorem t99107_ok : checkTreeNode 12 85 11 [1,5,0,3,0,9,4,7,0,8,2] [] [] t99107 = true := by
  dsimp only [t99107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137645_ok]
  decide +kernel
def t99106 : CertTree := (.advance 5 7 t137644)
theorem t99106_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,4,0,9,8,2] [] [] t99106 = true := by
  dsimp only [t99106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137644_ok]
  decide +kernel
def t99105 : CertTree := (.advance 5 7 t137643)
theorem t99105_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,4,9,0,8,2] [] [] t99105 = true := by
  dsimp only [t99105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137643_ok]
  decide +kernel
def t99104 : CertTree := (.advance 5 7 t137642)
theorem t99104_ok : checkTreeNode 12 85 11 [1,5,0,3,9,7,4,0,0,8,2] [] [] t99104 = true := by
  dsimp only [t99104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137642_ok]
  decide +kernel
def t99103 : CertTree := (.advance 9 11 t137641)
theorem t99103_ok : checkTreeNode 12 85 11 [1,5,0,3,7,0,4,0,8,9,2] [] [] t99103 = true := by
  dsimp only [t99103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137641_ok]
  decide +kernel
def t61211 : CertTree := (.branch false t99133 [(2,t99134),(4,t99135),(5,t99136),(7,t99137)])
theorem t61211_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,4,0,8,7,2] [] [] t61211 = true := by
  dsimp only [t61211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99133_ok,t99134_ok,t99135_ok,t99136_ok,t99137_ok]
  decide +kernel
def t61210 : CertTree := (.branch false t99128 [(2,t99129),(4,t99130),(5,t99131),(8,t99132)])
theorem t61210_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,4,8,0,7,2] [] [] t61210 = true := by
  dsimp only [t61210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99128_ok,t99129_ok,t99130_ok,t99131_ok,t99132_ok]
  decide +kernel
def t61209 : CertTree := (.branch false t99123 [(2,t99124),(4,t99125),(7,t99126),(8,t99127)])
theorem t61209_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,4,0,0,7,2] [] [] t61209 = true := by
  dsimp only [t61209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99123_ok,t99124_ok,t99125_ok,t99126_ok,t99127_ok]
  decide +kernel
def t61208 : CertTree := (.branch false t99118 [(2,t99119),(5,t99120),(7,t99121),(8,t99122)])
theorem t61208_ok : checkTreeNode 12 85 10 [1,5,0,3,8,0,4,0,0,7,2] [] [] t61208 = true := by
  dsimp only [t61208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99118_ok,t99119_ok,t99120_ok,t99121_ok,t99122_ok]
  decide +kernel
def t61207 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2),(476,p 0x294a)] [])
theorem t61207_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,4,9,7,8,2] [] [] t61207 = true := by
  decide +kernel
def t61206 : CertTree := (.advance 9 11 t99117)
theorem t61206_ok : checkTreeNode 12 85 10 [1,5,0,3,0,9,4,0,7,8,2] [] [] t61206 = true := by
  dsimp only [t61206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99117_ok]
  decide +kernel
def t61205 : CertTree := (.advance 9 11 t99116)
theorem t61205_ok : checkTreeNode 12 85 10 [1,5,0,3,9,0,4,0,7,8,2] [] [] t61205 = true := by
  dsimp only [t61205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99116_ok]
  decide +kernel
def t61204 : CertTree := (.conflictDup 1 4 8 11)
theorem t61204_ok : checkTreeNode 12 85 10 [1,5,9,3,0,0,4,0,7,8,2] [] [] t61204 = true := by
  decide +kernel
def t61203 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t61203_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,4,0,7,8,2] [9] [] t61203 = true := by
  decide +kernel
def t61202 : CertTree := (.branch false t99112 [(2,t99113),(4,t99114),(7,t99115)])
theorem t61202_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,4,0,7,9,2] [] [] t61202 = true := by
  dsimp only [t61202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99112_ok,t99113_ok,t99114_ok,t99115_ok]
  decide +kernel
def t61201 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61201_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,4,9,7,0,2] [] [] t61201 = true := by
  decide +kernel
def t61200 : CertTree := (.conflictDup 3 5 5 7)
theorem t61200_ok : checkTreeNode 12 85 10 [1,5,0,3,9,8,4,0,7,0,2] [] [] t61200 = true := by
  decide +kernel
def t61199 : CertTree := (.conflictDup 2 4 5 7)
theorem t61199_ok : checkTreeNode 12 85 10 [1,5,9,3,0,8,4,0,7,0,2] [] [] t61199 = true := by
  decide +kernel
def t61198 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61198_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,4,0,7,0,2] [9] [] t61198 = true := by
  decide +kernel
def t61197 : CertTree := (.conflictDup 3 5 9 11)
theorem t61197_ok : checkTreeNode 12 85 10 [1,5,0,3,8,0,4,0,7,9,2] [] [] t61197 = true := by
  decide +kernel
def t61196 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61196_ok : checkTreeNode 12 85 10 [1,5,0,3,8,0,4,9,7,0,2] [] [] t61196 = true := by
  decide +kernel
def t61195 : CertTree := (.branch false t99108 [(2,t99109),(7,t99110),(9,t99111)])
theorem t61195_ok : checkTreeNode 12 85 10 [1,5,0,3,8,9,4,0,7,0,2] [] [] t61195 = true := by
  dsimp only [t61195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99108_ok,t99109_ok,t99110_ok,t99111_ok]
  decide +kernel
def t61194 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61194_ok : checkTreeNode 12 85 10 [1,5,9,3,8,0,4,0,7,0,2] [] [] t61194 = true := by
  decide +kernel
def t61193 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t61193_ok : checkTreeNode 12 85 10 [1,5,0,3,8,0,4,0,7,0,2] [9] [] t61193 = true := by
  decide +kernel
def t61192 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2),(476,p 0x294a)] [])
theorem t61192_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,4,7,9,8,2] [] [] t61192 = true := by
  decide +kernel
def t61191 : CertTree := (.advance 9 11 t99107)
theorem t61191_ok : checkTreeNode 12 85 10 [1,5,0,3,0,9,4,7,0,8,2] [] [] t61191 = true := by
  dsimp only [t61191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99107_ok]
  decide +kernel
def t61190 : CertTree := (.dual 10002 [(426,p 0x5cb4a05a4e4c8314418834518828c2),(425,p 0x5cb4a05a4e44831441882c518828c2),(213,p 0x5cb4a05a4e44731439882c518828c2)] [])
theorem t61190_ok : checkTreeNode 12 85 10 [1,5,0,3,9,0,4,7,0,8,2] [] [] t61190 = true := by
  decide +kernel
def t61189 : CertTree := (.dual 10000 [(3333,p 0xb4a47962948),(3334,p 0x1a294a)] [])
theorem t61189_ok : checkTreeNode 12 85 10 [1,5,9,3,0,0,4,7,0,8,2] [] [] t61189 = true := by
  decide +kernel
def t61188 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t61188_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,4,7,0,8,2] [9] [] t61188 = true := by
  decide +kernel
def t61187 : CertTree := (.conflictDup 6 8 9 11)
theorem t61187_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,4,7,0,9,2] [] [] t61187 = true := by
  decide +kernel
def t61186 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61186_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,4,7,9,0,2] [] [] t61186 = true := by
  decide +kernel
def t61185 : CertTree := (.conflictDup 3 5 5 7)
theorem t61185_ok : checkTreeNode 12 85 10 [1,5,0,3,9,8,4,7,0,0,2] [] [] t61185 = true := by
  decide +kernel
def t61184 : CertTree := (.conflictDup 2 4 5 7)
theorem t61184_ok : checkTreeNode 12 85 10 [1,5,9,3,0,8,4,7,0,0,2] [] [] t61184 = true := by
  decide +kernel
def t61183 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t61183_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,4,7,0,0,2] [9] [] t61183 = true := by
  decide +kernel
def t61182 : CertTree := (.advance 9 11 t99106)
theorem t61182_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,4,0,9,8,2] [] [] t61182 = true := by
  dsimp only [t61182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99106_ok]
  decide +kernel
def t61181 : CertTree := (.advance 9 11 t99105)
theorem t61181_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,4,9,0,8,2] [] [] t61181 = true := by
  dsimp only [t61181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99105_ok]
  decide +kernel
def t61180 : CertTree := (.advance 9 11 t99104)
theorem t61180_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,4,0,0,8,2] [] [] t61180 = true := by
  dsimp only [t61180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99104_ok]
  decide +kernel
def t61179 : CertTree := (.dual 10000 [(3333,p 0x5d12107162948),(3334,p 0x8420294a)] [])
theorem t61179_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,4,0,0,8,2] [] [] t61179 = true := by
  decide +kernel
def t61178 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t61178_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,4,0,0,8,2] [9] [] t61178 = true := by
  decide +kernel
def t61177 : CertTree := (.conflictDup 5 7 9 11)
theorem t61177_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,4,0,8,9,2] [] [] t61177 = true := by
  decide +kernel
def t61176 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61176_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,4,9,8,0,2] [] [] t61176 = true := by
  decide +kernel
def t61175 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t61175_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,4,0,8,0,2] [] [] t61175 = true := by
  decide +kernel
def t61174 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t61174_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,4,0,8,0,2] [] [] t61174 = true := by
  decide +kernel
def t61173 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61173_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,4,0,8,0,2] [9] [] t61173 = true := by
  decide +kernel
def t61172 : CertTree := (.conflictDup 5 7 9 11)
theorem t61172_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,4,8,0,9,2] [] [] t61172 = true := by
  decide +kernel
def t61171 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61171_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,4,8,9,0,2] [] [] t61171 = true := by
  decide +kernel
def t61170 : CertTree := (.conflictDup 3 5 6 8)
theorem t61170_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,4,8,0,0,2] [] [] t61170 = true := by
  decide +kernel
def t61169 : CertTree := (.conflictDup 2 4 6 8)
theorem t61169_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,4,8,0,0,2] [] [] t61169 = true := by
  decide +kernel
def t61168 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t61168_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,4,8,0,0,2] [9] [] t61168 = true := by
  decide +kernel
def t61167 : CertTree := (.advance 3 5 t99103)
theorem t61167_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,4,0,8,9,2] [] [] t61167 = true := by
  dsimp only [t61167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99103_ok]
  decide +kernel
def t61166 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61166_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,4,9,8,0,2] [] [] t61166 = true := by
  decide +kernel
def t61165 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t61165_ok : checkTreeNode 12 85 10 [1,5,0,3,7,9,4,0,8,0,2] [] [] t61165 = true := by
  decide +kernel
def t61164 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61164_ok : checkTreeNode 12 85 10 [1,5,9,3,7,0,4,0,8,0,2] [] [] t61164 = true := by
  decide +kernel
def t61163 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t61163_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,4,0,8,0,2] [9] [] t61163 = true := by
  decide +kernel
def t32469 : CertTree := (.advance 9 11 t61211)
theorem t32469_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,4,0,8,7,2] [] [] t32469 = true := by
  dsimp only [t32469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61211_ok]
  decide +kernel
def t32468 : CertTree := (.advance 9 11 t61210)
theorem t32468_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,4,8,0,7,2] [] [] t32468 = true := by
  dsimp only [t32468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61210_ok]
  decide +kernel
def t32467 : CertTree := (.advance 9 11 t61209)
theorem t32467_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,4,0,0,7,2] [] [] t32467 = true := by
  dsimp only [t32467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61209_ok]
  decide +kernel
def t32466 : CertTree := (.advance 9 11 t61208)
theorem t32466_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,4,0,0,7,2] [] [] t32466 = true := by
  dsimp only [t32466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61208_ok]
  decide +kernel
def t32465 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t32465_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,4,0,0,7,2] [] [] t32465 = true := by
  decide +kernel
def t32464 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t32464_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,4,0,0,7,2] [8] [] t32464 = true := by
  decide +kernel
def t32463 : CertTree := (.branch false t61203 [(2,t61204),(4,t61205),(5,t61206),(7,t61207)])
theorem t32463_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,4,0,7,8,2] [] [] t32463 = true := by
  dsimp only [t32463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61203_ok,t61204_ok,t61205_ok,t61206_ok,t61207_ok]
  decide +kernel
def t32462 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32462_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,4,8,7,0,2] [] [] t32462 = true := by
  decide +kernel
def t32461 : CertTree := (.branch false t61198 [(2,t61199),(4,t61200),(7,t61201),(9,t61202)])
theorem t32461_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,4,0,7,0,2] [] [] t32461 = true := by
  dsimp only [t32461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61198_ok,t61199_ok,t61200_ok,t61201_ok,t61202_ok]
  decide +kernel
def t32460 : CertTree := (.branch false t61193 [(2,t61194),(5,t61195),(7,t61196),(9,t61197)])
theorem t32460_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,4,0,7,0,2] [] [] t32460 = true := by
  dsimp only [t32460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61193_ok,t61194_ok,t61195_ok,t61196_ok,t61197_ok]
  decide +kernel
def t32459 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t32459_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,4,0,7,0,2] [] [] t32459 = true := by
  decide +kernel
def t32458 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t32458_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,4,0,7,0,2] [8] [] t32458 = true := by
  decide +kernel
def t32457 : CertTree := (.branch false t61188 [(2,t61189),(4,t61190),(5,t61191),(8,t61192)])
theorem t32457_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,4,7,0,8,2] [] [] t32457 = true := by
  dsimp only [t32457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61188_ok,t61189_ok,t61190_ok,t61191_ok,t61192_ok]
  decide +kernel
def t32456 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32456_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,4,7,8,0,2] [] [] t32456 = true := by
  decide +kernel
def t32455 : CertTree := (.branch false t61183 [(2,t61184),(4,t61185),(8,t61186),(9,t61187)])
theorem t32455_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,4,7,0,0,2] [] [] t32455 = true := by
  dsimp only [t32455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61183_ok,t61184_ok,t61185_ok,t61186_ok,t61187_ok]
  decide +kernel
def t32454 : CertTree := (.conflictDup 3 5 6 8)
theorem t32454_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,4,7,0,0,2] [] [] t32454 = true := by
  decide +kernel
def t32453 : CertTree := (.conflictDup 2 4 6 8)
theorem t32453_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,4,7,0,0,2] [] [] t32453 = true := by
  decide +kernel
def t32452 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t32452_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,4,7,0,0,2] [8] [] t32452 = true := by
  decide +kernel
def t32451 : CertTree := (.branch false t61178 [(2,t61179),(4,t61180),(7,t61181),(8,t61182)])
theorem t32451_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,4,0,0,8,2] [] [] t32451 = true := by
  dsimp only [t32451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61178_ok,t61179_ok,t61180_ok,t61181_ok,t61182_ok]
  decide +kernel
def t32450 : CertTree := (.branch false t61173 [(2,t61174),(4,t61175),(7,t61176),(9,t61177)])
theorem t32450_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,4,0,8,0,2] [] [] t32450 = true := by
  dsimp only [t32450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61173_ok,t61174_ok,t61175_ok,t61176_ok,t61177_ok]
  decide +kernel
def t32449 : CertTree := (.branch false t61168 [(2,t61169),(4,t61170),(8,t61171),(9,t61172)])
theorem t32449_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,4,8,0,0,2] [] [] t32449 = true := by
  dsimp only [t32449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61168_ok,t61169_ok,t61170_ok,t61171_ok,t61172_ok]
  decide +kernel
def t32448 : CertTree := (.conflictDup 3 5 5 7)
theorem t32448_ok : checkTreeNode 12 85 9 [1,5,0,3,8,7,4,0,0,0,2] [] [] t32448 = true := by
  decide +kernel
def t32447 : CertTree := (.conflictDup 2 4 5 7)
theorem t32447_ok : checkTreeNode 12 85 9 [1,5,8,3,0,7,4,0,0,0,2] [] [] t32447 = true := by
  decide +kernel
def t32446 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t32446_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,4,0,0,0,2] [8] [] t32446 = true := by
  decide +kernel
def t32445 : CertTree := (.conflictDup 3 5 9 11)
theorem t32445_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,4,0,0,8,2] [] [] t32445 = true := by
  decide +kernel
def t32444 : CertTree := (.branch false t61163 [(2,t61164),(5,t61165),(7,t61166),(9,t61167)])
theorem t32444_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,4,0,8,0,2] [] [] t32444 = true := by
  dsimp only [t32444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61163_ok,t61164_ok,t61165_ok,t61166_ok,t61167_ok]
  decide +kernel
def t32443 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32443_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,4,8,0,0,2] [] [] t32443 = true := by
  decide +kernel
def t32442 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t32442_ok : checkTreeNode 12 85 9 [1,5,0,3,7,8,4,0,0,0,2] [] [] t32442 = true := by
  decide +kernel
def t32441 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t32441_ok : checkTreeNode 12 85 9 [1,5,8,3,7,0,4,0,0,0,2] [] [] t32441 = true := by
  decide +kernel
def t32440 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t32440_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,4,0,0,0,2] [8] [] t32440 = true := by
  decide +kernel
def t16251 : CertTree := (.branch false t32464 [(2,t32465),(4,t32466),(5,t32467),(7,t32468),(8,t32469)])
theorem t16251_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,4,0,0,7,2] [] [] t16251 = true := by
  dsimp only [t16251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32464_ok,t32465_ok,t32466_ok,t32467_ok,t32468_ok,t32469_ok]
  decide +kernel
def t16250 : CertTree := (.branch false t32458 [(2,t32459),(4,t32460),(5,t32461),(7,t32462),(9,t32463)])
theorem t16250_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,4,0,7,0,2] [] [] t16250 = true := by
  dsimp only [t16250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32458_ok,t32459_ok,t32460_ok,t32461_ok,t32462_ok,t32463_ok]
  decide +kernel
def t16249 : CertTree := (.branch false t32452 [(2,t32453),(4,t32454),(5,t32455),(8,t32456),(9,t32457)])
theorem t16249_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,4,7,0,0,2] [] [] t16249 = true := by
  dsimp only [t16249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32452_ok,t32453_ok,t32454_ok,t32455_ok,t32456_ok,t32457_ok]
  decide +kernel
def t16248 : CertTree := (.branch false t32446 [(2,t32447),(4,t32448),(7,t32449),(8,t32450),(9,t32451)])
theorem t16248_ok : checkTreeNode 12 85 8 [1,5,0,3,0,7,4,0,0,0,2] [] [] t16248 = true := by
  dsimp only [t16248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32446_ok,t32447_ok,t32448_ok,t32449_ok,t32450_ok,t32451_ok]
  decide +kernel
def t16247 : CertTree := (.branch false t32440 [(2,t32441),(5,t32442),(7,t32443),(8,t32444),(9,t32445)])
theorem t16247_ok : checkTreeNode 12 85 8 [1,5,0,3,7,0,4,0,0,0,2] [] [] t16247 = true := by
  dsimp only [t16247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32440_ok,t32441_ok,t32442_ok,t32443_ok,t32444_ok,t32445_ok]
  decide +kernel
def t16246 : CertTree := (.dual 10000 [(357,p 0x2ebae5a0e4d11ca40c51852882942),(357,p 0xbaeb9283913c62902946),(357,p 0x5d74c841c89a2948),(715,p 0x5d744841c79a2948),(357,p 0x5d344841c7962948)] [])
theorem t16246_ok : checkTreeNode 12 85 8 [1,5,7,3,0,0,4,0,0,0,2] [] [] t16246 = true := by
  decide +kernel
def t16245 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t16245_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,4,0,0,0,2] [7] [] t16245 = true := by
  decide +kernel
def t7497 : CertTree := (.branch false t16245 [(2,t16246),(4,t16247),(5,t16248),(7,t16249),(8,t16250),(9,t16251)])
theorem t7497_ok : checkTreeNode 12 85 7 [1,5,0,3,0,0,4,0,0,0,2] [] [] t7497 = true := by
  dsimp only [t7497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16245_ok,t16246_ok,t16247_ok,t16248_ok,t16249_ok,t16250_ok,t16251_ok]
  decide +kernel
def t2922 : CertTree := (.advance 0 2 t7497)
theorem t2922_ok : checkTreeNode 12 85 6 [1,5,0,3,0,0,4,0,0,0,2] [] [] t2922 = true := by
  dsimp only [t2922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7497_ok]
  decide +kernel
end Pure12L85
