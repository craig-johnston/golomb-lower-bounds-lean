import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230498 : CertTree := (.conflictDup 3 6 6 8)
theorem t230498_ok : checkTreeNode 11 72 19 [3,1,12,9,5,6,18,2,8,7] [] [] t230498 = true := by
  decide +kernel
def t230497 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230497_ok : checkTreeNode 11 72 19 [3,1,12,9,5,6,0,2,8,7] [18] [] t230497 = true := by
  decide +kernel
def t230175 : CertTree := (.branch false t230497 [(6,t230498)])
theorem t230175_ok : checkTreeNode 11 72 18 [3,1,12,9,5,6,0,2,8,7] [] [] t230175 = true := by
  dsimp only [t230175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230497_ok,t230498_ok]
  decide +kernel
def t229476 : CertTree := (.advance 7 10 t230175)
theorem t229476_ok : checkTreeNode 11 72 17 [3,1,12,9,5,6,0,2,8,7] [] [] t229476 = true := by
  dsimp only [t229476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230175_ok]
  decide +kernel
def t227647 : CertTree := (.advance 0 3 t229476)
theorem t227647_ok : checkTreeNode 11 72 16 [3,1,12,9,5,6,0,2,8,7] [] [] t227647 = true := by
  dsimp only [t227647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229476_ok]
  decide +kernel
def t224246 : CertTree := (.advance 8 10 t227647)
theorem t224246_ok : checkTreeNode 11 72 15 [3,1,12,9,5,6,0,2,8,7] [] [] t224246 = true := by
  dsimp only [t224246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227647_ok]
  decide +kernel
def t216351 : CertTree := (.conflictDup 3 6 6 10)
theorem t216351_ok : checkTreeNode 11 72 14 [3,1,0,7,5,13,9,2,8,6] [] [] t216351 = true := by
  decide +kernel
def t216350 : CertTree := (.conflictDup 1 3 8 10)
theorem t216350_ok : checkTreeNode 11 72 14 [3,1,13,7,5,0,9,2,8,6] [] [] t216350 = true := by
  decide +kernel
def t216349 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216349_ok : checkTreeNode 11 72 14 [3,1,0,7,5,0,9,2,8,6] [13] [] t216349 = true := by
  decide +kernel
def t216348 : CertTree := (.conflictDup 3 6 6 10)
theorem t216348_ok : checkTreeNode 11 72 14 [3,1,0,7,5,13,8,2,9,6] [] [] t216348 = true := by
  decide +kernel
def t216347 : CertTree := (.conflictDup 0 3 7 10)
theorem t216347_ok : checkTreeNode 11 72 14 [3,1,13,7,5,0,8,2,9,6] [] [] t216347 = true := by
  decide +kernel
def t216346 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216346_ok : checkTreeNode 11 72 14 [3,1,0,7,5,0,8,2,9,6] [13] [] t216346 = true := by
  decide +kernel
def t216345 : CertTree := (.advance 3 5 t224246)
theorem t216345_ok : checkTreeNode 11 72 14 [3,1,12,9,5,6,0,2,8,7] [] [] t216345 = true := by
  dsimp only [t216345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224246_ok]
  decide +kernel
def t200117 : CertTree := (.branch false t216349 [(2,t216350),(5,t216351)])
theorem t200117_ok : checkTreeNode 11 72 13 [3,1,0,7,5,0,9,2,8,6] [] [] t200117 = true := by
  dsimp only [t200117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216349_ok,t216350_ok,t216351_ok]
  decide +kernel
def t200116 : CertTree := (.branch false t216346 [(2,t216347),(5,t216348)])
theorem t200116_ok : checkTreeNode 11 72 13 [3,1,0,7,5,0,8,2,9,6] [] [] t200116 = true := by
  dsimp only [t200116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216346_ok,t216347_ok,t216348_ok]
  decide +kernel
def t200115 : CertTree := (.conflictDup 3 5 6 8)
theorem t200115_ok : checkTreeNode 11 72 13 [3,1,0,9,5,6,12,2,8,7] [] [] t200115 = true := by
  decide +kernel
def t200114 : CertTree := (.advance 1 3 t216345)
theorem t200114_ok : checkTreeNode 11 72 13 [3,1,12,9,5,6,0,2,8,7] [] [] t200114 = true := by
  dsimp only [t200114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216345_ok]
  decide +kernel
def t200113 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200113_ok : checkTreeNode 11 72 13 [3,1,0,9,5,6,0,2,8,7] [12] [] t200113 = true := by
  decide +kernel
def t200112 : CertTree := (.conflictDup 4 6 6 8)
theorem t200112_ok : checkTreeNode 11 72 13 [3,1,0,6,5,9,12,2,8,7] [] [] t200112 = true := by
  decide +kernel
def t200111 : CertTree := (.dual 2 [(1,p 0x41ce)] [])
theorem t200111_ok : checkTreeNode 11 72 13 [3,1,12,6,5,9,0,2,8,7] [] [] t200111 = true := by
  decide +kernel
def t200110 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200110_ok : checkTreeNode 11 72 13 [3,1,0,6,5,9,0,2,8,7] [12] [] t200110 = true := by
  decide +kernel
def t173009 : CertTree := (.conflictDup 4 6 8 10)
theorem t173009_ok : checkTreeNode 11 72 12 [3,1,0,8,5,11,7,2,10,6] [] [] t173009 = true := by
  decide +kernel
def t173008 : CertTree := (.conflictDup 1 3 7 9)
theorem t173008_ok : checkTreeNode 11 72 12 [3,1,11,8,5,0,7,2,10,6] [] [] t173008 = true := by
  decide +kernel
def t173007 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173007_ok : checkTreeNode 11 72 12 [3,1,0,8,5,0,7,2,10,6] [11] [] t173007 = true := by
  decide +kernel
def t173006 : CertTree := (.advance 3 5 t200117)
theorem t173006_ok : checkTreeNode 11 72 12 [3,1,0,7,5,0,9,2,8,6] [] [] t173006 = true := by
  dsimp only [t173006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200117_ok]
  decide +kernel
def t173005 : CertTree := (.advance 3 5 t200116)
theorem t173005_ok : checkTreeNode 11 72 12 [3,1,0,7,5,0,8,2,9,6] [] [] t173005 = true := by
  dsimp only [t173005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200116_ok]
  decide +kernel
def t173004 : CertTree := (.branch false t200113 [(2,t200114),(6,t200115)])
theorem t173004_ok : checkTreeNode 11 72 12 [3,1,0,9,5,6,0,2,8,7] [] [] t173004 = true := by
  dsimp only [t173004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200113_ok,t200114_ok,t200115_ok]
  decide +kernel
def t173003 : CertTree := (.branch false t200110 [(2,t200111),(6,t200112)])
theorem t173003_ok : checkTreeNode 11 72 12 [3,1,0,6,5,9,0,2,8,7] [] [] t173003 = true := by
  dsimp only [t173003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200110_ok,t200111_ok,t200112_ok]
  decide +kernel
def t138043 : CertTree := (.branch false t173007 [(2,t173008),(5,t173009)])
theorem t138043_ok : checkTreeNode 11 72 11 [3,1,0,8,5,0,7,2,10,6] [] [] t138043 = true := by
  dsimp only [t138043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173007_ok,t173008_ok,t173009_ok]
  decide +kernel
def t138042 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t138042_ok : checkTreeNode 11 72 11 [3,1,0,8,5,10,7,2,0,6] [] [] t138042 = true := by
  decide +kernel
def t138041 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t138041_ok : checkTreeNode 11 72 11 [3,1,10,8,5,0,7,2,0,6] [] [] t138041 = true := by
  decide +kernel
def t138040 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138040_ok : checkTreeNode 11 72 11 [3,1,0,8,5,0,7,2,0,6] [10] [] t138040 = true := by
  decide +kernel
def t138039 : CertTree := (.conflictDup 5 7 7 10)
theorem t138039_ok : checkTreeNode 11 72 11 [3,1,0,8,5,7,10,2,9,6] [] [] t138039 = true := by
  decide +kernel
def t138038 : CertTree := (.conflictDup 1 3 7 9)
theorem t138038_ok : checkTreeNode 11 72 11 [3,1,10,8,5,7,0,2,9,6] [] [] t138038 = true := by
  decide +kernel
def t138037 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138037_ok : checkTreeNode 11 72 11 [3,1,0,8,5,7,0,2,9,6] [10] [] t138037 = true := by
  decide +kernel
def t138036 : CertTree := (.advance 6 8 t173006)
theorem t138036_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,9,2,8,6] [] [] t138036 = true := by
  dsimp only [t138036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173006_ok]
  decide +kernel
def t138035 : CertTree := (.advance 7 9 t173005)
theorem t138035_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,8,2,9,6] [] [] t138035 = true := by
  dsimp only [t138035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173005_ok]
  decide +kernel
def t138034 : CertTree := (.conflictDup 3 5 6 8)
theorem t138034_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,10,2,9,6] [] [] t138034 = true := by
  decide +kernel
def t138033 : CertTree := (.conflictDup 2 4 7 10)
theorem t138033_ok : checkTreeNode 11 72 11 [3,1,10,7,5,8,0,2,9,6] [] [] t138033 = true := by
  decide +kernel
def t138032 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138032_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,0,2,9,6] [10] [] t138032 = true := by
  decide +kernel
def t138031 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t138031_ok : checkTreeNode 11 72 11 [3,1,7,0,5,9,0,2,10,6] [] [] t138031 = true := by
  decide +kernel
def t138030 : CertTree := (.dual 9 [(1,p 0xa94940a49c68a41852082902),(3,p 0x4a52)] [])
theorem t138030_ok : checkTreeNode 11 72 11 [3,1,7,0,5,9,10,2,0,6] [] [] t138030 = true := by
  decide +kernel
def t138029 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t138029_ok : checkTreeNode 11 72 11 [3,1,7,10,5,9,0,2,0,6] [] [] t138029 = true := by
  decide +kernel
def t138028 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138028_ok : checkTreeNode 11 72 11 [3,1,7,0,5,9,0,2,0,6] [10] [] t138028 = true := by
  decide +kernel
def t138027 : CertTree := (.dual 9 [(3,p 0xb1c318818c2)] [])
theorem t138027_ok : checkTreeNode 11 72 11 [3,1,0,0,5,9,10,2,6,7] [] [] t138027 = true := by
  decide +kernel
def t138026 : CertTree := (.conflictDup 3 5 7 10)
theorem t138026_ok : checkTreeNode 11 72 11 [3,1,0,10,5,9,0,2,6,7] [] [] t138026 = true := by
  decide +kernel
def t138025 : CertTree := (.conflictDup 0 3 4 6)
theorem t138025_ok : checkTreeNode 11 72 11 [3,1,10,0,5,9,0,2,6,7] [] [] t138025 = true := by
  decide +kernel
def t138024 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138024_ok : checkTreeNode 11 72 11 [3,1,0,0,5,9,0,2,6,7] [10] [] t138024 = true := by
  decide +kernel
def t138023 : CertTree := (.dual 2 [(1,p 0xd18c50e18c4)] [])
theorem t138023_ok : checkTreeNode 11 72 11 [3,1,0,9,5,0,10,2,6,7] [] [] t138023 = true := by
  decide +kernel
def t138022 : CertTree := (.conflictDup 4 6 7 10)
theorem t138022_ok : checkTreeNode 11 72 11 [3,1,0,9,5,10,0,2,6,7] [] [] t138022 = true := by
  decide +kernel
def t138021 : CertTree := (.conflictDup 0 3 3 5)
theorem t138021_ok : checkTreeNode 11 72 11 [3,1,10,9,5,0,0,2,6,7] [] [] t138021 = true := by
  decide +kernel
def t138020 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138020_ok : checkTreeNode 11 72 11 [3,1,0,9,5,0,0,2,6,7] [10] [] t138020 = true := by
  decide +kernel
def t138019 : CertTree := (.conflictDup 5 7 7 10)
theorem t138019_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,10,2,6,9] [] [] t138019 = true := by
  decide +kernel
def t138018 : CertTree := (.conflictDup 3 5 8 10)
theorem t138018_ok : checkTreeNode 11 72 11 [3,1,0,10,5,7,0,2,6,9] [] [] t138018 = true := by
  decide +kernel
def t138017 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t138017_ok : checkTreeNode 11 72 11 [3,1,10,0,5,7,0,2,6,9] [] [] t138017 = true := by
  decide +kernel
def t138016 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138016_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,0,2,6,9] [10] [] t138016 = true := by
  decide +kernel
def t138015 : CertTree := (.advance 4 6 t173004)
theorem t138015_ok : checkTreeNode 11 72 11 [3,1,0,9,5,6,0,2,8,7] [] [] t138015 = true := by
  dsimp only [t138015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173004_ok]
  decide +kernel
def t138014 : CertTree := (.conflictDup 0 3 7 9)
theorem t138014_ok : checkTreeNode 11 72 11 [3,1,8,0,5,6,0,2,10,7] [] [] t138014 = true := by
  decide +kernel
def t138013 : CertTree := (.conflictDup 0 3 6 8)
theorem t138013_ok : checkTreeNode 11 72 11 [3,1,8,0,5,6,10,2,0,7] [] [] t138013 = true := by
  decide +kernel
def t138012 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t138012_ok : checkTreeNode 11 72 11 [3,1,8,10,5,6,0,2,0,7] [] [] t138012 = true := by
  decide +kernel
def t138011 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138011_ok : checkTreeNode 11 72 11 [3,1,8,0,5,6,0,2,0,7] [10] [] t138011 = true := by
  decide +kernel
def t138010 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t138010_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,10,2,7,8] [] [] t138010 = true := by
  decide +kernel
def t138009 : CertTree := (.conflictDup 3 5 8 10)
theorem t138009_ok : checkTreeNode 11 72 11 [3,1,0,10,5,6,0,2,7,8] [] [] t138009 = true := by
  decide +kernel
def t138008 : CertTree := (.conflictDup 1 3 4 6)
theorem t138008_ok : checkTreeNode 11 72 11 [3,1,10,0,5,6,0,2,7,8] [] [] t138008 = true := by
  decide +kernel
def t138007 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138007_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,0,2,7,8] [10] [] t138007 = true := by
  decide +kernel
def t138006 : CertTree := (.advance 3 5 t173003)
theorem t138006_ok : checkTreeNode 11 72 11 [3,1,0,6,5,9,0,2,8,7] [] [] t138006 = true := by
  dsimp only [t138006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173003_ok]
  decide +kernel
def t138005 : CertTree := (.dual 9 [(1,p 0x4c831431882c518828c2),(1,p 0x318c)] [])
theorem t138005_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,10,2,7,8] [] [] t138005 = true := by
  decide +kernel
def t138004 : CertTree := (.conflictDup 4 6 8 10)
theorem t138004_ok : checkTreeNode 11 72 11 [3,1,0,6,5,10,0,2,7,8] [] [] t138004 = true := by
  decide +kernel
def t138003 : CertTree := (.conflictDup 1 4 7 10)
theorem t138003_ok : checkTreeNode 11 72 11 [3,1,10,6,5,0,0,2,7,8] [] [] t138003 = true := by
  decide +kernel
def t138002 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138002_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,0,2,7,8] [10] [] t138002 = true := by
  decide +kernel
def t99178 : CertTree := (.branch false t138040 [(2,t138041),(5,t138042),(8,t138043)])
theorem t99178_ok : checkTreeNode 11 72 10 [3,1,0,8,5,0,7,2,0,6] [] [] t99178 = true := by
  dsimp only [t99178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138040_ok,t138041_ok,t138042_ok,t138043_ok]
  decide +kernel
def t99177 : CertTree := (.conflictDup 5 7 7 10)
theorem t99177_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,9,2,8,6] [] [] t99177 = true := by
  decide +kernel
def t99176 : CertTree := (.conflictDup 3 5 8 10)
theorem t99176_ok : checkTreeNode 11 72 10 [3,1,0,9,5,7,0,2,8,6] [] [] t99176 = true := by
  decide +kernel
def t99175 : CertTree := (.conflictDup 1 3 7 9)
theorem t99175_ok : checkTreeNode 11 72 10 [3,1,9,0,5,7,0,2,8,6] [] [] t99175 = true := by
  decide +kernel
def t99174 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t99174_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,0,2,8,6] [9] [] t99174 = true := by
  decide +kernel
def t99173 : CertTree := (.branch false t138037 [(2,t138038),(6,t138039)])
theorem t99173_ok : checkTreeNode 11 72 10 [3,1,0,8,5,7,0,2,9,6] [] [] t99173 = true := by
  dsimp only [t99173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138037_ok,t138038_ok,t138039_ok]
  decide +kernel
def t99172 : CertTree := (.dual 10001 [(263,p 0xa94940a49c4a4c2c518820c2),(790,p 0xa94940a49c4a4c24418820c2),(526,p 0x54a4a04a4e24418820c2)] [])
theorem t99172_ok : checkTreeNode 11 72 10 [3,1,0,8,5,7,9,2,0,6] [] [] t99172 = true := by
  decide +kernel
def t99171 : CertTree := (.conflictDup 0 3 3 5)
theorem t99171_ok : checkTreeNode 11 72 10 [3,1,9,8,5,7,0,2,0,6] [] [] t99171 = true := by
  decide +kernel
def t99170 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99170_ok : checkTreeNode 11 72 10 [3,1,0,8,5,7,0,2,0,6] [9] [] t99170 = true := by
  decide +kernel
def t99169 : CertTree := (.advance 7 9 t138036)
theorem t99169_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,9,2,8,6] [] [] t99169 = true := by
  dsimp only [t99169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138036_ok]
  decide +kernel
def t99168 : CertTree := (.conflictDup 4 6 8 10)
theorem t99168_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,0,2,8,6] [] [] t99168 = true := by
  decide +kernel
def t99167 : CertTree := (.conflictDup 2 4 7 10)
theorem t99167_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,0,2,8,6] [] [] t99167 = true := by
  decide +kernel
def t99166 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99166_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,0,2,8,6] [9] [] t99166 = true := by
  decide +kernel
def t99165 : CertTree := (.advance 6 8 t138035)
theorem t99165_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,8,2,9,6] [] [] t99165 = true := by
  dsimp only [t99165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138035_ok]
  decide +kernel
def t99164 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t99164_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,8,2,0,6] [] [] t99164 = true := by
  decide +kernel
def t99163 : CertTree := (.conflictDup 1 3 6 8)
theorem t99163_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,8,2,0,6] [] [] t99163 = true := by
  decide +kernel
def t99162 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t99162_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,8,2,0,6] [9] [] t99162 = true := by
  decide +kernel
def t99161 : CertTree := (.branch false t138032 [(2,t138033),(6,t138034)])
theorem t99161_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,0,2,9,6] [] [] t99161 = true := by
  dsimp only [t99161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138032_ok,t138033_ok,t138034_ok]
  decide +kernel
def t99160 : CertTree := (.dual 10000 [(909,p 0x15292814938a498524a34618828c2),(455,p 0x5252)] [])
theorem t99160_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,9,2,0,6] [] [] t99160 = true := by
  decide +kernel
def t99159 : CertTree := (.conflictDup 0 3 4 6)
theorem t99159_ok : checkTreeNode 11 72 10 [3,1,9,7,5,8,0,2,0,6] [] [] t99159 = true := by
  decide +kernel
def t99158 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99158_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,0,2,0,6] [9] [] t99158 = true := by
  decide +kernel
def t99157 : CertTree := (.conflictDup 0 3 7 9)
theorem t99157_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,0,2,9,6] [] [] t99157 = true := by
  decide +kernel
def t99156 : CertTree := (.conflictDup 0 3 6 8)
theorem t99156_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,9,2,0,6] [] [] t99156 = true := by
  decide +kernel
def t99155 : CertTree := (.branch false t138028 [(3,t138029),(6,t138030),(8,t138031)])
theorem t99155_ok : checkTreeNode 11 72 10 [3,1,7,0,5,9,0,2,0,6] [] [] t99155 = true := by
  dsimp only [t99155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138028_ok,t138029_ok,t138030_ok,t138031_ok]
  decide +kernel
def t99154 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t99154_ok : checkTreeNode 11 72 10 [3,1,7,9,5,0,0,2,0,6] [] [] t99154 = true := by
  decide +kernel
def t99153 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t99153_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,0,2,0,6] [9] [] t99153 = true := by
  decide +kernel
def t99152 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t99152_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,9,2,6,7] [] [] t99152 = true := by
  decide +kernel
def t99151 : CertTree := (.branch false t138024 [(2,t138025),(3,t138026),(6,t138027)])
theorem t99151_ok : checkTreeNode 11 72 10 [3,1,0,0,5,9,0,2,6,7] [] [] t99151 = true := by
  dsimp only [t99151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138024_ok,t138025_ok,t138026_ok,t138027_ok]
  decide +kernel
def t99150 : CertTree := (.branch false t138020 [(2,t138021),(5,t138022),(6,t138023)])
theorem t99150_ok : checkTreeNode 11 72 10 [3,1,0,9,5,0,0,2,6,7] [] [] t99150 = true := by
  dsimp only [t99150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138020_ok,t138021_ok,t138022_ok,t138023_ok]
  decide +kernel
def t99149 : CertTree := (.conflictDup 0 3 8 10)
theorem t99149_ok : checkTreeNode 11 72 10 [3,1,9,0,5,0,0,2,6,7] [] [] t99149 = true := by
  decide +kernel
def t99148 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t99148_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,0,2,6,7] [9] [] t99148 = true := by
  decide +kernel
def t99147 : CertTree := (.branch false t138016 [(2,t138017),(3,t138018),(6,t138019)])
theorem t99147_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,0,2,6,9] [] [] t99147 = true := by
  dsimp only [t99147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138016_ok,t138017_ok,t138018_ok,t138019_ok]
  decide +kernel
def t99146 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t99146_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,9,2,6,0] [] [] t99146 = true := by
  decide +kernel
def t99145 : CertTree := (.dual 9999 [(638,p 0xa94a48a520a94730939441c834618830c2),(213,p 0x54a52452904c939841ca34618828c2)] [])
theorem t99145_ok : checkTreeNode 11 72 10 [3,1,0,9,5,7,0,2,6,0] [] [] t99145 = true := by
  decide +kernel
def t99144 : CertTree := (.dual 16 [(1,p 0xa94a48a520a92730939468c41852082902),(2,p 0x15294914a40939c2908),(1,p 0xa94a48a5202908),(3,p 0x5294)] [])
theorem t99144_ok : checkTreeNode 11 72 10 [3,1,9,0,5,7,0,2,6,0] [] [] t99144 = true := by
  decide +kernel
def t99143 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t99143_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,0,2,6,0] [9] [] t99143 = true := by
  decide +kernel
def t99142 : CertTree := (.conflictDup 5 7 8 10)
theorem t99142_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,9,2,8,7] [] [] t99142 = true := by
  decide +kernel
def t99141 : CertTree := (.advance 7 9 t138015)
theorem t99141_ok : checkTreeNode 11 72 10 [3,1,0,9,5,6,0,2,8,7] [] [] t99141 = true := by
  dsimp only [t99141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138015_ok]
  decide +kernel
def t99140 : CertTree := (.conflictDup 1 3 7 9)
theorem t99140_ok : checkTreeNode 11 72 10 [3,1,9,0,5,6,0,2,8,7] [] [] t99140 = true := by
  decide +kernel
def t99139 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t99139_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,0,2,8,7] [9] [] t99139 = true := by
  decide +kernel
def t99138 : CertTree := (.conflictDup 4 6 7 9)
theorem t99138_ok : checkTreeNode 11 72 10 [3,1,0,8,5,6,0,2,9,7] [] [] t99138 = true := by
  decide +kernel
def t99137 : CertTree := (.conflictDup 4 6 6 8)
theorem t99137_ok : checkTreeNode 11 72 10 [3,1,0,8,5,6,9,2,0,7] [] [] t99137 = true := by
  decide +kernel
def t99136 : CertTree := (.conflictDup 0 3 3 5)
theorem t99136_ok : checkTreeNode 11 72 10 [3,1,9,8,5,6,0,2,0,7] [] [] t99136 = true := by
  decide +kernel
def t99135 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99135_ok : checkTreeNode 11 72 10 [3,1,0,8,5,6,0,2,0,7] [9] [] t99135 = true := by
  decide +kernel
def t99134 : CertTree := (.branch false t138011 [(3,t138012),(6,t138013),(8,t138014)])
theorem t99134_ok : checkTreeNode 11 72 10 [3,1,8,0,5,6,0,2,0,7] [] [] t99134 = true := by
  dsimp only [t99134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138011_ok,t138012_ok,t138013_ok,t138014_ok]
  decide +kernel
def t99133 : CertTree := (.branch false t138007 [(2,t138008),(3,t138009),(6,t138010)])
theorem t99133_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,0,2,7,8] [] [] t99133 = true := by
  dsimp only [t99133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138007_ok,t138008_ok,t138009_ok,t138010_ok]
  decide +kernel
def t99132 : CertTree := (.conflictDup 3 5 6 8)
theorem t99132_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,9,2,8,7] [] [] t99132 = true := by
  decide +kernel
def t99131 : CertTree := (.advance 7 9 t138006)
theorem t99131_ok : checkTreeNode 11 72 10 [3,1,0,6,5,9,0,2,8,7] [] [] t99131 = true := by
  dsimp only [t99131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138006_ok]
  decide +kernel
def t99130 : CertTree := (.conflictDup 2 4 8 10)
theorem t99130_ok : checkTreeNode 11 72 10 [3,1,9,6,5,0,0,2,8,7] [] [] t99130 = true := by
  decide +kernel
def t99129 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99129_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,0,2,8,7] [9] [] t99129 = true := by
  decide +kernel
def t99128 : CertTree := (.conflictDup 3 5 7 9)
theorem t99128_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,0,2,9,7] [] [] t99128 = true := by
  decide +kernel
def t99127 : CertTree := (.conflictDup 3 5 6 8)
theorem t99127_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,9,2,0,7] [] [] t99127 = true := by
  decide +kernel
def t99126 : CertTree := (.conflictDup 0 3 4 6)
theorem t99126_ok : checkTreeNode 11 72 10 [3,1,9,6,5,8,0,2,0,7] [] [] t99126 = true := by
  decide +kernel
def t99125 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99125_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,0,2,0,7] [9] [] t99125 = true := by
  decide +kernel
def t99124 : CertTree := (.branch false t138002 [(2,t138003),(5,t138004),(6,t138005)])
theorem t99124_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,0,2,7,8] [] [] t99124 = true := by
  dsimp only [t99124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138002_ok,t138003_ok,t138004_ok,t138005_ok]
  decide +kernel
def t61063 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t61063_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,8,2,7,6] [] [] t61063 = true := by
  decide +kernel
def t61062 : CertTree := (.conflictDup 4 6 8 10)
theorem t61062_ok : checkTreeNode 11 72 9 [3,1,0,0,5,8,0,2,7,6] [] [] t61062 = true := by
  decide +kernel
def t61061 : CertTree := (.conflictDup 3 5 8 10)
theorem t61061_ok : checkTreeNode 11 72 9 [3,1,0,8,5,0,0,2,7,6] [] [] t61061 = true := by
  decide +kernel
def t61060 : CertTree := (.conflictDup 1 3 7 9)
theorem t61060_ok : checkTreeNode 11 72 9 [3,1,8,0,5,0,0,2,7,6] [] [] t61060 = true := by
  decide +kernel
def t61059 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t61059_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,0,2,7,6] [8] [] t61059 = true := by
  decide +kernel
def t61058 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t61058_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,7,2,8,6] [] [] t61058 = true := by
  decide +kernel
def t61057 : CertTree := (.dual 10001 [(833,p 0x2a5250292712930f2c518828c2),(834,p 0x15292812938b1c318818c2)] [])
theorem t61057_ok : checkTreeNode 11 72 9 [3,1,0,0,5,8,7,2,0,6] [] [] t61057 = true := by
  decide +kernel
def t61056 : CertTree := (.advance 6 8 t99178)
theorem t61056_ok : checkTreeNode 11 72 9 [3,1,0,8,5,0,7,2,0,6] [] [] t61056 = true := by
  dsimp only [t61056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99178_ok]
  decide +kernel
def t61055 : CertTree := (.conflictDup 1 3 6 8)
theorem t61055_ok : checkTreeNode 11 72 9 [3,1,8,0,5,0,7,2,0,6] [] [] t61055 = true := by
  decide +kernel
def t61054 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t61054_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,7,2,0,6] [8] [] t61054 = true := by
  decide +kernel
def t61053 : CertTree := (.branch false t99174 [(2,t99175),(3,t99176),(6,t99177)])
theorem t61053_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,0,2,8,6] [] [] t61053 = true := by
  dsimp only [t61053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99174_ok,t99175_ok,t99176_ok,t99177_ok]
  decide +kernel
def t61052 : CertTree := (.dual 10001 [(833,p 0x2a5250292712930f2c518828c2),(834,p 0x15292812938b1c318818c2)] [])
theorem t61052_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,8,2,0,6] [] [] t61052 = true := by
  decide +kernel
def t61051 : CertTree := (.branch false t99170 [(2,t99171),(6,t99172),(8,t99173)])
theorem t61051_ok : checkTreeNode 11 72 9 [3,1,0,8,5,7,0,2,0,6] [] [] t61051 = true := by
  dsimp only [t61051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99170_ok,t99171_ok,t99172_ok,t99173_ok]
  decide +kernel
def t61050 : CertTree := (.conflictDup 0 3 4 6)
theorem t61050_ok : checkTreeNode 11 72 9 [3,1,8,0,5,7,0,2,0,6] [] [] t61050 = true := by
  decide +kernel
def t61049 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61049_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,0,2,0,6] [8] [] t61049 = true := by
  decide +kernel
def t61048 : CertTree := (.branch false t99166 [(2,t99167),(5,t99168),(6,t99169)])
theorem t61048_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,0,2,8,6] [] [] t61048 = true := by
  dsimp only [t61048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99166_ok,t99167_ok,t99168_ok,t99169_ok]
  decide +kernel
def t61047 : CertTree := (.branch false t99162 [(2,t99163),(5,t99164),(8,t99165)])
theorem t61047_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,8,2,0,6] [] [] t61047 = true := by
  dsimp only [t61047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99162_ok,t99163_ok,t99164_ok,t99165_ok]
  decide +kernel
def t61046 : CertTree := (.branch false t99158 [(2,t99159),(6,t99160),(8,t99161)])
theorem t61046_ok : checkTreeNode 11 72 9 [3,1,0,7,5,8,0,2,0,6] [] [] t61046 = true := by
  dsimp only [t61046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99158_ok,t99159_ok,t99160_ok,t99161_ok]
  decide +kernel
def t61045 : CertTree := (.conflictDup 0 3 3 5)
theorem t61045_ok : checkTreeNode 11 72 9 [3,1,8,7,5,0,0,2,0,6] [] [] t61045 = true := by
  decide +kernel
def t61044 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61044_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,0,2,0,6] [8] [] t61044 = true := by
  decide +kernel
def t61043 : CertTree := (.branch false t99153 [(3,t99154),(5,t99155),(6,t99156),(8,t99157)])
theorem t61043_ok : checkTreeNode 11 72 9 [3,1,7,0,5,0,0,2,0,6] [] [] t61043 = true := by
  dsimp only [t61043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99153_ok,t99154_ok,t99155_ok,t99156_ok,t99157_ok]
  decide +kernel
def t61042 : CertTree := (.branch false t99148 [(2,t99149),(3,t99150),(5,t99151),(6,t99152)])
theorem t61042_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,0,2,6,7] [] [] t61042 = true := by
  dsimp only [t61042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99148_ok,t99149_ok,t99150_ok,t99151_ok,t99152_ok]
  decide +kernel
def t61041 : CertTree := (.branch false t99143 [(2,t99144),(3,t99145),(6,t99146),(9,t99147)])
theorem t61041_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,0,2,6,0] [] [] t61041 = true := by
  dsimp only [t61041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99143_ok,t99144_ok,t99145_ok,t99146_ok,t99147_ok]
  decide +kernel
def t61040 : CertTree := (.branch false t99139 [(2,t99140),(3,t99141),(6,t99142)])
theorem t61040_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,2,8,7] [] [] t61040 = true := by
  dsimp only [t61040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99139_ok,t99140_ok,t99141_ok,t99142_ok]
  decide +kernel
def t61039 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t61039_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,8,2,0,7] [] [] t61039 = true := by
  decide +kernel
def t61038 : CertTree := (.branch false t99135 [(2,t99136),(6,t99137),(8,t99138)])
theorem t61038_ok : checkTreeNode 11 72 9 [3,1,0,8,5,6,0,2,0,7] [] [] t61038 = true := by
  dsimp only [t61038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99135_ok,t99136_ok,t99137_ok,t99138_ok]
  decide +kernel
def t61037 : CertTree := (.advance 1 3 t99134)
theorem t61037_ok : checkTreeNode 11 72 9 [3,1,8,0,5,6,0,2,0,7] [] [] t61037 = true := by
  dsimp only [t61037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99134_ok]
  decide +kernel
def t61036 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61036_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,2,0,7] [8] [] t61036 = true := by
  decide +kernel
def t61035 : CertTree := (.advance 7 9 t99133)
theorem t61035_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,2,7,8] [] [] t61035 = true := by
  dsimp only [t61035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99133_ok]
  decide +kernel
def t61034 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61034_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,8,2,7,0] [] [] t61034 = true := by
  decide +kernel
def t61033 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t61033_ok : checkTreeNode 11 72 9 [3,1,0,8,5,6,0,2,7,0] [] [] t61033 = true := by
  decide +kernel
def t61032 : CertTree := (.conflictDup 1 3 7 9)
theorem t61032_ok : checkTreeNode 11 72 9 [3,1,8,0,5,6,0,2,7,0] [] [] t61032 = true := by
  decide +kernel
def t61031 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t61031_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,2,7,0] [8] [] t61031 = true := by
  decide +kernel
def t61030 : CertTree := (.branch false t99129 [(2,t99130),(5,t99131),(6,t99132)])
theorem t61030_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,2,8,7] [] [] t61030 = true := by
  dsimp only [t61030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99129_ok,t99130_ok,t99131_ok,t99132_ok]
  decide +kernel
def t61029 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t61029_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,8,2,0,7] [] [] t61029 = true := by
  decide +kernel
def t61028 : CertTree := (.branch false t99125 [(2,t99126),(6,t99127),(8,t99128)])
theorem t61028_ok : checkTreeNode 11 72 9 [3,1,0,6,5,8,0,2,0,7] [] [] t61028 = true := by
  dsimp only [t61028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99125_ok,t99126_ok,t99127_ok,t99128_ok]
  decide +kernel
def t61027 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t61027_ok : checkTreeNode 11 72 9 [3,1,8,6,5,0,0,2,0,7] [] [] t61027 = true := by
  decide +kernel
def t61026 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61026_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,2,0,7] [8] [] t61026 = true := by
  decide +kernel
def t61025 : CertTree := (.advance 7 9 t99124)
theorem t61025_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,2,7,8] [] [] t61025 = true := by
  dsimp only [t61025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99124_ok]
  decide +kernel
def t61024 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61024_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,8,2,7,0] [] [] t61024 = true := by
  decide +kernel
def t61023 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t61023_ok : checkTreeNode 11 72 9 [3,1,0,6,5,8,0,2,7,0] [] [] t61023 = true := by
  decide +kernel
def t61022 : CertTree := (.conflictDup 1 3 7 9)
theorem t61022_ok : checkTreeNode 11 72 9 [3,1,8,6,5,0,0,2,7,0] [] [] t61022 = true := by
  decide +kernel
def t61021 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t61021_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,2,7,0] [8] [] t61021 = true := by
  decide +kernel
def t31175 : CertTree := (.branch false t61059 [(2,t61060),(3,t61061),(5,t61062),(6,t61063)])
theorem t31175_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,2,7,6] [] [] t31175 = true := by
  dsimp only [t31175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61059_ok,t61060_ok,t61061_ok,t61062_ok,t61063_ok]
  decide +kernel
def t31174 : CertTree := (.branch false t61054 [(2,t61055),(3,t61056),(5,t61057),(8,t61058)])
theorem t31174_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,7,2,0,6] [] [] t31174 = true := by
  dsimp only [t31174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61054_ok,t61055_ok,t61056_ok,t61057_ok,t61058_ok]
  decide +kernel
def t31173 : CertTree := (.branch false t61049 [(2,t61050),(3,t61051),(6,t61052),(8,t61053)])
theorem t31173_ok : checkTreeNode 11 72 8 [3,1,0,0,5,7,0,2,0,6] [] [] t31173 = true := by
  dsimp only [t31173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61049_ok,t61050_ok,t61051_ok,t61052_ok,t61053_ok]
  decide +kernel
def t31172 : CertTree := (.branch false t61044 [(2,t61045),(5,t61046),(6,t61047),(8,t61048)])
theorem t31172_ok : checkTreeNode 11 72 8 [3,1,0,7,5,0,0,2,0,6] [] [] t31172 = true := by
  dsimp only [t31172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61044_ok,t61045_ok,t61046_ok,t61047_ok,t61048_ok]
  decide +kernel
def t31171 : CertTree := (.advance 1 3 t61043)
theorem t31171_ok : checkTreeNode 11 72 8 [3,1,7,0,5,0,0,2,0,6] [] [] t31171 = true := by
  dsimp only [t31171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61043_ok]
  decide +kernel
def t31170 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t31170_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,2,0,6] [7] [] t31170 = true := by
  decide +kernel
def t31169 : CertTree := (.advance 7 9 t61042)
theorem t31169_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,2,6,7] [] [] t31169 = true := by
  dsimp only [t31169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61042_ok]
  decide +kernel
def t31168 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31168_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,7,2,6,0] [] [] t31168 = true := by
  decide +kernel
def t31167 : CertTree := (.advance 7 9 t61041)
theorem t31167_ok : checkTreeNode 11 72 8 [3,1,0,0,5,7,0,2,6,0] [] [] t31167 = true := by
  dsimp only [t31167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61041_ok]
  decide +kernel
def t31166 : CertTree := (.dual 10000 [(1111,p 0x15294914a4154c831431882c518828c2),(1111,p 0xa528318c),(4445,p 0x5294)] [])
theorem t31166_ok : checkTreeNode 11 72 8 [3,1,0,7,5,0,0,2,6,0] [] [] t31166 = true := by
  decide +kernel
def t31165 : CertTree := (.conflictDup 1 3 7 9)
theorem t31165_ok : checkTreeNode 11 72 8 [3,1,7,0,5,0,0,2,6,0] [] [] t31165 = true := by
  decide +kernel
def t31164 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t31164_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,2,6,0] [7] [] t31164 = true := by
  decide +kernel
def t31163 : CertTree := (.branch false t61036 [(2,t61037),(3,t61038),(6,t61039),(8,t61040)])
theorem t31163_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,0,2,0,7] [] [] t31163 = true := by
  dsimp only [t31163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61036_ok,t61037_ok,t61038_ok,t61039_ok,t61040_ok]
  decide +kernel
def t31162 : CertTree := (.branch false t61031 [(2,t61032),(3,t61033),(6,t61034),(9,t61035)])
theorem t31162_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,0,2,7,0] [] [] t31162 = true := by
  dsimp only [t31162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61031_ok,t61032_ok,t61033_ok,t61034_ok,t61035_ok]
  decide +kernel
def t31161 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t31161_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,7,2,0,0] [] [] t31161 = true := by
  decide +kernel
def t31160 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t31160_ok : checkTreeNode 11 72 8 [3,1,0,7,5,6,0,2,0,0] [] [] t31160 = true := by
  decide +kernel
def t31159 : CertTree := (.conflictDup 0 3 4 6)
theorem t31159_ok : checkTreeNode 11 72 8 [3,1,7,0,5,6,0,2,0,0] [] [] t31159 = true := by
  decide +kernel
def t31158 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t31158_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,0,2,0,0] [7] [] t31158 = true := by
  decide +kernel
def t31157 : CertTree := (.branch false t61026 [(2,t61027),(5,t61028),(6,t61029),(8,t61030)])
theorem t31157_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,0,2,0,7] [] [] t31157 = true := by
  dsimp only [t31157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61026_ok,t61027_ok,t61028_ok,t61029_ok,t61030_ok]
  decide +kernel
def t31156 : CertTree := (.branch false t61021 [(2,t61022),(5,t61023),(6,t61024),(9,t61025)])
theorem t31156_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,0,2,7,0] [] [] t31156 = true := by
  dsimp only [t31156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61021_ok,t61022_ok,t61023_ok,t61024_ok,t61025_ok]
  decide +kernel
def t31155 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t31155_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,7,2,0,0] [] [] t31155 = true := by
  decide +kernel
def t31154 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t31154_ok : checkTreeNode 11 72 8 [3,1,0,6,5,7,0,2,0,0] [] [] t31154 = true := by
  decide +kernel
def t31153 : CertTree := (.conflictDup 0 3 3 5)
theorem t31153_ok : checkTreeNode 11 72 8 [3,1,7,6,5,0,0,2,0,0] [] [] t31153 = true := by
  decide +kernel
def t31152 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t31152_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,0,2,0,0] [7] [] t31152 = true := by
  decide +kernel
def t13051 : CertTree := (.branch false t31170 [(2,t31171),(3,t31172),(5,t31173),(6,t31174),(8,t31175)])
theorem t13051_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,0,2,0,6] [] [] t13051 = true := by
  dsimp only [t13051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31170_ok,t31171_ok,t31172_ok,t31173_ok,t31174_ok,t31175_ok]
  decide +kernel
def t13050 : CertTree := (.branch false t31164 [(2,t31165),(3,t31166),(5,t31167),(6,t31168),(9,t31169)])
theorem t13050_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,0,2,6,0] [] [] t13050 = true := by
  dsimp only [t13050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31164_ok,t31165_ok,t31166_ok,t31167_ok,t31168_ok,t31169_ok]
  decide +kernel
def t13049 : CertTree := (.dual 10002 [(536,p 0x2aa94940a49c990628d2c518828c2),(535,p 0x2aa94940a49c990628d2c418820c2),(358,p 0x2aa94940a49c88c628b24318818c2),(357,p 0x5494a42108),(3928,p 0x5294)] [])
theorem t13049_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,6,2,0,0] [] [] t13049 = true := by
  decide +kernel
def t13048 : CertTree := (.branch false t31158 [(2,t31159),(3,t31160),(6,t31161),(8,t31162),(9,t31163)])
theorem t13048_ok : checkTreeNode 11 72 7 [3,1,0,0,5,6,0,2,0,0] [] [] t13048 = true := by
  dsimp only [t13048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31158_ok,t31159_ok,t31160_ok,t31161_ok,t31162_ok,t31163_ok]
  decide +kernel
def t13047 : CertTree := (.branch false t31152 [(2,t31153),(5,t31154),(6,t31155),(8,t31156),(9,t31157)])
theorem t13047_ok : checkTreeNode 11 72 7 [3,1,0,6,5,0,0,2,0,0] [] [] t13047 = true := by
  dsimp only [t13047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31152_ok,t31153_ok,t31154_ok,t31155_ok,t31156_ok,t31157_ok]
  decide +kernel
def t13046 : CertTree := (.dual 10003 [(870,p 0x2aa94941344731468a41852082902),(1304,p 0x2a99294113463142108),(869,p 0xaa64a503c63182108),(1305,p 0x1525291e318c),(3913,p 0x5294)] [])
theorem t13046_ok : checkTreeNode 11 72 7 [3,1,6,0,5,0,0,2,0,0] [] [] t13046 = true := by
  decide +kernel
def t13045 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t13045_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,0,2,0,0] [6] [] t13045 = true := by
  decide +kernel
def t4193 : CertTree := (.branch false t13045 [(2,t13046),(3,t13047),(5,t13048),(6,t13049),(8,t13050),(9,t13051)])
theorem t4193_ok : checkTreeNode 11 72 6 [3,1,0,0,5,0,0,2,0,0] [] [] t4193 = true := by
  dsimp only [t4193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13045_ok,t13046_ok,t13047_ok,t13048_ok,t13049_ok,t13050_ok,t13051_ok]
  decide +kernel
end Pure11L72
